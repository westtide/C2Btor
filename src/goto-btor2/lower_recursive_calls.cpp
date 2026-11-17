// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#include "lower_recursive_calls.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/find_symbols.h>
#include <util/fresh_symbol.h>
#include <util/pointer_expr.h>
#include <util/replace_symbol.h>
#include <util/replace_expr.h>
#include <util/simplify_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/std_types.h>
#include <util/symbol.h>

#include <goto-programs/goto_model.h>
#include <goto-programs/remove_skip.h>

#include <algorithm>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <string>
#include <set>
#include <vector>

namespace
{
using instructiont = goto_programt::instructiont;

// 诊断开关：C2BTOR_DEBUG_RECURSION=1 时打印每条拒绝路径，便于定位未降低的递归。
static bool recursion_reject(const irep_idt &id, int line, const char *what)
{
  if(std::getenv("C2BTOR_DEBUG_RECURSION") != nullptr)
    std::cerr << "c2btor recursion reject [" << id2string(id) << "] line " << line
              << (what && *what ? what : "") << "\n";
  return false;
}
using symbol_sett = find_symbols_sett;

// `&*p` is exactly `p` (no lvalue-to-rvalue conversion happens for the operand
// of address-of), so a pointer passed as `&(*x)` does not make the automatic
// storage of `x` escape. Stripping that pattern is required by the loop-lifted
// benchmarks, which spell pointer arguments as `&(*b)`.
bool addressed_local(const exprt &expr, const symbol_sett &locals)
{
  if(expr.id() == ID_address_of)
  {
    const exprt &object = to_address_of_expr(expr).object();
    // `&*p` 的值就是 `p` 本身，不构成"取局部变量地址"；继续检查 p 内部是否
    // 还嵌着真正的 address_of（例如 `&*&local`）。
    if(object.id() == ID_dereference)
      return addressed_local(to_dereference_expr(object).pointer(), locals);
    for(const auto &id : find_symbol_identifiers(object))
      if(locals.count(id))
        return true;
  }
  for(const auto &op : expr.operands())
    if(addressed_local(op, locals))
      return true;
  return false;
}

// Defined with the mutual-recursion merging code below; used by the tail-site
// epilogue analysis above.
bool reaches_end_function(
  const goto_programt &body,
  goto_programt::targett target);

static void scc_debug(const std::string &message)
{
  if(std::getenv("C2BTOR_DEBUG_RECURSION") != nullptr)
    std::cerr << "c2btor recursion scc: " << message << "\n";
}

// A same-width conversion between bit-vector C types is bit-preserving, so it
// does not change which value is handed to a parameter and is transparent for
// argument matching (`f((unsigned)x - 1)` advances `x` by one, too).
static bool is_same_width_bitvector(const typet &a, const typet &b)
{
  auto width = [](const typet &t) -> std::optional<std::size_t>
  {
    const irep_idt &id = t.id();
    if(id == ID_signedbv || id == ID_unsignedbv || id == ID_bv || id == ID_c_bool)
      return to_bitvector_type(t).get_width();
    return {};
  };
  const auto wa = width(a), wb = width(b);
  return wa && wb && *wa == *wb;
}

static bool matches_parameter(const exprt &arg, const symbol_exprt &p)
{
  if(arg == p)
    return true;
  if(arg.id() == ID_typecast && is_same_width_bitvector(arg.type(), p.type()))
    return matches_parameter(to_typecast_expr(arg).op(), p);
  return false;
}

// One self call, an acyclic body, and no saved automatic values other than
// reversible parameters. This is a loop transformation, not bounded inlining.
bool lower_linear(
  const irep_idt &id,
  goto_functionst::goto_functiont &function,
  symbol_tablet &symbols)
{
  auto &body = function.body;
  if(body.empty())
    return recursion_reject(id, __LINE__, "");
  const namespacet ns(symbols);
  auto call = body.instructions.end();
  std::vector<goto_programt::targett> nodes;
  std::map<const instructiont *, std::size_t> indices;
  symbol_sett locals, parameters;
  for(const auto &p : function.parameter_identifiers)
  {
    const auto &type = symbols.lookup_ref(p).type;
    if(
      type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
      type.id() != ID_pointer && type.id() != ID_bool && type.id() != ID_c_bool)
      return recursion_reject(id, __LINE__, "");
    locals.insert(p);
    parameters.insert(p);
  }
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    indices[&*it] = nodes.size();
    nodes.push_back(it);
    if(it->is_decl())
    {
      const auto &symbol = it->decl_symbol();
      const auto &type = symbol.type();
      if(
        type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
        type.id() != ID_pointer && type.id() != ID_bool &&
        type.id() != ID_c_bool)
        return recursion_reject(id, __LINE__, "");
      locals.insert(symbol.get_identifier());
    }
    if(
      it->is_function_call() && it->call_function().id() == ID_symbol &&
      to_symbol_expr(it->call_function()).get_identifier() == id)
    {
      if(call != body.instructions.end())
        return recursion_reject(id, __LINE__, "");
      call = it;
    }
  }
  if(
    call == body.instructions.end() ||
    (!call->call_lhs().is_nil() && call->call_lhs().id() != ID_symbol) ||
    call->call_arguments().size() != function.parameter_identifiers.size())
    return recursion_reject(id, __LINE__, "");
  const auto call_index = indices.at(&*call);
  // 空接收左值只说明"调用者丢弃了结果"，推不出函数是 void 的：
  // 一个有返回值的函数若在某处被丢弃结果，用 bool 占位承载结果槽会让
  // 其他调用者读到被截断的值（错 TRUE）。只有返回类型为 empty 才是 void 调用。
  const auto &function_code_type = to_code_type(symbols.lookup_ref(id).type);
  const bool function_returns_void =
    function_code_type.return_type().id() == ID_empty;
  const bool void_call = call->call_lhs().is_nil() && function_returns_void;
  if(call->call_lhs().is_nil() && !function_returns_void)
    return recursion_reject(id, __LINE__, "");
  const symbol_exprt lhs =
    void_call
      ? get_fresh_aux_symbol(
          bool_typet(),
          id2string(id),
          "recursion_void",
          call->source_location(),
          ID_C,
          symbols)
          .symbol_expr()
      : to_symbol_expr(call->call_lhs());
  if(!void_call && parameters.count(lhs.get_identifier()))
    return recursion_reject(id, __LINE__, "");
  const auto end = std::prev(body.instructions.end());
  if(!end->is_end_function())
    return recursion_reject(id, __LINE__, "");

  // 回卷用 `inverse(arg(V))` 还原"调用时刻"的实参值，要求回卷时共享槽里
  // 仍是 `arg(V)`。形参在自调用之后（或基例路径上）被改写时该前提不成立，
  // 回卷会恢复出错误的调用者参数（错 TRUE）。保守起见禁止任何位置写形参。
  const auto writes_parameter = [&](const exprt &lhs) -> bool
  {
    const exprt *current = &lhs;
    while(current->id() == ID_typecast)
      current = &to_typecast_expr(*current).op();
    return current->id() == ID_symbol &&
           parameters.count(to_symbol_expr(*current).get_identifier()) != 0;
  };
  // No addresses of automatic storage may escape a frame. All control-flow
  // edges must go forward, so each activation executes the self call at most
  // once, and the return continuation cannot enter it again.
  for(std::size_t i = 0; i < nodes.size(); ++i)
  {
    const auto &ins = *nodes[i];
    if(
      addressed_local(ins.code(), locals) ||
      (ins.has_condition() && addressed_local(ins.condition(), locals)))
      return recursion_reject(id, __LINE__, "");
    if(ins.is_goto())
      for(const auto &target : ins.targets)
        if(indices.at(&*target) <= i)
          return recursion_reject(id, __LINE__, "");
    if(ins.is_assign() && writes_parameter(ins.assign_lhs()))
      return recursion_reject(id, __LINE__, "");
    if(ins.is_function_call() && writes_parameter(ins.call_lhs()))
      return recursion_reject(id, __LINE__, "");
    if(!(ins.is_decl() || ins.is_dead() || ins.is_assign() || ins.is_goto() ||
         ins.is_assert() || ins.is_assume() || ins.is_skip() ||
         ins.is_location() || ins.is_function_call() ||
         ins.is_set_return_value() || ins.is_end_function()))
      return recursion_reject(id, __LINE__, "");
  }

  // Standard backwards liveness on the acyclic CFG. Scalars that the caller
  // needs after the self call would require a stack and are not handled here.
  std::vector<symbol_sett> live(nodes.size());
  symbol_sett across;
  for(std::size_t r = nodes.size(); r-- > 0;)
  {
    const auto &ins = *nodes[r];
    auto &now = live[r];
    auto merge = [&](std::size_t n)
    { now.insert(live[n].begin(), live[n].end()); };
    if(
      !ins.is_end_function() && !(ins.is_goto() && ins.condition().is_true()) &&
      r + 1 < nodes.size())
      merge(r + 1);
    for(const auto &target : ins.targets)
      merge(indices.at(&*target));
    if(r == call_index)
      across = now;
    if(ins.is_decl())
      now.erase(ins.decl_symbol().get_identifier());
    else if(ins.is_dead())
      now.erase(ins.dead_symbol().get_identifier());
    else if(ins.is_assign())
    {
      if(ins.assign_lhs().id() == ID_symbol)
        now.erase(to_symbol_expr(ins.assign_lhs()).get_identifier());
      else
        find_symbols(ins.assign_lhs(), now);
      find_symbols(ins.assign_rhs(), now);
    }
    else if(ins.is_function_call())
    {
      if(ins.call_lhs().id() == ID_symbol)
        now.erase(to_symbol_expr(ins.call_lhs()).get_identifier());
      else
        find_symbols(ins.call_lhs(), now);
      for(const auto &arg : ins.call_arguments())
        find_symbols(arg, now);
    }
    else if(ins.is_set_return_value())
      find_symbols(ins.return_value(), now);
    if(ins.has_condition())
      find_symbols(ins.condition(), now);
  }
  across.erase(lhs.get_identifier());
  for(const auto &var : across)
    if(locals.count(var) && !parameters.count(var))
      return recursion_reject(id, __LINE__, "");

  // Every argument must be its own parameter plus/minus a constant. Hence
  // updates commute, and their inverse restores the suspended caller exactly.
  std::vector<exprt> inverses;
  std::vector<symbol_exprt> params;
  std::vector<bool> unit_step;
  for(std::size_t i = 0; i < function.parameter_identifiers.size(); ++i)
  {
    auto p =
      symbols.lookup_ref(function.parameter_identifiers[i]).symbol_expr();
    params.push_back(p);
    unit_step.push_back(false);
    auto arg = simplify_expr(call->call_arguments()[i], ns);
    if(matches_parameter(arg, p))
    {
      inverses.push_back(p);
      // 递归推进也可能写在函数体里（n := n - 1; f(n)）。只要体内对 p 的更新
      // 是 p ± 常数，每次激活最多走 2^W 个不同取值，深度仍可用 W 位表示。
      for(std::size_t k = 0; k < call_index; ++k)
      {
        const auto &ins = *nodes[k];
        if(!ins.is_assign())
          continue;
        auto target = ins.assign_lhs();
        while(target.id() == ID_typecast)
          target = to_typecast_expr(target).op();
        if(target != p)
          continue;
        auto rhs = simplify_expr(ins.assign_rhs(), ns);
        if(
          (rhs.id() == ID_plus || rhs.id() == ID_minus) &&
          rhs.operands().size() == 2 && rhs.operands()[0] == p &&
          numeric_cast<mp_integer>(rhs.operands()[1]))
          unit_step[i] = true;
      }
      continue;
    }
    if(
      (arg.id() != ID_plus && arg.id() != ID_minus) ||
      arg.operands().size() != 2 || !matches_parameter(arg.operands()[0], p))
      return recursion_reject(id, __LINE__, "");
    const auto step =
      numeric_cast<mp_integer>(simplify_expr(arg.operands()[1], ns));
    if(!step || !is_same_width_bitvector(arg.type(), p.type()))
      return recursion_reject(id, __LINE__, "");
    const auto step_as_p_type =
      typecast_exprt::conditional_cast(arg.operands()[1], p.type());
    inverses.push_back(
      arg.id() == ID_plus ? exprt(minus_exprt(p, step_as_p_type))
                          : exprt(plus_exprt(p, step_as_p_type)));
    if(p.type().id() == ID_signedbv || p.type().id() == ID_unsignedbv)
    {
      const auto modulus = mp_integer(1)
                           << to_bitvector_type(p.type()).get_width();
      if(*step == 1 || *step == -1 || *step == modulus - 1)
        unit_step[i] = true;
    }
  }

  // Establish a finite descent bound without imposing one: a unit step visits
  // every W-bit parameter value within 2^W steps. Prefix branch decisions may
  // depend only on that parameter; at least one tested value must bypass the
  // self call. Thus at most 2^W-1 suspended frames exist and a W-bit depth is
  // exact, including modular arithmetic after a reported source overflow.
  //
  // 多个参数可能同时以单位步长变化（例如 sum(n-1, m+1)），但决定基例的只有其中
  // 一个；因此逐个候选参数尝试，而不是"最后一个匹配项优先"。
  std::optional<std::size_t> counter_parameter;
  for(std::size_t candidate = 0; candidate < params.size(); ++candidate)
  {
    if(!unit_step[candidate])
      continue;
    const auto &counter = params[candidate];
    bool prefix_ok = true;
    for(std::size_t i = 0; i < call_index && prefix_ok; ++i)
    {
      const auto &ins = *nodes[i];
      if(ins.is_function_call() || ins.is_assume())
        prefix_ok = false;
      else if(ins.is_assign())
      {
        auto target = ins.assign_lhs();
        while(target.id() == ID_typecast)
          target = to_typecast_expr(target).op();
        const auto rhs = simplify_expr(ins.assign_rhs(), ns);
        // 计数器自身的推进（n := n - 1）是递归的一部分，必须放行；
        // 其余前缀赋值只允许给局部量赋常数。
        const bool counter_update =
          target == counter &&
          (rhs.id() == ID_plus || rhs.id() == ID_minus) &&
          rhs.operands().size() == 2 && rhs.operands()[0] == counter &&
          numeric_cast<mp_integer>(rhs.operands()[1]).has_value();
        if(
          !counter_update &&
          (ins.assign_lhs().id() != ID_symbol ||
           !locals.count(to_symbol_expr(ins.assign_lhs()).get_identifier()) ||
           !rhs.is_constant()))
          prefix_ok = false;
      }
      else if(ins.is_goto())
        for(const auto &var : find_symbol_identifiers(ins.condition()))
          if(var != counter.get_identifier())
            prefix_ok = false;
    }
    if(!prefix_ok)
      continue;

    bool base_found = false;
    for(const int value : {0, 1, 2, -1})
    {
      std::size_t i = 0;
      while(i < call_index)
      {
        const auto &ins = *nodes[i];
        if(ins.is_goto())
        {
          auto cond = ins.condition();
          replace_expr(counter, from_integer(value, counter.type()), cond);
          cond = simplify_expr(cond, ns);
          if(!cond.is_true() && !cond.is_false())
            break;
          if(cond.is_true())
          {
            if(ins.targets.size() != 1)
              break;
            i = indices.at(&*ins.targets.front());
            continue;
          }
        }
        ++i;
      }
      if(i > call_index)
      {
        base_found = true;
        break;
      }
    }
    if(base_found)
    {
      counter_parameter = candidate;
      break;
    }
  }
  if(!counter_parameter)
    return recursion_reject(id, __LINE__, "");
  const auto &counter = params[*counter_parameter];

  const auto location = call->source_location();
  auto auxiliary = [&](const typet &type, const char *name)
  {
    return get_fresh_aux_symbol(
             type, id2string(id), name, location, ID_C, symbols)
      .symbol_expr();
  };
  const auto depth = auxiliary(
    unsignedbv_typet(to_bitvector_type(counter.type()).get_width()),
    "recursion_depth");
  const auto result = auxiliary(lhs.type(), "recursion_result");
  const auto entry = body.instructions.begin();
  const auto continuation = std::next(call);
  auto insert_prologue = [&](instructiont ins)
  { body.instructions.insert(entry, std::move(ins)); };
  insert_prologue(goto_programt::make_decl(depth, location));
  insert_prologue(goto_programt::make_decl(result, location));
  insert_prologue(
    goto_programt::make_assignment(
      depth, from_integer(0, depth.type()), location));
  for(auto &ins : body.instructions)
    if(ins.is_set_return_value())
      ins = goto_programt::make_assignment(
        result, ins.return_value(), ins.source_location());

  goto_programt descend;
  auto emit = [&](goto_programt &program, instructiont ins)
  {
    auto target = program.add_instruction();
    *target = std::move(ins);
    return target;
  };
  emit(
    descend,
    goto_programt::make_assignment(
      depth, plus_exprt(depth, from_integer(1, depth.type())), location));
  for(std::size_t i = 0; i < params.size(); ++i)
    emit(
      descend,
      goto_programt::make_assignment(
        params[i], call->call_arguments()[i], location));
  emit(descend, goto_programt::make_goto(entry, location));
  call->turn_into_skip();
  body.insert_before_swap(call, descend);

  end->turn_into_skip();
  const auto done = emit(
    body,
    goto_programt::make_goto(
      end, equal_exprt(depth, from_integer(0, depth.type())), location));
  emit(
    body,
    goto_programt::make_assignment(
      depth, minus_exprt(depth, from_integer(1, depth.type())), location));
  for(std::size_t i = 0; i < params.size(); ++i)
    emit(
      body, goto_programt::make_assignment(params[i], inverses[i], location));
  emit(body, goto_programt::make_assignment(lhs, result, location));
  emit(body, goto_programt::make_goto(continuation, location));
  const auto return_value =
    emit(body, goto_programt::make_set_return_value(result, location));
  done->targets = {return_value};
  emit(body, goto_programt::make_end_function(location));
  body.update();
  return true;
}

// A pure tail call needs no stack: the parameters are updated in place and the
// frame is reused, so the recursion collapses into a loop. No counter parameter
// and no termination argument are needed: the resulting cycle is an ordinary
// GOTO back edge, exactly like a source-level loop. All self-call sites must be
// in tail position; this covers void recursion, pointer-parameter recursion
// (the "recursified" loop benchmarks) and multi-site tail recursion such as
// `return f(n-1)` in several branches.
bool lower_tail_sites(
  const irep_idt &id,
  goto_functionst::goto_functiont &function,
  symbol_tablet &symbols)
{
  auto &body = function.body;
  if(body.empty())
    return recursion_reject(id, __LINE__, "");
  const namespacet ns(symbols);
  std::vector<goto_programt::targett> nodes, sites;
  std::map<const instructiont *, std::size_t> indices;
  symbol_sett locals, parameters;
  for(const auto &p : function.parameter_identifiers)
  {
    const auto &type = symbols.lookup_ref(p).type;
    if(
      type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
      type.id() != ID_pointer && type.id() != ID_bool && type.id() != ID_c_bool)
      return recursion_reject(id, __LINE__, "");
    locals.insert(p);
    parameters.insert(p);
  }
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    indices[&*it] = nodes.size();
    nodes.push_back(it);
    if(it->is_decl())
    {
      const auto &symbol = it->decl_symbol();
      const auto &type = symbol.type();
      if(
        type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
        type.id() != ID_pointer && type.id() != ID_bool &&
        type.id() != ID_c_bool)
        return recursion_reject(id, __LINE__, "");
      locals.insert(symbol.get_identifier());
    }
    if(
      it->is_function_call() && it->call_function().id() == ID_symbol &&
      to_symbol_expr(it->call_function()).get_identifier() == id)
      sites.push_back(it);
  }
  if(sites.empty())
    return recursion_reject(id, __LINE__, "");
  for(const auto &site : sites)
    if(site->call_arguments().size() != function.parameter_identifiers.size())
      return recursion_reject(id, __LINE__, "");

  // 每个自调用点之后必须只有"把调用结果原样返回"的尾声；任何其它操作都说明
  // 该帧在调用返回后仍需工作，必须用栈。
  std::set<std::size_t> epilogue_values;
  for(const auto &site : sites)
  {
    if(indices.at(&*site) == 0)
      return recursion_reject(id, __LINE__, "");
    const auto &lhs = site->call_lhs();
    auto it = std::next(site);
    std::size_t steps = 0;
    for(; it != body.instructions.end(); ++it)
    {
      if(++steps > nodes.size())
        return recursion_reject(id, __LINE__, "");
      if(it->is_end_function())
        break;
      if(it->is_set_return_value())
      {
        if(lhs.is_nil() || it->return_value() != lhs)
          return recursion_reject(id, __LINE__, "");
        epilogue_values.insert(indices.at(&*it));
        continue;
      }
      if(it->is_dead() || it->is_skip() || it->is_location())
        continue;
      if(it->is_goto() && it->condition().is_true() && it->targets.size() == 1 &&
         reaches_end_function(body, it->targets.front()))
        break;
      return recursion_reject(id, __LINE__, "");
    }
    if(it == body.instructions.end())
      return recursion_reject(id, __LINE__, "");
  }

  // 尾声只能顺序进入：跳进尾声中间会破坏"调用结果即返回值"的语义。
  for(std::size_t i = 0; i < nodes.size(); ++i)
  {
    const auto &ins = *nodes[i];
    if(!ins.is_goto())
      continue;
    for(const auto &target : ins.targets)
    {
      // 只有"把调用结果原样返回"的赋值对值语义敏感；DEAD/SKIP 被跳转命中无妨。
      if(epilogue_values.count(indices.at(&*target)))
        return recursion_reject(id, __LINE__, "");
    }
  }

  // 帧复用要求自动变量地址不逃逸，否则重复进入会别名到同一个对象。
  for(std::size_t i = 0; i < nodes.size(); ++i)
  {
    const auto &ins = *nodes[i];
    if(
      addressed_local(ins.code(), locals) ||
      (ins.has_condition() && addressed_local(ins.condition(), locals)))
      return recursion_reject(id, __LINE__, "");
  }

  std::vector<symbol_exprt> params;
  for(const auto &p : function.parameter_identifiers)
    params.push_back(symbols.lookup_ref(p).symbol_expr());
  const auto entry = body.instructions.begin();

  for(const auto &site : sites)
  {
    const auto location = site->source_location();
    auto auxiliary = [&](const typet &type, const char *name)
    {
      return get_fresh_aux_symbol(
               type, id2string(id), name, location, ID_C, symbols)
        .symbol_expr();
    };
    const auto arguments = site->call_arguments();
    std::vector<symbol_exprt> snapshots;
    for(std::size_t i = 0; i < arguments.size(); ++i)
      snapshots.push_back(auxiliary(arguments[i].type(), "tail_argument"));
    for(const auto &snapshot : snapshots)
      body.instructions.insert(
        entry, goto_programt::make_decl(snapshot, location));

    // 参数先快照再写回：f(n+1, n-1) 这类调用不能按顺序就地覆盖。
    goto_programt descend;
    auto emit = [&](goto_programt &program, instructiont ins)
    {
      auto target = program.add_instruction();
      *target = std::move(ins);
      return target;
    };
    for(std::size_t i = 0; i < arguments.size(); ++i)
      emit(
        descend,
        goto_programt::make_assignment(snapshots[i], arguments[i], location));
    for(std::size_t i = 0; i < arguments.size(); ++i)
      emit(
        descend,
        goto_programt::make_assignment(
          params[i],
          typecast_exprt::conditional_cast(snapshots[i], params[i].type()),
          location));
    emit(descend, goto_programt::make_goto(entry, location));

    site->turn_into_skip();
    body.insert_before_swap(site, descend);
  }
  body.update();
  return true;
}

// ---------------------------------------------------------------------------
// Mutual tail recursion.
//
// 一个强连通分量（SCC）里如果**所有**内部调用都在尾位置，那么每个激活帧在
// 调用返回后都无事可做，只需要把被调用者的返回值原样上抛——这样的帧可以复用。
// 于是整个 SCC 可以合并成一个函数，用 PC 选择当前活跃的成员；互递归就变成普
// 通的 GOTO 回边。该变换与"尾调用消除成循环"是同一件事：
//   * 精确（不引入任何深度上界/assume），TRUE 与 FALSE 两个方向都可靠；
//   * 零栈，对 EvenOdd 这种纯尾互递归和 fuzzle 的 1800 个互递归格子同样适用；
//   * 顺带修掉 fuzzle 的转换爆炸：原先把 1800 节点互递归 SCC 交给 goto_inline
//     展开简单路径，耗时 >210 s；合并后 inliner 只需内联一次。
// 只要有一个内部调用不在尾位置（比如 fibo1/fibo2 的结果要相加），就整体放弃，
// 保持 UNKNOWN，绝不改成有界近似。

using call_edgest = std::map<irep_idt, std::set<irep_idt>>;

void tarjan_scc(
  const irep_idt &node,
  const call_edgest &edges,
  std::map<irep_idt, std::size_t> &index,
  std::map<irep_idt, std::size_t> &low_link,
  std::vector<irep_idt> &stack,
  std::set<irep_idt> &on_stack,
  std::size_t &next_index,
  std::vector<std::vector<irep_idt>> &components)
{
  index[node] = low_link[node] = next_index++;
  stack.push_back(node);
  on_stack.insert(node);

  const auto outgoing = edges.find(node);
  if(outgoing != edges.end())
    for(const auto &successor : outgoing->second)
    {
      const auto successor_index = index.find(successor);
      if(successor_index == index.end())
      {
        tarjan_scc(
          successor,
          edges,
          index,
          low_link,
          stack,
          on_stack,
          next_index,
          components);
        low_link[node] = std::min(low_link[node], low_link[successor]);
      }
      else if(on_stack.count(successor) != 0)
        low_link[node] = std::min(low_link[node], successor_index->second);
    }

  if(low_link[node] != index[node])
    return;
  std::vector<irep_idt> component;
  while(true)
  {
    const irep_idt top = stack.back();
    stack.pop_back();
    on_stack.erase(top);
    component.push_back(top);
    if(top == node)
      break;
  }
  components.push_back(std::move(component));
}

// 从 target 顺序执行（SKIP/LOCATION/DEAD 是空操作）是否直接落到 END_FUNCTION。
// C 前端会在分支合流/返回前留下带标签的 SKIP，局部 `remove_skip` 不一定能删掉
// 它们（作为块尾目标会被保留），所以尾声检查必须能看穿这类透明指令。
bool reaches_end_function(
  const goto_programt &body,
  goto_programt::targett target)
{
  std::size_t steps = 0;
  const std::size_t limit = body.instructions.size() + 1;
  auto it = target;
  while(steps++ <= limit)
  {
    if(it == body.instructions.end())
      return false;
    if(it->is_end_function())
      return true;
    if(it->is_dead() || it->is_skip() || it->is_location())
    {
      ++it;
      continue;
    }
    // 合流处的无条件跳转也是透明的（`GOTO` 到 DEAD 再落到 END_FUNCTION 是
    // C 前端给 `if/else if` 生成的常见尾声）。
    if(
      it->is_goto() && it->condition().is_true() && it->targets.size() == 1)
    {
      it = it->targets.front();
      continue;
    }
    return false;
  }
  return false;
}

// 调用点之后只能有"把返回值原样上抛"的尾声：SET_RETURN_VALUE(lhs)、
// DEAD/SKIP/LOCATION 记账、以及返回。任何其它操作说明该帧在调用返回后还要
// 干活，必须用栈——那不是本变换能精确处理的形状，放弃。
bool tail_position(
  const goto_programt &body,
  goto_programt::targett site)
{
  const auto lhs = site->call_lhs();
  auto it = std::next(site);
  for(; it != body.instructions.end(); ++it)
  {
    if(it->is_end_function())
      return true;
    if(it->is_set_return_value())
    {
      if(lhs.is_nil() || it->return_value() != lhs)
        return false;
      continue;
    }
    if(it->is_dead() || it->is_skip() || it->is_location())
      continue;
    if(it->is_goto() && it->condition().is_true() && it->targets.size() == 1 &&
       reaches_end_function(body, it->targets.front()))
      return true;
    return false;
  }
  return false;
}

bool merge_tail_scc(
  const std::vector<irep_idt> &members,
  goto_functionst::function_mapt &functions,
  symbol_tablet &symbols)
{
  if(members.size() < 2)
    return false;
  const namespacet ns(symbols);

  // 1) 合并后的函数只有一个形参表和一个返回类型：SCC 内所有成员的签名必须一致。
  const auto first = functions.find(members.front());
  if(first == functions.end() || !first->second.body_available())
  {
    scc_debug("no body for " + id2string(members.front()));
    return false;
  }
  const typet &return_type = to_code_type(symbols.lookup_ref(members.front()).type)
                               .return_type();
  const std::size_t parameter_count =
    first->second.parameter_identifiers.size();
  std::vector<typet> parameter_types;
  for(const auto &parameter : first->second.parameter_identifiers)
    parameter_types.push_back(symbols.lookup_ref(parameter).type);
  for(const auto &member : members)
  {
    const auto function = functions.find(member);
    if(function == functions.end() || !function->second.body_available())
      return false;
    if(
      to_code_type(symbols.lookup_ref(member).type).return_type() != return_type ||
      function->second.parameter_identifiers.size() != parameter_count)
    {
      scc_debug("signature mismatch: " + id2string(member));
      return false;
    }
    for(std::size_t i = 0; i < parameter_count; ++i)
      if(
        symbols.lookup_ref(function->second.parameter_identifiers[i]).type !=
        parameter_types[i])
      {
        scc_debug("parameter type mismatch: " + id2string(member));
        return false;
      }
  }

  // 2) 帧复用的前提：SCC 内所有调用都在尾位置，且没有自动变量地址逃逸。
  //    内部调用点的实参数必须等于合并后形参表（= parameter_count），否则
  //    合并函数时 `merged_parameters[i]` 会越界（变参互递归可直接 SIGSEGV）。
  const std::set<irep_idt> member_set_snapshot(members.begin(), members.end());
  for(const auto &member : members)
    for(const auto &ins : functions.at(member).body.instructions)
      if(
        ins.is_function_call() && ins.call_function().id() == ID_symbol &&
        member_set_snapshot.count(
          to_symbol_expr(ins.call_function()).get_identifier()) != 0 &&
        ins.call_arguments().size() != parameter_count)
      {
        scc_debug("internal call arity mismatch: " + id2string(member));
        return false;
      }
  std::set<irep_idt> member_set(members.begin(), members.end());
  std::map<irep_idt, std::size_t> member_index;
  for(std::size_t i = 0; i < members.size(); ++i)
    member_index[members[i]] = i;
  for(const auto &member : members)
  {
    auto &function = functions.at(member);
    symbol_sett locals;
    for(const auto &parameter : function.parameter_identifiers)
      locals.insert(parameter);
    for(const auto &ins : function.body.instructions)
    {
      if(ins.is_decl())
        locals.insert(ins.decl_symbol().get_identifier());
      if(
        addressed_local(ins.code(), locals) ||
        (ins.has_condition() && addressed_local(ins.condition(), locals)))
      {
        scc_debug("addressed local in " + id2string(member));
        return false;
      }
    }
    // 逐个调用点做尾位置检查（上面的循环只做 locals 收集与地址逃逸扫描）。
  }
  for(const auto &member : members)
  {
    auto &function = functions.at(member);
    for(auto it = function.body.instructions.begin();
        it != function.body.instructions.end();
        ++it)
    {
      if(
        it->is_function_call() && it->call_function().id() == ID_symbol &&
        member_set.count(
          to_symbol_expr(it->call_function()).get_identifier()) != 0 &&
        !tail_position(function.body, it))
      {
        scc_debug(
          "non-tail call in " + id2string(member) + " to " +
          id2string(
            to_symbol_expr(it->call_function()).get_identifier()));
        return false;
      }
    }
  }

  // 3) 新函数符号与参数符号。
  const source_locationt location =
    first->second.body.instructions.front().source_location();
  std::string merged_base = id2string(members.front()) + "$scc_merged";
  irep_idt merged_id = merged_base;
  for(std::size_t suffix = 0;
      symbols.has_symbol(merged_id) || functions.count(merged_id) != 0;
      ++suffix)
    merged_id = merged_base + "_" + std::to_string(suffix);

  std::size_t pc_width = 1;
  while((std::size_t(1) << pc_width) < members.size())
    ++pc_width;
  const typet pc_type = unsignedbv_typet(pc_width);

  auto fresh_parameter = [&](const typet &type, const std::string &base_name)
  {
    parameter_symbolt symbol;
    symbol.name = id2string(merged_id) + "::" + base_name;
    symbol.base_name = base_name;
    symbol.mode = ID_C;
    symbol.type = type;
    symbol.location = location;
    symbols.insert(symbol);
    return symbol.symbol_expr();
  };

  const symbol_exprt pc = fresh_parameter(pc_type, "pc");
  std::vector<symbol_exprt> merged_parameters;
  code_typet::parameterst code_parameters;
  code_typet::parametert pc_parameter(pc_type);
  pc_parameter.set_identifier(pc.get_identifier());
  code_parameters.push_back(pc_parameter);
  std::vector<irep_idt> parameter_identifiers{pc.get_identifier()};
  for(std::size_t i = 0; i < parameter_count; ++i)
  {
    const auto parameter =
      fresh_parameter(parameter_types[i], "arg_" + std::to_string(i));
    merged_parameters.push_back(parameter);
    code_typet::parametert code_parameter(parameter_types[i]);
    code_parameter.set_identifier(parameter.get_identifier());
    code_parameters.push_back(code_parameter);
    parameter_identifiers.push_back(parameter.get_identifier());
  }
  const code_typet merged_type(code_parameters, return_type);

  symbolt merged_symbol;
  merged_symbol.name = merged_id;
  merged_symbol.base_name = id2string(merged_id);
  merged_symbol.mode = ID_C;
  merged_symbol.type = merged_type;
  merged_symbol.location = location;
  merged_symbol.set_compiled();
  symbols.insert(merged_symbol);

  // 合并后同一个函数体里会出现上千个成员各自的全新局部量。BTOR2 转换器的
  // scalar-LBE 会对每个基本块登记"全部变量"的环境，变量数 × 块数 = O(n^2)：
  // fuzzle 50x50（2500 个格子函数）因此 >210 s。尾调用保证任何时刻只有一个
  // 激活的局部量是活的，所以可以把同类型的局部量合并到同一个（少量）槽位上，
  // 每个块进入时仍会执行自己的 DECL（转换器把 DECL 建模成新鲜输入），语义不变。
  // Share slots across members. Two locals in the same member can be live
  // together, so each gets a distinct slot within that member.
  auto poolable_type = [](const typet &type)
  {
    const irep_idt &id = type.id();
    return id == ID_signedbv || id == ID_unsignedbv || id == ID_bool ||
           id == ID_c_bool || id == ID_bv || id == ID_pointer;
  };
  std::map<typet, std::vector<symbol_exprt>> local_pool;
  auto pooled_local = [&](const typet &type, std::size_t index)
  {
    auto &slots = local_pool[type];
    if(index == slots.size())
      slots.push_back(
        get_fresh_aux_symbol(
          type, id2string(merged_id), "scc_local", location, ID_C, symbols)
          .symbol_expr());
    return slots.at(index);
  };

  // 4) 逐成员生成代码块。参数符号重命名到合并函数的形参；尾调用替换成
  //    "快照实参 -> 写形参 -> 写 PC -> 跳分派"，原位跳转由 GOTO 完成。
  goto_programt dispatch;
  std::vector<goto_programt::targett> dispatch_slots;
  for(std::size_t i = 0; i < members.size(); ++i)
    dispatch_slots.push_back(dispatch.add_instruction());
  goto_programt::targett dispatch_head = dispatch.instructions.begin();
  const auto default_dispatch =
    dispatch.add_instruction(NO_INSTRUCTION_TYPE);

  std::vector<goto_programt> blocks;
  std::vector<goto_programt::targett> block_entries;
  std::vector<goto_programt::targett> block_tail_gotos;
  std::vector<std::pair<
    goto_programt::targett,
    std::vector<const instructiont *>>>
    pending_gotos;

  std::map<const instructiont *, goto_programt::targett> copied;
  for(std::size_t k = 0; k < members.size(); ++k)
  {
    auto &function = functions.at(members[k]);
    replace_symbolt renamer;
    for(std::size_t i = 0; i < parameter_count; ++i)
      renamer.insert(
        symbols.lookup_ref(function.parameter_identifiers[i]).symbol_expr(),
        merged_parameters[i]);
    std::map<typet, std::size_t> local_counts;
    symbol_sett pooled_symbols;
    for(const auto &ins : function.body.instructions)
      if(
        ins.is_decl() && poolable_type(ins.decl_symbol().type()) &&
        pooled_symbols.insert(ins.decl_symbol().get_identifier()).second)
      {
        const auto &type = ins.decl_symbol().type();
        renamer.insert(
          ins.decl_symbol(), pooled_local(type, local_counts[type]++));
      }

    goto_programt block;
    auto begin = function.body.instructions.begin();
    for(auto it = begin; it != function.body.instructions.end(); ++it)
    {
      const bool in_scc_call =
        it->is_function_call() && it->call_function().id() == ID_symbol &&
        member_set.count(
          to_symbol_expr(it->call_function()).get_identifier()) != 0;
      if(in_scc_call)
      {
        const std::size_t target_index =
          member_index.at(to_symbol_expr(it->call_function()).get_identifier());
        auto arguments = it->call_arguments();
        goto_programt descend;
        // 单形参时 `p := arg` 先读后写，天然安全，不需要实参快照——fuzzle 的
        // 每个格子函数都只有一个 cnt 参数，省掉两层指令能显著缩小模型。
        const bool direct = arguments.size() == 1;
        std::vector<symbol_exprt> snapshots;
        if(!direct)
          for(const auto &argument : arguments)
            snapshots.push_back(
              get_fresh_aux_symbol(
                argument.type(),
                id2string(merged_id),
                "scc_tail_argument",
                it->source_location(),
                ID_C,
                symbols)
                .symbol_expr());
        for(std::size_t i = 0; i < arguments.size(); ++i)
        {
          exprt value = arguments[i];
          renamer(value);
          if(direct)
          {
            descend.add(goto_programt::make_assignment(
              merged_parameters[i],
              typecast_exprt::conditional_cast(
                value, merged_parameters[i].type()),
              it->source_location()));
            continue;
          }
          auto &snapshot = snapshots[i];
          descend.add(
            goto_programt::make_decl(snapshot, it->source_location()));
          descend.add(goto_programt::make_assignment(
            snapshot, value, it->source_location()));
        }
        if(!direct)
          for(std::size_t i = 0; i < arguments.size(); ++i)
            descend.add(goto_programt::make_assignment(
              merged_parameters[i],
              typecast_exprt::conditional_cast(
                snapshots[i], merged_parameters[i].type()),
              it->source_location()));
        descend.add(goto_programt::make_assignment(
          pc, from_integer(target_index, pc_type), it->source_location()));
        descend.add(goto_programt::make_goto(dispatch_head, it->source_location()));
        copied[&*it] = descend.instructions.begin();
        block.destructive_append(descend);
        continue;
      }
      if(it->is_end_function())
        continue;
      block.add_instruction();
      const auto copy = std::prev(block.instructions.end());
      *copy = *it;
      // 不同成员里的同名标签（如 ERROR/1/2）合并后可能冲突；属性与错误事件都
      // 由 source_location 携带，这里清掉标签不影响语义。
      copy->labels.clear();
      // 参数 -> 合并函数形参。
      renamer(copy->code_nonconst());
      if(copy->has_condition())
        renamer(copy->condition_nonconst());
      if(copy->is_goto())
      {
        std::vector<const instructiont *> targets;
        for(const auto &target : copy->targets)
          targets.push_back(&*target);
        pending_gotos.emplace_back(copy, std::move(targets));
      }
      copied[&*it] = copy;
    }
    // 每个块末尾补一条"返回/落回合并函数末尾"的占位跳转，稍后统一指向 END。
    block.add_instruction();
    block_tail_gotos.push_back(std::prev(block.instructions.end()));
    block_entries.push_back(block.instructions.begin());
    blocks.push_back(std::move(block));
  }

  for(std::size_t k = 0; k < members.size(); ++k)
    *dispatch_slots[k] = goto_programt::make_goto(
      block_entries[k],
      equal_exprt(pc, from_integer(k, pc_type)),
      location);

  goto_functionst::goto_functiont merged;
  merged.parameter_identifiers = parameter_identifiers;
  merged.body.destructive_append(dispatch);
  for(auto &block : blocks)
    merged.body.destructive_append(block);
  const auto end_location = location;
  const auto end_instruction =
    merged.body.add(goto_programt::make_end_function(end_location));

  for(const auto &pending : pending_gotos)
  {
    std::vector<goto_programt::targett> targets;
    for(const auto *original : pending.second)
    {
      const auto copy = copied.find(original);
      targets.push_back(
        copy == copied.end() ? end_instruction : copy->second);
    }
    pending.first->targets.assign(targets.begin(), targets.end());
  }
  for(const auto &tail : block_tail_gotos)
    *tail = goto_programt::make_goto(end_instruction, location);
  *default_dispatch = goto_programt::make_goto(end_instruction, location);

  // 5) 外部调用点改指向合并函数，并把 PC 作为第一个实参传入。
  for(auto &entry : functions)
  {
    if(member_set.count(entry.first) != 0)
      continue;
    for(auto &ins : entry.second.body.instructions)
    {
      if(!ins.is_function_call() || ins.call_function().id() != ID_symbol)
        continue;
      const auto callee =
        to_symbol_expr(ins.call_function()).get_identifier();
      const auto index = member_index.find(callee);
      if(index == member_index.end())
        continue;
      ins.call_function() = symbol_exprt(merged_id, merged_type);
      ins.call_arguments().insert(
        ins.call_arguments().begin(),
        from_integer(index->second, pc_type));
    }
  }

  // 6) 用合并函数替换整个 SCC。
  functions.erase(merged_id); // 不可能存在，防御性
  functions.emplace(merged_id, std::move(merged));
  for(const auto &member : members)
    functions.erase(member);
  return true;
}

void merge_mutual_tail_recursion(
  goto_functionst::function_mapt &functions,
  symbol_tablet &symbols)
{
  call_edgest edges;
  for(const auto &entry : functions)
    for(const auto &ins : entry.second.body.instructions)
      if(ins.is_function_call() && ins.call_function().id() == ID_symbol)
      {
        const auto callee =
          to_symbol_expr(ins.call_function()).get_identifier();
        if(functions.count(callee) != 0)
          edges[entry.first].insert(callee);
      }

  std::map<irep_idt, std::size_t> index, low_link;
  std::vector<irep_idt> stack;
  std::set<irep_idt> on_stack;
  std::size_t next_index = 0;
  std::vector<std::vector<irep_idt>> components;
  for(const auto &entry : functions)
    if(index.count(entry.first) == 0)
      tarjan_scc(
        entry.first,
        edges,
        index,
        low_link,
        stack,
        on_stack,
        next_index,
        components);

  for(const auto &component : components)
    if(component.size() > 1)
    {
      scc_debug(
        "component size " + std::to_string(component.size()) + " first " +
        id2string(component.front()));
      if(merge_tail_scc(component, functions, symbols))
        scc_debug("merged " + std::to_string(component.size()));
      else
        scc_debug("merge failed " + std::to_string(component.size()));
    }
}

} // namespace

void lower_recursive_calls(goto_modelt &model)
{
  // 分析前先做一遍 skip 归一化。C 前端会在分支合流处留下 SKIP，而全局的
  // remove_skip 在本 pass 之后才运行：那时尾调用尾声里的 `GOTO 2` 才会被改指
  // END_FUNCTION。若此处不归一化，"GOTO 到一个带标签的 SKIP"这样的普通尾声
  // 会被误判成"调用返回后还有工作"，尾递归 lowering 直接放弃。
  // remove_skip 是幂等的语义保持变换，后续全局调用不受影响。
  remove_skip(model);

  auto &functions = model.goto_functions.function_map;
  for(auto &entry : functions)
  {
    if(lower_tail_sites(entry.first, entry.second, model.symbol_table))
      continue;
    lower_linear(entry.first, entry.second, model.symbol_table);
  }

  // 互递归：把"内部调用全在尾位置"的 SCC 合并成 PC 分派循环（零栈、精确）。
  merge_mutual_tail_recursion(functions, model.symbol_table);

  // Preserve evidence of unresolved cycles before goto_inline can replace a
  // recursive call with SKIP. Mark the cyclic functions themselves: unreachable
  // recursive helpers must not prevent conversion of main. This also catches
  // mutual recursion, which a direct-self-call scan misses.
  std::map<irep_idt, std::set<irep_idt>> edges;
  for(const auto &entry : functions)
    for(const auto &ins : entry.second.body.instructions)
      if(ins.is_function_call() && ins.call_function().id() == ID_symbol)
        edges[entry.first].insert(
          to_symbol_expr(ins.call_function()).get_identifier());
  for(auto &entry : functions)
  {
    std::set<irep_idt> visited;
    std::function<bool(const irep_idt &)> reaches_self =
      [&](const irep_idt &node)
    {
      if(!visited.insert(node).second)
        return false;
      for(const auto &next : edges[node])
        if(next == entry.first || reaches_self(next))
          return true;
      return false;
    };
    if(!reaches_self(entry.first))
      continue;
    auto &body = entry.second.body;
    if(body.empty())
      continue;
    codet marker("c2btor_unlowered_recursion");
    marker.set("function", entry.first);
    body.instructions.insert(
      body.instructions.begin(),
      goto_programt::make_other(
        marker, body.instructions.front().source_location()));
  }
  model.goto_functions.update();
}
