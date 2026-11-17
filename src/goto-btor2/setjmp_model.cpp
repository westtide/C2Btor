// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#include "setjmp_model.h"

#include "btor2_type_utils.h"
#include "pre_state_optimization.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/fresh_symbol.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <cstdlib>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace
{
using instructiont = goto_programt::instructiont;
using targett = goto_programt::const_targett;
using objectst = std::set<irep_idt>;

constexpr char frame_entry[] = "c2btor_setjmp_frame_entry";
constexpr char frame_exit[] = "c2btor_setjmp_frame_exit";
constexpr char frame_objects[] = "c2btor_setjmp_frame_objects";

void debug(const std::string &message)
{
  if(std::getenv("C2BTOR_DEBUG_SETJMP") != nullptr)
    std::cerr << "c2btor setjmp: " << message << '\n';
}

const std::set<irep_idt> &setjmp_names()
{
  static const std::set<irep_idt> names{
    "setjmp",
    "_setjmp",
    "sigsetjmp",
    "__sigsetjmp",
    "__builtin_setjmp",
    "__builtin_sigsetjmp",
    "_setjmpex"};
  return names;
}

const std::set<irep_idt> &longjmp_names()
{
  static const std::set<irep_idt> names{
    "longjmp",
    "_longjmp",
    "siglongjmp",
    "__longjmp_chk",
    "__builtin_longjmp"};
  return names;
}

// Recognize a directly named buffer or a pointer whose stability can be checked
// separately. Array decay can hide the underlying object under index zero.
std::optional<irep_idt> buffer_key(exprt expr)
{
  while(expr.id() == ID_typecast)
    expr = to_typecast_expr(expr).op();
  if(expr.id() == ID_address_of)
  {
    expr = to_address_of_expr(expr).object();
    if(expr.id() == ID_index)
    {
      const auto &index = to_index_expr(expr);
      if(index.array().type().id() != ID_array || !index.index().is_zero())
        return {};
      expr = index.array();
    }
    if(expr.id() == ID_symbol && expr.type().id() == ID_array)
      return to_symbol_expr(expr).get_identifier();
    if(expr.id() != ID_dereference)
      return {};
    expr = to_dereference_expr(expr).pointer();
  }
  if(expr.id() != ID_symbol || expr.type().id() != ID_pointer)
    return {};
  return to_symbol_expr(expr).get_identifier();
}

bool stable_buffer_pointer(const goto_programt &body, const symbolt &symbol)
{
  if(symbol.is_static_lifetime)
    return false;
  const auto is_pointer = [&](const exprt &expr)
  {
    return expr.id() == ID_symbol &&
           to_symbol_expr(expr).get_identifier() == symbol.name;
  };
  const instructiont *initialization = nullptr;
  bool alive = false;
  const auto takes_address = [&](const exprt &expr)
  {
    return has_subexpr(
      expr,
      [&](const exprt &part)
      {
        return part.id() == ID_address_of &&
               is_pointer(to_address_of_expr(part).object());
      });
  };
  for(const auto &ins : body.instructions)
  {
    if(
      takes_address(ins.code()) ||
      (ins.has_condition() && takes_address(ins.condition())))
      return false;
    if(ins.is_decl() && is_pointer(ins.decl_symbol()))
    {
      if(alive || initialization)
        return false;
      alive = true;
    }
    if(ins.is_dead() && is_pointer(ins.dead_symbol()))
      alive = false;
    if(ins.is_assign() && is_pointer(ins.assign_lhs()))
    {
      if(!alive || initialization)
        return false;
      initialization = &ins;
    }
    if(ins.is_function_call() && is_pointer(ins.call_lhs()))
      return false;
    if(
      ins.is_other() &&
      (ins.get_other().get_statement() == "c2btor_setjmp" ||
       ins.get_other().get_statement() == "c2btor_longjmp") &&
      (!alive || !initialization))
      return false;
  }
  if(!initialization)
    return false;
  // Control flow cannot skip the initializer or return to it after a save.
  std::set<const instructiont *> before;
  for(const auto &ins : body.instructions)
  {
    if(&ins == initialization)
      break;
    before.insert(&ins);
  }
  for(const auto &ins : body.instructions)
  {
    const bool source_before = before.count(&ins) != 0;
    for(const auto &target : ins.targets)
    {
      const bool target_at_or_before =
        &*target == initialization || before.count(&*target) != 0;
      if(source_before != target_at_or_before)
        return false;
    }
  }
  return true;
}

exprt marker_payload(const instructiont &instruction, std::size_t index)
{
  const auto &operands = instruction.get_other().operands();
  if(index >= operands.size())
    return nil_exprt();
  return operands[index];
}

bool is_jump_marker(const instructiont &instruction, const irep_idt &name)
{
  return instruction.is_other() &&
         instruction.get_other().get_statement() == name;
}

// Only a syntactically named base can rule out an indirect memory effect.
irep_idt lvalue_root(const exprt &lvalue)
{
  if(lvalue.id() == ID_symbol)
    return to_symbol_expr(lvalue).get_identifier();
  if(lvalue.id() == ID_member)
    return lvalue_root(to_member_expr(lvalue).compound());
  if(lvalue.id() == ID_index)
  {
    const auto &array = to_index_expr(lvalue).array();
    if(array.type().id() == ID_array)
      return lvalue_root(array);
  }
  return {};
}

struct accessest
{
  objectst reads;
  objectst writes;
  irep_idt full_definition;
  bool indirect_read = false;
  bool indirect_write = false;

  void read(const exprt &expr, bool address_only = false)
  {
    if(expr.id() == ID_symbol)
    {
      if(!address_only)
        reads.insert(to_symbol_expr(expr).get_identifier());
      return;
    }
    if(expr.id() == ID_address_of)
      read(to_address_of_expr(expr).object(), true);
    else if(expr.id() == ID_member)
      read(to_member_expr(expr).compound(), address_only);
    else if(expr.id() == ID_index)
    {
      const auto &index = to_index_expr(expr);
      const bool through_pointer = index.array().type().id() != ID_array;
      indirect_read |= !address_only && through_pointer;
      read(index.array(), address_only && !through_pointer);
      read(index.index());
    }
    else
    {
      indirect_read |= expr.id() == ID_dereference && !address_only;
      if(expr.id() == ID_side_effect && expr.get(ID_statement) != ID_nondet &&
         expr.get(ID_statement) != ID_allocate)
      {
        indirect_read = indirect_write = true;
        find_symbols_sett mentioned;
        find_symbols(expr, mentioned);
        writes.insert(mentioned.begin(), mentioned.end());
      }
      for(const auto &operand : expr.operands())
        read(operand);
    }
  }

  void write(const exprt &lhs)
  {
    if(lhs.is_nil())
      return;
    read(lhs, true);
    const auto root = lvalue_root(lhs);
    indirect_write |= root.empty();
    if(!root.empty())
      writes.insert(root);
    else if(
      lhs.id() != ID_dereference &&
      !(lhs.id() == ID_index &&
        to_index_expr(lhs).array().type().id() == ID_pointer))
    {
      // An unsupported lvalue form can also write a directly named object
      // (for example, a byte-extract of a local aggregate).
      find_symbols_sett mentioned;
      find_symbols(lhs, mentioned);
      writes.insert(mentioned.begin(), mentioned.end());
    }
    if(lhs.id() == ID_symbol)
      full_definition = root;
  }
};

accessest accesses(const instructiont &instruction, const namespacet &ns)
{
  accessest result;
  if(instruction.has_condition())
    result.read(instruction.condition());
  if(instruction.is_assign())
  {
    result.read(instruction.assign_rhs());
    result.write(instruction.assign_lhs());
  }
  else if(instruction.is_decl())
  {
    // A variable-length declaration can evaluate an earlier local's value.
    find_symbols_sett size_reads;
    find_type_and_expr_symbols(instruction.decl_symbol().type(), size_reads);
    result.reads.insert(size_reads.begin(), size_reads.end());
    result.full_definition = instruction.decl_symbol().get_identifier();
    result.writes.insert(result.full_definition);
  }
  else if(is_jump_marker(instruction, "c2btor_setjmp"))
  {
    const auto buffer = marker_payload(instruction, 0);
    result.read(buffer);
    result.write(marker_payload(instruction, 1));
    // Saving the environment writes the buffer, in addition to the result.
    const auto key = buffer_key(buffer).value();
    if(ns.lookup(key).type.id() == ID_pointer)
      result.indirect_write = true;
    else
      result.writes.insert(key);
  }
  else if(is_jump_marker(instruction, "c2btor_longjmp"))
  {
    result.read(marker_payload(instruction, 0));
    result.read(marker_payload(instruction, 1));
  }
  else if(instruction.is_function_call())
  {
    for(const auto &operand : instruction.call_arguments())
      result.read(operand);
    result.read(instruction.call_function());
    result.write(instruction.call_lhs());
    // A residual call has no general effect summary.
    result.indirect_read = result.indirect_write = true;
  }
  else if(instruction.is_other())
  {
    result.read(instruction.get_other());
    if(instruction.get_other().get_statement() != ID_expression)
    {
      result.indirect_read = result.indirect_write = true;
      result.writes = result.reads;
    }
  }
  else if(instruction.is_set_return_value())
    result.read(instruction.return_value());
  return result;
}

struct jumpt
{
  const instructiont *save;
  const instructiont *resume;
};

struct flow_nodet
{
  targett instruction;
  accessest effects;
  std::vector<std::size_t> successors;
};

bool merge_objects(objectst &into, const objectst &from)
{
  const auto old_size = into.size();
  into.insert(from.begin(), from.end());
  return into.size() != old_size;
}

bool observes_indeterminate(
  const accessest &effects,
  const objectst &indeterminate,
  const objectst &aliased)
{
  for(const auto &id : indeterminate)
    if(effects.reads.count(id) || (effects.indirect_read && aliased.count(id)))
      return true;
  return false;
}

bool check_saved_frame(
  const std::vector<flow_nodet> &flow,
  std::size_t save,
  const std::map<const instructiont *, jumpt> &jumps,
  const pre_state_memory_symbolst &memory)
{
  const auto &marker = flow[save].instruction->get_other();
  const auto &owner = marker.get(ID_function);
  std::size_t first = 0, last = flow.size();
  if(owner != ID_main)
  {
    first = save;
    while(first > 0 &&
          flow[first].instruction->source_location().get(frame_entry) != owner)
      --first;
    last = save;
    while(last < flow.size() &&
          flow[last].instruction->source_location().get(frame_exit) != owner)
      ++last;
    if(owner.empty() || last == flow.size() ||
       flow[first].instruction->source_location().get(frame_entry) != owner)
    {
      debug("cannot identify the original setjmp frame");
      return false;
    }
  }

  objectst candidates, aliased;
  for(const auto &object : marker.find(frame_objects).get_sub())
  {
    candidates.insert(object.id());
    if(memory.arbitrary_pointer_input ||
       memory.addressed_symbols.count(object.id()))
      aliased.insert(object.id());
  }

  struct saved_statet
  {
    bool inactive = false;
    bool active = false;
    objectst written;
  };
  std::vector<saved_statet> before(flow.size());
  before[0].inactive = true;
  std::vector<std::size_t> pending{0};
  objectst may_write;
  while(!pending.empty())
  {
    const auto index = pending.back();
    pending.pop_back();
    const auto &point = flow[index];
    auto state = before[index];
    if(index == save)
      state = {false, true, {}};
    if(state.active)
    {
      for(const auto &id : point.effects.writes)
        if(candidates.count(id))
          state.written.insert(id);
      if(point.effects.indirect_write)
        merge_objects(state.written, aliased);
    }
    const auto jump = jumps.find(&*point.instruction);
    if(jump != jumps.end() && jump->second.save == &*flow[save].instruction)
    {
      if(state.inactive)
      {
        debug("longjmp may reach a save that is inactive");
        return false;
      }
      merge_objects(may_write, state.written);
    }
    for(const auto successor : point.successors)
    {
      // Ordinary exits and jumps to an enclosing frame both end this frame.
      const bool remains_active = state.active && first <= successor &&
                                  successor < last;
      auto &destination = before[successor];
      const bool inactive = state.inactive || !remains_active;
      bool changed = (inactive && !destination.inactive) ||
                     (remains_active && !destination.active);
      destination.inactive |= inactive;
      destination.active |= remains_active;
      if(remains_active)
        changed |= merge_objects(destination.written, state.written);
      if(changed)
        pending.push_back(successor);
    }
  }

  // A second return assigns the setjmp result before entering its successor.
  if(observes_indeterminate(flow[save].effects, may_write, aliased))
    return false;
  may_write.erase(flow[save].effects.full_definition);
  if(may_write.empty())
    return true;

  // Track possible reads before a definite whole-object overwrite. Joins
  // deliberately lose path correlation, and a read on an RHS precedes its kill.
  std::vector<objectst> indeterminate(flow.size());
  indeterminate[save + 1] = std::move(may_write);
  pending.push_back(save + 1);
  while(!pending.empty())
  {
    const auto index = pending.back();
    pending.pop_back();
    auto state = indeterminate[index];
    const auto &point = flow[index];
    if(observes_indeterminate(point.effects, state, aliased))
    {
      debug(
        "may read an indeterminate automatic object after longjmp at " +
        point.instruction->source_location().as_string());
      return false;
    }
    state.erase(point.effects.full_definition);
    for(const auto successor : point.successors)
      if(merge_objects(indeterminate[successor], state))
        pending.push_back(successor);
  }
  return true;
}

bool check_nonlocal_effects(
  const goto_programt &body,
  const std::map<irep_idt, goto_programt::targett> &saves,
  const namespacet &ns)
{
  std::vector<flow_nodet> flow;
  std::map<const instructiont *, std::size_t> indices;
  std::map<const instructiont *, jumpt> jumps;
  objectst restored;
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    indices.emplace(&*it, flow.size());
    flow.push_back({it, accesses(*it, ns), {}});
    if(!is_jump_marker(*it, "c2btor_longjmp"))
      continue;
    const auto key = buffer_key(marker_payload(*it, 0)).value();
    const auto save = saves.find(key);
    if(save == saves.end() || std::next(save->second) == body.instructions.end())
    {
      debug("longjmp without landing: " + id2string(key));
      return false;
    }
    // The restoration edge evaluates and assigns the saved result lvalue
    // before entering the successor of setjmp.
    flow.back().effects.write(marker_payload(*save->second, 1));
    jumps.emplace(&*it, jumpt{&*save->second, &*std::next(save->second)});
    restored.insert(key);
  }
  if(jumps.empty())
    return true;
  for(auto &point : flow)
  {
    const auto jump = jumps.find(&*point.instruction);
    if(jump != jumps.end())
      point.successors.push_back(indices.at(jump->second.resume));
    else
      for(const auto successor : body.get_successors(point.instruction))
        point.successors.push_back(indices.at(&*successor));
  }
  const auto memory = scan_pre_state_memory_symbols(body, ns);
  for(const auto &key : restored)
    if(!check_saved_frame(flow, indices.at(&*saves.at(key)), jumps, memory))
      return false;
  return true;
}

} // namespace

bool instrument_nonlocal_jumps(goto_modelt &model)
{
  bool found = false;
  const namespacet ns(model.symbol_table);
  for(auto &entry : model.goto_functions.function_map)
  {
    auto &body = entry.second.body;
    bool changed = false;
    bool saves_environment = false;
    irept automatic_objects;
    for(auto &instruction : body.instructions)
    {
      if(!instruction.is_function_call() || instruction.call_function().id() != ID_symbol)
        continue;
      const auto &name =
        to_symbol_expr(instruction.call_function()).get_identifier();
      const bool is_setjmp = setjmp_names().count(name) != 0;
      const bool is_longjmp = longjmp_names().count(name) != 0;
      if(!is_setjmp && !is_longjmp)
        continue;
      if(instruction.call_arguments().empty())
        continue;
      // 任务自带实现时保留其普通语义（与旧检测逻辑一致）。
      const auto callee = model.goto_functions.function_map.find(name);
      if(
        callee != model.goto_functions.function_map.end() &&
        callee->second.body_available() &&
        id2string(
          callee->second.body.instructions.front().source_location().get_file())
            .find("<builtin-library-") != 0)
        continue;
      const auto location = instruction.source_location();
      codet marker(is_setjmp ? "c2btor_setjmp" : "c2btor_longjmp");
      marker.add_source_location() = location;
      marker.copy_to_operands(instruction.call_arguments().front());
      if(is_setjmp)
      {
        if(!saves_environment)
        {
          // Record ownership before inlining puts unrelated local objects
          // into the same GOTO body and relocates parameter declarations.
          objectst declarations;
          for(const auto &id : entry.second.parameter_identifiers)
            if(!id.empty())
              declarations.insert(id);
          for(const auto &ins : body.instructions)
            if(ins.is_decl())
              declarations.insert(ins.decl_symbol().get_identifier());
          for(const auto &id : declarations)
          {
            const auto &symbol = ns.lookup(id);
            if(symbol.is_lvalue && !symbol.is_static_lifetime &&
               !symbol.is_auxiliary && !symbol.type.get_bool(ID_C_volatile) &&
               !follow_tag_type(symbol.type, ns).get_bool(ID_C_volatile))
              automatic_objects.get_sub().emplace_back(id);
          }
          saves_environment = true;
        }
        marker.set(ID_function, entry.first);
        marker.add(frame_objects) = automatic_objects;
        marker.copy_to_operands(instruction.call_lhs());
      }
      else if(instruction.call_arguments().size() > 1)
        marker.copy_to_operands(instruction.call_arguments()[1]);
      else
        marker.copy_to_operands(from_integer(1, signed_int_type()));
      auto replacement = goto_programt::make_other(marker, location);
      replacement.labels = instruction.labels;
      instruction = std::move(replacement);
      changed = true;
      found = true;
    }
    if(saves_environment && entry.first != ID_main)
    {
      // A separate entry survives rewriting the original first instruction.
      auto location = body.instructions.front().source_location();
      location.set(frame_entry, entry.first);
      body.instructions.push_front(goto_programt::make_location(location));
      body.instructions.back().source_location_nonconst().set(
        frame_exit, entry.first);
    }
    if(changed)
      body.update();
  }
  if(found)
    model.goto_functions.update();
  return found;
}

bool lower_nonlocal_jumps(goto_modelt &model)
{
  // 只处理会被转换成 BTOR2 的那份函数体（内联后的 main）。其它函数体里
  // 残留的标记属于未被内联、也不会被转换的代码。
  const auto main_entry = model.goto_functions.function_map.find(ID_main);
  if(main_entry == model.goto_functions.function_map.end() ||
     main_entry->second.body.empty())
    return true;
  auto &body = main_entry->second.body;

  // 第一遍：为每个缓冲区确定唯一的落地位置。
  std::map<irep_idt, goto_programt::targett> saves;
  std::set<irep_idt> referenced_buffers;
  bool has_longjmp = false;
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(!it->is_other())
      continue;
    const auto &statement = it->get_other().get_statement();
    if(statement != "c2btor_setjmp" && statement != "c2btor_longjmp")
      continue;
    const auto key = buffer_key(marker_payload(*it, 0));
    if(!key)
    {
      debug(
        "unsupported buffer expression: " + marker_payload(*it, 0).pretty());
      return false;
    }
    referenced_buffers.insert(*key);
    if(statement == "c2btor_longjmp")
      has_longjmp = true;
    else if(!saves.emplace(*key, it).second)
    {
      debug("ambiguous buffer " + id2string(*key));
      return false;
    }
  }
  if(saves.empty())
    return !has_longjmp;
  for(const auto &key : referenced_buffers)
  {
    const auto &symbol = model.symbol_table.lookup_ref(key);
    if(
      symbol.type.id() == ID_pointer &&
      (referenced_buffers.size() != 1 || !stable_buffer_pointer(body, symbol)))
    {
      debug("cannot prove a stable buffer pointer: " + id2string(key));
      return false;
    }
  }
  if(has_longjmp &&
     !check_nonlocal_effects(body, saves, namespacet(model.symbol_table)))
    return false;  // setjmp 保存环境会写入缓冲区；C11 6.5p7 允许按字符类型读对象表示，
  // 所以如果用户代码可能观察这些字节，就不能把保存操作省掉。保守判据：
  // 任何非 marker 指令提到缓冲区符号（读或写）即拒转。
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(
      is_jump_marker(*it, "c2btor_setjmp") ||
      is_jump_marker(*it, "c2btor_longjmp"))
      continue;
    // 声明/销毁缓冲区本身不观察其中的字节（局部 jmp_buf 只有 DECL/DEAD）。
    if(it->is_decl() || it->is_dead())
      continue;
    for(const auto &key : referenced_buffers)
    {
      // 指针型缓冲区（`jmp_buf *p`）的"提到符号"通常只是把指针/解引用传给
      // setjmp 参数，不构成对已保存字节的观察；这里只对数组型缓冲区做检查。
      if(model.symbol_table.lookup_ref(key).type.id() == ID_pointer)
        continue;
      // 对整个缓冲区符号的赋值（如 `buf = malloc(...)`、`*p = ...` 的指针赋值）
      // 只是定义，不暴露已有字节；其余任何提到缓冲区符号的指令都按"可能观察"处理。
      const bool whole_write =
        it->is_assign() && it->assign_lhs().id() == ID_symbol &&
        to_symbol_expr(it->assign_lhs()).get_identifier() == key;
      if(whole_write)
        continue;
      if(
        has_symbol_expr(it->code(), key, true) ||
        (it->has_condition() && has_symbol_expr(it->condition(), key, true)))
      {
        debug("observable jmp_buf bytes: " + id2string(key));
        return false;
      }
    }
  }

  // 只清理本 pass 自己插入的帧入口 LOCATION。若按 source_location 属性盲扫，
  // 会连带把其它 pass 继承该属性造出的证据 instruction（例如
  // c2btor_unlowered_recursion 标记）改成 SKIP，导致未降级的递归被静默忽略。
  for(auto &instruction : body.instructions)
    if(
      instruction.is_location() &&
      !instruction.source_location().get(frame_entry).empty())
      instruction.turn_into_skip();

  // 跳跃值通道；longjmp 的第二个参数是 int，这里用 32 位整数承载。
  const auto location = body.instructions.front().source_location();
  const auto jump_value =
    get_fresh_aux_symbol(
      signed_int_type(), "c2btor_setjmp", "jump_value", location, ID_C,
      model.symbol_table)
      .symbol_expr();
  body.instructions.insert(
    body.instructions.begin(),
    goto_programt::make_decl(jump_value, location));

  // 第二遍：把每个 setjmp 站点改写成"返回两次"，并记下落地指令。
  std::map<irep_idt, goto_programt::targett> landings;
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(!it->is_other() || it->get_other().get_statement() != "c2btor_setjmp")
      continue;
    const auto key = buffer_key(marker_payload(*it, 0)).value();
    const auto lhs = marker_payload(*it, 1);
    const auto here = it->source_location();
    const auto after = std::next(it);

    goto_programt prelude;
    const auto &buffer = model.symbol_table.lookup_ref(key);
    if(buffer.type.id() == ID_pointer)
      prelude.add(
        goto_programt::make_assumption(
          notequal_exprt(
            buffer.symbol_expr(),
            null_pointer_exprt(to_pointer_type(buffer.type))),
          here));
    if(!lhs.is_nil())
    {
      auto assign = prelude.add_instruction();
      *assign =
        goto_programt::make_assignment(lhs, from_integer(0, lhs.type()), here);
    }
    auto jump = prelude.add_instruction();
    *jump = goto_programt::make_goto(after, here);
    it->turn_into_skip();
    body.insert_before_swap(it, prelude);

    if(lhs.is_nil())
      landings[key] = after;
    else
      landings[key] = body.instructions.insert(
        after,
        goto_programt::make_assignment(
          lhs,
          typecast_exprt::conditional_cast(jump_value, lhs.type()),
          here));
  }

  // 第三遍：把 longjmp 改成"写值 + 直接跳转"。
  bool ok = true;
  for(auto it = body.instructions.begin(); it != body.instructions.end(); ++it)
  {
    if(!it->is_other() || it->get_other().get_statement() != "c2btor_longjmp")
      continue;
    const auto key = buffer_key(marker_payload(*it, 0)).value();
    const auto target = landings.find(key);
    if(target == landings.end())
    {
      debug("longjmp without landing: " + id2string(key));
      ok = false;
      continue;
    }
    const auto value = marker_payload(*it, 1);
    const auto here = it->source_location();
    goto_programt jump;
    // C11 7.13.2.1: `longjmp(env, 0)` makes the matching `setjmp` return 1, not
    // 0. Without this the model would take the "first return" branch again.
    auto stored =
      typecast_exprt::conditional_cast(value, jump_value.type());
    stored = if_exprt(
      equal_exprt(stored, from_integer(0, stored.type())),
      from_integer(1, stored.type()),
      stored);
    auto store = jump.add_instruction();
    *store = goto_programt::make_assignment(jump_value, stored, here);
    auto branch = jump.add_instruction();
    *branch = goto_programt::make_goto(target->second, here);
    it->turn_into_skip();
    body.insert_before_swap(it, jump);
  }

  // 未被内联的函数体里可能还留着标记；它们不会被转换，清掉以免混淆。
  for(auto &entry : model.goto_functions.function_map)
  {
    if(&entry.second.body == &body)
      continue;
    for(auto &instruction : entry.second.body.instructions)
      if(
        instruction.is_other() &&
        (instruction.get_other().get_statement() == "c2btor_setjmp" ||
         instruction.get_other().get_statement() == "c2btor_longjmp"))
        instruction.turn_into_skip();
    entry.second.body.update();
  }
  body.update();
  model.goto_functions.update();
  return ok;
}
