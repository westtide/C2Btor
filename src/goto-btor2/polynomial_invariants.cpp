// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#include "polynomial_invariants.h"

#include "pre_state_optimization.h"

#include <goto-programs/goto_program.h>
#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/find_symbols.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <util/symbol_table.h>

#include <algorithm>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace
{
struct budgett : std::runtime_error
{
  explicit budgett(const std::string &what) : std::runtime_error(what) {}
};
struct declinedt : std::runtime_error
{
  explicit declinedt(const std::string &what) : std::runtime_error(what) {}
};

bool integer(const typet &type)
{
  return (type.id() == ID_signedbv || type.id() == ID_unsignedbv) &&
         !type.get_bool(ID_C_volatile) && !type.get_bool(ID_C_atomic);
}
std::size_t width(const typet &type)
{
  return integer(type) ? to_bitvector_type(type).get_width() : 0;
}
using monomialt = std::vector<exprt>;
using polynomialt = std::map<monomialt, mp_integer>;
using rulest = std::map<exprt, polynomialt>;
using statet = std::map<irep_idt, exprt>;

class ringt
{
  const namespacet &ns;
  const std::set<irep_idt> &modified;
  const polynomial_invariant_optionst &options;
  mp_integer modulus;

  void check(const polynomialt &p) const
  {
    if(p.size() > options.term_budget)
      throw budgett("polynomial term budget");
    for(const auto &term : p)
      if(term.first.size() > options.degree_budget)
        throw budgett("polynomial degree budget");
  }
  mp_integer coefficient(mp_integer value) const
  {
    value %= modulus;
    if(value < 0)
      value += modulus;
    return value;
  }

public:
  std::size_t bits;
  ringt(
    const namespacet &ns,
    const std::set<irep_idt> &modified,
    const polynomial_invariant_optionst &options,
    std::size_t bits)
    : ns(ns), modified(modified), options(options),
      modulus(mp_integer(1) << bits), bits(bits)
  {
  }
  polynomialt clean(polynomialt p) const
  {
    for(auto it = p.begin(); it != p.end();)
    {
      it->second = coefficient(it->second);
      if(it->second == 0)
        it = p.erase(it);
      else
        ++it;
    }
    check(p);
    return p;
  }
  polynomialt constant(const mp_integer &value) const
  {
    return clean({{monomialt{}, value}});
  }
  polynomialt add(polynomialt lhs, const polynomialt &rhs, bool subtract = false) const
  {
    for(const auto &term : rhs)
      lhs[term.first] += subtract ? -term.second : term.second;
    return clean(std::move(lhs));
  }
  polynomialt multiply(const polynomialt &lhs, const polynomialt &rhs) const
  {
    polynomialt result;
    for(const auto &left : lhs)
      for(const auto &right : rhs)
      {
        monomialt product = left.first;
        product.insert(product.end(), right.first.begin(), right.first.end());
        std::sort(product.begin(), product.end());
        if(product.size() > options.degree_budget)
          throw budgett("polynomial degree budget");
        result[product] += left.second * right.second;
        if(result.size() > options.term_budget)
          throw budgett("polynomial term budget");
      }
    return clean(std::move(result));
  }
  std::optional<polynomialt> parse(const exprt &expr) const
  {
    if(width(expr.type()) != bits)
      return {};
    if(expr.id() == ID_constant)
    {
      const auto value = numeric_cast<mp_integer>(expr);
      return value ? std::optional<polynomialt>(constant(*value)) : std::nullopt;
    }
    if(expr.id() == ID_symbol)
      return polynomialt{{monomialt{expr}, 1}};
    if(expr.id() == ID_typecast && expr.operands().size() == 1)
    {
      if(expr.operands()[0].id() == ID_constant)
      {
        const auto folded = simplify_expr(expr, ns);
        return folded == expr ? std::nullopt : parse(folded);
      }
      if(width(expr.operands()[0].type()) == bits)
        return parse(expr.operands()[0]);
      if(!integer(expr.operands()[0].type()))
        return {};
      // A mixed-width cast is one uninterpreted stable parameter, never a
      // ring homomorphism. Changing source variables cannot use this shortcut.
      const auto stable = [&](const auto &self, const exprt &operand) -> bool
      {
        if(operand.id() != ID_symbol && operand.id() != ID_constant &&
           operand.id() != ID_typecast && operand.id() != ID_plus &&
           operand.id() != ID_minus && operand.id() != ID_mult &&
           operand.id() != ID_unary_minus)
          return false;
        return std::all_of(operand.operands().begin(), operand.operands().end(),
          [&](const exprt &child) { return self(self, child); });
      };
      // In particular, two syntactically identical casts of a nondeterministic
      // sample do not denote one stable value and must never cancel here.
      if(!stable(stable, expr.operands()[0]))
        return {};
      for(const auto &id : find_symbol_identifiers(expr.operands()[0]))
        if(modified.count(id))
          return {};
      // Destination signedness only changes the interpretation of these W
      // bits. Preserve the complete source expression and its signedness:
      // that source determines sign extension versus zero extension.
      const typecast_exprt atom(expr.operands()[0], unsignedbv_typet(bits));
      return polynomialt{{monomialt{atom}, 1}};
    }
    if(expr.id() == ID_unary_minus && expr.operands().size() == 1)
    {
      const auto operand = parse(expr.operands()[0]);
      return operand ? std::optional<polynomialt>(add({}, *operand, true))
                     : std::nullopt;
    }
    if(expr.operands().size() < 2 ||
       (expr.id() != ID_plus && expr.id() != ID_minus && expr.id() != ID_mult))
      return {};
    auto value = parse(expr.operands()[0]);
    if(!value)
      return {};
    for(std::size_t i = 1; i < expr.operands().size(); ++i)
    {
      const auto operand = parse(expr.operands()[i]);
      if(!operand)
        return {};
      value = expr.id() == ID_mult
                ? multiply(*value, *operand)
                : add(*value, *operand, expr.id() == ID_minus);
    }
    return value;
  }
  polynomialt reduce(const polynomialt &value, const rulest &rules) const
  {
    polynomialt result;
    for(const auto &term : value)
    {
      auto product = constant(term.second);
      for(const auto &atom : term.first)
      {
        const auto rule = rules.find(atom);
        product = multiply(
          product, rule == rules.end() ? polynomialt{{monomialt{atom}, 1}}
                                      : reduce(rule->second, rules));
      }
      result = add(std::move(result), product);
    }
    return result;
  }
  void orient(const polynomialt &original, rulest &rules) const
  {
    const auto p = reduce(original, rules);
    for(const auto &term : p)
    {
      if(term.first.size() != 1 || term.first.front().id() != ID_symbol ||
         (term.second != 1 && term.second != modulus - 1))
        continue;
      const auto atom = term.first.front();
      if(rules.count(atom))
        continue;
      bool unique = true;
      for(const auto &other : p)
        if(other.first != term.first &&
           std::find(other.first.begin(), other.first.end(), atom) != other.first.end())
          unique = false;
      if(!unique)
        continue;
      auto rhs = p;
      rhs.erase(term.first);
      if(term.second == 1)
        rhs = add({}, rhs, true);
      rules.emplace(atom, clean(std::move(rhs)));
      return;
    }
  }
  exprt expression(const polynomialt &p, const typet &type) const
  {
    exprt result = from_integer(0, type);
    for(const auto &term : p)
    {
      exprt product = from_integer(term.second, type);
      for(const auto &atom : term.first)
        product = mult_exprt(product, typecast_exprt::conditional_cast(atom, type));
      result = plus_exprt(result, product);
    }
    return simplify_expr(result, ns);
  }
};

struct candidatet
{
  exprt equality;
  polynomialt value;
  bool proved = false;
};

class analysist
{
  using instructiont = goto_programt::instructiont;
  goto_programt &program;
  const namespacet &ns;
  polynomial_invariant_optionst options;
  polynomial_invariant_reportt report;
  std::vector<goto_programt::targett> order;
  std::map<const instructiont *, std::size_t> positions;
  std::vector<std::vector<std::size_t>> edges;
  std::set<std::size_t> reachable, loop;
  std::size_t header = 0, fresh = 0, visits = 0, paths = 0;
  std::set<irep_idt> modified;
  std::set<irep_idt> reserved_identifiers;
  std::set<irep_idt> havoc_identifiers;
  std::vector<statet> entries, backedges;
  std::map<std::size_t, std::vector<statet>> contexts;
  std::vector<std::set<std::size_t>> dominators;

  std::size_t expression_nodes(const exprt &expr) const
  {
    std::size_t result = 1;
    for(const auto &operand : expr.operands())
    {
      result += expression_nodes(operand);
      if(result > options.context_budget)
        throw budgett("symbolic expression budget");
    }
    return result;
  }
  exprt unknown(const typet &type)
  {
    irep_idt identifier;
    do
      identifier = "__c2btor_poly_havoc$" + std::to_string(++fresh);
    while(!reserved_identifiers.insert(identifier).second);
    havoc_identifiers.insert(identifier);
    return symbol_exprt(identifier, type);
  }
  exprt evaluate(const exprt &expr, const statet &state) const
  {
    if(expr.id() == ID_symbol)
    {
      const auto found = state.find(to_symbol_expr(expr).get_identifier());
      return found == state.end() ? expr : found->second;
    }
    exprt value = expr;
    for(auto &operand : value.operands())
      operand = evaluate(operand, state);
    expression_nodes(value);
    // Do not invoke the general algebraic simplifier here: division/shift
    // totalization and fresh samples are outside this ring proof contract.
    return value;
  }
  void transfer(const instructiont &instruction, statet &state)
  {
    if(instruction.is_decl() || instruction.is_dead())
    {
      const auto &symbol = instruction.is_decl() ? instruction.decl_symbol()
                                                : instruction.dead_symbol();
      state[symbol.get_identifier()] = unknown(symbol.type());
    }
    else if(instruction.is_assign())
    {
      const auto &lhs = to_symbol_expr(instruction.assign_lhs());
      auto rhs = evaluate(instruction.assign_rhs(), state);
      const auto pure = [&](const auto &self, const exprt &expr) -> bool
      {
        if(
          expr.id() != ID_symbol && expr.id() != ID_constant &&
          expr.id() != ID_typecast && expr.id() != ID_plus &&
          expr.id() != ID_minus && expr.id() != ID_mult &&
          expr.id() != ID_unary_minus)
          return false;
        return std::all_of(expr.operands().begin(), expr.operands().end(),
          [&](const exprt &operand) { return self(self, operand); });
      };
      if(!pure(pure, rhs))
        rhs = unknown(lhs.type());
      else
        rhs = typecast_exprt::conditional_cast(rhs, lhs.type());
      state[lhs.get_identifier()] = std::move(rhs);
    }
  }
  void prepare()
  {
    if(program.instructions.empty())
      throw declinedt("empty program");
    const auto check_effects = [&](const auto &self, const exprt &expr) -> void
    {
      // Havocing only an assignment's LHS is sufficient for a fresh value,
      // but not for an embedded assignment, increment, call or allocation
      // that can mutate another symbol even when its result is scalar.
      if(expr.id() == ID_side_effect &&
         (expr.get(ID_statement) != ID_nondet || !expr.operands().empty()))
        throw declinedt("embedded state-changing side effect");
      const auto identifiers = find_symbol_identifiers(expr);
      reserved_identifiers.insert(identifiers.begin(), identifiers.end());
      for(const auto &operand : expr.operands())
        self(self, operand);
    };
    for(const auto &entry : ns.get_symbol_table().symbols)
    {
      reserved_identifiers.insert(entry.first);
      if(entry.second.is_static_lifetime && entry.second.value.is_not_nil())
        check_effects(check_effects, entry.second.value);
    }
    const auto memory = scan_pre_state_memory_symbols(program, ns);
    if(memory.arbitrary_pointer_input || !memory.addressed_symbols.empty())
      throw declinedt("addressed storage or open alias universe");
    const auto scalar = [&](const auto &self, const exprt &expr) -> bool
    {
      const auto id = expr.type().id();
      if(id != ID_bool && !integer(expr.type()) && id != ID_empty)
        return false;
      return std::all_of(expr.operands().begin(), expr.operands().end(),
        [&](const exprt &operand) { return self(self, operand); });
    };
    for(auto it = program.instructions.begin(); it != program.instructions.end(); ++it)
    {
      check_effects(check_effects, it->code());
      if(it->has_condition())
        check_effects(check_effects, it->condition());
      if(
        (!it->is_assign() && !it->is_decl() && !it->is_dead() &&
         !it->is_goto() && !it->is_assume() && !it->is_assert() &&
         !it->is_skip() && !it->is_location() && !it->is_end_function() &&
         !it->is_set_return_value()) ||
        (it->is_assign() && it->assign_lhs().id() != ID_symbol))
        throw declinedt("non-scalar or nonsequential instruction");
      if(it->is_decl() || it->is_dead())
      {
        const auto &symbol = it->is_decl() ? it->decl_symbol() : it->dead_symbol();
        if(!integer(symbol.type()) && symbol.type().id() != ID_bool)
          throw declinedt("non-scalar lifetime");
      }
      if(it->is_assign() && !scalar(scalar, it->assign_rhs()))
        throw declinedt("non-integer assignment");
      if(it->has_condition() && !scalar(scalar, it->condition()))
        throw declinedt("non-integer condition");
      auto referenced = find_symbol_identifiers(it->code());
      if(it->has_condition())
      {
        const auto guard_symbols = find_symbol_identifiers(it->condition());
        referenced.insert(guard_symbols.begin(), guard_symbols.end());
      }
      for(const auto &id : referenced)
      {
        const symbolt *symbol = nullptr;
        if(!ns.lookup(id, symbol) && symbol &&
           (symbol->type.get_bool(ID_C_volatile) ||
            symbol->type.get_bool(ID_C_atomic)))
          throw declinedt("volatile or atomic scalar");
      }
      positions.emplace(&*it, order.size());
      order.push_back(it);
    }
    edges.resize(order.size());
    for(std::size_t i = 0; i < order.size(); ++i)
    {
      const auto &instruction = *order[i];
      if(instruction.is_end_function() ||
         (instruction.is_assume() && instruction.condition().is_false()))
        continue;
      for(const auto next : program.get_successors(order[i]))
        if(next != program.instructions.end())
        {
          const auto found = positions.find(&*next);
          if(found == positions.end())
            throw declinedt("external CFG target");
          edges[i].push_back(found->second);
        }
    }
    std::vector<std::size_t> todo{0};
    while(!todo.empty())
    {
      const auto i = todo.back();
      todo.pop_back();
      if(reachable.insert(i).second)
        todo.insert(todo.end(), edges[i].begin(), edges[i].end());
    }
    std::vector<int> number(order.size(), -1), low(order.size(), -1);
    std::set<std::size_t> stacked;
    std::vector<std::size_t> stack;
    std::vector<std::set<std::size_t>> cyclic;
    int next_number = 0;
    const auto visit = [&](const auto &self, std::size_t i) -> void
    {
      number[i] = low[i] = next_number++;
      stack.push_back(i);
      stacked.insert(i);
      for(const auto next : edges[i])
        if(number[next] == -1)
        {
          self(self, next);
          low[i] = std::min(low[i], low[next]);
        }
        else if(stacked.count(next))
          low[i] = std::min(low[i], number[next]);
      if(low[i] != number[i])
        return;
      std::set<std::size_t> component;
      while(true)
      {
        const auto node = stack.back();
        stack.pop_back();
        stacked.erase(node);
        component.insert(node);
        if(node == i)
          break;
      }
      if(component.size() > 1 ||
         std::find(edges[i].begin(), edges[i].end(), i) != edges[i].end())
        cyclic.push_back(std::move(component));
    };
    visit(visit, 0);
    if(cyclic.size() != 1)
      throw declinedt("requires exactly one cyclic SCC");
    loop = cyclic.front();
    std::set<std::size_t> entry_nodes;
    if(loop.count(0))
      entry_nodes.insert(0);
    for(const auto i : reachable)
      for(const auto next : edges[i])
        if(!loop.count(i) && loop.count(next))
          entry_nodes.insert(next);
    if(entry_nodes.size() != 1)
      throw declinedt("multiple loop entries");
    header = *entry_nodes.begin();
    for(const auto i : loop)
    {
      const auto &instruction = *order[i];
      if(instruction.is_assign())
        modified.insert(to_symbol_expr(instruction.assign_lhs()).get_identifier());
      if(instruction.is_decl() || instruction.is_dead())
        modified.insert((instruction.is_decl() ? instruction.decl_symbol()
                                              : instruction.dead_symbol()).get_identifier());
    }
    std::vector<std::vector<std::size_t>> predecessors(order.size());
    for(const auto i : reachable)
      for(const auto next : edges[i])
        predecessors[next].push_back(i);
    dominators.assign(order.size(), reachable);
    dominators[0] = {0};
    for(bool changed = true; changed;)
    {
      changed = false;
      for(const auto i : reachable)
      {
        if(i == 0)
          continue;
        auto result = reachable;
        for(const auto predecessor : predecessors[i])
        {
          std::set<std::size_t> intersection;
          std::set_intersection(result.begin(), result.end(),
            dominators[predecessor].begin(), dominators[predecessor].end(),
            std::inserter(intersection, intersection.end()));
          result = std::move(intersection);
        }
        result.insert(i);
        if(result != dominators[i])
        {
          dominators[i] = std::move(result);
          changed = true;
        }
      }
    }
  }
  void count_path()
  {
    if(++paths > options.path_budget)
      throw budgett("CFG path budget");
  }
  void walk(std::size_t i, statet state, std::set<std::size_t> seen, bool prefix)
  {
    if(++visits > options.context_budget)
      throw budgett("CFG context budget");
    if(prefix && i == header)
    {
      entries.push_back(std::move(state));
      count_path();
      return;
    }
    if(!seen.insert(i).second)
      throw declinedt("cycle does not pass through the unique header");
    if(prefix && loop.count(i))
      throw declinedt("prefix enters loop away from header");
    if(!prefix)
      contexts[i].push_back(state);
    transfer(*order[i], state);
    if(edges[i].empty())
      count_path();
    for(const auto next : edges[i])
      if(!prefix && next == header)
      {
        backedges.push_back(state);
        count_path();
      }
      else
        walk(next, state, seen, prefix);
  }
  std::optional<polynomialt> difference(
    const exprt &equality, const statet &state, const ringt &ring) const
  {
    if(equality.id() != ID_equal || equality.operands().size() != 2)
      return {};
    const auto lhs = ring.parse(evaluate(equality.operands()[0], state));
    const auto rhs = ring.parse(evaluate(equality.operands()[1], state));
    return lhs && rhs ? std::optional<polynomialt>(ring.add(*lhs, *rhs, true))
                      : std::nullopt;
  }
  bool zero(
    const polynomialt &value,
    const ringt &ring,
    const rulest &rules,
    const std::vector<candidatet> &candidates) const
  {
    const auto reduced = ring.reduce(value, rules);
    if(reduced.empty())
      return true;
    for(const auto &candidate : candidates)
      if(candidate.proved &&
         (ring.reduce(ring.add(value, candidate.value, true), rules).empty() ||
          ring.reduce(ring.add(value, candidate.value), rules).empty()))
        return true;
    return false;
  }

public:
  analysist(goto_programt &program, const namespacet &ns,
            polynomial_invariant_optionst options)
    : program(program), ns(ns), options(options)
  {
  }
  polynomial_invariant_reportt run()
  {
    prepare();
    statet initial;
    for(const auto &entry : ns.get_symbol_table().symbols)
      if(entry.second.is_static_lifetime && integer(entry.second.type) &&
         entry.second.value.is_not_nil())
        initial.emplace(entry.first, evaluate(entry.second.value, initial));
    walk(0, initial, {}, true);
    report.entry_paths = entries.size();
    if(entries.empty())
      throw declinedt("loop has no independent entry state");
    paths = visits = 0;
    walk(header, {}, {}, false);
    report.backedge_paths = backedges.size();
    if(backedges.empty())
      throw declinedt("no loop backedge");
    std::map<std::size_t, std::vector<exprt>> equalities;
    const auto collect = [&](const auto &self, const exprt &expr) -> void
    {
      if(expr.id() == ID_equal && expr.operands().size() == 2 &&
         width(expr.operands()[0].type()) != 0 &&
         width(expr.operands()[0].type()) == width(expr.operands()[1].type()))
      {
        auto &values = equalities[width(expr.operands()[0].type())];
        if(std::find(values.begin(), values.end(), expr) == values.end())
          values.push_back(expr);
      }
      for(const auto &operand : expr.operands())
        self(self, operand);
    };
    for(const auto i : reachable)
    {
      collect(collect, order[i]->code());
      if(order[i]->has_condition())
        collect(collect, order[i]->condition());
    }
    // Synchronized counters need not appear together in a source equality.
    // A guessed relation is only another candidate: matching constant entry
    // values are a cheap filter, never a substitute for the full proof below.
    std::map<std::size_t, std::map<irep_idt, symbol_exprt>> linear_symbols;
    for(const auto i : loop)
    {
      const auto &instruction = *order[i];
      const symbol_exprt *symbol = nullptr;
      if(instruction.is_assign())
        symbol = &to_symbol_expr(instruction.assign_lhs());
      else if(instruction.is_decl())
        symbol = &instruction.decl_symbol();
      else if(instruction.is_dead())
        symbol = &instruction.dead_symbol();
      if(symbol && integer(symbol->type()) && width(symbol->type()) > 0 &&
         width(symbol->type()) <= 256)
        linear_symbols[width(symbol->type())].emplace(
          symbol->get_identifier(), *symbol);
    }
    std::size_t pair_checks = 0;
    for(const auto &group : linear_symbols)
    {
      ringt ring(ns, modified, options, group.first);
      for(auto left = group.second.begin(); left != group.second.end(); ++left)
        for(auto right = std::next(left); right != group.second.end(); ++right)
        {
          if(++pair_checks > options.context_budget)
            throw budgett("linear candidate pair budget");
          bool same_constant = true;
          for(const auto &entry : entries)
          {
            const auto a = ring.parse(evaluate(left->second, entry));
            const auto b = ring.parse(evaluate(right->second, entry));
            const auto is_constant = [](const polynomialt &p)
            {
              return p.empty() ||
                     (p.size() == 1 && p.begin()->first.empty());
            };
            if(!a || !b || !is_constant(*a) || !is_constant(*b) || *a != *b)
            {
              same_constant = false;
              break;
            }
          }
          if(!same_constant)
            continue;
          const equal_exprt equality(
            left->second,
            typecast_exprt::conditional_cast(right->second, left->second.type()));
          auto &values = equalities[group.first];
          if(std::find(values.begin(), values.end(), equality) == values.end())
          {
            values.push_back(equality);
            ++report.linear_candidates;
            if(values.size() > options.candidate_budget)
              throw budgett("polynomial candidate budget");
          }
        }
    }
    std::size_t multiplier_checks = 0;
    std::map<std::size_t, exprt> new_rhs, new_condition;
    for(const auto &group : equalities)
    {
      if(group.first > 256)
        continue;
      ringt ring(ns, modified, options, group.first);
      std::vector<candidatet> candidates;
      for(const auto &equality : group.second)
      {
        const auto p = difference(equality, {}, ring);
        if(p)
          candidates.push_back({equality, *p, false});
        if(candidates.size() > options.candidate_budget)
          throw budgett("polynomial candidate budget");
      }
      report.candidates += candidates.size();
      rulest rules;
      for(bool changed = true; changed;)
      {
        changed = false;
        for(auto &candidate : candidates)
        {
          if(candidate.proved)
            continue;
          bool valid = true;
          for(const auto &entry : entries)
          {
            const auto p = difference(candidate.equality, entry, ring);
            if(!p || !p->empty())
              valid = false;
          }
          if(!valid)
            continue;
          std::set<exprt> multipliers;
          const auto collect_multipliers = [&](const polynomialt &value)
          {
            for(const auto &term : value)
              for(const auto &atom : term.first)
              {
                const auto identifiers = find_symbol_identifiers(atom);
                if(std::none_of(identifiers.begin(), identifiers.end(),
                     [&](const irep_idt &id)
                     {
                       return modified.count(id) || havoc_identifiers.count(id);
                     }))
                  multipliers.insert(atom);
              }
          };
          collect_multipliers(candidate.value);
          bool used_multiplier = false;
          for(const auto &backedge : backedges)
          {
            const auto p = difference(candidate.equality, backedge, ring);
            if(!p)
            {
              valid = false;
              break;
            }
            if(ring.reduce(ring.add(*p, candidate.value, true), rules).empty() ||
               ring.reduce(*p, rules).empty())
              continue;
            collect_multipliers(*p);
            bool preserves = false;
            for(const auto &atom : multipliers)
            {
              if(++multiplier_checks > options.context_budget)
                throw budgett("polynomial multiplier budget");
              const auto product = ring.multiply(
                polynomialt{{monomialt{atom}, 1}}, candidate.value);
              // p(T)=q*p implies preservation of p=0 in every BV ring,
              // including zero divisors. We check this identity exactly;
              // no division, cancellation or converse implication is used.
              if(ring.reduce(ring.add(*p, product, true), rules).empty())
              {
                preserves = used_multiplier = true;
                break;
              }
            }
            if(!preserves)
            {
              valid = false;
              break;
            }
          }
          if(!valid)
            continue;
          candidate.proved = changed = true;
          ++report.proved;
          if(used_multiplier)
            ++report.multiplicative_proofs;
          ring.orient(candidate.value, rules);
        }
      }
      if(rules.empty() && std::none_of(candidates.begin(), candidates.end(),
                                      [](const auto &c) { return c.proved; }))
        continue;
      const auto rewrite = [&](const auto &self, exprt &expr,
                               const std::vector<statet> &states) -> void
      {
        if(expr.id() == ID_equal && expr.operands().size() == 2 &&
           width(expr.operands()[0].type()) == group.first)
        {
          bool valid = true;
          for(const auto &state : states)
          {
            const auto p = difference(expr, state, ring);
            if(!p || !zero(*p, ring, rules, candidates))
              valid = false;
          }
          if(valid)
          {
            expr = true_exprt();
            ++report.equalities_replaced;
            return;
          }
        }
        if(options.substitute_values && expr.id() == ID_symbol &&
           width(expr.type()) == group.first)
        {
          const auto rule = rules.find(expr);
          if(rule != rules.end())
          {
            const auto replacement = ring.expression(ring.reduce(rule->second, rules), expr.type());
            const equal_exprt relation(expr, replacement);
            bool valid = true;
            for(const auto &state : states)
            {
              const auto p = difference(relation, state, ring);
              if(!p || !zero(*p, ring, rules, candidates))
                valid = false;
            }
            if(valid && replacement != expr)
            {
              expr = replacement;
              ++report.scalar_reads_replaced;
              return;
            }
          }
        }
        for(auto &operand : expr.operands())
          self(self, operand, states);
      };
      for(const auto &entry : contexts)
      {
        const auto i = entry.first;
        if(!dominators[i].count(header))
          continue;
        if(order[i]->is_assign())
        {
          auto rhs = new_rhs.count(i) ? new_rhs.at(i) : order[i]->assign_rhs();
          rewrite(rewrite, rhs, entry.second);
          new_rhs[i] = std::move(rhs);
        }
        if(order[i]->has_condition())
        {
          auto condition = new_condition.count(i) ? new_condition.at(i) : order[i]->condition();
          rewrite(rewrite, condition, entry.second);
          new_condition[i] = std::move(condition);
        }
      }
    }
    // No earlier mutation occurred: a late budget failure discards all work.
    for(const auto &entry : new_rhs)
      order[entry.first]->assign_rhs_nonconst() = entry.second;
    for(const auto &entry : new_condition)
      order[entry.first]->condition_nonconst() = entry.second;
    report.diagnostics.push_back(
      std::to_string(report.linear_candidates) +
      " independently checked linear candidates synthesized; " +
      std::to_string(report.multiplicative_proofs) +
      " invariants proved using exact stable-atom multiplication identities");
    return report;
  }
};
} // namespace

polynomial_invariant_reportt prune_polynomial_invariants(
  goto_programt &program, const namespacet &ns,
  polynomial_invariant_optionst options)
{
  try
  {
    return analysist(program, ns, options).run();
  }
  catch(const budgett &error)
  {
    polynomial_invariant_reportt report;
    report.budget_exhausted = true;
    report.skipped_reason = error.what();
    return report;
  }
  catch(const declinedt &error)
  {
    polynomial_invariant_reportt report;
    report.skipped_reason = error.what();
    return report;
  }
}
