// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#include "memory_pointer_tags.h"

#include "btor2_type_utils.h"
#include "memory_access.h"

#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <algorithm>
#include <deque>
#include <limits>
#include <optional>
#include <vector>

namespace
{
using instructiont = goto_programt::instructiont;
using tag_sett = memory_pointer_tagst::tag_sett;
using environmentt = memory_pointer_tagst::environmentt;
using possiblet = std::optional<tag_sett>;

struct statet
{
  bool reachable = false;
  // nullopt means any fresh-event count, not zero events.
  possiblet counts = tag_sett{0};
  environmentt pointers;
};

bool pointer_type(const typet &type, const namespacet &ns)
{
  return follow_tag_type(type, ns).id() == ID_pointer;
}

bool qualified(const typet &type, const namespacet &ns)
{
  const auto followed = follow_tag_type(type, ns);
  return type.get_bool(ID_C_volatile) || type.get_bool(ID_C_atomic) ||
         followed.get_bool(ID_C_volatile) || followed.get_bool(ID_C_atomic);
}

bool known_nondet_call(const instructiont &instruction)
{
  if(instruction.call_function().id() != ID_symbol)
    return false;
  const auto name =
    id2string(to_symbol_expr(instruction.call_function()).get_identifier());
  return name.rfind("__VERIFIER_nondet_", 0) == 0 ||
         name.rfind("__CPROVER_nondet_", 0) == 0;
}

const exprt &strip_pointer_casts(const exprt &expr, const namespacet &ns)
{
  const exprt *value = &expr;
  while(value->id() == ID_typecast && value->operands().size() == 1 &&
        pointer_type(value->type(), ns) &&
        pointer_type(value->operands()[0].type(), ns))
    value = &value->operands()[0];
  return *value;
}

class pointer_tag_analysist
{
  const namespacet &ns;
  unsigned first_tag, limit;
  const std::map<irep_idt, unsigned> &static_tags;
  std::set<irep_idt> addressed_pointers;
  memory_pointer_tagst result;

  void scan(const exprt &expr, unsigned &allocations, bool &unknown_effect)
  {
    // Raw GOTO byte lvalues can overwrite a pointer's representation without
    // an explicit address-of. Do not retain scalar tag facts through them.
    if(expr.id() == ID_byte_extract_little_endian ||
       expr.id() == ID_byte_extract_big_endian ||
       expr.id() == ID_byte_update_little_endian ||
       expr.id() == ID_byte_update_big_endian)
      unknown_effect = true;
    if(expr.id() == ID_address_of)
    {
      const auto &object = expr.operands()[0];
      const exprt *base = &object;
      while(base->id() == ID_index || base->id() == ID_member)
      {
        // The raw pointer-index lvalue path has a separate backend lowering
        // boundary. Decline before simplify_expr can hide that shape; never
        // infer idealized C pointer semantics to prune its existing model.
        if(base->id() == ID_index &&
           pointer_type(base->operands()[0].type(), ns))
          unknown_effect = true;
        base = &base->operands()[0];
      }
      if(object.id() == ID_symbol && pointer_type(object.type(), ns))
        addressed_pointers.insert(to_symbol_expr(object).get_identifier());
    }
    if(expr.id() == ID_side_effect)
    {
      if(expr.get(ID_statement) == ID_allocate)
        ++allocations;
      else if(expr.get(ID_statement) != ID_nondet)
        unknown_effect = true;
    }
    for(const auto &operand : expr.operands())
      scan(operand, allocations, unknown_effect);
  }

  bool prepare(const goto_programt &program)
  {
    if(!limit || has_arbitrary_pointer_input(program, ns))
    {
      result.reason = "open pointer universe or disabled tracking budget";
      return false;
    }
    // Static initializer aliases exist before the CFG's first instruction.
    for(const auto &entry : ns.get_symbol_table().symbols)
      if(entry.second.is_static_lifetime && !entry.second.is_type &&
         follow_tag_type(entry.second.type, ns).id() != ID_code &&
         entry.second.value.is_not_nil())
      {
        unsigned allocations = 0;
        bool effect = false;
        scan(entry.second.value, allocations, effect);
        if(allocations || effect)
        {
          result.reason = "effectful static initializer";
          return false;
        }
      }
    for(const auto &instruction : program.instructions)
    {
      unsigned allocations = 0;
      bool effect = false;
      scan(instruction.code(), allocations, effect);
      if(instruction.has_condition())
        scan(instruction.condition(), allocations, effect);
      if(effect)
      {
        result.reason = "unknown expression side effect";
        return false;
      }
      if(allocations)
      {
        const bool canonical = instruction.is_assign() &&
          instruction.assign_lhs().id() == ID_symbol &&
          pointer_type(instruction.assign_lhs().type(), ns) &&
          strip_pointer_casts(instruction.assign_rhs(), ns).id() == ID_side_effect &&
          strip_pointer_casts(instruction.assign_rhs(), ns).get(ID_statement) == ID_allocate &&
          strip_pointer_casts(instruction.assign_rhs(), ns).operands().size() == 2;
        if(allocations != 1 || !canonical)
        {
          result.reason = "noncanonical or conditionally evaluated allocation";
          return false;
        }
      }
      if(instruction.is_function_call() && !known_nondet_call(instruction))
      {
        result.reason = "unknown call may change pointers or fresh-event count";
        return false;
      }
      if(instruction.is_other())
      {
        const auto statement = instruction.get_other().get_statement();
        if(statement != ID_expression && statement != "c2btor_deallocate" &&
           statement != "c2btor_copy_check" && statement != "c2btor_copy_byte" &&
           statement != "c2btor_copy_range")
        {
          result.reason = "unknown GOTO operation";
          return false;
        }
      }
      else if(!instruction.is_assign() && !instruction.is_decl() &&
              !instruction.is_dead() && !instruction.is_function_call() &&
              !instruction.is_goto() && !instruction.is_assume() &&
              !instruction.is_assert() && !instruction.is_skip() &&
              !instruction.is_location() && !instruction.is_end_function() &&
              !instruction.is_set_return_value())
      {
        result.reason = "nonsequential GOTO operation";
        return false;
      }
    }
    return true;
  }

  possiblet tags(const exprt &raw, const statet &state) const
  {
    const auto expr = simplify_expr(raw, ns);
    if(!pointer_type(expr.type(), ns) || qualified(expr.type(), ns))
      return {};
    if(expr.id() == ID_symbol)
    {
      const auto found = state.pointers.find(to_symbol_expr(expr).get_identifier());
      return found == state.pointers.end() ? possiblet{} : found->second;
    }
    if(expr.id() == ID_constant && to_constant_expr(expr).is_null_pointer())
      return tag_sett{0};
    if(expr.id() == ID_side_effect && expr.get(ID_statement) == ID_allocate)
    {
      if(!state.counts)
        return {};
      tag_sett roots;
      for(const auto count : *state.counts)
      {
        if(count >= limit || count > std::numeric_limits<unsigned>::max()-first_tag)
          return {};
        roots.insert(first_tag + count);
      }
      return roots;
    }
    if(expr.id() == ID_typecast)
    {
      const auto &value = expr.operands()[0];
      if(pointer_type(value.type(), ns))
        return tags(value, state);
      if(value.is_zero())
        return tag_sett{0};
      return {};
    }
    if(expr.id() == ID_if)
    {
      auto left = tags(expr.operands()[1], state);
      const auto right = tags(expr.operands()[2], state);
      if(!left || !right)
        return {};
      left->insert(right->begin(), right->end());
      return left->size() <= limit ? left : possiblet{};
    }
    if(expr.id() == ID_plus || expr.id() == ID_minus)
    {
      const exprt *pointer = nullptr;
      for(const auto &operand : expr.operands())
        if(pointer_type(operand.type(), ns))
        {
          if(pointer)
            return {};
          pointer = &operand;
        }
      // C2Btor's add_offset preserves the object field even if the offset
      // wraps. This fact is never used for full-pointer byte_address carries.
      return pointer ? tags(*pointer, state) : possiblet{};
    }
    if(expr.id() == ID_address_of)
    {
      const exprt *object = &expr.operands()[0];
      while(object->id() == ID_index || object->id() == ID_member)
      {
        // prepare() declines this raw backend boundary before simplification.
        if(object->id() == ID_index &&
           pointer_type(object->operands()[0].type(), ns))
          return {};
        object = &object->operands()[0];
      }
      if(object->id() == ID_dereference)
        return tags(object->operands()[0], state);
      if(object->id() == ID_symbol)
      {
        const auto found = static_tags.find(to_symbol_expr(*object).get_identifier());
        if(found != static_tags.end())
          return tag_sett{found->second};
      }
    }
    return {};
  }

  void havoc_addressed(statet &state) const
  {
    for(const auto &id : addressed_pointers)
      state.pointers.erase(id);
  }

  statet transfer(const instructiont &instruction, statet state)
  {
    if(instruction.is_decl())
      state.pointers.erase(instruction.decl_symbol().get_identifier());
    else if(instruction.is_dead())
      state.pointers.erase(instruction.dead_symbol().get_identifier());
    else if(instruction.is_assign())
    {
      const auto &lhs = instruction.assign_lhs();
      const auto &rhs = instruction.assign_rhs();
      const auto value = tags(rhs, state);
      if(lhs.id() == ID_symbol)
      {
        const auto id = to_symbol_expr(lhs).get_identifier();
        state.pointers.erase(id);
        if(pointer_type(lhs.type(), ns) && !qualified(lhs.type(), ns) && value)
          state.pointers.emplace(id, *value);
      }
      else
      {
        // A cast lvalue may write a scalar pointer's representation directly.
        const exprt *root = &lhs;
        while(root->id() == ID_typecast && root->operands().size() == 1)
          root = &root->operands()[0];
        if(root->id() == ID_symbol)
          state.pointers.erase(to_symbol_expr(*root).get_identifier());
        havoc_addressed(state);
      }
      const auto &base = strip_pointer_casts(rhs, ns);
      if(base.id() == ID_side_effect && base.get(ID_statement) == ID_allocate)
      {
        if(state.counts)
        {
          tag_sett incremented;
          for(const auto count : *state.counts)
            if(count >= limit)
            {
              state.counts.reset();
              result.tracking_limit_reached = true;
              break;
            }
            else
              incremented.insert(count + 1);
          if(state.counts)
            state.counts = std::move(incremented);
        }
      }
    }
    else if(instruction.is_function_call())
    {
      const auto &lhs = instruction.call_lhs();
      if(lhs.id() == ID_symbol)
        state.pointers.erase(to_symbol_expr(lhs).get_identifier());
      else if(lhs.is_not_nil())
        havoc_addressed(state);
    }
    else if(instruction.is_other())
    {
      const auto statement = instruction.get_other().get_statement();
      if(statement == "c2btor_copy_byte" || statement == "c2btor_copy_range")
        havoc_addressed(state);
    }
    return state;
  }

public:
  pointer_tag_analysist(
    const namespacet &ns, unsigned first_tag,
    const std::map<irep_idt, unsigned> &static_tags, unsigned limit)
    : ns(ns), first_tag(first_tag), limit(limit), static_tags(static_tags)
  {
  }

  memory_pointer_tagst run(const goto_programt &program)
  {
    if(program.instructions.empty() || !prepare(program))
      return result;
    std::vector<goto_programt::const_targett> order;
    std::map<const instructiont *, std::size_t> positions;
    for(auto i = program.instructions.begin(); i != program.instructions.end(); ++i)
    {
      positions.emplace(&*i, order.size());
      order.push_back(i);
    }
    std::vector<statet> before(order.size());
    before[0].reachable = true;
    std::deque<std::size_t> pending{0};
    std::vector<bool> queued(order.size(), false);
    queued[0] = true;
    const auto merge = [&](std::size_t to, const statet &incoming)
    {
      auto &state = before[to];
      bool changed = !state.reachable;
      if(!state.reachable)
        state = incoming;
      else
      {
        if(state.counts && !incoming.counts)
        {
          state.counts.reset();
          changed = true;
        }
        else if(state.counts && incoming.counts)
        {
          const auto size = state.counts->size();
          state.counts->insert(incoming.counts->begin(), incoming.counts->end());
          changed |= state.counts->size() != size;
        }
        for(auto i = state.pointers.begin(); i != state.pointers.end();)
        {
          const auto other = incoming.pointers.find(i->first);
          if(other == incoming.pointers.end())
          {
            i = state.pointers.erase(i);
            changed = true;
          }
          else
          {
            const auto size = i->second.size();
            i->second.insert(other->second.begin(), other->second.end());
            changed |= i->second.size() != size;
            if(i->second.size() > limit)
            {
              i = state.pointers.erase(i);
              result.tracking_limit_reached = true;
            }
            else
              ++i;
          }
        }
      }
      if(changed && !queued[to])
      {
        pending.push_back(to);
        queued[to] = true;
      }
    };
    while(!pending.empty())
    {
      const auto index = pending.front();
      pending.pop_front();
      queued[index] = false;
      const auto next = transfer(*order[index], before[index]);
      if(order[index]->is_end_function())
        continue;
      for(const auto successor : program.get_successors(order[index]))
      {
        if(successor == program.instructions.end())
          continue;
        const auto found = positions.find(&*successor);
        if(found == positions.end())
        {
          result.reason = "CFG successor outside analyzed program";
          return result;
        }
        merge(found->second, next);
      }
    }
    for(std::size_t i = 0; i < order.size(); ++i)
      if(before[i].reachable)
      {
        const auto &instruction = *order[i];
        result.before.emplace(&instruction, before[i].pointers);
        if(instruction.is_assign())
        {
          const auto &rhs = strip_pointer_casts(instruction.assign_rhs(), ns);
          if(rhs.id() == ID_side_effect && rhs.get(ID_statement) == ID_allocate)
            if(const auto value = tags(rhs, before[i]))
              result.allocations.emplace(&instruction, *value);
        }
      }
    result.enabled = true;
    result.reason = result.tracking_limit_reached
                      ? "per-instruction may-tags; over-budget facts discarded"
                      : "per-instruction may-tags and exact fresh-event counts";
    return result;
  }
};
} // namespace

memory_pointer_tagst infer_memory_pointer_tags(
  const goto_programt &program, const namespacet &ns,
  unsigned first_dynamic_tag, const std::map<irep_idt, unsigned> &static_tags,
  unsigned tracking_limit)
{
  return pointer_tag_analysist(ns, first_dynamic_tag, static_tags, tracking_limit).run(program);
}
