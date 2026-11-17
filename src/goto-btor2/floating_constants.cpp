// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#include "floating_constants.h"

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/config.h>
#include <util/expr_util.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/pointer_offset_size.h>
#include <util/std_expr.h>
#include <util/symbol.h>
#include <util/symbol_table_base.h>

#include "btor2_type_utils.h"
#include "memory_access.h"
#include "pre_state_optimization.h"

#include <algorithm>
#include <deque>
#include <map>
#include <unordered_map>

namespace
{
struct bitst
{
  mp_integer value, known;
  unsigned width;
};
using factst = std::map<irep_idt, bitst>;

mp_integer mask(unsigned width)
{
  return (mp_integer(1) << width) - 1;
}

class evaluatort
{
  const namespacet &ns;
  const std::set<irep_idt> &addressed;

  bool storage_type(const typet &raw) const
  {
    const auto type = follow_tag_type(raw, ns);
    if(
      raw.get_bool(ID_C_volatile) || raw.get_bool(ID_C_atomic) ||
      type.get_bool(ID_C_volatile) || type.get_bool(ID_C_atomic))
      return false;
    if(type.id() == ID_struct || type.id() == ID_union)
    {
      for(const auto &field : to_struct_union_type(type).components())
        if(!storage_type(field.type()))
          return false;
      return true;
    }
    return is_btor2_block_value_type(type) || type.id() == ID_c_bit_field;
  }

public:
  evaluatort(const namespacet &ns, const std::set<irep_idt> &addressed)
    : ns(ns), addressed(addressed)
  {
  }

  std::optional<unsigned> width(const typet &type) const
  {
    const auto bits = pointer_offset_bits(type, ns);
    return bits && *bits > 0 && *bits <= 256
             ? std::optional<unsigned>(numeric_cast_v<unsigned>(*bits))
             : std::nullopt;
  }

  struct viewt
  {
    irep_idt root;
    unsigned offset, width, root_width;
  };

  std::optional<viewt> view(const exprt &e) const
  {
    const auto bits = width(e.type());
    if(!bits)
      return {};
    if(e.id() == ID_symbol)
    {
      const auto id = to_symbol_expr(e).get_identifier();
      const auto *symbol = ns.get_symbol_table().lookup(id);
      if(
        !symbol || symbol->is_type || symbol->is_macro || addressed.count(id) ||
        !storage_type(symbol->type))
        return {};
      return viewt{id, 0, *bits, *bits};
    }
    if(e.id() == ID_member)
    {
      const auto &member = to_member_expr(e);
      auto base = view(member.compound());
      if(!base)
        return {};
      const auto type = follow_tag_type(member.compound().type(), ns);
      const auto offset =
        type.id() == ID_union ? std::optional<mp_integer>(0)
        : type.id() == ID_struct
          ? member_offset_bits(
              to_struct_type(type), member.get_component_name(), ns)
          : std::nullopt;
      if(!offset || *offset < 0 || *offset + *bits > base->width)
        return {};
      base->offset += numeric_cast_v<unsigned>(*offset);
      base->width = *bits;
      return base;
    }
    if(e.id() == ID_byte_extract_little_endian)
    {
      const auto &extract = to_byte_extract_expr(e);
      auto base = view(extract.op());
      const auto offset = numeric_cast<mp_integer>(extract.offset());
      if(
        !base || !offset || *offset < 0 ||
        extract.get_bits_per_byte() != config.ansi_c.char_width ||
        *offset * config.ansi_c.char_width + *bits > base->width)
        return {};
      base->offset +=
        numeric_cast_v<unsigned>(*offset * config.ansi_c.char_width);
      base->width = *bits;
      return base;
    }
    return {};
  }

  std::optional<mp_integer> bits(const exprt &e, const factst &facts) const
  {
    if(e.is_constant() && width(e.type()) && storage_type(e.type()))
    {
      if(e.type().id() == ID_bool)
        return mp_integer(e.is_true() ? 1 : 0);
      return bvrep2integer(
        to_constant_expr(e).get_value(), *width(e.type()), false);
    }
    const auto access = view(e);
    if(!access)
      return {};
    const auto found = facts.find(access->root);
    if(found == facts.end())
      return {};
    const auto selected = mask(access->width) << access->offset;
    if(bitwise_and(found->second.known, selected) != selected)
      return {};
    return bitwise_and(
      found->second.value >> access->offset, mask(access->width));
  }

  exprt literal(const mp_integer &value, const typet &type) const
  {
    if(type.id() == ID_bool)
      return value == 0 ? static_cast<exprt>(false_exprt()) : true_exprt();
    return constant_exprt(integer2bvrep(value, *width(type)), type);
  }

  exprt evaluate(const exprt &e, const factst &facts) const
  {
    const auto type = follow_tag_type(e.type(), ns);
    if(
      e.is_constant() || e.id() == ID_address_of || e.id() == ID_side_effect ||
      !storage_type(e.type()))
      return e;
    if(type.id() != ID_struct && type.id() != ID_union)
      if(const auto value = bits(e, facts))
        return literal(*value, e.type());
    // Unknown byte/array/pointer accesses are never speculatively evaluated.
    static const std::set<irep_idt> operations{
      ID_typecast,
      ID_floatbv_typecast,
      ID_floatbv_round_to_integral,
      ID_floatbv_plus,
      ID_floatbv_minus,
      ID_floatbv_mult,
      ID_floatbv_div,
      ID_isnan,
      ID_isinf,
      ID_isnormal,
      ID_isfinite,
      ID_sign,
      ID_ieee_float_equal,
      ID_ieee_float_notequal,
      ID_equal,
      ID_notequal,
      ID_lt,
      ID_le,
      ID_gt,
      ID_ge,
      ID_if,
      ID_plus,
      ID_minus,
      ID_mult,
      ID_unary_minus,
      ID_unary_plus,
      ID_abs,
      ID_div,
      ID_mod,
      ID_bitand,
      ID_bitor,
      ID_bitxor,
      ID_bitnot,
      ID_shl,
      ID_lshr,
      ID_ashr,
      ID_and,
      ID_or,
      ID_xor,
      ID_not,
      ID_implies,
      "c2btor_sqrt",
      "c2btor_fma",
      "c2btor_remainder",
      "c2btor_fmod"};
    if(!operations.count(e.id()) || !width(e.type()))
      return e;
    exprt result = e;
    for(auto &operand : result.operands())
      operand = evaluate(operand, facts);
    const auto id = result.id();
    const bool explicit_rounding_mode =
      id == ID_floatbv_typecast || id == ID_floatbv_round_to_integral ||
      id == ID_floatbv_plus || id == ID_floatbv_minus ||
      id == ID_floatbv_mult || id == ID_floatbv_div || id == "c2btor_sqrt" ||
      id == "c2btor_fma";
    if(
      explicit_rounding_mode && !result.operands().empty() &&
      !e.operands().back().is_constant())
    {
      const auto value = numeric_cast<mp_integer>(result.operands().back());
      // Dynamic invalid modes have unspecified fresh rounding decisions;
      // literal invalid modes are rejected. Keep the dynamic operand when
      // substituting its fact would change that translation boundary.
      if(value && (*value < 0 || *value > 4))
        result.operands().back() = e.operands().back();
    }
    if(
      type.id() == ID_floatbv &&
      (id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div ||
       id == ID_mod))
      return result; // Only explicit-mode IEEE operations are constant-folded.
    if(
      result.operands().empty() ||
      std::any_of(
        result.operands().begin(),
        result.operands().end(),
        [&](const exprt &op)
        {
          return !op.is_constant() || !width(op.type()) ||
                 !storage_type(op.type()) ||
                 follow_tag_type(op.type(), ns).id() == ID_struct ||
                 follow_tag_type(op.type(), ns).id() == ID_union;
        }))
      return result;
    const auto &ops = result.operands();
    // These exact operations use the BTOR2 math circuits. Substitute their
    // known arguments (especially rounding modes), but do not approximate
    // their results with the host's math library or generic simplifier.
    if(
      id == "c2btor_sqrt" || id == "c2btor_fma" || id == "c2btor_remainder" ||
      id == "c2btor_fmod")
      return result;
    if(
      id == ID_typecast &&
      (type.id() == ID_floatbv || ops[0].type().id() == ID_floatbv))
      return result; // Ordinary casts here may be representation views.
    if(
      id == ID_floatbv_typecast || id == ID_floatbv_round_to_integral ||
      id == ID_floatbv_plus || id == ID_floatbv_minus ||
      id == ID_floatbv_mult || id == ID_floatbv_div)
    {
      const auto mode = numeric_cast<mp_integer>(ops.back());
      if(!mode || *mode < 0 || *mode > 4)
        return result;
      if(
        id == ID_floatbv_typecast && ops[0].type().id() == ID_floatbv &&
        type.id() != ID_floatbv)
      {
        if(type.id() != ID_signedbv && type.id() != ID_unsignedbv)
          return result;
        ieee_float_valuet value(to_constant_expr(ops[0]));
        if(*mode != 3 || value.is_NaN() || value.is_infinity())
          return result;
        const auto integer = value.to_integer();
        const auto w = *width(type);
        const bool sign = type.id() == ID_signedbv;
        if(
          integer < (sign ? -(mp_integer(1) << (w - 1)) : mp_integer(0)) ||
          integer >= (mp_integer(1) << (sign ? w - 1 : w)))
          return result; // Keep CBMC's out-of-range cast circuit intact.
      }
      if(id == ID_floatbv_round_to_integral)
      {
        // float_utilst returns the original bits for NaN, infinity and zero.
        // ieee_float_valuet discards a NaN's payload while unpacking it.
        const ieee_float_valuet value(to_constant_expr(ops[0]));
        if(value.is_NaN() || value.is_infinity() || value.is_zero())
        {
          auto original = ops[0];
          original.type() = e.type();
          return original;
        }
      }
    }
    if(
      (id == ID_equal || id == ID_notequal) &&
      ops[0].type().id() == ID_floatbv && ops[1].type() == ops[0].type())
    {
      // The encoder interprets floating ==/!= numerically. The generic
      // simplifier's ID_equal compares constant representation strings.
      const ieee_float_valuet lhs(to_constant_expr(ops[0]));
      const ieee_float_valuet rhs(to_constant_expr(ops[1]));
      return literal(
        id == ID_equal ? lhs.ieee_equal(rhs) : lhs.ieee_not_equal(rhs),
        e.type());
    }
    if(id == ID_sign)
    {
      const auto operand_type = follow_tag_type(ops[0].type(), ns).id();
      if(operand_type == ID_unsignedbv)
        return literal(0, e.type());
      if(
        operand_type == ID_signedbv || operand_type == ID_fixedbv ||
        operand_type == ID_floatbv)
        return literal(
          (*bits(ops[0], {})) >> (*width(ops[0].type()) - 1), e.type());
      return result;
    }
    if(
      type.id() == ID_floatbv &&
      (id == ID_unary_minus || id == ID_unary_plus || id == ID_abs))
    {
      const auto sign = mp_integer(1) << (*width(type) - 1);
      const auto value = *bits(ops[0], {});
      return literal(
        id == ID_unary_minus ? bitwise_xor(value, sign)
        : id == ID_abs       ? bitwise_and(value, mask(*width(type) - 1))
                             : value,
        e.type());
    }
    if((id == ID_div || id == ID_mod) && numeric_cast<mp_integer>(ops[1]) == 0)
      return result;
    if(id == ID_shl || id == ID_lshr || id == ID_ashr)
    {
      const auto w = *width(type);
      // The encoder first casts both operands to the result type, including
      // signed extension. Leave mixed-width shifts to that existing path.
      if(*width(ops[0].type()) != w || *width(ops[1].type()) != w)
        return result;
      const auto distance = bitwise_and(*bits(ops[1], {}), mask(w));
      auto value = bitwise_and(*bits(ops[0], {}), mask(w));
      if(id == ID_ashr && value >= (mp_integer(1) << (w - 1)))
        value -= mp_integer(1) << w;
      if(distance >= w)
        return literal(
          id == ID_ashr && value < 0 ? mask(w) : mp_integer(0), e.type());
      return literal(
        id == ID_shl ? value << distance : value >> distance, e.type());
    }
    const bool canonical_nan =
      id == ID_floatbv_plus || id == ID_floatbv_minus ||
      id == ID_floatbv_mult || id == ID_floatbv_div ||
      (id == ID_floatbv_typecast && ops[0].type() != e.type());
    result = simplify_expr(std::move(result), ns);
    if(result.is_constant())
      result.type() = e.type();
    if(type.id() == ID_floatbv && result.is_constant() && canonical_nan)
    {
      // float_utilst::pack clears the NaN sign and emits payload bit zero.
      const ieee_float_valuet value(to_constant_expr(result));
      if(value.is_NaN())
        result =
          literal((value.spec.max_exponent() << value.spec.f) + 1, e.type());
    }
    return result;
  }

  void transfer(const goto_programt::instructiont &ins, factst &facts) const
  {
    if(ins.is_decl() || ins.is_dead())
      facts.erase((ins.is_decl() ? ins.decl_symbol() : ins.dead_symbol())
                    .get_identifier());
    else if(ins.is_assign())
    {
      if(
        has_subexpr(
          ins.assign_rhs(),
          [](const exprt &e)
          {
            return e.id() == ID_side_effect && e.get(ID_statement) != ID_nondet;
          }))
      {
        facts.clear();
        return;
      }
      const auto access = view(ins.assign_lhs());
      if(!access)
      {
        facts.clear();
        return;
      }
      const auto rhs = evaluate(ins.assign_rhs(), facts);
      const auto value = bits(rhs, facts);
      auto &state = facts[access->root];
      state.width = access->root_width;
      const auto selected = mask(access->width) << access->offset;
      const auto keep = bitwise_xor(mask(state.width), selected);
      state.value = bitwise_and(state.value, keep);
      state.known = bitwise_and(state.known, keep);
      if(value)
      {
        state.value = bitwise_or(
          state.value,
          bitwise_and(*value, mask(access->width)) << access->offset);
        state.known = bitwise_or(state.known, selected);
      }
    }
    else if(
      ins.is_function_call() || ins.is_other() || ins.is_set_return_value())
      facts.clear();
  }
};
} // namespace

floating_constant_reportt
propagate_floating_constants(goto_programt &program, const namespacet &ns)
{
  floating_constant_reportt report;
  for(auto &ins : program.instructions)
    ins.source_location_nonconst().remove("c2btor_constant_unreachable");
  if(
    program.instructions.empty() || program.instructions.size() > 5000 ||
    config.ansi_c.endianness != configt::ansi_ct::endiannesst::IS_LITTLE_ENDIAN)
    return report;
  const auto memory = scan_pre_state_memory_symbols(program, ns);
  if(memory.arbitrary_pointer_input)
    return report;
  bool has_float = false;
  for(const auto &ins : program.instructions)
  {
    if(
      ins.is_start_thread() || ins.is_end_thread() ||
      (ins.is_goto() && ins.targets.size() != 1))
      return report;
    const auto changes_identity = [](const exprt &e)
    {
      if(e.id() == ID_side_effect && e.get(ID_statement) == ID_allocate)
        return true;
      if(
        e.id() == ID_pointer_object || e.id() == ID_pointer_offset ||
        e.id() == ID_object_size)
        return true;
      if(e.id() == ID_typecast && e.operands().size() == 1)
      {
        const auto from = e.operands()[0].type().id(), to = e.type().id();
        return (from == ID_pointer && to != ID_pointer && to != ID_bool &&
                to != ID_c_bool) ||
               (to == ID_pointer && from != ID_pointer && from != ID_array);
      }
      return false;
    };
    // An OTHER "expression" statement only evaluates a side-effect-free
    // expression (CBMC emits one for constructs such as "(void)*str"); the
    // dataflow clears its facts at that point, so it stays sound to continue.
    const bool unsupported_other =
      ins.is_other() && ins.get_other().get_statement() != ID_expression;
    if(
      unsupported_other || has_subexpr(ins.code(), changes_identity) ||
      (ins.has_condition() && has_subexpr(ins.condition(), changes_identity)))
      return report;
    has_float |= has_subexpr(
      ins.code(), [](const exprt &e) { return e.type().id() == ID_floatbv; });
  }
  if(!has_float)
    return report;
  evaluatort evaluator(ns, memory.addressed_symbols);
  factst initial;
  for(const auto &entry : ns.get_symbol_table().symbols)
  {
    const auto &symbol = entry.second;
    if(
      symbol.is_static_lifetime && symbol.value.is_constant() &&
      evaluator.view(symbol.symbol_expr()))
      if(const auto bits = evaluator.bits(symbol.value, {}))
      {
        const auto width = *evaluator.width(symbol.type);
        initial.emplace(symbol.name, bitst{*bits, mask(width), width});
      }
  }
  std::unordered_map<const goto_programt::instructiont *, factst> states;
  std::deque<goto_programt::targett> pending{program.instructions.begin()};
  states.emplace(&*pending.front(), std::move(initial));
  unsigned budget = 50000;
  while(!pending.empty())
  {
    if(!budget--)
      return {}; // No program rewrite has happened yet.
    const auto current = pending.front();
    pending.pop_front();
    auto after = states.at(&*current);
    const auto guard = current->is_goto() || current->is_assume()
                         ? evaluator.evaluate(current->condition(), after)
                         : true_exprt();
    evaluator.transfer(*current, after);
    auto successors = program.get_successors(current);
    if(current->is_goto())
    {
      successors.clear();
      if(!guard.is_false())
        successors.insert(
          successors.end(), current->targets.begin(), current->targets.end());
      if(!guard.is_true() && std::next(current) != program.instructions.end())
        successors.push_back(std::next(current));
    }
    if(current->is_assume() && guard.is_false())
      successors.clear();
    for(const auto successor : successors)
    {
      if(successor == program.instructions.end())
        continue;
      auto inserted = states.emplace(&*successor, after);
      bool changed = inserted.second;
      if(!changed)
        for(auto it = inserted.first->second.begin();
            it != inserted.first->second.end();)
        {
          const auto incoming = after.find(it->first);
          if(incoming == after.end())
          {
            it = inserted.first->second.erase(it);
            changed = true;
            continue;
          }
          auto &old = it->second;
          const auto common = bitwise_and(old.known, incoming->second.known);
          const auto same = bitwise_xor(
            mask(old.width), bitwise_xor(old.value, incoming->second.value));
          const auto known = bitwise_and(common, same);
          changed |= known != old.known;
          old.known = known;
          old.value = bitwise_and(old.value, known);
          ++it;
        }
      if(changed)
        pending.push_back(successor);
    }
  }
  for(auto &ins : program.instructions)
  {
    const auto found = states.find(&ins);
    if(found == states.end())
    {
      // Keep the original objects, instruction identities and unsupported
      // lowering obligations. Only the proved-unreachable execution guard
      // may be folded while building transitions.
      ins.source_location_nonconst().set("c2btor_constant_unreachable", true);
      ++report.unreachable;
      continue;
    }
    if(ins.is_assign())
    {
      const auto rhs = evaluator.evaluate(ins.assign_rhs(), found->second);
      if(rhs != ins.assign_rhs())
      {
        ins.assign_rhs_nonconst() = rhs;
        ++report.replacements;
      }
    }
    if(ins.has_condition())
    {
      const auto condition = evaluator.evaluate(ins.condition(), found->second);
      if(condition != ins.condition())
      {
        ins.condition_nonconst() = condition;
        ++report.replacements;
        if((ins.is_goto() || ins.is_assume()) && condition.is_constant())
          ++report.guards;
      }
    }
  }
  return report;
}
