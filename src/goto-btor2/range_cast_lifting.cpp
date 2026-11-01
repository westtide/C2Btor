// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#include "range_cast_lifting.h"

#include "memory_capacity.h"

#include <goto-programs/goto_program.h>
#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/std_expr.h>

#include <algorithm>
#include <map>
#include <optional>
#include <vector>

namespace
{
bool integer(const typet &type)
{
  return (type.id() == ID_signedbv || type.id() == ID_unsignedbv) &&
         !type.get_bool(ID_C_volatile) && !type.get_bool(ID_C_atomic) &&
         to_bitvector_type(type).get_width() > 0;
}
struct candidatet
{
  const goto_programt::instructiont *point;
  exprt original;
  symbol_exprt symbol;
  mp_integer amount;
};
std::optional<candidatet> candidate(
  const exprt &expr,
  const goto_programt::instructiont *point)
{
  if(expr.id() != ID_typecast || expr.operands().size() != 1 ||
     !integer(expr.type()))
    return {};
  const auto &source = expr.operands()[0];
  if(!integer(source.type()) ||
     to_bitvector_type(expr.type()).get_width() <=
       to_bitvector_type(source.type()).get_width() ||
     (source.id() != ID_plus && source.id() != ID_minus) ||
     source.operands().size() != 2 ||
     source.operands()[0].type() != source.type() ||
     source.operands()[1].type() != source.type())
    return {};
  std::size_t symbol = 0, literal = 1;
  if(source.id() == ID_plus && source.operands()[0].id() == ID_constant)
  {
    symbol = 1;
    literal = 0;
  }
  if(source.operands()[symbol].id() != ID_symbol ||
     source.operands()[literal].id() != ID_constant)
    return {};
  const auto amount = numeric_cast<mp_integer>(source.operands()[literal]);
  if(!amount)
    return {};
  return candidatet{
    point, expr, to_symbol_expr(source.operands()[symbol]),
    source.id() == ID_minus ? -(*amount) : *amount};
}
} // namespace

range_cast_lifting_reportt lift_range_proven_widening_casts(
  goto_programt &program,
  const namespacet &ns)
{
  range_cast_lifting_reportt report;
  std::vector<candidatet> candidates;
  scalar_point_range_queriest queries;
  const auto collect = [&](const auto &self, const exprt &expr,
                           const goto_programt::instructiont *point) -> void
  {
    if(const auto found = candidate(expr, point))
    {
      candidates.push_back(*found);
      auto &values = queries[point];
      if(std::find(values.begin(), values.end(), found->symbol) == values.end())
        values.push_back(found->symbol);
    }
    for(const auto &operand : expr.operands())
      self(self, operand, point);
  };
  for(const auto &instruction : program.instructions)
  {
    if(instruction.is_assign())
      collect(collect, instruction.assign_rhs(), &instruction);
    if(instruction.has_condition())
      collect(collect, instruction.condition(), &instruction);
    if(instruction.is_set_return_value())
      for(const auto &operand : instruction.code().operands())
        collect(collect, operand, &instruction);
  }
  report.candidates = candidates.size();
  if(candidates.empty())
    return report;
  const auto ranges = infer_scalar_point_ranges(program, ns, queries);
  if(!ranges.skipped_reason.empty())
  {
    report.skipped_reason = ranges.skipped_reason;
    return report;
  }
  std::map<const goto_programt::instructiont *, std::map<exprt, exprt>> replacements;
  for(const auto &entry : candidates)
  {
    const auto point = ranges.intervals.find(entry.point);
    if(point == ranges.intervals.end())
      continue;
    const auto range = point->second.find(entry.symbol);
    if(range == point->second.end())
      continue;
    const auto &source_type = to_integer_bitvector_type(entry.symbol.type());
    const mp_integer lower = range->second.first + entry.amount;
    const mp_integer upper = range->second.second + entry.amount;
    // Check the mathematical operation BEFORE source wrapping. A final
    // machine interval (including a wrapped singleton) is not this proof.
    if(lower < source_type.smallest() || upper > source_type.largest())
      continue;
    const auto &source = entry.original.operands()[0];
    exprt replacement(source.id(), entry.original.type());
    for(const auto &operand : source.operands())
      replacement.add_to_operands(
        typecast_exprt::conditional_cast(operand, entry.original.type()));
    replacements[entry.point].emplace(entry.original, std::move(replacement));
    report.diagnostics.push_back(
      "source range [" + integer2string(range->second.first) + "," +
      integer2string(range->second.second) + "] with delta " +
      integer2string(entry.amount) + " fits its original " +
      std::to_string(source_type.get_width()) + "-bit type before widening");
  }
  // Every rewrite is a local equality at the original before-instruction
  // state. Buffer certificates before touching any program expression.
  for(auto &instruction : program.instructions)
  {
    const auto point = replacements.find(&instruction);
    if(point == replacements.end())
      continue;
    const auto rewrite = [&](const auto &self, exprt &expr) -> void
    {
      const auto found = point->second.find(expr);
      if(found != point->second.end())
      {
        expr = found->second;
        ++report.lifted;
        return;
      }
      for(auto &operand : expr.operands())
        self(self, operand);
    };
    if(instruction.is_assign())
      rewrite(rewrite, instruction.assign_rhs_nonconst());
    if(instruction.has_condition())
      rewrite(rewrite, instruction.condition_nonconst());
    if(instruction.is_set_return_value())
      for(auto &operand : instruction.code_nonconst().operands())
        rewrite(rewrite, operand);
  }
  return report;
}
