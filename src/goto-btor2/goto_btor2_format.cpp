// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/expr_util.h>
#include <util/pointer_expr.h>
#include <util/string_constant.h>

#include <goto-programs/compute_called_functions.h>
#include <goto-programs/system_library_symbols.h>

#include "goto_btor2.h"
#include "goto_btor2_converter.h"

#include <algorithm>
#include <iterator>
#include <optional>
#include <set>
#include <string_view>

namespace
{
bool observes_printf_state(const goto_modelt &model)
{
  static const std::set<irep_idt> state_symbols{
    "errno", "__CPROVER_errno", "stdout", "__stdoutp", "_IO_2_1_stdout_"};
  static const std::set<irep_idt> accessors{
    "__error",
    "__errno_location",
    "__errno",
    "___errno",
    "_errno",
    "__acrt_iob_func",
    "__iob_func",
    "open_memstream",
    "fmemopen",
    "lseek",
    "dup2",
    "dprintf",
    "vdprintf"};
  const system_library_symbolst library;
  const auto references_state = [](const exprt &expr)
  {
    return has_subexpr(
      expr,
      [](const exprt &part)
      {
        return part.id() == ID_symbol &&
               state_symbols.count(to_symbol_expr(part).get_identifier()) != 0;
      });
  };

  for(const auto &name : compute_called_functions(model))
  {
    if(accessors.count(name) != 0)
      return true;
    const auto symbol = model.symbol_table.symbols.find(name);
    // Plain logging is allowed. Other standard I/O calls can inspect stream
    // state through a handle or descriptor, including when no stdout symbol
    // appears at the call site.
    if(
      symbol != model.symbol_table.symbols.end() && name != ID_printf &&
      name != "puts" && name != "putchar" && name != "__printf_chk")
    {
      std::set<std::string> headers;
      library.is_symbol_internal_symbol(symbol->second, headers);
      if(
        headers.count("errno.h") || headers.count("stdio.h") ||
        headers.count("unistd.h") || headers.count("fcntl.h") ||
        headers.count("sys/stat.h") || headers.count("fenv.h"))
        return true;
    }
    const auto function = model.goto_functions.function_map.find(name);
    if(function == model.goto_functions.function_map.end())
      continue;
    for(const auto &ins : function->second.body.instructions)
    {
      if(
        ins.is_function_call() && ins.call_lhs().is_not_nil() &&
        ins.call_function().id() == ID_symbol)
      {
        const auto &callee =
          to_symbol_expr(ins.call_function()).get_identifier();
        if(callee == "puts" || callee == "putchar")
          return true;
      }
      // Runtime initialization precedes calls in main. Its destination is
      // harmless here, but an initializer may save an alias to stream state.
      if(name == "__CPROVER_initialize" && ins.is_assign())
      {
        if(references_state(ins.assign_rhs()))
          return true;
        continue;
      }
      bool referenced = false;
      ins.apply([&](const exprt &expr)
                { referenced = referenced || references_state(expr); });
      if(referenced)
        return true;
    }
  }
  return false;
}
} // namespace

bool printf_format_has_no_writes(const exprt &argument)
{
  exprt format = argument;
  while(format.id() == ID_typecast)
    format = to_typecast_expr(format).op();
  if(format.id() == ID_address_of)
    format = to_address_of_expr(format).object();
  if(format.id() == ID_index && to_index_expr(format).index().is_zero())
    format = to_index_expr(format).array();
  if(format.id() != ID_string_constant)
    return false;

  const std::string &text = id2string(format.get(ID_value));
  const std::string_view prefix = "0123456789.$#-+ 'I*hljztLqZ";
  const std::string_view conversions = "diouxXfFeEgGaAcspm%";
  for(std::size_t i = 0; i < text.size() && text[i] != '\0'; ++i)
  {
    if(text[i] != '%')
      continue;
    do
      ++i;
    while(i < text.size() && prefix.find(text[i]) != std::string_view::npos);
    if(i == text.size() || conversions.find(text[i]) == std::string_view::npos)
      return false;
  }
  return true;
}

void lower_ignored_printf_calls(goto_modelt &model)
{
  const auto &functions = model.goto_functions.function_map;
  std::optional<bool> output_unobserved;
  const auto can_elide_output = [&]()
  {
    if(!output_unobserved.has_value())
      output_unobserved = !observes_printf_state(model);
    return *output_unobserved;
  };
  for(auto &entry : model.goto_functions.function_map)
  {
    auto &instructions = entry.second.body.instructions;
    for(auto it = instructions.begin(); it != instructions.end(); ++it)
    {
      auto &ins = *it;
      if(ins.is_other() && ins.get_other().get_statement() == ID_printf)
      {
        if(can_elide_output())
          ins.code_nonconst().set("c2btor_printf_state_unobserved", true);
        else
          ins.code_nonconst().set(
            ID_statement, "c2btor_printf_with_observed_io");
        continue;
      }
      if(!ins.is_function_call() || ins.call_function().id() != ID_symbol)
        continue;
      const auto &name = to_symbol_expr(ins.call_function()).get_identifier();
      if(name != ID_printf && name != "__printf_chk")
        continue;
      const auto callee = functions.find(name);
      if(
        callee != functions.end() && callee->second.body_available() &&
        id2string(
          callee->second.body.instructions.front().source_location().get_file())
            .find("<builtin-library-") != 0)
        continue;
      const std::size_t format_index = name == ID_printf ? 0 : 1;
      const bool effects_unobserved = can_elide_output();
      bool ignored_output_only = false;
      if(
        effects_unobserved && ins.call_lhs().is_nil() &&
        ins.call_arguments().size() > format_index)
      {
        auto format = ins.call_arguments()[format_index];
        while(format.id() == ID_typecast)
          format = to_typecast_expr(format).op();
        // CIL often puts the literal in a temporary just before the call.
        // With no alternate incoming edge, the assignment is the only way in.
        if(
          format.id() == ID_symbol && it != instructions.begin() &&
          !ins.is_target())
        {
          const auto &previous = *std::prev(it);
          if(previous.is_assign() && previous.assign_lhs() == format)
            format = previous.assign_rhs();
        }
        ignored_output_only = printf_format_has_no_writes(format);
      }
      if(ignored_output_only)
        ins.turn_into_skip();
      else
      {
        auto replacement = goto_programt::make_other(
          codet(
            effects_unobserved ? "c2btor_unsupported_printf"
                               : "c2btor_printf_with_observed_io"),
          ins.source_location());
        replacement.labels = ins.labels;
        ins = std::move(replacement);
      }
    }
  }
  if(output_unobserved.has_value())
    model.goto_functions.update();
}

bool goto_to_btor2_convertert::process_sprintf_hex(
  unsigned loc,
  btor2_nid_t at_loc,
  const goto_programt::instructiont &instruction)
{
  const auto &args = instruction.call_arguments();
  if(
    args.size() != 3 || (!instruction.call_lhs().is_nil() &&
                         instruction.call_lhs().id() != ID_symbol))
    return false;
  // Only a declaration may use this library primitive. A user-supplied body
  // must be inlined and keep its own semantics.
  const auto &callee = to_symbol_expr(instruction.call_function());
  if(ns.lookup(callee.get_identifier()).value.is_not_nil())
    return false;
  exprt format = args[1];
  while(format.id() == ID_typecast)
    format = to_typecast_expr(format).op();
  if(format.id() == ID_address_of)
    format = to_address_of_expr(format).object();
  if(format.id() == ID_index && to_index_expr(format).index().is_zero())
    format = to_index_expr(format).array();
  if(format.id() != ID_string_constant)
    return false;
  const auto text = id2string(format.get(ID_value));
  if(text.size() < 2 || text[0] != '%')
    return false;
  std::size_t position = 1;
  unsigned precision = 1;
  if(text[position] == '.')
  {
    precision = 0;
    ++position;
    while(position < text.size() && text[position] >= '0' &&
          text[position] <= '9')
    {
      precision = precision * 10 + (text[position++] - '0');
      if(precision > 4096)
        return false;
    }
  }
  if(
    position + 1 != text.size() ||
    (text[position] != 'x' && text[position] != 'X'))
    return false;
  const bool upper = text[position] == 'X';
  const auto type = unsigned_int_type();
  const auto width = config.ansi_c.int_width;
  const auto byte_width = memory.heap.byte_bits;
  if(
    byte_width > width || width < 16 ||
    (args[2].type().id() != ID_signedbv &&
     args[2].type().id() != ID_unsignedbv) ||
    expr_converter.get_width(args[2].type()) != width)
    return false;
  auto destination = expr_converter.convert(args[0]);
  auto value =
    expr_converter.convert(typecast_exprt::conditional_cast(args[2], type));
  if(!destination || !value)
  {
    conversion_error("Cannot encode hexadecimal sprintf arguments");
    return true;
  }
  const auto sort = expr_converter.convert_type(type);
  const auto bool_sort = builder.get_bool_sort();
  const auto byte_sort = builder.get_or_create_bitvec_sort(byte_width);
  const unsigned digits = (width + 3) / 4;
  auto constant = [&](unsigned n) { return builder.constd(sort, n); };
  auto length = constant(precision);
  for(unsigned n = 1; n <= digits; ++n)
  {
    // For precision zero, zero has no digits. Otherwise the precision
    // already supplies its required zero padding.
    auto nonzero_digit = builder.ugte(
      bool_sort, value, builder.constd(sort, mp_integer(1) << (4 * (n - 1))));
    length = builder.ite(
      sort, nonzero_digit, constant(std::max(n, precision)), length);
  }
  auto pointer_size = [&](btor2_nid_t n)
  {
    if(width < memory.heap.pointer_bits)
      return builder.uext(
        memory.heap.size_sort, n, memory.heap.pointer_bits - width);
    if(width > memory.heap.pointer_bits)
      return builder.slice(
        memory.heap.size_sort, n, memory.heap.pointer_bits - 1, 0);
    return n;
  };
  const auto saved_guard = memory.heap.path_guard;
  for(unsigned i = 0; i < std::max(digits, precision); ++i)
  {
    memory.heap.path_guard = builder.land(
      bool_sort, saved_guard, builder.ult(bool_sort, constant(i), length));
    const auto shift = builder.mul(
      sort, builder.sub(sort, length, constant(i + 1)), constant(4));
    const auto digit =
      builder.land(sort, builder.srl(sort, value, shift), constant(15));
    const auto character = builder.ite(
      sort,
      builder.ult(bool_sort, digit, constant(10)),
      builder.add(sort, digit, constant('0')),
      builder.add(sort, digit, constant((upper ? 'A' : 'a') - 10)));
    memory.heap.store(
      memory.heap.add_offset(
        destination, builder.constd(memory.heap.size_sort, i)),
      width == byte_width
        ? character
        : builder.slice(byte_sort, character, byte_width - 1, 0),
      byte_width);
  }
  memory.heap.path_guard = saved_guard;
  memory.heap.store(
    memory.heap.add_offset(destination, pointer_size(length)),
    builder.zero(byte_sort),
    byte_width);
  const auto &lhs = instruction.call_lhs();
  if(lhs.is_not_nil())
  {
    const auto lhs_width = expr_converter.get_width(lhs.type());
    if(!lhs_width || *lhs_width != width)
      conversion_error("Unexpected sprintf return width");
    else if(memory.owns_lvalue(lhs))
      memory.heap.store(memory.address(lhs), length, width);
    else
      state_updates[to_symbol_expr(lhs).get_identifier()].push_back(
        {at_loc, length});
  }
  add_pc_fallthrough(loc, at_loc);
  return true;
}
