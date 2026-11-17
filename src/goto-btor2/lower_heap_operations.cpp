// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#include "lower_heap_operations.h"
#include "lower_recursive_calls.h"

#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/fresh_symbol.h>

#include <goto-programs/goto_model.h>

void lower_heap_operations(goto_modelt &model)
{
  lower_recursive_calls(model);
  const auto is_builtin = [](const goto_programt &program) {
    return !program.empty() &&
           id2string(program.instructions.front().source_location().get_file())
               .find("<builtin-library-") == 0;
  };
  const auto malloc_function = model.goto_functions.function_map.find("malloc");
  const bool fresh_malloc =
    malloc_function != model.goto_functions.function_map.end() &&
    is_builtin(malloc_function->second.body);
  // Unlike nullary nondet_X(), nondet_memory has a memory side effect and no
  // return value. Snapshot both arguments and write independent arbitrary
  // bytes, preserving enum object representations, padding and aliases.
  for(auto &entry : model.goto_functions.function_map)
  {
    auto &program = entry.second.body;
    const bool disjoint_realloc =
      fresh_malloc && entry.first == "realloc" && is_builtin(program);
    for(auto it = program.instructions.begin(); it != program.instructions.end(); ++it)
    {
      if(disjoint_realloc && it->is_other() &&
         it->get_other().get_statement() == ID_array_copy)
      {
        // The library allocates the replacement before copying or freeing the
        // old object. These bytes cannot overlap on a defined execution.
        it->code_nonconst().set("c2btor_disjoint_copy", true);
        continue;
      }
      if(!it->is_function_call() || it->call_function().id() != ID_symbol ||
         to_symbol_expr(it->call_function()).get_identifier() != "__VERIFIER_nondet_memory")
        continue;
      const auto defined = model.goto_functions.function_map.find("__VERIFIER_nondet_memory");
      if(defined != model.goto_functions.function_map.end() && defined->second.body_available())
        continue; // Preserve user-defined implementations.
      if(it->call_arguments().size() != 2 || !it->call_lhs().is_nil())
        continue; // Residual malformed calls are rejected by the converter.
      const auto location = it->source_location();
      const auto arguments = it->call_arguments();
      goto_programt block;
      auto emit = [&](goto_programt::instructiont instruction) {
        const auto target = block.add_instruction();
        *target = std::move(instruction);
        return target;
      };
      auto auxiliary = [&](const typet &type, const std::string &name) {
        const auto value = get_fresh_aux_symbol(
          type, id2string(entry.first), name, location, ID_C, model.symbol_table).symbol_expr();
        emit(goto_programt::make_decl(value, location));
        return value;
      };
      const auto pointer = auxiliary(pointer_type(unsigned_char_type()), "nondet_memory_pointer");
      const auto count = auxiliary(size_type(), "nondet_memory_count");
      const auto index = auxiliary(size_type(), "nondet_memory_index");
      emit(goto_programt::make_assignment(pointer,
        typecast_exprt::conditional_cast(arguments[0], pointer.type()), location));
      emit(goto_programt::make_assignment(count,
        typecast_exprt::conditional_cast(arguments[1], count.type()), location));
      emit(goto_programt::make_assignment(index, from_integer(0, index.type()), location));
      const auto head = emit(goto_programt::make_skip(location));
      const auto done = emit(goto_programt::make_goto(head,
        binary_relation_exprt(index, ID_ge, count), location));
      emit(goto_programt::make_assignment(
        dereference_exprt(plus_exprt(pointer, index), unsigned_char_type()),
        side_effect_expr_nondett(unsigned_char_type(), location), location));
      emit(goto_programt::make_assignment(index,
        plus_exprt(index, from_integer(1, index.type())), location));
      emit(goto_programt::make_goto(head, location));
      const auto end = emit(goto_programt::make_skip(location));
      done->targets = {end};
      *it = goto_programt::make_skip(location);
      program.insert_before_swap(it, block);
    }
  }
  for(const auto &name :
      {"__CPROVER_deallocate",
       "memcpy",
       "memmove",
       "__builtin___memcpy_chk",
       "__builtin___memmove_chk"})
  {
    auto it = model.goto_functions.function_map.find(name);
    if(
      it == model.goto_functions.function_map.end() ||
      it->second.body.instructions.empty())
      continue;
    auto &function = it->second;
    const auto location = function.body.instructions.front().source_location();
    // A user-defined function of the same name must retain its actual body.
    if(id2string(location.get_file()).find("<builtin-library-") != 0)
      continue;
    const bool release = std::string(name) == "__CPROVER_deallocate";
    const unsigned count = release ? 1 : 3;
    if(function.parameter_identifiers.size() < count)
      continue;
    codet event(release ? "c2btor_deallocate" : "c2btor_copy_check");
    for(unsigned i = 0; i < count; ++i)
      event.add_to_operands(
        model.symbol_table.lookup_ref(function.parameter_identifiers[i])
          .symbol_expr());
    if(!release)
      event.set(
        "allow_overlap",
        std::string(name).find("memmove") != std::string::npos);
    auto instruction = goto_programt::make_other(event, location);
    function.body.insert_before_swap(
      function.body.instructions.begin(), instruction);
  }
  model.goto_functions.update();
}
