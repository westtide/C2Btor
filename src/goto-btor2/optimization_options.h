// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#ifndef CPROVER_GOTO_BTOR2_OPTIMIZATION_OPTIONS_H
#define CPROVER_GOTO_BTOR2_OPTIMIZATION_OPTIONS_H

enum class path_constant_modet
{
  NONE,
  SCALAR,
  FINITE_SETS,
  GUARDS
};

// Independent opt-in stages; storage and source-property options remain
// unchanged. Keeping this separate makes each stage comparable in isolation.
struct btor2_optimization_optionst
{
  bool state_projection = false;
  bool logical_arrays = false;
  bool scalar_blocks = false;
  bool array_blocks = false;
  bool array_loop_summary = false;
  bool scalar_loop_summary = false;
  bool array_pointwise = true;
  bool polynomial_invariants = false;
  bool range_cast_lifting = false;
  path_constant_modet path_constants = path_constant_modet::NONE;
  bool pre_state_constant_propagation = true;
};

#endif
