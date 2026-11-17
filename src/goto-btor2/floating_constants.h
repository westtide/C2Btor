// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#ifndef CPROVER_GOTO_BTOR2_FLOATING_CONSTANTS_H
#define CPROVER_GOTO_BTOR2_FLOATING_CONSTANTS_H

#include <cstddef>
class goto_programt;
class namespacet;

struct floating_constant_reportt
{
  std::size_t replacements = 0, guards = 0;
  std::size_t unreachable = 0;
};

// Propagate exact scalar/union representation bits without deleting storage,
// instructions or source properties. Unknown effects discard facts; assertions
// are observations only. Addressed objects and arbitrary pointer inputs are
// excluded. The finite analysis budget declines the pass without any rewrite.
floating_constant_reportt
propagate_floating_constants(goto_programt &, const namespacet &);

#endif
