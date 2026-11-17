// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#ifndef CPROVER_GOTO_BTOR2_RANGE_CAST_LIFTING_H
#define CPROVER_GOTO_BTOR2_RANGE_CAST_LIFTING_H

#include <cstddef>
#include <string>
#include <vector>

class goto_programt;
class namespacet;

struct range_cast_lifting_reportt
{
  std::size_t candidates = 0, lifted = 0;
  std::string skipped_reason;
  std::vector<std::string> diagnostics;
};

/// Optional exact local normalization, with no production caller by default.
/// For a widening cast of (same-typed scalar symbol +/- constant), independently
/// prove the mathematical source operation fits its original machine type at
/// that program point before moving the operation to the destination width.
/// Original source signedness determines each converted operand. Inserts no
/// instructions or assumptions; unsupported scalar/alias/effect cases decline.
range_cast_lifting_reportt lift_range_proven_widening_casts(
  goto_programt &,
  const namespacet &);

#endif
