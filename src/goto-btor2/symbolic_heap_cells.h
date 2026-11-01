// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#ifndef CPROVER_GOTO_BTOR2_SYMBOLIC_HEAP_CELLS_H
#define CPROVER_GOTO_BTOR2_SYMBOLIC_HEAP_CELLS_H

#include <cstddef>
#include <string>

class goto_programt;
class namespacet;

struct symbolic_heap_cell_certificatet
{
  /// Zero means byte fallback. Otherwise every indirect access uses a
  /// uniformly sized, aligned four- or eight-byte scalar cell.
  unsigned cell_bytes = 0;
  /// Compatibility field for existing 64-bit certificate consumers.
  bool word64 = false;
  std::size_t accesses = 0;
  std::string reason;
};

/// Sufficient, conservative certificate for uniform aligned 32/64-bit cells.
/// The final CFG is analyzed without modifying its operations or properties.
/// Failure selects byte storage; it never rejects conversion or restricts C.
symbolic_heap_cell_certificatet
certify_symbolic_heap_cells(const goto_programt &, const namespacet &);

#endif
