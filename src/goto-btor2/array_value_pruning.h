// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#ifndef CPROVER_GOTO_BTOR2_ARRAY_VALUE_PRUNING_H
#define CPROVER_GOTO_BTOR2_ARRAY_VALUE_PRUNING_H
#include <cstddef>
class goto_programt;
class namespacet;
/// Infer exact pointwise values from certified complete, cell-independent
/// counted loops and substitute subsequent proven in-bounds direct reads.
/// Keeps original stores, loops and assertions. Unsupported aliases, extents,
/// cross-cell dependencies and effects retain the original program.
std::size_t prune_pointwise_array_reads(goto_programt &, const namespacet &);
#endif
