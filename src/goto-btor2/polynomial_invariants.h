// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#ifndef CPROVER_GOTO_BTOR2_POLYNOMIAL_INVARIANTS_H
#define CPROVER_GOTO_BTOR2_POLYNOMIAL_INVARIANTS_H

#include <cstddef>
#include <string>
#include <vector>

class goto_programt;
class namespacet;

struct polynomial_invariant_optionst
{
  std::size_t path_budget = 4096;
  std::size_t context_budget = 65536;
  std::size_t term_budget = 256;
  std::size_t degree_budget = 8;
  std::size_t candidate_budget = 64;
  bool substitute_values = true;
};

struct polynomial_invariant_reportt
{
  std::size_t candidates = 0, proved = 0;
  std::size_t linear_candidates = 0, multiplicative_proofs = 0;
  std::size_t equalities_replaced = 0, scalar_reads_replaced = 0;
  std::size_t entry_paths = 0, backedge_paths = 0;
  bool budget_exhausted = false;
  std::string skipped_reason;
  std::vector<std::string> diagnostics;
};

/// Optional exact BV-ring proof and simplification for one simple scalar SCC.
/// Equalities are candidates only: every entry and backedge is independently
/// checked before using induction. No assertion supplies an assumption; no
/// assertion or property is removed and no constraint is introduced. An
/// unsupported CFG or exhausted budget leaves the original program untouched.
polynomial_invariant_reportt prune_polynomial_invariants(
  goto_programt &,
  const namespacet &,
  polynomial_invariant_optionst = {});

#endif
