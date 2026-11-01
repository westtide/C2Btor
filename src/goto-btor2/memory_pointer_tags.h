// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#ifndef CPROVER_GOTO_BTOR2_MEMORY_POINTER_TAGS_H
#define CPROVER_GOTO_BTOR2_MEMORY_POINTER_TAGS_H

#include <goto-programs/goto_program.h>
#include <util/irep.h>

#include <map>
#include <set>
#include <string>

class namespacet;

/// May-tag facts immediately before an original CFG instruction. Absence is
/// Top, never an empty set. Facts are conditional on that instruction executing
/// and must not populate a process-wide expression cache.
struct memory_pointer_tagst
{
  using tag_sett = std::set<unsigned>;
  using environmentt = std::map<irep_idt, tag_sett>;
  std::map<const goto_programt::instructiont *, environmentt> before;
  std::map<const goto_programt::instructiont *, tag_sett> allocations;
  bool enabled = false;
  bool tracking_limit_reached = false;
  std::string reason;
};

/// Track exact fresh-event counts and conservative pointer tag sets over the
/// final CFG. Runtime pointers, allocations, guards and properties are intact.
/// The finite analysis budget only discards facts; it never caps C execution.
memory_pointer_tagst infer_memory_pointer_tags(
  const goto_programt &,
  const namespacet &,
  unsigned first_dynamic_tag,
  const std::map<irep_idt, unsigned> &static_tags,
  unsigned tracking_limit = 64);

#endif
