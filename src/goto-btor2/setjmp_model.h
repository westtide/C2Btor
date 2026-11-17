// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

/*******************************************************************\

Module: Model setjmp/longjmp for the BTOR2 conversion

\*******************************************************************/

/// \file
/// A non-local jump is modelled as "setjmp returns twice":
///
///   r = setjmp(buf)   ==>   r := 0;  goto after;
///                         landing: r := jump_value;
///                         after:
///
///   longjmp(buf, v)   ==>   jump_value := v;  goto landing(buf);
///
/// The supported control-flow shape requires one setjmp site per directly
/// named buffer. An indirect buffer requires a stable local pointer and a
/// single setjmp site in the flattened body.
///
/// The rewriting needs the whole call graph flattened, so the instrumentation
/// runs before function inlining and the lowering after it.

#ifndef CPROVER_GOTO_BTOR2_SETJMP_MODEL_H
#define CPROVER_GOTO_BTOR2_SETJMP_MODEL_H

#include <goto-programs/goto_model.h>

/// Replace calls to the setjmp/longjmp family with markers. Must run before
/// function inlining. Returns true if any call was found.
bool instrument_nonlocal_jumps(goto_modelt &);

/// Rewrite the markers into explicit control flow. Must run after inlining.
/// Returns false when a jump cannot be matched to an active, supported save
/// or a restored frame may read an indeterminate local before overwriting it.
bool lower_nonlocal_jumps(goto_modelt &);

#endif // CPROVER_GOTO_BTOR2_SETJMP_MODEL_H
