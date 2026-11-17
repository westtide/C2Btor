// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors

#ifndef CPROVER_ANSI_C_FLOATING_LIBRARY_CONSTANTS_H
#define CPROVER_ANSI_C_FLOATING_LIBRARY_CONSTANTS_H

// A preprocessed translation unit may carry a different libc ABI from the
// development host. Keep its enum constants available to library loading.
inline constexpr const char *floating_library_constants[] = {
  "FP_NAN",
  "FP_INFINITE",
  "FP_NORMAL",
  "FP_SUBNORMAL",
  "FP_ZERO",
  "FE_TONEAREST",
  "FE_DOWNWARD",
  "FE_UPWARD",
  "FE_TOWARDZERO"};

#endif
