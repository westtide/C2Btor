/* FUNCTION: __CPROVER_logf */

/*
 * Adapted from ESBMC src/c2goto/library/libm/musl/logf.c,
 * logf_data.{c,h}, libm.h, __math_divzerof.c and __math_invalidf.c.
 * The table and arithmetic order are retained. double_t is fixed to binary64;
 * declared-format IEEE operations retain the GOTO runtime rounding mode.
 *
 * Copyright (c) 2017-2018, Arm Limited.
 * Copyright (c) 2005-2020 Rich Felker, et al.
 * SPDX-License-Identifier: MIT
 *
 * Permission is hereby granted, free of charge, to any person obtaining
 * a copy of this software and associated documentation files (the
 * "Software"), to deal in the Software without restriction, including
 * without limitation the rights to use, copy, modify, merge, publish,
 * distribute, sublicense, and/or sell copies of the Software, and to
 * permit persons to whom the Software is furnished to do so, subject to
 * the following conditions:
 *
 * The above copyright notice and this permission notice shall be
 * included in all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
 * EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
 * MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
 * IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
 * CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
 * TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
 * SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 */

#include <float.h>
#include <limits.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 ||              \
  DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#  error __CPROVER_logf requires IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4,
  "__CPROVER_logf requires IEEE binary32/binary64 storage");

#define __CPROVER_LOGF_TABLE_BITS 4
#define __CPROVER_LOGF_POLY_ORDER 4
#define __CPROVER_LOGF_WANT_ROUNDING 1
#define __CPROVER_LOGF_PREDICT_FALSE(x) (x)

/* ESBMC src/c2goto/library/libm/musl/logf_data.h. */
static const struct
{
  struct
  {
    double invc, logc;
  } tab[1 << __CPROVER_LOGF_TABLE_BITS];
  double ln2;
  double poly[__CPROVER_LOGF_POLY_ORDER - 1];
} __CPROVER_logf_data = {
  /* ESBMC src/c2goto/library/libm/musl/logf_data.c. */
  .tab =
    {
      {0x1.661ec79f8f3bep+0, -0x1.57bf7808caadep-2},
      {0x1.571ed4aaf883dp+0, -0x1.2bef0a7c06ddbp-2},
      {0x1.49539f0f010bp+0, -0x1.01eae7f513a67p-2},
      {0x1.3c995b0b80385p+0, -0x1.b31d8a68224e9p-3},
      {0x1.30d190c8864a5p+0, -0x1.6574f0ac07758p-3},
      {0x1.25e227b0b8eap+0, -0x1.1aa2bc79c81p-3},
      {0x1.1bb4a4a1a343fp+0, -0x1.a4e76ce8c0e5ep-4},
      {0x1.12358f08ae5bap+0, -0x1.1973c5a611cccp-4},
      {0x1.0953f419900a7p+0, -0x1.252f438e10c1ep-5},
      {0x1p+0, 0x0p+0},
      {0x1.e608cfd9a47acp-1, 0x1.aa5aa5df25984p-5},
      {0x1.ca4b31f026aap-1, 0x1.c5e53aa362eb4p-4},
      {0x1.b2036576afce6p-1, 0x1.526e57720db08p-3},
      {0x1.9c2d163a1aa2dp-1, 0x1.bc2860d22477p-3},
      {0x1.886e6037841edp-1, 0x1.1058bc8a07ee1p-2},
      {0x1.767dcf5534862p-1, 0x1.4043057b6ee09p-2},
    },
  .ln2 = 0x1.62e42fefa39efp-1,
  .poly = {
    -0x1.00ea348b88334p-2,
    0x1.5575b0be00b6ap-2,
    -0x1.ffffef20a4123p-2,
  }};

/* ESBMC src/c2goto/library/libm/musl/libm.h. */
static uint32_t __CPROVER_logf_asuint(float x)
{
  union
  {
    float f;
    uint32_t i;
  } u = {x};
  return u.i;
}

static float __CPROVER_logf_asfloat(uint32_t x)
{
  union
  {
    uint32_t i;
    float f;
  } u = {x};
  return u.f;
}

static float __CPROVER_logf_eval_as_float(float x)
{
  float y = x;
  return y;
}

/* ESBMC src/c2goto/library/libm/musl/__math_divzerof.c; fp_barrierf
 * only prevents native compiler folding, unnecessary for GOTO expressions. */
static float __CPROVER_logf_divzerof(uint32_t sign)
{
  return (sign ? -1.0f : 1.0f) / 0.0f;
}

/* ESBMC src/c2goto/library/libm/musl/__math_invalidf.c. */
static float __CPROVER_logf_invalidf(float x)
{
  return (x - x) / (x - x);
}

/*
 * ESBMC src/c2goto/library/libm/musl/logf.c.
 * ULP error: 0.818 (nearest rounding), per the imported implementation.
 * Relative error: 1.957 * 2^-26 (before rounding).
 */
#define __CPROVER_LOGF_T __CPROVER_logf_data.tab
#define __CPROVER_LOGF_A __CPROVER_logf_data.poly
#define __CPROVER_LOGF_LN2 __CPROVER_logf_data.ln2
#define __CPROVER_LOGF_N (1 << __CPROVER_LOGF_TABLE_BITS)
#define __CPROVER_LOGF_OFF 0x3f330000

float __CPROVER_logf(float x)
{
  double z, r, r2, y, y0, invc, logc;
  uint32_t ix, iz, tmp;
  int k, i;

  ix = __CPROVER_logf_asuint(x);
  /* Fix sign of zero with downward rounding when x == 1. */
  if(
    __CPROVER_LOGF_WANT_ROUNDING &&
    __CPROVER_LOGF_PREDICT_FALSE(ix == 0x3f800000))
    return 0;
  if(__CPROVER_LOGF_PREDICT_FALSE(ix - 0x00800000 >= 0x7f800000 - 0x00800000))
  {
    /* x < 0x1p-126 or inf or nan. */
    if(ix * 2 == 0)
      return __CPROVER_logf_divzerof(1);
    if(ix == 0x7f800000)
      return x;
    if((ix & 0x80000000) || ix * 2 >= 0xff000000)
      return __CPROVER_logf_invalidf(x);
    /* x is subnormal, normalize it. */
    ix = __CPROVER_logf_asuint(x * 0x1p23f);
    ix -= 23 << 23;
  }

  /* x = 2^k z; z is in [OFF, 2*OFF] and exact. */
  tmp = ix - __CPROVER_LOGF_OFF;
  i = (tmp >> (23 - __CPROVER_LOGF_TABLE_BITS)) % __CPROVER_LOGF_N;
  k = (int32_t)tmp >> 23;
  iz = ix - (tmp & 0xff800000);
  invc = __CPROVER_LOGF_T[i].invc;
  logc = __CPROVER_LOGF_T[i].logc;
  z = (double)__CPROVER_logf_asfloat(iz);

  r = z * invc - 1;
  y0 = logc + (double)k * __CPROVER_LOGF_LN2;
  r2 = r * r;
  y = __CPROVER_LOGF_A[1] * r + __CPROVER_LOGF_A[2];
  y = __CPROVER_LOGF_A[0] * r2 + y;
  y = y * r2 + (y0 + r);
  return __CPROVER_logf_eval_as_float(y);
}

#undef __CPROVER_LOGF_TABLE_BITS
#undef __CPROVER_LOGF_POLY_ORDER
#undef __CPROVER_LOGF_WANT_ROUNDING
#undef __CPROVER_LOGF_PREDICT_FALSE
#undef __CPROVER_LOGF_T
#undef __CPROVER_LOGF_A
#undef __CPROVER_LOGF_LN2
#undef __CPROVER_LOGF_N
#undef __CPROVER_LOGF_OFF

/* FUNCTION: log1pf */

/* ESBMC src/c2goto/library/libm/musl/log1pf.c.
 * float_t is fixed to binary32. FORCE_EVAL only raises exception flags, which
 * the GOTO floating-point model does not track per operation. */
/* origin: FreeBSD /usr/src/lib/msun/src/s_log1pf.c */
/*
 * ====================================================
 * Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
 *
 * Developed at SunPro, a Sun Microsystems, Inc. business.
 * Permission to use, copy, modify, and distribute this
 * software is freely granted, provided that this notice
 * is preserved.
 * ====================================================
 */

#include <float.h>
#include <limits.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128
#  error log1pf requires IEEE binary32 float
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(uint32_t) == 4,
  "log1pf requires IEEE binary32 storage");

static const float __CPROVER_log1pf_ln2_hi = 6.9313812256e-01, /* 0x3f317180 */
  __CPROVER_log1pf_ln2_lo = 9.0580006145e-06,                  /* 0x3717f7d1 */
  /* |(log(1+s)-log(1-s))/s - Lg(s)| < 2**-34.24. */
  __CPROVER_log1pf_Lg1 = 0xaaaaaa.0p-24, __CPROVER_log1pf_Lg2 = 0xccce13.0p-25,
                   __CPROVER_log1pf_Lg3 = 0x91e9ee.0p-25,
                   __CPROVER_log1pf_Lg4 = 0xf89e26.0p-26;

#define __CPROVER_LOG1PF_FORCE_EVAL(x) ((void)sizeof(x))

float log1pf(float x)
{
  union
  {
    float f;
    uint32_t i;
  } u = {x};
  float hfsq, f, c, s, z, R, w, t1, t2, dk;
  uint32_t ix, iu;
  int k;

  ix = u.i;
  k = 1;
  if(ix < 0x3ed413d0 || ix >> 31)
  {
    if(ix >= 0xbf800000)
    {
      if(x == -1)
        return x / 0.0f; /* log1p(-1) = -inf. */
      return (x - x) / 0.0f;
    }
    if(ix << 1 < 0x33800000 << 1)
    {
      if((ix & 0x7f800000) == 0)
        __CPROVER_LOG1PF_FORCE_EVAL(x * x);
      return x;
    }
    if(ix <= 0xbe95f619)
    {
      k = 0;
      c = 0;
      f = x;
    }
  }
  else if(ix >= 0x7f800000)
    return x;
  if(k)
  {
    u.f = 1 + x;
    iu = u.i;
    iu += 0x3f800000 - 0x3f3504f3;
    k = (int)(iu >> 23) - 0x7f;
    /* Correction term avoids underflow in c/u. */
    if(k < 25)
    {
      c = k >= 2 ? 1 - (u.f - x) : x - (u.f - 1);
      c /= u.f;
    }
    else
      c = 0;
    iu = (iu & 0x007fffff) + 0x3f3504f3;
    u.i = iu;
    f = u.f - 1;
  }

  s = f / (2.0f + f);
  z = s * s;
  w = z * z;
  t1 = w * (__CPROVER_log1pf_Lg2 + w * __CPROVER_log1pf_Lg4);
  t2 = z * (__CPROVER_log1pf_Lg1 + w * __CPROVER_log1pf_Lg3);
  R = t2 + t1;
  hfsq = 0.5f * f * f;
  dk = k;
  return s * (hfsq + R) + (dk * __CPROVER_log1pf_ln2_lo + c) - hfsq + f +
         dk * __CPROVER_log1pf_ln2_hi;
}

#undef __CPROVER_LOG1PF_FORCE_EVAL

/* FUNCTION: atanhf */

/* ESBMC src/c2goto/library/libm/musl/atanhf.c (MIT, musl notice above).
 * float_t is fixed to binary32; exception-only FORCE_EVAL is omitted as above.
 * atanh(x) = log1p(2x/(1-x))/2. */

#include <float.h>
#include <limits.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128
#  error atanhf requires IEEE binary32 float
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(uint32_t) == 4,
  "atanhf requires IEEE binary32 storage");

float log1pf(float);

#define __CPROVER_ATANHF_FORCE_EVAL(x) ((void)sizeof(x))

float atanhf(float x)
{
  union
  {
    float f;
    uint32_t i;
  } u = {.f = x};
  unsigned s = u.i >> 31;
  float y;

  u.i &= 0x7fffffff;
  y = u.f;
  if(u.i < 0x3f800000 - (1 << 23))
  {
    if(u.i < 0x3f800000 - (32 << 23))
    {
      if(u.i < (1 << 23))
        __CPROVER_ATANHF_FORCE_EVAL((float)(y * y));
    }
    else
    {
      /* |x| < 0.5, up to 1.7 ULP error in the imported implementation. */
      y = 0.5f * log1pf(2 * y + 2 * y * y / (1 - y));
    }
  }
  else
  {
    y = 0.5f * log1pf(2 * (y / (1 - y)));
  }
  return s ? -y : y;
}

#undef __CPROVER_ATANHF_FORCE_EVAL
