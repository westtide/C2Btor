/* FUNCTION: __CPROVER_exp_familyf */

/*
 * Source: ESBMC src/c2goto/library/libm/musl/{expf,exp2f,exp2f_data,
 * __math_xflowf,__math_oflowf,__math_uflowf}.c and exp2f_data.h.
 * The upstream Arm/MIT notices and all coefficients are retained below.
 *
 * The TOINT_INTRINSICS=0 path is musl's portable default. double_t is fixed
 * to binary64 and every operation retains its declared-format IEEE rounding;
 * no host excess precision or implicit fused operation is introduced.
 * fp_barrierf is an identity at this GOTO boundary: each arithmetic node is
 * already evaluated separately, including the overflow/underflow product.
 */

/*
 * Copyright © 2005-2020 Rich Felker, et al.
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
#  error exp-family models require IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8,
  "exp-family models require IEEE binary32/binary64 storage");

#define __CPROVER_EXP_TABLE_BITS 5
#define __CPROVER_EXP_POLY_ORDER 3
#define __CPROVER_EXP_N (1 << __CPROVER_EXP_TABLE_BITS)
#define __CPROVER_EXP_PREDICT_FALSE(x) (x)
#define __CPROVER_EXP_ASUINT(x)                                                \
  ((union {                                                                    \
    float f;                                                                   \
    uint32_t i;                                                                \
  }){.f = (x)})                                                                \
    .i
#define __CPROVER_EXP_ASUINT64(x)                                              \
  ((union {                                                                    \
    double f;                                                                  \
    uint64_t i;                                                                \
  }){.f = (x)})                                                                \
    .i
#define __CPROVER_EXP_ASDOUBLE(x)                                              \
  ((union {                                                                    \
    uint64_t i;                                                                \
    double f;                                                                  \
  }){.i = (x)})                                                                \
    .f
#define __CPROVER_EXP_INFINITY                                                 \
  ((union {                                                                    \
    uint32_t i;                                                                \
    float f;                                                                   \
  }){.i = 0x7f800000u})                                                        \
    .f

static float __CPROVER_exp_eval_as_float(float x)
{
  float y = x;
  return y;
}

static double __CPROVER_exp_eval_as_double(double x)
{
  double y = x;
  return y;
}

static float __CPROVER_exp_barrierf(float x)
{
  return x;
}

static uint32_t __CPROVER_exp_top12(float x)
{
  return __CPROVER_EXP_ASUINT(x) >> 20;
}

/* ESBMC musl/exp2f_data.h: private data type. */
struct __CPROVER_exp_data_type
{
  uint64_t tab[1 << __CPROVER_EXP_TABLE_BITS];
  double shift_scaled;
  double poly[__CPROVER_EXP_POLY_ORDER];
  double shift;
  double invln2_scaled;
  double poly_scaled[__CPROVER_EXP_POLY_ORDER];
};

/* ESBMC musl/exp2f_data.c */
/*
 * Shared data between expf, exp2f and powf.
 *
 * Copyright (c) 2017-2018, Arm Limited.
 * SPDX-License-Identifier: MIT
 */

static const struct __CPROVER_exp_data_type __CPROVER_exp_data = {
  /* tab[i] = uint(2^(i/__CPROVER_EXP_N)) - (i << 52-BITS)
     used for computing 2^(k/__CPROVER_EXP_N) for an int |k| < 150 __CPROVER_EXP_N as
     double(tab[k%__CPROVER_EXP_N] + (k << 52-BITS)) */
  .tab =
    {
      0x3ff0000000000000, 0x3fefd9b0d3158574, 0x3fefb5586cf9890f,
      0x3fef9301d0125b51, 0x3fef72b83c7d517b, 0x3fef54873168b9aa,
      0x3fef387a6e756238, 0x3fef1e9df51fdee1, 0x3fef06fe0a31b715,
      0x3feef1a7373aa9cb, 0x3feedea64c123422, 0x3feece086061892d,
      0x3feebfdad5362a27, 0x3feeb42b569d4f82, 0x3feeab07dd485429,
      0x3feea47eb03a5585, 0x3feea09e667f3bcd, 0x3fee9f75e8ec5f74,
      0x3feea11473eb0187, 0x3feea589994cce13, 0x3feeace5422aa0db,
      0x3feeb737b0cdc5e5, 0x3feec49182a3f090, 0x3feed503b23e255d,
      0x3feee89f995ad3ad, 0x3feeff76f2fb5e47, 0x3fef199bdd85529c,
      0x3fef3720dcef9069, 0x3fef5818dcfba487, 0x3fef7c97337b9b5f,
      0x3fefa4afa2a490da, 0x3fefd0765b6e4540,
    },
  .shift_scaled = 0x1.8p+52 / __CPROVER_EXP_N,
  .poly =
    {
      0x1.c6af84b912394p-5,
      0x1.ebfce50fac4f3p-3,
      0x1.62e42ff0c52d6p-1,
    },
  .shift = 0x1.8p+52,
  .invln2_scaled = 0x1.71547652b82fep+0 * __CPROVER_EXP_N,
  .poly_scaled =
    {
      0x1.c6af84b912394p-5 / __CPROVER_EXP_N / __CPROVER_EXP_N /
        __CPROVER_EXP_N,
      0x1.ebfce50fac4f3p-3 / __CPROVER_EXP_N / __CPROVER_EXP_N,
      0x1.62e42ff0c52d6p-1 / __CPROVER_EXP_N,
    },
};

/* ESBMC musl/__math_xflowf.c */

static float __CPROVER_exp_xflowf(uint32_t sign, float y)
{
  return __CPROVER_exp_eval_as_float(__CPROVER_exp_barrierf(sign ? -y : y) * y);
}

/* ESBMC musl/__math_oflowf.c */

static float __CPROVER_exp_oflowf(uint32_t sign)
{
  return __CPROVER_exp_xflowf(sign, 0x1p97f);
}

/* ESBMC musl/__math_uflowf.c */

static float __CPROVER_exp_uflowf(uint32_t sign)
{
  return __CPROVER_exp_xflowf(sign, 0x1p-95f);
}

/* ESBMC musl/expf.c */
/*
 * Single-precision e^x function.
 *
 * Copyright (c) 2017-2018, Arm Limited.
 * SPDX-License-Identifier: MIT
 */

/*
__CPROVER_EXP_TABLE_BITS = 5
__CPROVER_EXP_POLY_ORDER = 3

ULP error: 0.502 (nearest rounding.)
Relative error: 1.69 * 2^-34 in [-ln2/64, ln2/64] (before rounding.)
Wrong count: 170635 (all nearest rounding wrong results with fma.)
Non-nearest ULP error: 1 (rounded ULP error)
*/

static float __CPROVER_exp_exp(float x)
{
  uint32_t abstop;
  uint64_t ki, t;
  double kd, xd, z, r, r2, y, s;

  xd = (double)x;
  abstop = __CPROVER_exp_top12(x) & 0x7ff;
  if(__CPROVER_EXP_PREDICT_FALSE(abstop >= __CPROVER_exp_top12(88.0f)))
  {
    /* |x| >= 88 or x is nan.  */
    if(__CPROVER_EXP_ASUINT(x) == __CPROVER_EXP_ASUINT(-__CPROVER_EXP_INFINITY))
      return 0.0f;
    if(abstop >= __CPROVER_exp_top12(__CPROVER_EXP_INFINITY))
      return x + x;
    if(x > 0x1.62e42ep6f) /* x > log(0x1p128) ~= 88.72 */
      return __CPROVER_exp_oflowf(0);
    if(x < -0x1.9fe368p6f) /* x < log(0x1p-150) ~= -103.97 */
      return __CPROVER_exp_uflowf(0);
  }

  /* x*__CPROVER_EXP_N/Ln2 = k + r with r in [-1/2, 1/2] and int k.  */
  z = __CPROVER_exp_data.invln2_scaled * xd;

  /* Round and convert z to int, the result is in [-150*__CPROVER_EXP_N, 128*__CPROVER_EXP_N] and
	   ideally ties-to-even rule is used, otherwise the magnitude of r
	   can be bigger which gives larger approximation error.  */
  kd = __CPROVER_exp_eval_as_double(z + __CPROVER_exp_data.shift);
  ki = __CPROVER_EXP_ASUINT64(kd);
  kd -= __CPROVER_exp_data.shift;

  r = z - kd;

  /* exp(x) = 2^(k/__CPROVER_EXP_N) * 2^(r/__CPROVER_EXP_N) ~= s * (C0*r^3 + C1*r^2 + C2*r + 1) */
  t = __CPROVER_exp_data.tab[ki % __CPROVER_EXP_N];
  t += ki << (52 - __CPROVER_EXP_TABLE_BITS);
  s = __CPROVER_EXP_ASDOUBLE(t);
  z = __CPROVER_exp_data.poly_scaled[0] * r + __CPROVER_exp_data.poly_scaled[1];
  r2 = r * r;
  y = __CPROVER_exp_data.poly_scaled[2] * r + 1;
  y = z * r2 + y;
  y = y * s;
  return __CPROVER_exp_eval_as_float(y);
}

/* ESBMC musl/exp2f.c */
/*
 * Single-precision 2^x function.
 *
 * Copyright (c) 2017-2018, Arm Limited.
 * SPDX-License-Identifier: MIT
 */

/*
__CPROVER_EXP_TABLE_BITS = 5
__CPROVER_EXP_POLY_ORDER = 3

ULP error: 0.502 (nearest rounding.)
Relative error: 1.69 * 2^-34 in [-1/64, 1/64] (before rounding.)
Wrong count: 168353 (all nearest rounding wrong results with fma.)
Non-nearest ULP error: 1 (rounded ULP error)
*/

static float __CPROVER_exp_exp2(float x)
{
  uint32_t abstop;
  uint64_t ki, t;
  double kd, xd, z, r, r2, y, s;

  xd = (double)x;
  abstop = __CPROVER_exp_top12(x) & 0x7ff;
  if(__CPROVER_EXP_PREDICT_FALSE(abstop >= __CPROVER_exp_top12(128.0f)))
  {
    /* |x| >= 128 or x is nan.  */
    if(__CPROVER_EXP_ASUINT(x) == __CPROVER_EXP_ASUINT(-__CPROVER_EXP_INFINITY))
      return 0.0f;
    if(abstop >= __CPROVER_exp_top12(__CPROVER_EXP_INFINITY))
      return x + x;
    if(x > 0.0f)
      return __CPROVER_exp_oflowf(0);
    if(x <= -150.0f)
      return __CPROVER_exp_uflowf(0);
  }

  /* x = k/__CPROVER_EXP_N + r with r in [-1/(2N), 1/(2N)] and int k.  */
  kd = __CPROVER_exp_eval_as_double(xd + __CPROVER_exp_data.shift_scaled);
  ki = __CPROVER_EXP_ASUINT64(kd);
  kd -= __CPROVER_exp_data.shift_scaled; /* k/__CPROVER_EXP_N for int k.  */
  r = xd - kd;

  /* exp2(x) = 2^(k/__CPROVER_EXP_N) * 2^r ~= s * (C0*r^3 + C1*r^2 + C2*r + 1) */
  t = __CPROVER_exp_data.tab[ki % __CPROVER_EXP_N];
  t += ki << (52 - __CPROVER_EXP_TABLE_BITS);
  s = __CPROVER_EXP_ASDOUBLE(t);
  z = __CPROVER_exp_data.poly[0] * r + __CPROVER_exp_data.poly[1];
  r2 = r * r;
  y = __CPROVER_exp_data.poly[2] * r + 1;
  y = z * r2 + y;
  y = y * s;
  return __CPROVER_exp_eval_as_float(y);
}

float __CPROVER_exp_familyf(float x, int operation)
{
  return operation == 0 ? __CPROVER_exp_exp(x) : __CPROVER_exp_exp2(x);
}

#undef __CPROVER_EXP_TABLE_BITS
#undef __CPROVER_EXP_POLY_ORDER
#undef __CPROVER_EXP_N
#undef __CPROVER_EXP_PREDICT_FALSE
#undef __CPROVER_EXP_ASUINT
#undef __CPROVER_EXP_ASUINT64
#undef __CPROVER_EXP_ASDOUBLE
#undef __CPROVER_EXP_INFINITY

/* FUNCTION: expm1f */

/* Source: ESBMC src/c2goto/library/libm/musl/expm1f.c.
 * float_t is evaluated as binary32. FORCE_EVAL only raises IEEE exception
 * status flags, which CBMC does not maintain per floating operation. */

/*
 * Copyright © 2005-2020 Rich Felker, et al.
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
#  error exp-family models require IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8,
  "exp-family models require IEEE binary32/binary64 storage");

#define __CPROVER_EXPM1F_FORCE_EVAL(x) ((void)sizeof(x))

/* origin: FreeBSD /usr/src/lib/msun/src/s_expm1f.c */
/*
 * Conversion to float by Ian Lance Taylor, Cygnus Support, ian@cygnus.com.
 */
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

static const float __CPROVER_expm1f_ln2_hi = 6.9313812256e-01, /* 0x3f317180 */
  __CPROVER_expm1f_ln2_lo = 9.0580006145e-06,                  /* 0x3717f7d1 */
  __CPROVER_expm1f_invln2 = 1.4426950216e+00,                  /* 0x3fb8aa3b */
  /*
 * Domain [-0.34568, 0.34568], range ~[-6.694e-10, 6.696e-10]:
 * |6 / x * (1 + 2 * (1 / (exp(x) - 1) - 1 / x)) - q(x)| < 2**-30.04
 * Scaled coefficients: Qn_here = 2**n * Qn_for_q (see s_expm1.c):
 */
  __CPROVER_expm1f_Q1 = -3.3333212137e-2, /* -0x888868.0p-28 */
  __CPROVER_expm1f_Q2 = 1.5807170421e-3;  /*  0xcf3010.0p-33 */

float expm1f(float x)
{
  float y, hi, lo, c, t, e, hxs, hfx, r1, twopk;
  union
  {
    float f;
    uint32_t i;
  } u = {x};
  uint32_t hx = u.i & 0x7fffffff;
  int k, sign = u.i >> 31;

  /* filter out huge and non-finite argument */
  if(hx >= 0x4195b844)
  {                     /* if |x|>=27*ln2 */
    if(hx > 0x7f800000) /* NaN */
      return x;
    if(sign)
      return -1;
    if(hx > 0x42b17217)
    { /* x > log(FLT_MAX) */
      x *= 0x1p127f;
      return x;
    }
  }

  /* argument reduction */
  if(hx > 0x3eb17218)
  { /* if  |x| > 0.5 ln2 */
    if(hx < 0x3F851592)
    { /* and |x| < 1.5 ln2 */
      if(!sign)
      {
        hi = x - __CPROVER_expm1f_ln2_hi;
        lo = __CPROVER_expm1f_ln2_lo;
        k = 1;
      }
      else
      {
        hi = x + __CPROVER_expm1f_ln2_hi;
        lo = -__CPROVER_expm1f_ln2_lo;
        k = -1;
      }
    }
    else
    {
      k = __CPROVER_expm1f_invln2 * x + (sign ? -0.5f : 0.5f);
      t = k;
      hi =
        x -
        t *
          __CPROVER_expm1f_ln2_hi; /* t*__CPROVER_expm1f_ln2_hi is exact here */
      lo = t * __CPROVER_expm1f_ln2_lo;
    }
    x = hi - lo;
    c = (hi - x) - lo;
  }
  else if(hx < 0x33000000)
  { /* when |x|<2**-25, return x */
    if(hx < 0x00800000)
      __CPROVER_EXPM1F_FORCE_EVAL(x * x);
    return x;
  }
  else
    k = 0;

  /* x is now in primary range */
  hfx = 0.5f * x;
  hxs = x * hfx;
  r1 = 1.0f + hxs * (__CPROVER_expm1f_Q1 + hxs * __CPROVER_expm1f_Q2);
  t = 3.0f - r1 * hfx;
  e = hxs * ((r1 - t) / (6.0f - x * t));
  if(k == 0) /* c is 0 */
    return x - (x * e - hxs);
  e = x * (e - c) - c;
  e -= hxs;
  /* exp(x) ~ 2^k (x_reduced - e + 1) */
  if(k == -1)
    return 0.5f * (x - e) - 0.5f;
  if(k == 1)
  {
    if(x < -0.25f)
      return -2.0f * (e - (x + 0.5f));
    return 1.0f + 2.0f * (x - e);
  }
  u.i = (0x7f + k) << 23; /* 2^k */
  twopk = u.f;
  if(k < 0 || k > 56)
  { /* suffice to return exp(x)-1 */
    y = x - e + 1.0f;
    if(k == 128)
      y = y * 2.0f * 0x1p127f;
    else
      y = y * twopk;
    return y - 1.0f;
  }
  u.i = (0x7f - k) << 23; /* 2^-k */
  if(k < 23)
    y = (x - e + (1 - u.f)) * twopk;
  else
    y = (x - (e + u.f) + 1) * twopk;
  return y;
}

#undef __CPROVER_EXPM1F_FORCE_EVAL

/* FUNCTION: tanhf */

/* Source: ESBMC src/c2goto/library/libm/musl/tanhf.c.
 * Its expm1f dependency is loaded through the usual library factory. */

/*
 * Copyright © 2005-2020 Rich Felker, et al.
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
#  error exp-family models require IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8,
  "exp-family models require IEEE binary32/binary64 storage");

float expm1f(float);
#define __CPROVER_TANHF_FORCE_EVAL(x) ((void)sizeof(x))

float tanhf(float x)
{
  union
  {
    float f;
    uint32_t i;
  } u = {.f = x};
  uint32_t w;
  int sign;
  float t;

  /* x = |x| */
  sign = u.i >> 31;
  u.i &= 0x7fffffff;
  x = u.f;
  w = u.i;

  if(w > 0x3f0c9f54)
  {
    /* |x| > log(3)/2 ~= 0.5493 or nan */
    if(w > 0x41200000)
    {
      /* |x| > 10 */
      t = 1 + 0 / x;
    }
    else
    {
      t = expm1f(2 * x);
      t = 1 - 2 / (t + 2);
    }
  }
  else if(w > 0x3e82c578)
  {
    /* |x| > log(5/3)/2 ~= 0.2554 */
    t = expm1f(2 * x);
    t = t / (t + 2);
  }
  else if(w >= 0x00800000)
  {
    /* |x| >= 0x1p-126 */
    t = expm1f(-2 * x);
    t = -t / (t + 2);
  }
  else
  {
    /* |x| is subnormal */
    __CPROVER_TANHF_FORCE_EVAL(x * x);
    t = x;
  }
  return sign ? -t : t;
}

#undef __CPROVER_TANHF_FORCE_EVAL
