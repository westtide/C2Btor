/* FUNCTION: asinf */

/*
 * Source: esbmc/src/c2goto/library/libm/musl/asinf.c.
 * The declared binary32/binary64 formats are used without host excess precision.
 */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 ||              \
  DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#  error special_mathf requires IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4,
  "special_mathf requires IEEE binary32/binary64 storage");

#define __CPROVER_ASINF_GET_FLOAT_WORD(word, value)                            \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      uint32_t i;                                                              \
    } __CPROVER_ASINF_word = {(value)};                                        \
    (word) = __CPROVER_ASINF_word.i;                                           \
  } while(0)
/* origin: FreeBSD /usr/src/lib/msun/src/e_asinf.c */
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

static const double __CPROVER_asinf_pio2 = 1.570796326794896558e+00;

static const float
  /* coefficients for __CPROVER_asinf_R(x^2) */
  __CPROVER_asinf_pS0 = 1.6666586697e-01,
  __CPROVER_asinf_pS1 = -4.2743422091e-02,
  __CPROVER_asinf_pS2 = -8.6563630030e-03,
  __CPROVER_asinf_qS1 = -7.0662963390e-01;

static float __CPROVER_asinf_R(float z)
{
  float p, q;
  p = z * (__CPROVER_asinf_pS0 +
           z * (__CPROVER_asinf_pS1 + z * __CPROVER_asinf_pS2));
  q = 1.0f + z * __CPROVER_asinf_qS1;
  return p / q;
}

float asinf(float x)
{
  double s;
  float z;
  uint32_t hx, ix;

  __CPROVER_ASINF_GET_FLOAT_WORD(hx, x);
  ix = hx & 0x7fffffff;
  if(ix >= 0x3f800000)
  {                      /* |x| >= 1 */
    if(ix == 0x3f800000) /* |x| == 1 */
      return x * __CPROVER_asinf_pio2 +
             0x1p-120f; /* asin(+-1) = +-pi/2 with inexact */
    return 0 / (x - x); /* asin(|x|>1) is NaN */
  }
  if(ix < 0x3f000000)
  { /* |x| < 0.5 */
    /* if 0x1p-126 <= |x| < 0x1p-12, avoid raising underflow */
    if(ix < 0x39800000 && ix >= 0x00800000)
      return x;
    return x + x * __CPROVER_asinf_R(x * x);
  }
  /* 1 > |x| >= 0.5 */
  z = (1 - fabsf(x)) * 0.5f;
  s = sqrt(z);
  x = __CPROVER_asinf_pio2 - 2 * (s + s * __CPROVER_asinf_R(z));
  if(hx >> 31)
    return -x;
  return x;
}

#undef __CPROVER_ASINF_GET_FLOAT_WORD

/* FUNCTION: acosf */

/* Source: esbmc/src/c2goto/library/libm/musl/acosf.c. */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 ||              \
  DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#  error special_mathf requires IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4,
  "special_mathf requires IEEE binary32/binary64 storage");

#define __CPROVER_ACOSF_GET_FLOAT_WORD(word, value)                            \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      uint32_t i;                                                              \
    } __CPROVER_ACOSF_word = {(value)};                                        \
    (word) = __CPROVER_ACOSF_word.i;                                           \
  } while(0)

#define __CPROVER_ACOSF_SET_FLOAT_WORD(value, word)                            \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      uint32_t i;                                                              \
    } __CPROVER_ACOSF_word;                                                    \
    __CPROVER_ACOSF_word.i = (word);                                           \
    (value) = __CPROVER_ACOSF_word.f;                                          \
  } while(0)
/* origin: FreeBSD /usr/src/lib/msun/src/e_acosf.c */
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

static const float __CPROVER_acosf_pio2_hi = 1.5707962513e+00, /* 0x3fc90fda */
  __CPROVER_acosf_pio2_lo = 7.5497894159e-08,                  /* 0x33a22168 */
  __CPROVER_acosf_pS0 = 1.6666586697e-01,
                   __CPROVER_acosf_pS1 = -4.2743422091e-02,
                   __CPROVER_acosf_pS2 = -8.6563630030e-03,
                   __CPROVER_acosf_qS1 = -7.0662963390e-01;

static float __CPROVER_acosf_R(float z)
{
  float p, q;
  p = z * (__CPROVER_acosf_pS0 +
           z * (__CPROVER_acosf_pS1 + z * __CPROVER_acosf_pS2));
  q = 1.0f + z * __CPROVER_acosf_qS1;
  return p / q;
}

float acosf(float x)
{
  float z, w, s, c, df;
  uint32_t hx, ix;

  __CPROVER_ACOSF_GET_FLOAT_WORD(hx, x);
  ix = hx & 0x7fffffff;
  /* |x| >= 1 or nan */
  if(ix >= 0x3f800000)
  {
    if(ix == 0x3f800000)
    {
      if(hx >> 31)
        return 2 * __CPROVER_acosf_pio2_hi + 0x1p-120f;
      return 0;
    }
    return 0 / (x - x);
  }
  /* |x| < 0.5 */
  if(ix < 0x3f000000)
  {
    if(ix <= 0x32800000) /* |x| < 2**-26 */
      return __CPROVER_acosf_pio2_hi + 0x1p-120f;
    return __CPROVER_acosf_pio2_hi -
           (x - (__CPROVER_acosf_pio2_lo - x * __CPROVER_acosf_R(x * x)));
  }
  /* x < -0.5 */
  if(hx >> 31)
  {
    z = (1 + x) * 0.5f;
    s = sqrtf(z);
    w = __CPROVER_acosf_R(z) * s - __CPROVER_acosf_pio2_lo;
    return 2 * (__CPROVER_acosf_pio2_hi - (s + w));
  }
  /* x > 0.5 */
  z = (1 - x) * 0.5f;
  s = sqrtf(z);
  __CPROVER_ACOSF_GET_FLOAT_WORD(hx, s);
  __CPROVER_ACOSF_SET_FLOAT_WORD(df, hx & 0xfffff000);
  c = (z - df * df) / (s + df);
  w = __CPROVER_acosf_R(z) * s + c;
  return 2 * (df + w);
}

#undef __CPROVER_ACOSF_GET_FLOAT_WORD
#undef __CPROVER_ACOSF_SET_FLOAT_WORD

/* FUNCTION: cbrtf */

/* Source: esbmc/src/c2goto/library/libm/musl/cbrtf.c. */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 ||              \
  DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#  error special_mathf requires IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4,
  "special_mathf requires IEEE binary32/binary64 storage");
/* origin: FreeBSD /usr/src/lib/msun/src/s_cbrtf.c */
/*
 * Conversion to float by Ian Lance Taylor, Cygnus Support, ian@cygnus.com.
 * Debugged and optimized by Bruce D. Evans.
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
/* cbrtf(x)
 * Return cube root of x
 */

static const unsigned
  __CPROVER_cbrtf_B1 =
    709958130, /* __CPROVER_cbrtf_B1 = (127-127.0/3-0.03306235651)*2**23 */
  __CPROVER_cbrtf_B2 =
    642849266; /* __CPROVER_cbrtf_B2 = (127-127.0/3-24/3-0.03306235651)*2**23 */

float cbrtf(float x)
{
  double r, T;
  union
  {
    float f;
    uint32_t i;
  } u = {x};
  uint32_t hx = u.i & 0x7fffffff;

  if(hx >= 0x7f800000) /* cbrt(NaN,INF) is itself */
    return x + x;

  /* rough cbrt to 5 bits */
  if(hx < 0x00800000)
  { /* zero or subnormal? */
    if(hx == 0)
      return x; /* cbrt(+-0) is itself */
    u.f = x * 0x1p24f;
    hx = u.i & 0x7fffffff;
    hx = hx / 3 + __CPROVER_cbrtf_B2;
  }
  else
    hx = hx / 3 + __CPROVER_cbrtf_B1;
  u.i &= 0x80000000;
  u.i |= hx;

  /*
	 * First step Newton iteration (solving t*t-x/t == 0) to 16 bits.  In
	 * double precision so that its terms can be arranged for efficiency
	 * without causing overflow or underflow.
	 */
  T = u.f;
  r = T * T * T;
  T = T * ((double)x + x + r) / (x + r + r);

  /*
	 * Second step Newton iteration to 47 bits.  In double precision for
	 * efficiency and accuracy.
	 */
  r = T * T * T;
  T = T * ((double)x + x + r) / (x + r + r);

  /* rounding to 24 bits is perfect in round-to-nearest mode */
  return T;
}

/* FUNCTION: __CPROVER_erf_familyf */

/* Source: esbmc/src/c2goto/library/libm/musl/erff.c (erff and erfcf). */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 ||              \
  DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024
#  error special_mathf requires IEEE binary32 float and binary64 double
#endif
_Static_assert(
  CHAR_BIT == 8 && sizeof(float) == 4 && sizeof(double) == 8 &&
    sizeof(uint32_t) == 4,
  "special_mathf requires IEEE binary32/binary64 storage");

#define __CPROVER_ERF_GET_FLOAT_WORD(word, value)                              \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      uint32_t i;                                                              \
    } __CPROVER_ERF_word = {(value)};                                          \
    (word) = __CPROVER_ERF_word.i;                                             \
  } while(0)

#define __CPROVER_ERF_SET_FLOAT_WORD(value, word)                              \
  do                                                                           \
  {                                                                            \
    union                                                                      \
    {                                                                          \
      float f;                                                                 \
      uint32_t i;                                                              \
    } __CPROVER_ERF_word;                                                      \
    __CPROVER_ERF_word.i = (word);                                             \
    (value) = __CPROVER_ERF_word.f;                                            \
  } while(0)
/* origin: FreeBSD /usr/src/lib/msun/src/s_erff.c */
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

static const float __CPROVER_erf_erx = 8.4506291151e-01, /* 0x3f58560b */
  /*
 * Coefficients for approximation to  erf on [0,0.84375]
 */
  __CPROVER_erf_efx8 = 1.0270333290e+00, /* 0x3f8375d4 */
  __CPROVER_erf_pp0 = 1.2837916613e-01,  /* 0x3e0375d4 */
  __CPROVER_erf_pp1 = -3.2504209876e-01, /* 0xbea66beb */
  __CPROVER_erf_pp2 = -2.8481749818e-02, /* 0xbce9528f */
  __CPROVER_erf_pp3 = -5.7702702470e-03, /* 0xbbbd1489 */
  __CPROVER_erf_pp4 = -2.3763017452e-05, /* 0xb7c756b1 */
  __CPROVER_erf_qq1 = 3.9791721106e-01,  /* 0x3ecbbbce */
  __CPROVER_erf_qq2 = 6.5022252500e-02,  /* 0x3d852a63 */
  __CPROVER_erf_qq3 = 5.0813062117e-03,  /* 0x3ba68116 */
  __CPROVER_erf_qq4 = 1.3249473704e-04,  /* 0x390aee49 */
  __CPROVER_erf_qq5 = -3.9602282413e-06, /* 0xb684e21a */
  /*
 * Coefficients for approximation to  erf  in [0.84375,1.25]
 */
  __CPROVER_erf_pa0 = -2.3621185683e-03, /* 0xbb1acdc6 */
  __CPROVER_erf_pa1 = 4.1485610604e-01,  /* 0x3ed46805 */
  __CPROVER_erf_pa2 = -3.7220788002e-01, /* 0xbebe9208 */
  __CPROVER_erf_pa3 = 3.1834661961e-01,  /* 0x3ea2fe54 */
  __CPROVER_erf_pa4 = -1.1089469492e-01, /* 0xbde31cc2 */
  __CPROVER_erf_pa5 = 3.5478305072e-02,  /* 0x3d1151b3 */
  __CPROVER_erf_pa6 = -2.1663755178e-03, /* 0xbb0df9c0 */
  __CPROVER_erf_qa1 = 1.0642088205e-01,  /* 0x3dd9f331 */
  __CPROVER_erf_qa2 = 5.4039794207e-01,  /* 0x3f0a5785 */
  __CPROVER_erf_qa3 = 7.1828655899e-02,  /* 0x3d931ae7 */
  __CPROVER_erf_qa4 = 1.2617121637e-01,  /* 0x3e013307 */
  __CPROVER_erf_qa5 = 1.3637083583e-02,  /* 0x3c5f6e13 */
  __CPROVER_erf_qa6 = 1.1984500103e-02,  /* 0x3c445aa3 */
  /*
 * Coefficients for approximation to  erfc in [1.25,1/0.35]
 */
  __CPROVER_erf_ra0 = -9.8649440333e-03, /* 0xbc21a093 */
  __CPROVER_erf_ra1 = -6.9385856390e-01, /* 0xbf31a0b7 */
  __CPROVER_erf_ra2 = -1.0558626175e+01, /* 0xc128f022 */
  __CPROVER_erf_ra3 = -6.2375331879e+01, /* 0xc2798057 */
  __CPROVER_erf_ra4 = -1.6239666748e+02, /* 0xc322658c */
  __CPROVER_erf_ra5 = -1.8460508728e+02, /* 0xc3389ae7 */
  __CPROVER_erf_ra6 = -8.1287437439e+01, /* 0xc2a2932b */
  __CPROVER_erf_ra7 = -9.8143291473e+00, /* 0xc11d077e */
  __CPROVER_erf_sa1 = 1.9651271820e+01,  /* 0x419d35ce */
  __CPROVER_erf_sa2 = 1.3765776062e+02,  /* 0x4309a863 */
  __CPROVER_erf_sa3 = 4.3456588745e+02,  /* 0x43d9486f */
  __CPROVER_erf_sa4 = 6.4538726807e+02,  /* 0x442158c9 */
  __CPROVER_erf_sa5 = 4.2900814819e+02,  /* 0x43d6810b */
  __CPROVER_erf_sa6 = 1.0863500214e+02,  /* 0x42d9451f */
  __CPROVER_erf_sa7 = 6.5702495575e+00,  /* 0x40d23f7c */
  __CPROVER_erf_sa8 = -6.0424413532e-02, /* 0xbd777f97 */
  /*
 * Coefficients for approximation to  erfc in [1/.35,28]
 */
  __CPROVER_erf_rb0 = -9.8649431020e-03, /* 0xbc21a092 */
  __CPROVER_erf_rb1 = -7.9928326607e-01, /* 0xbf4c9dd4 */
  __CPROVER_erf_rb2 = -1.7757955551e+01, /* 0xc18e104b */
  __CPROVER_erf_rb3 = -1.6063638306e+02, /* 0xc320a2ea */
  __CPROVER_erf_rb4 = -6.3756646729e+02, /* 0xc41f6441 */
  __CPROVER_erf_rb5 = -1.0250950928e+03, /* 0xc480230b */
  __CPROVER_erf_rb6 = -4.8351919556e+02, /* 0xc3f1c275 */
  __CPROVER_erf_sb1 = 3.0338060379e+01,  /* 0x41f2b459 */
  __CPROVER_erf_sb2 = 3.2579251099e+02,  /* 0x43a2e571 */
  __CPROVER_erf_sb3 = 1.5367296143e+03,  /* 0x44c01759 */
  __CPROVER_erf_sb4 = 3.1998581543e+03,  /* 0x4547fdbb */
  __CPROVER_erf_sb5 = 2.5530502930e+03,  /* 0x451f90ce */
  __CPROVER_erf_sb6 = 4.7452853394e+02,  /* 0x43ed43a7 */
  __CPROVER_erf_sb7 = -2.2440952301e+01; /* 0xc1b38712 */

static float __CPROVER_erf_erfc1(float x)
{
  float s, P, Q;

  s = fabsf(x) - 1;
  P = __CPROVER_erf_pa0 +
      s * (__CPROVER_erf_pa1 +
           s * (__CPROVER_erf_pa2 +
                s * (__CPROVER_erf_pa3 +
                     s * (__CPROVER_erf_pa4 +
                          s * (__CPROVER_erf_pa5 + s * __CPROVER_erf_pa6)))));
  Q =
    1 + s * (__CPROVER_erf_qa1 +
             s * (__CPROVER_erf_qa2 +
                  s * (__CPROVER_erf_qa3 +
                       s * (__CPROVER_erf_qa4 +
                            s * (__CPROVER_erf_qa5 + s * __CPROVER_erf_qa6)))));
  return 1 - __CPROVER_erf_erx - P / Q;
}

static float __CPROVER_erf_erfc2(uint32_t ix, float x)
{
  float s, R, S;
  float z;

  if(ix < 0x3fa00000) /* |x| < 1.25 */
    return __CPROVER_erf_erfc1(x);

  x = fabsf(x);
  s = 1 / (x * x);
  if(ix < 0x4036db6d)
  { /* |x| < 1/0.35 */
    R =
      __CPROVER_erf_ra0 +
      s *
        (__CPROVER_erf_ra1 +
         s *
           (__CPROVER_erf_ra2 +
            s * (__CPROVER_erf_ra3 +
                 s * (__CPROVER_erf_ra4 +
                      s * (__CPROVER_erf_ra5 +
                           s * (__CPROVER_erf_ra6 + s * __CPROVER_erf_ra7))))));
    S = 1.0f + s * (__CPROVER_erf_sa1 +
                    s * (__CPROVER_erf_sa2 +
                         s * (__CPROVER_erf_sa3 +
                              s * (__CPROVER_erf_sa4 +
                                   s * (__CPROVER_erf_sa5 +
                                        s * (__CPROVER_erf_sa6 +
                                             s * (__CPROVER_erf_sa7 +
                                                  s * __CPROVER_erf_sa8)))))));
  }
  else
  { /* |x| >= 1/0.35 */
    R = __CPROVER_erf_rb0 +
        s * (__CPROVER_erf_rb1 +
             s * (__CPROVER_erf_rb2 +
                  s * (__CPROVER_erf_rb3 +
                       s * (__CPROVER_erf_rb4 +
                            s * (__CPROVER_erf_rb5 + s * __CPROVER_erf_rb6)))));
    S = 1.0f + s * (__CPROVER_erf_sb1 +
                    s * (__CPROVER_erf_sb2 +
                         s * (__CPROVER_erf_sb3 +
                              s * (__CPROVER_erf_sb4 +
                                   s * (__CPROVER_erf_sb5 +
                                        s * (__CPROVER_erf_sb6 +
                                             s * __CPROVER_erf_sb7))))));
  }
  __CPROVER_ERF_GET_FLOAT_WORD(ix, x);
  __CPROVER_ERF_SET_FLOAT_WORD(z, ix & 0xffffe000);
  return expf(-z * z - 0.5625f) * expf((z - x) * (z + x) + R / S) / x;
}

static float __CPROVER_erf_erff(float x)
{
  float r, s, z, y;
  uint32_t ix;
  int sign;

  __CPROVER_ERF_GET_FLOAT_WORD(ix, x);
  sign = ix >> 31;
  ix &= 0x7fffffff;
  if(ix >= 0x7f800000)
  {
    /* erf(nan)=nan, erf(+-inf)=+-1 */
    return 1 - 2 * sign + 1 / x;
  }
  if(ix < 0x3f580000)
  { /* |x| < 0.84375 */
    if(ix < 0x31800000)
    { /* |x| < 2**-28 */
      /*avoid underflow */
      return 0.125f * (8 * x + __CPROVER_erf_efx8 * x);
    }
    z = x * x;
    r = __CPROVER_erf_pp0 +
        z * (__CPROVER_erf_pp1 +
             z * (__CPROVER_erf_pp2 +
                  z * (__CPROVER_erf_pp3 + z * __CPROVER_erf_pp4)));
    s = 1 + z * (__CPROVER_erf_qq1 +
                 z * (__CPROVER_erf_qq2 +
                      z * (__CPROVER_erf_qq3 +
                           z * (__CPROVER_erf_qq4 + z * __CPROVER_erf_qq5))));
    y = r / s;
    return x + x * y;
  }
  if(ix < 0x40c00000) /* |x| < 6 */
    y = 1 - __CPROVER_erf_erfc2(ix, x);
  else
    y = 1 - 0x1p-120f;
  return sign ? -y : y;
}

static float __CPROVER_erf_erfcf(float x)
{
  float r, s, z, y;
  uint32_t ix;
  int sign;

  __CPROVER_ERF_GET_FLOAT_WORD(ix, x);
  sign = ix >> 31;
  ix &= 0x7fffffff;
  if(ix >= 0x7f800000)
  {
    /* erfc(nan)=nan, erfc(+-inf)=0,2 */
    return 2 * sign + 1 / x;
  }

  if(ix < 0x3f580000)
  {                     /* |x| < 0.84375 */
    if(ix < 0x23800000) /* |x| < 2**-56 */
      return 1.0f - x;
    z = x * x;
    r = __CPROVER_erf_pp0 +
        z * (__CPROVER_erf_pp1 +
             z * (__CPROVER_erf_pp2 +
                  z * (__CPROVER_erf_pp3 + z * __CPROVER_erf_pp4)));
    s =
      1.0f + z * (__CPROVER_erf_qq1 +
                  z * (__CPROVER_erf_qq2 +
                       z * (__CPROVER_erf_qq3 +
                            z * (__CPROVER_erf_qq4 + z * __CPROVER_erf_qq5))));
    y = r / s;
    if(sign || ix < 0x3e800000) /* x < 1/4 */
      return 1.0f - (x + x * y);
    return 0.5f - (x - 0.5f + x * y);
  }
  if(ix < 0x41e00000)
  { /* |x| < 28 */
    return sign ? 2 - __CPROVER_erf_erfc2(ix, x) : __CPROVER_erf_erfc2(ix, x);
  }
  return sign ? 2 - 0x1p-120f : 0x1p-120f * 0x1p-120f;
}

float __CPROVER_erf_familyf(float x, int complementary)
{
  return complementary ? __CPROVER_erf_erfcf(x) : __CPROVER_erf_erff(x);
}

#undef __CPROVER_ERF_GET_FLOAT_WORD
#undef __CPROVER_ERF_SET_FLOAT_WORD

/* FUNCTION: erff */

/* Source: esbmc/src/c2goto/library/libm/musl/erff.c. */
float __CPROVER_erf_familyf(float, int);

float erff(float x)
{
  return __CPROVER_erf_familyf(x, 0);
}

/* FUNCTION: erfcf */

/* Source: esbmc/src/c2goto/library/libm/musl/erff.c. */
float __CPROVER_erf_familyf(float, int);

float erfcf(float x)
{
  return __CPROVER_erf_familyf(x, 1);
}
