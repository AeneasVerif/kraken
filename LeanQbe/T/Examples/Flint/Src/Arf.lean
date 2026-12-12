/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.Mag
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# FLINT / Arb `arf` Arbitrary-Precision Floating-Point Core (`Flint/Src/Arf.lean`)

High-fidelity port of upstream FLINT 3 / Arb `src/arf/` over `Std.BigNum` (`BiPool`):
* Scratch allocator: `arb_ctx_alloc` (8-byte aligned bump stack inside `ArbCtx`)
* Bit-level `BigInt` helpers: `arf_bi_bitlen`, `arf_bi_top64`, `arf_bi_shl`, `arf_bi_shr_rnd`
  (with exact sticky bit for `ARF_RND_{DOWN,UP,FLOOR,CEIL,NEAR}`)
* Constructors & predicates: `arf_zero`, `arf_one`, `arf_pos_inf`, `arf_neg_inf`, `arf_nan`,
  `arf_is_zero`, `arf_is_finite`, `arf_is_nan`, `arf_sgn`, `arf_set`, `arf_neg`, `arf_abs`
* Conversions & comparisons: `arf_set_si`, `arf_set_fmpz`, `arf_set_fmpz_2exp`,
  `arf_set_round_fmpz_err`, `arf_set_fmpq_err`, `arf_cmp`, `arf_get_mag`, `arf_get_mag_lower`,
  `arf_cmp_abs_mag`, `arf_get_si_floor`
* Rigorous arithmetic with exact `mag_t` error bounds: `arf_add_err`, `arf_sub_err`,
  `arf_mul_err`, `arf_div_err`, `arf_sqrt_err`.

Strictly acyclic, `0` exits, `0` `malloc`, `0` stack locals/arrays, `<= 6` args/fn.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.Arf

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat

@[expose] public section

flint_c0! flintArf "
#include \"flint_arb_types.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);

extern void mag_zero(mag_t *x);
extern void mag_inf(mag_t *x);
extern void mag_set_ui_2exp_si(mag_t *res, ulong x, slong e);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);

/* 8-byte aligned bump scratch allocator inside ArbCtx. */
// -- intentional deviation: replaces flint_malloc and stack locals in zero-malloc verified C0.
u8 *arb_ctx_alloc(ArbCtx *ctx, u64 bytes) {
  if (bytes == 0ULL) {
    bytes = 8ULL;
  }
  if (bytes > 0xFFFFFFFFFFFFFFF8ULL) {
    return (u8 *)0ULL;
  }
  u64 aligned = (bytes + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (aligned > ctx->scratch_cap) {
    return (u8 *)0ULL;
  }
  u8 *ptr = ctx->scratch;
  ctx->scratch = ptr + aligned;
  ctx->scratch_cap = ctx->scratch_cap - aligned;
  return ptr;
}

/* Exact bit length floor(log2(|a|)) + 1 of a BiPool BigInt handle (0 if zero/OOM). */
u64 arf_bi_bitlen(BiPool *pool, u64 a) {
  if (a == BI_ZERO || a == BI_OOM) {
    return 0ULL;
  }
  if ((a & 1ULL) != 0ULL) {
    u64 neg = a >> 63ULL;
    u64 sx = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 mag = (neg != 0ULL) ? (0ULL - sx) : sx;
    return 64ULL - c0_clz64(mag);
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *limbs = (u64 *)pool->limbs;
  u64 n = limbs[idx] >> 1ULL;
  if (n == 0ULL) {
    return 0ULL;
  }
  u64 top = limbs[idx + n];
  return (n - 1ULL) * 64ULL + (64ULL - c0_clz64(top));
}

/* Left-aligned top 64 bits of |a| (bit 63 set for nonzero a) + exact lower-bits sticky flag. */
flint_u64_u64 arf_bi_top64(BiPool *pool, u64 a) {
  if (a == BI_ZERO || a == BI_OOM) {
    return C0_TUP2(flint_u64_u64, 0ULL, 0ULL);
  }
  if ((a & 1ULL) != 0ULL) {
    u64 neg = a >> 63ULL;
    u64 sx = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 mag = (neg != 0ULL) ? (0ULL - sx) : sx;
    u64 lz = c0_clz64(mag);
    return C0_TUP2(flint_u64_u64, mag << lz, 0ULL);
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *limbs = (u64 *)pool->limbs;
  u64 n = limbs[idx] >> 1ULL;
  if (n == 0ULL) {
    return C0_TUP2(flint_u64_u64, 0ULL, 0ULL);
  }
  u64 w_top = limbs[idx + n];
  u64 lz = c0_clz64(w_top);
  if (n == 1ULL) {
    return C0_TUP2(flint_u64_u64, w_top << lz, 0ULL);
  }
  u64 w_prev = limbs[idx + n - 1ULL];
  u64 top = 0ULL;
  u64 sticky = 0ULL;
  if (lz == 0ULL) {
    top = w_top;
    if (w_prev != 0ULL) {
      sticky = 1ULL;
    }
  } else {
    top = (w_top << lz) | (w_prev >> (64ULL - lz));
    if ((w_prev << lz) != 0ULL) {
      sticky = 1ULL;
    }
  }
  u64 i = 1ULL;
  while (i + 1ULL < n) {
    if (limbs[idx + i] != 0ULL) {
      sticky = 1ULL;
    }
    i = i + 1ULL;
  }
  return C0_TUP2(flint_u64_u64, top, sticky);
}

/* Exact left shift a * 2^shift in BiPool. */
u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift) {
  if (a == BI_ZERO || a == BI_OOM || shift == 0ULL) {
    return a;
  }
  u64 na = bi_limb_len(pool, a);
  u64 ws = shift >> 6ULL;
  u64 bs = shift & 63ULL;
  u64 nout = na + ws + ((bs != 0ULL) ? 1ULL : 0ULL);
  if (nout > BI_MAX_LIMBS || na + nout > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *src = (u64 *)pool->scratch;
  u64 *dst = src + na;
  u64 hdr = bi_unpack_mag(pool, a, src);
  u64 neg = hdr & 1ULL;
  u64 i = 0ULL;
  while (i < ws) {
    dst[i] = 0ULL;
    i = i + 1ULL;
  }
  if (bs == 0ULL) {
    i = 0ULL;
    while (i < na) {
      dst[ws + i] = src[i];
      i = i + 1ULL;
    }
  } else {
    u64 carry = 0ULL;
    u64 rsh = 64ULL - bs;
    i = 0ULL;
    while (i < na) {
      u64 w = src[i];
      dst[ws + i] = (w << bs) | carry;
      carry = w >> rsh;
      i = i + 1ULL;
    }
    dst[ws + na] = carry;
  }
  return bi_pack_limbs(pool, neg, dst, nout);
}

/* Right shift a / 2^shift with exact sticky bit and directed rounding; returns (res, inexact). */
flint_u64_u64 arf_bi_shr_rnd(BiPool *pool, u64 a, u64 shift, u64 rnd) {
  if (a == BI_ZERO || a == BI_OOM || shift == 0ULL) {
    return C0_TUP2(flint_u64_u64, a, 0ULL);
  }
  u64 na = bi_limb_len(pool, a);
  if (na == 0ULL) {
    return C0_TUP2(flint_u64_u64, BI_ZERO, 0ULL);
  }
  if (na > BI_MAX_LIMBS || 2ULL * na + 1ULL > pool->scratch_cap) {
    return C0_TUP2(flint_u64_u64, BI_OOM, 0ULL);
  }
  u64 *src = (u64 *)pool->scratch;
  u64 *dst = src + na;
  u64 hdr = bi_unpack_mag(pool, a, src);
  u64 neg = hdr & 1ULL;

  u64 hidx = shift - 1ULL;
  u64 hw = hidx >> 6ULL;
  u64 hb = hidx & 63ULL;
  u64 half_bit = (hw < na) ? ((src[hw] >> hb) & 1ULL) : 0ULL;
  u64 below_half = 0ULL;
  u64 lim = (hw < na) ? hw : na;
  u64 i = 0ULL;
  while (i < lim) {
    if (src[i] != 0ULL) {
      below_half = 1ULL;
    }
    i = i + 1ULL;
  }
  if (hw < na && hb > 0ULL) {
    if ((src[hw] & ((1ULL << hb) - 1ULL)) != 0ULL) {
      below_half = 1ULL;
    }
  }
  u64 rem_nz = (half_bit != 0ULL || below_half != 0ULL) ? 1ULL : 0ULL;

  u64 ws = shift >> 6ULL;
  u64 bs = shift & 63ULL;
  u64 nq = 0ULL;
  if (ws < na) {
    nq = na - ws;
    if (bs == 0ULL) {
      i = 0ULL;
      while (i < nq) {
        dst[i] = src[ws + i];
        i = i + 1ULL;
      }
    } else {
      u64 lsh = 64ULL - bs;
      i = 0ULL;
      while (i < nq) {
        u64 lo = src[ws + i] >> bs;
        u64 hi = (ws + i + 1ULL < na) ? (src[ws + i + 1ULL] << lsh) : 0ULL;
        dst[i] = lo | hi;
        i = i + 1ULL;
      }
    }
  }
  u64 q_odd = (nq > 0ULL) ? (dst[0ULL] & 1ULL) : 0ULL;

  u64 inc_mag = 0ULL;
  if (rem_nz != 0ULL) {
    if (rnd == ARF_RND_UP) {
      inc_mag = 1ULL;
    } else if (rnd == ARF_RND_FLOOR) {
      inc_mag = neg;
    } else if (rnd == ARF_RND_CEIL) {
      inc_mag = (neg == 0ULL) ? 1ULL : 0ULL;
    } else if (rnd == ARF_RND_NEAR) {
      if (half_bit != 0ULL) {
        if (below_half != 0ULL || q_odd != 0ULL) {
          inc_mag = 1ULL;
        }
      }
    }
  }
  if (inc_mag != 0ULL) {
    u64 carry = 1ULL;
    i = 0ULL;
    while (i < nq && carry != 0ULL) {
      u64 w = dst[i] + 1ULL;
      dst[i] = w;
      carry = (w == 0ULL) ? 1ULL : 0ULL;
      i = i + 1ULL;
    }
    if (carry != 0ULL) {
      dst[nq] = 1ULL;
      nq = nq + 1ULL;
    }
  }
  u64 rh = bi_pack_limbs(pool, neg, dst, nq);
  return C0_TUP2(flint_u64_u64, rh, rem_nz);
}

/* Upstream src/arf.h arf_zero. */
void arf_zero(arf_t *x) {
  x->mant = BI_ZERO;
  x->exp = 0;
  x->special = ARF_SPECIAL_FINITE;
}

/* Upstream src/arf.h arf_one. */
void arf_one(arf_t *x) {
  x->mant = BI_ONE;
  x->exp = 0;
  x->special = ARF_SPECIAL_FINITE;
}

/* Upstream src/arf.h arf_pos_inf. */
void arf_pos_inf(arf_t *x) {
  x->mant = BI_ZERO;
  x->exp = 0;
  x->special = ARF_SPECIAL_POS_INF;
}

/* Upstream src/arf.h arf_neg_inf. */
void arf_neg_inf(arf_t *x) {
  x->mant = BI_ZERO;
  x->exp = 0;
  x->special = ARF_SPECIAL_NEG_INF;
}

/* Upstream src/arf.h arf_nan. */
void arf_nan(arf_t *x) {
  x->mant = BI_ZERO;
  x->exp = 0;
  x->special = ARF_SPECIAL_NAN;
}

/* Upstream src/arf.h arf_is_zero. */
ulong arf_is_zero(const arf_t *x) {
  return (x->special == ARF_SPECIAL_FINITE && x->mant == BI_ZERO) ? 1ULL : 0ULL;
}

/* Upstream src/arf.h arf_is_finite. */
ulong arf_is_finite(const arf_t *x) {
  return (x->special == ARF_SPECIAL_FINITE) ? 1ULL : 0ULL;
}

/* Upstream src/arf.h arf_is_nan. */
ulong arf_is_nan(const arf_t *x) {
  return (x->special == ARF_SPECIAL_NAN) ? 1ULL : 0ULL;
}

/* Upstream src/arf.h arf_sgn: -1, 0, +1 (0 for zero and NaN). */
i64 arf_sgn(BiPool *pool, const arf_t *x) {
  if (x->special == ARF_SPECIAL_POS_INF) {
    return 1;
  }
  if (x->special == ARF_SPECIAL_NEG_INF) {
    return -1;
  }
  if (x->special == ARF_SPECIAL_NAN || x->mant == BI_ZERO) {
    return 0;
  }
  return (bi_is_neg(pool, x->mant) != 0ULL) ? -1 : 1;
}

/* Upstream src/arf.h arf_set. */
void arf_set(arf_t *res, const arf_t *x) {
  res->mant = x->mant;
  res->exp = x->exp;
  res->special = x->special;
}

/* Upstream src/arf.h arf_neg (aliasing-safe). */
u64 arf_neg(BiPool *pool, arf_t *res, const arf_t *x) {
  ulong sp = x->special;
  if (sp == ARF_SPECIAL_POS_INF) {
    arf_neg_inf(res);
    return 1ULL;
  }
  if (sp == ARF_SPECIAL_NEG_INF) {
    arf_pos_inf(res);
    return 1ULL;
  }
  if (sp == ARF_SPECIAL_NAN) {
    arf_nan(res);
    return 1ULL;
  }
  if (x->mant == BI_ZERO) {
    arf_zero(res);
    return 1ULL;
  }
  u64 nm = bi_neg(pool, x->mant);
  if (nm == BI_OOM) {
    return 0ULL;
  }
  res->mant = nm;
  res->exp = x->exp;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Upstream src/arf.h arf_abs (aliasing-safe). */
u64 arf_abs(BiPool *pool, arf_t *res, const arf_t *x) {
  ulong sp = x->special;
  if (sp == ARF_SPECIAL_POS_INF || sp == ARF_SPECIAL_NEG_INF) {
    arf_pos_inf(res);
    return 1ULL;
  }
  if (sp == ARF_SPECIAL_NAN) {
    arf_nan(res);
    return 1ULL;
  }
  if (x->mant == BI_ZERO) {
    arf_zero(res);
    return 1ULL;
  }
  if (bi_is_neg(pool, x->mant) != 0ULL) {
    u64 nm = bi_neg(pool, x->mant);
    if (nm == BI_OOM) {
      return 0ULL;
    }
    res->mant = nm;
  } else {
    res->mant = x->mant;
  }
  res->exp = x->exp;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Upstream src/arf.h arf_set_si. */
u64 arf_set_si(BiPool *pool, arf_t *res, slong v) {
  if (v == 0) {
    arf_zero(res);
    return 1ULL;
  }
  u64 h = bi_from_i64(pool, v);
  if (h == BI_OOM) {
    return 0ULL;
  }
  res->mant = h;
  res->exp = 0;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Upstream src/arf.h arf_set_fmpz: exact value z * 2^0. */
u64 arf_set_fmpz(arf_t *res, u64 z) {
  if (z == BI_OOM) {
    return 0ULL;
  }
  if (z == BI_ZERO) {
    arf_zero(res);
    return 1ULL;
  }
  res->mant = z;
  res->exp = 0;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Upstream src/arf.h arf_set_fmpz_2exp: exact z * 2^e (saturating on extreme exp). */
u64 arf_set_fmpz_2exp(BiPool *pool, arf_t *res, u64 z, slong e) {
  if (z == BI_OOM) {
    return 0ULL;
  }
  if (z == BI_ZERO) {
    arf_zero(res);
    return 1ULL;
  }
  slong emax = (slong)ARF_EXP_BOUND;
  slong emin = (slong)(0ULL - ARF_EXP_BOUND);
  if (e > emax) {
    if (bi_is_neg(pool, z) != 0ULL) {
      arf_neg_inf(res);
    } else {
      arf_pos_inf(res);
    }
    return 1ULL;
  }
  if (e < emin) {
    arf_zero(res);
    return 1ULL;
  }
  res->mant = z;
  res->exp = e;
  res->special = ARF_SPECIAL_FINITE;
  return 1ULL;
}

/* Round z * 2^e to prec bits (nearest-even) and write rigorous error upper bound to *err. */
u64 arf_set_round_fmpz_err(BiPool *pool, arf_t *res, mag_t *err,
                           u64 z, slong e, ulong prec) {
  if (z == BI_OOM) {
    return 0ULL;
  }
  if (z == BI_ZERO) {
    arf_zero(res);
    mag_zero(err);
    return 1ULL;
  }
  if (prec == 0ULL) {
    prec = 1ULL;
  }
  u64 bl = arf_bi_bitlen(pool, z);
  slong emax = (slong)ARF_EXP_BOUND;
  slong emin = (slong)(0ULL - ARF_EXP_BOUND);
  if (bl <= prec) {
    if (e > emax) {
      if (bi_is_neg(pool, z) != 0ULL) {
        arf_neg_inf(res);
      } else {
        arf_pos_inf(res);
      }
      mag_inf(err);
      return 1ULL;
    }
    if (e < emin) {
      arf_zero(res);
      slong top_e = (e < emin - (slong)bl) ? emin : (e + (slong)bl);
      mag_set_ui_2exp_si(err, 1ULL, top_e);
      return 1ULL;
    }
    res->mant = z;
    res->exp = e;
    res->special = ARF_SPECIAL_FINITE;
    mag_zero(err);
    return 1ULL;
  }
  u64 sh = bl - prec;
  u64 q = BI_ZERO;
  u64 inexact = 0ULL;
  C0_TIE2(q, inexact, arf_bi_shr_rnd(pool, z, sh, ARF_RND_NEAR));
  if (q == BI_OOM) {
    return 0ULL;
  }
  u64 total_sh = sh;
  if (arf_bi_bitlen(pool, q) > prec) {
    u64 q2 = BI_ZERO;
    u64 inx2 = 0ULL;
    C0_TIE2(q2, inx2, arf_bi_shr_rnd(pool, q, 1ULL, ARF_RND_DOWN));
    if (q2 == BI_OOM) {
      return 0ULL;
    }
    q = q2;
    total_sh = total_sh + 1ULL;
  }
  if (e > emax - (slong)total_sh) {
    if (bi_is_neg(pool, q) != 0ULL) {
      arf_neg_inf(res);
    } else {
      arf_pos_inf(res);
    }
    mag_inf(err);
    return 1ULL;
  }
  if (e < emin - (slong)total_sh) {
    arf_zero(res);
    slong top_e = (e < emin - (slong)bl) ? emin : (e + (slong)bl);
    mag_set_ui_2exp_si(err, 1ULL, top_e);
    return 1ULL;
  }
  res->mant = q;
  res->exp = e + (slong)total_sh;
  res->special = ARF_SPECIAL_FINITE;
  if (inexact == 0ULL) {
    mag_zero(err);
  } else {
    mag_set_ui_2exp_si(err, 1ULL, e + (slong)sh - 1);
  }
  return 1ULL;
}

/* Upstream src/arf/cmp.c: exact total order on non-NaN arf_t (-1, 0, +1; 0 on NaN). */
i64 arf_cmp(BiPool *pool, const arf_t *x, const arf_t *y) {
  if (x->special == ARF_SPECIAL_NAN || y->special == ARF_SPECIAL_NAN) {
    return 0;
  }
  i64 sx = arf_sgn(pool, x);
  i64 sy = arf_sgn(pool, y);
  if (sx < sy) {
    return -1;
  }
  if (sx > sy) {
    return 1;
  }
  if (sx == 0) {
    return 0;
  }
  if (x->special != ARF_SPECIAL_FINITE || y->special != ARF_SPECIAL_FINITE) {
    if (x->special == y->special) {
      return 0;
    }
    if (x->special != ARF_SPECIAL_FINITE) {
      return sx;
    }
    return 0 - sx;
  }
  u64 bx = arf_bi_bitlen(pool, x->mant);
  u64 by = arf_bi_bitlen(pool, y->mant);
  slong mx = x->exp + (slong)bx;
  slong my = y->exp + (slong)by;
  if (mx < my) {
    return (sx > 0) ? -1 : 1;
  }
  if (mx > my) {
    return (sx > 0) ? 1 : -1;
  }
  if (x->exp == y->exp) {
    return bi_cmp(pool, x->mant, y->mant);
  }
  if (x->exp > y->exp) {
    u64 sh = (u64)(x->exp - y->exp);
    u64 xm2 = arf_bi_shl(pool, x->mant, sh);
    if (xm2 == BI_OOM) {
      return 0;
    }
    return bi_cmp(pool, xm2, y->mant);
  }
  u64 sh = (u64)(y->exp - x->exp);
  u64 ym2 = arf_bi_shl(pool, y->mant, sh);
  if (ym2 == BI_OOM) {
    return 0;
  }
  return bi_cmp(pool, x->mant, ym2);
}

/* Upstream src/arf/get_mag.c: tight upward-rounded mag_t upper bound res >= |x|. */
void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x) {
  if (x->special != ARF_SPECIAL_FINITE) {
    mag_inf(res);
    return;
  }
  if (x->mant == BI_ZERO) {
    mag_zero(res);
    return;
  }
  u64 bl = arf_bi_bitlen(pool, x->mant);
  u64 top = 0ULL;
  u64 sticky = 0ULL;
  C0_TIE2(top, sticky, arf_bi_top64(pool, x->mant));
  ulong m = top >> 34ULL;
  ulong rem = (top & 0x3FFFFFFFFULL) | sticky;
  slong e = x->exp + (slong)bl;
  if (rem != 0ULL) {
    m = m + 1ULL;
    if (m >= MAG_LIMB_TOP) {
      m = MAG_LIMB_MIN;
      e = e + 1;
    }
  }
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e > emax) {
    mag_inf(res);
    return;
  }
  if (e < emin) {
    res->man = MAG_LIMB_MIN;
    res->exp = emin;
    return;
  }
  res->man = m;
  res->exp = e;
}

/* Upstream src/arf/get_mag_lower.c: tight downward-rounded mag_t lower bound res <= |x|. */
void arf_get_mag_lower(BiPool *pool, mag_t *res, const arf_t *x) {
  if (x->special == ARF_SPECIAL_NAN) {
    mag_zero(res);
    return;
  }
  if (x->special != ARF_SPECIAL_FINITE) {
    mag_inf(res);
    return;
  }
  if (x->mant == BI_ZERO) {
    mag_zero(res);
    return;
  }
  u64 bl = arf_bi_bitlen(pool, x->mant);
  u64 top = 0ULL;
  u64 sticky = 0ULL;
  C0_TIE2(top, sticky, arf_bi_top64(pool, x->mant));
  ulong m = top >> 34ULL;
  slong e = x->exp + (slong)bl;
  slong emax = (slong)MAG_EXP_BOUND;
  slong emin = (slong)(0ULL - MAG_EXP_BOUND);
  if (e < emin) {
    mag_zero(res);
    return;
  }
  if (e > emax) {
    res->man = MAG_LIMB_MAX;
    res->exp = emax;
    return;
  }
  res->man = m;
  res->exp = e;
}

/* Exact O(1) comparison of |x| against m (-1 if |x| < m, 0 if |x| == m, +1 if |x| > m). */
i64 arf_cmp_abs_mag(BiPool *pool, const arf_t *x, const mag_t *m) {
  if (x->special == ARF_SPECIAL_NAN) {
    return -1;
  }
  if (m->man == MAG_INF_MAN) {
    if (x->special == ARF_SPECIAL_POS_INF || x->special == ARF_SPECIAL_NEG_INF) {
      return 0;
    }
    return -1;
  }
  if (x->special != ARF_SPECIAL_FINITE) {
    return 1;
  }
  if (x->mant == BI_ZERO) {
    return (m->man == 0ULL) ? 0 : -1;
  }
  if (m->man == 0ULL) {
    return 1;
  }
  u64 bl = arf_bi_bitlen(pool, x->mant);
  slong mx = x->exp + (slong)bl;
  if (mx < m->exp) {
    return -1;
  }
  if (mx > m->exp) {
    return 1;
  }
  u64 top = 0ULL;
  u64 sticky = 0ULL;
  C0_TIE2(top, sticky, arf_bi_top64(pool, x->mant));
  ulong x30 = top >> 34ULL;
  if (x30 < m->man) {
    return -1;
  }
  if (x30 > m->man) {
    return 1;
  }
  ulong rem = (top & 0x3FFFFFFFFULL) | sticky;
  return (rem != 0ULL) ? 1 : 0;
}

/* Exact floor(x) clamped to [-2^60, 2^60] for argument reduction k = floor(x/c + 1/2). */
slong arf_get_si_floor(BiPool *pool, const arf_t *x) {
  slong hi = (slong)0x1000000000000000ULL;
  slong lo = (slong)(0ULL - 0x1000000000000000ULL);
  if (x->special == ARF_SPECIAL_NAN) {
    return 0;
  }
  if (x->special == ARF_SPECIAL_POS_INF) {
    return hi;
  }
  if (x->special == ARF_SPECIAL_NEG_INF) {
    return lo;
  }
  if (x->mant == BI_ZERO) {
    return 0;
  }
  u64 neg = bi_is_neg(pool, x->mant);
  u64 bl = arf_bi_bitlen(pool, x->mant);
  slong me = x->exp + (slong)bl;
  if (me > 60) {
    return (neg != 0ULL) ? lo : hi;
  }
  if (me <= 0) {
    return (neg != 0ULL) ? -1 : 0;
  }
  if (x->exp >= 0) {
    u64 sh = (u64)x->exp;
    u64 sx = (x->mant >> 1ULL) | (x->mant & BI_SIGN_BIT);
    u64 mag = (neg != 0ULL) ? (0ULL - sx) : sx;
    u64 v = mag << sh;
    return (neg != 0ULL) ? (slong)(0ULL - v) : (slong)v;
  }
  u64 sh = (u64)(0 - x->exp);
  u64 q = BI_ZERO;
  u64 inx = 0ULL;
  C0_TIE2(q, inx, arf_bi_shr_rnd(pool, x->mant, sh, ARF_RND_FLOOR));
  if (q == BI_OOM || (q & 1ULL) == 0ULL) {
    return 0;
  }
  u64 sx = (q >> 1ULL) | (q & BI_SIGN_BIT);
  return (slong)sx;
}

/* Upstream src/arf/add.c with rigorous mag_t rounding error bound (aliasing-safe). */
u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                const arf_t *x, const arf_t *y, ulong prec) {
  BiPool *pool = ctx->pool;
  if (x->special == ARF_SPECIAL_NAN || y->special == ARF_SPECIAL_NAN) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (x->special != ARF_SPECIAL_FINITE || y->special != ARF_SPECIAL_FINITE) {
    if (x->special == ARF_SPECIAL_POS_INF && y->special == ARF_SPECIAL_NEG_INF) {
      arf_nan(res);
      mag_inf(err);
      return 1ULL;
    }
    if (x->special == ARF_SPECIAL_NEG_INF && y->special == ARF_SPECIAL_POS_INF) {
      arf_nan(res);
      mag_inf(err);
      return 1ULL;
    }
    if (x->special != ARF_SPECIAL_FINITE) {
      arf_set(res, x);
    } else {
      arf_set(res, y);
    }
    mag_inf(err);
    return 1ULL;
  }
  if (x->mant == BI_ZERO) {
    return arf_set_round_fmpz_err(pool, res, err, y->mant, y->exp, prec);
  }
  if (y->mant == BI_ZERO) {
    return arf_set_round_fmpz_err(pool, res, err, x->mant, x->exp, prec);
  }
  if (prec == 0ULL) {
    prec = 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *x1 = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  arf_t *y1 = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  mag_t *ex = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  mag_t *ey = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  mag_t *ez = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  mag_t *ym = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)x1 == 0ULL || (u64)y1 == 0ULL || (u64)ex == 0ULL ||
      (u64)ey == 0ULL || (u64)ez == 0ULL || (u64)ym == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  ulong p2 = prec + 32ULL;
  if (p2 > ARB_PREC_MAX) {
    p2 = ARB_PREC_MAX;
  }
  if (arf_set_round_fmpz_err(pool, x1, ex, x->mant, x->exp, p2) == 0ULL ||
      arf_set_round_fmpz_err(pool, y1, ey, y->mant, y->exp, p2) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  if (x1->special != ARF_SPECIAL_FINITE || y1->special != ARF_SPECIAL_FINITE) {
    arf_nan(res);
    mag_inf(err);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  u64 bx = arf_bi_bitlen(pool, x1->mant);
  u64 by = arf_bi_bitlen(pool, y1->mant);
  slong mx = x1->exp + (slong)bx;
  slong my = y1->exp + (slong)by;
  if (mx < my) {
    arf_t *tp = x1;
    x1 = y1;
    y1 = tp;
    slong tm = mx;
    mx = my;
    my = tm;
  }
  u64 gap = (u64)(mx - my);
  if (gap > prec + 4ULL) {
    if (arf_set_round_fmpz_err(pool, res, ez, x1->mant, x1->exp, prec) == 0ULL) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    arf_get_mag(pool, ym, y1);
    mag_add(err, ex, ey);
    mag_add(err, err, ez);
    mag_add(err, err, ym);
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 1ULL;
  }
  u64 sm = BI_ZERO;
  slong se = 0;
  if (x1->exp >= y1->exp) {
    u64 sh = (u64)(x1->exp - y1->exp);
    u64 xs = arf_bi_shl(pool, x1->mant, sh);
    if (xs == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    sm = bi_add(pool, xs, y1->mant);
    se = y1->exp;
  } else {
    u64 sh = (u64)(y1->exp - x1->exp);
    u64 ys = arf_bi_shl(pool, y1->mant, sh);
    if (ys == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    sm = bi_add(pool, x1->mant, ys);
    se = x1->exp;
  }
  if (sm == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 ok = arf_set_round_fmpz_err(pool, res, ez, sm, se, prec);
  if (ok != 0ULL) {
    mag_add(err, ex, ey);
    mag_add(err, err, ez);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arf/sub.c with rigorous mag_t rounding error bound (aliasing-safe). */
u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                const arf_t *x, const arf_t *y, ulong prec) {
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *ny = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  if ((u64)ny == 0ULL) {
    return 0ULL;
  }
  if (arf_neg(ctx->pool, ny, y) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 ok = arf_add_err(ctx, res, err, x, ny, prec);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arf/mul.c with rigorous mag_t rounding error bound (aliasing-safe). */
u64 arf_mul_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                const arf_t *x, const arf_t *y, ulong prec) {
  BiPool *pool = ctx->pool;
  if (x->special == ARF_SPECIAL_NAN || y->special == ARF_SPECIAL_NAN) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (x->special != ARF_SPECIAL_FINITE || y->special != ARF_SPECIAL_FINITE) {
    i64 sx = arf_sgn(pool, x);
    i64 sy = arf_sgn(pool, y);
    if (sx == 0 || sy == 0) {
      arf_nan(res);
    } else if (sx == sy) {
      arf_pos_inf(res);
    } else {
      arf_neg_inf(res);
    }
    mag_inf(err);
    return 1ULL;
  }
  if (x->mant == BI_ZERO || y->mant == BI_ZERO) {
    arf_zero(res);
    mag_zero(err);
    return 1ULL;
  }
  u64 xm = x->mant;
  slong xe = x->exp;
  u64 ym = y->mant;
  slong ye = y->exp;
  u64 prod = bi_mul(pool, xm, ym);
  if (prod == BI_OOM) {
    return 0ULL;
  }
  return arf_set_round_fmpz_err(pool, res, err, prod, xe + ye, prec);
}

/* Upstream src/arf/div.c with rigorous mag_t rounding error bound (aliasing-safe). */
u64 arf_div_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                const arf_t *x, const arf_t *y, ulong prec) {
  BiPool *pool = ctx->pool;
  if (x->special == ARF_SPECIAL_NAN || y->special == ARF_SPECIAL_NAN) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (arf_is_zero(y) != 0ULL) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (x->special != ARF_SPECIAL_FINITE && y->special != ARF_SPECIAL_FINITE) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (y->special != ARF_SPECIAL_FINITE) {
    arf_zero(res);
    mag_zero(err);
    return 1ULL;
  }
  if (x->special != ARF_SPECIAL_FINITE) {
    i64 sx = arf_sgn(pool, x);
    i64 sy = arf_sgn(pool, y);
    if (sx == sy) {
      arf_pos_inf(res);
    } else {
      arf_neg_inf(res);
    }
    mag_inf(err);
    return 1ULL;
  }
  if (x->mant == BI_ZERO) {
    arf_zero(res);
    mag_zero(err);
    return 1ULL;
  }
  if (prec == 0ULL) {
    prec = 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  u64 *rem_slot = (u64 *)arb_ctx_alloc(ctx, sizeof(u64));
  mag_t *e_div = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  mag_t *e_rnd = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)rem_slot == 0ULL || (u64)e_div == 0ULL || (u64)e_rnd == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 xm = x->mant;
  slong xe = x->exp;
  u64 ym = y->mant;
  slong ye = y->exp;
  u64 xneg = bi_is_neg(pool, xm);
  u64 yneg = bi_is_neg(pool, ym);
  u64 rneg = xneg ^ yneg;
  u64 ax = (xneg != 0ULL) ? bi_neg(pool, xm) : xm;
  u64 ay = (yneg != 0ULL) ? bi_neg(pool, ym) : ym;
  if (ax == BI_OOM || ay == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 bx = arf_bi_bitlen(pool, ax);
  u64 by = arf_bi_bitlen(pool, ay);
  slong sh_s = (slong)(prec + 2ULL) + (slong)by - (slong)bx;
  u64 num = ax;
  u64 den = ay;
  slong re = xe - ye;
  if (sh_s > 0) {
    num = arf_bi_shl(pool, ax, (u64)sh_s);
    re = re - sh_s;
  } else if (sh_s < 0) {
    u64 lsh = (u64)(0 - sh_s);
    den = arf_bi_shl(pool, ay, lsh);
    re = re + (slong)lsh;
  }
  if (num == BI_OOM || den == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  *rem_slot = BI_ZERO;
  u64 q = bi_divmod(pool, num, den, rem_slot);
  if (q == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 r = *rem_slot;
  if (r == BI_ZERO) {
    mag_zero(e_div);
  } else {
    u64 r2 = arf_bi_shl(pool, r, 1ULL);
    if (r2 == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    if (bi_cmp(pool, r2, den) >= 0) {
      q = bi_add(pool, q, BI_ONE);
      if (q == BI_OOM) {
        ctx->scratch = s0;
        ctx->scratch_cap = c0;
        return 0ULL;
      }
    }
    mag_set_ui_2exp_si(e_div, 1ULL, re - 1);
  }
  u64 q_signed = (rneg != 0ULL) ? bi_neg(pool, q) : q;
  if (q_signed == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 ok = arf_set_round_fmpz_err(pool, res, e_rnd, q_signed, re, prec);
  if (ok != 0ULL) {
    mag_add(err, e_rnd, e_div);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arf/set_fmpq.c with rigorous mag_t rounding error bound. */
u64 arf_set_fmpq_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                     const BigRat *q, ulong prec) {
  if (q->den == BI_ZERO) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  arf_t *a = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  arf_t *b = (arf_t *)arb_ctx_alloc(ctx, sizeof(arf_t));
  if ((u64)a == 0ULL || (u64)b == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  if (arf_set_fmpz(a, q->num) == 0ULL || arf_set_fmpz(b, q->den) == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 ok = arf_div_err(ctx, res, err, a, b, prec);
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}

/* Upstream src/arf/sqrt.c: exact integer Newton sqrt + rigorous mag_t error bound. */
u64 arf_sqrt_err(ArbCtx *ctx, arf_t *res, mag_t *err,
                 const arf_t *x, ulong prec) {
  BiPool *pool = ctx->pool;
  if (x->special == ARF_SPECIAL_NAN || arf_sgn(pool, x) < 0) {
    arf_nan(res);
    mag_inf(err);
    return 1ULL;
  }
  if (x->special == ARF_SPECIAL_POS_INF) {
    arf_pos_inf(res);
    mag_inf(err);
    return 1ULL;
  }
  if (x->mant == BI_ZERO) {
    arf_zero(res);
    mag_zero(err);
    return 1ULL;
  }
  if (prec == 0ULL) {
    prec = 1ULL;
  }
  u8 *s0 = ctx->scratch;
  u64 c0 = ctx->scratch_cap;
  mag_t *e_sq = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  mag_t *e_rnd = (mag_t *)arb_ctx_alloc(ctx, sizeof(mag_t));
  if ((u64)e_sq == 0ULL || (u64)e_rnd == 0ULL) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 xm = x->mant;
  slong xe = x->exp;
  u64 bx = arf_bi_bitlen(pool, xm);
  slong need = (slong)(2ULL * (prec + 2ULL));
  slong sh = (need > (slong)bx) ? (need - (slong)bx) : 0;
  if ((((u64)(xe - sh)) & 1ULL) != 0ULL) {
    sh = sh + 1;
  }
  slong re = (xe - sh) / 2;
  u64 u = arf_bi_shl(pool, xm, (u64)sh);
  if (u == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  u64 bu = arf_bi_bitlen(pool, u);
  u64 s = arf_bi_shl(pool, BI_ONE, (bu + 1ULL) >> 1ULL);
  if (s == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  while (true) {
    u64 q = bi_divmod(pool, u, s, (u64 *)0ULL);
    if (q == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    u64 sum = bi_add(pool, s, q);
    if (sum == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    u64 nxt = BI_ZERO;
    u64 inx = 0ULL;
    C0_TIE2(nxt, inx, arf_bi_shr_rnd(pool, sum, 1ULL, ARF_RND_DOWN));
    if (nxt == BI_OOM) {
      ctx->scratch = s0;
      ctx->scratch_cap = c0;
      return 0ULL;
    }
    if (bi_cmp(pool, nxt, s) >= 0) {
      break;
    }
    s = nxt;
  }
  u64 sq = bi_mul(pool, s, s);
  if (sq == BI_OOM) {
    ctx->scratch = s0;
    ctx->scratch_cap = c0;
    return 0ULL;
  }
  if (bi_cmp(pool, sq, u) == 0) {
    mag_zero(e_sq);
  } else {
    mag_set_ui_2exp_si(e_sq, 1ULL, re);
  }
  u64 ok = arf_set_round_fmpz_err(pool, res, e_rnd, s, re, prec);
  if (ok != 0ULL) {
    mag_add(err, e_rnd, e_sq);
  }
  ctx->scratch = s0;
  ctx->scratch_cap = c0;
  return ok;
}
"

/-- Self-contained `mag` + `arf` + `Std.BigNum` QBE module (`0` externs, `0` exits, acyclic). -/
def flintArfMod : Module := ⟨bigNumMod.fns ++ flintMag_fns ++ flintArf_fns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.Arf
