/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage V2 Unified Arena-Backed Verified Exact Algebraic Runtime Engine
  (`BRep/Src/VKernelAlg.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`, `<= 6` GPR args/fn Extended C0 engine
(`51` functions: `24` exported public API symbols + `27` internal helpers):
- Layer 1 (`VkBigInt` & `VkDyadicBall`): `copy_num`, `copy_rat`, `bi_cmp_mag`, `bi_cmp`,
  `mag_add`, `mag_sub`, `bi_add_sub`, `bi_mul`, `bi_gcd_u64`, `bi_divrem_mag`, `bi_div_exact`,
  `bi_gcd`, `ball_eval_poly1`.
- Layer 2 (`VkPoly1`, Sturm, & `VkAlgReal`): `rat_cmp`, `poly1_eval_rat_sgn`, `poly1_deriv`,
  `poly1_prim_part`, `poly1_pseudo_rem`, `poly1_div_exact`, `poly1_gcd_prs`, `poly1_squarefree`,
  `poly1_sturm_count`, `bisect_rat_step`, `algreal_refine`, `algreal_cmp`.
- Layer 3 (`VkPoly2`, Bareiss Sylvester Resultant, & Curve Certification): `poly2_lc_v`,
  `poly2_deriv_uv`, `poly2_eval_u_rat`, `mat_det_bareiss`, `newton_interp`, `poly2_resultant_v`,
  `poly2_v_squarefree`, `poly2_disc_v`, `check_fiber_side`, `cert_curve_in_halfspace`,
  `check_alg_curves_disjoint`.
- Layer 4 (Exact Cyclotomic `Q(cos 2pi/n)`): `build_cyclo_raw`, `bisect_sqrt_bound`,
  `cyclotomic_cos_minpoly`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAlg

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelAlg "
#include \"brep_vkalg_types.h\"

/* === Layer 1: Exact Multi-Limb VkBigInt & Certified Dyadic Ball (Arb Fast-Path) === */

/* 0a. Internal helper: copy 4-word BrepVkAlgNum descriptor. */
u64 brep_vkalg_copy_num(BrepVkAlgNum *dst, const BrepVkAlgNum *src) {
  dst->off = src->off;
  dst->len = src->len;
  dst->neg = src->neg;
  dst->pad = 0ULL;
  return BREP_OK;
}

/* 0b. Internal helper: copy 8-word BrepVkAlgRat descriptor. */
u64 brep_vkalg_copy_rat(BrepVkAlgRat *dst, const BrepVkAlgRat *src) {
  brep_vkalg_copy_num(&dst->num, &src->num);
  brep_vkalg_copy_num(&dst->den, &src->den);
  return BREP_OK;
}

/* 1. Exact unsigned arbitrary-precision base-2^32 limb-slice comparator (-1 / 0 / +1). */
i64 brep_vkalg_bi_cmp_mag(const u64 *limbs, u64 off_a, u64 len_a, u64 off_b, u64 len_b) {
  if (len_a < len_b) return 0LL - 1LL;
  if (len_a > len_b) return 1LL;
  u64 i = len_a;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 la = limbs[off_a + i];
    u64 lb = limbs[off_b + i];
    if (la < lb) return 0LL - 1LL;
    if (la > lb) return 1LL;
  }
  return 0LL;
}

/* 2. Exact signed arbitrary-precision BrepVkAlgNum comparator (-1 / 0 / +1). */
i64 brep_vkalg_bi_cmp(const u64 *limbs, const BrepVkAlgNum *a, const BrepVkAlgNum *b) {
  u64 alen = a->len;
  u64 blen = b->len;
  if (alen == 0ULL && blen == 0ULL) return 0LL;
  u64 aneg = a->neg;
  u64 bneg = b->neg;
  if (alen == 0ULL) {
    if (bneg == 1ULL) return 1LL;
    return 0LL - 1LL;
  }
  if (blen == 0ULL) {
    if (aneg == 1ULL) return 0LL - 1LL;
    return 1LL;
  }
  if (aneg != bneg) {
    if (aneg == 1ULL) return 0LL - 1LL;
    return 1LL;
  }
  i64 c = brep_vkalg_bi_cmp_mag(limbs, a->off, alen, b->off, blen);
  if (aneg == 1ULL) return 0LL - c;
  return c;
}

/* 3a. Internal helper: exact unsigned magnitude sum hi + lo (hlen >= llen, hlen > 0). */
u64 brep_vkalg_mag_add(BrepVkAlgArena *arena, const BrepVkAlgNum *hi, const BrepVkAlgNum *lo,
                       u64 rneg, BrepVkAlgNum *out) {
  u64 hoff = hi->off;
  u64 hlen = hi->len;
  u64 loff = lo->off;
  u64 llen = lo->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (hlen >= BREP_VKALG_MAX_COUNT || hlen + 1ULL > cap - base) return BREP_ERR_CAPACITY;
  u64 carry = 0ULL;
  u64 k = 0ULL;
  while (k < hlen) {
    u64 la = limbs[hoff + k];
    u64 lb = 0ULL;
    if (k < llen) lb = limbs[loff + k];
    u64 sum = la + lb + carry;
    limbs[base + k] = sum & BREP_VKALG_LIMB_MASK;
    carry = sum >> 32ULL;
    k = k + 1ULL;
  }
  u64 out_len = hlen;
  if (carry != 0ULL) {
    limbs[base + hlen] = carry;
    out_len = hlen + 1ULL;
  }
  arena->len = base + out_len;
  out->off = base;
  out->len = out_len;
  out->neg = rneg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 3b. Internal helper: exact unsigned magnitude difference hi - lo (mag(hi) > mag(lo)). */
u64 brep_vkalg_mag_sub(BrepVkAlgArena *arena, const BrepVkAlgNum *hi, const BrepVkAlgNum *lo,
                       u64 rneg, BrepVkAlgNum *out) {
  u64 hoff = hi->off;
  u64 hlen = hi->len;
  u64 loff = lo->off;
  u64 llen = lo->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (hlen > cap - base) return BREP_ERR_CAPACITY;
  u64 borrow = 0ULL;
  u64 k = 0ULL;
  while (k < hlen) {
    u64 la = limbs[hoff + k];
    u64 lb = 0ULL;
    if (k < llen) lb = limbs[loff + k];
    u64 need = lb + borrow;
    if (la >= need) {
      limbs[base + k] = la - need;
      borrow = 0ULL;
    } else {
      limbs[base + k] = (la + BREP_VKALG_LIMB_BASE) - need;
      borrow = 1ULL;
    }
    k = k + 1ULL;
  }
  u64 out_len = hlen;
  while (out_len > 0ULL && limbs[base + out_len - 1ULL] == 0ULL) {
    out_len = out_len - 1ULL;
  }
  arena->len = base + out_len;
  out->off = base;
  out->len = out_len;
  out->neg = rneg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 3. Exact signed arbitrary-precision a + b (flip_b=0) or a - b (flip_b=1). */
u64 brep_vkalg_bi_add_sub(BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                          u64 flip_b, BrepVkAlgNum *out) {
  u64 alen = a->len;
  u64 blen = b->len;
  u64 aneg = 0ULL;
  if (alen != 0ULL) aneg = a->neg;
  u64 bneg = 0ULL;
  if (blen != 0ULL) bneg = b->neg ^ (flip_b & 1ULL);
  if (alen == 0ULL && blen == 0ULL) {
    out->off = arena->len;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (alen == 0ULL) return brep_vkalg_mag_add(arena, b, a, bneg, out);
  if (blen == 0ULL) return brep_vkalg_mag_add(arena, a, b, aneg, out);
  if (aneg == bneg) {
    if (alen >= blen) return brep_vkalg_mag_add(arena, a, b, aneg, out);
    return brep_vkalg_mag_add(arena, b, a, aneg, out);
  }
  i64 cmp = brep_vkalg_bi_cmp_mag(arena->limbs, a->off, alen, b->off, blen);
  if (cmp == 0LL) {
    out->off = arena->len;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (cmp > 0LL) return brep_vkalg_mag_sub(arena, a, b, aneg, out);
  return brep_vkalg_mag_sub(arena, b, a, bneg, out);
}

/* 4. Exact arbitrary-precision schoolbook base-2^32 multiplication a * b (ZERO overflow). */
u64 brep_vkalg_bi_mul(BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                      BrepVkAlgNum *out) {
  u64 aoff = a->off;
  u64 alen = a->len;
  u64 boff = b->off;
  u64 blen = b->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (alen == 0ULL || blen == 0ULL) {
    out->off = base;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (alen > BREP_VKALG_MAX_COUNT || blen > BREP_VKALG_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 prod_len = alen + blen;
  if (prod_len > cap - base) return BREP_ERR_CAPACITY;
  u64 z = 0ULL;
  while (z < prod_len) {
    limbs[base + z] = 0ULL;
    z = z + 1ULL;
  }
  u64 i = 0ULL;
  while (i < alen) {
    u64 ai = limbs[aoff + i];
    u64 carry = 0ULL;
    u64 j = 0ULL;
    while (j < blen) {
      u64 prod = ai * limbs[boff + j] + limbs[base + i + j] + carry;
      limbs[base + i + j] = prod & BREP_VKALG_LIMB_MASK;
      carry = prod >> 32ULL;
      j = j + 1ULL;
    }
    limbs[base + i + blen] = carry;
    i = i + 1ULL;
  }
  if (limbs[base + prod_len - 1ULL] == 0ULL) {
    prod_len = prod_len - 1ULL;
  }
  arena->len = base + prod_len;
  out->off = base;
  out->len = prod_len;
  out->neg = a->neg ^ b->neg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 5. Exact 64-bit unsigned Euclidean GCD. */
u64 brep_vkalg_bi_gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 r = a % b;
    a = b;
    b = r;
  }
  return a;
}

/* 6a0. Internal helper: shift limbs[r_off..r_off+rlen) left by 1 bit and insert bit (0/1). */
u64 brep_vkalg_divrem_shl1(u64 *limbs, u64 r_off, u64 rlen, u64 bit) {
  u64 carry = bit;
  u64 k = 0ULL;
  while (k < rlen) {
    u64 v = (limbs[r_off + k] << 1ULL) | carry;
    limbs[r_off + k] = v & BREP_VKALG_LIMB_MASK;
    carry = v >> 32ULL;
    k = k + 1ULL;
  }
  if (carry != 0ULL) {
    limbs[r_off + rlen] = carry;
    rlen = rlen + 1ULL;
  }
  return rlen;
}

/* 6a1. Internal helper: in-place r -= b (r >= b) and trim leading zero limbs; returns new rlen. */
u64 brep_vkalg_divrem_sub_trim(u64 *limbs, u64 r_off, u64 rlen, u64 boff, u64 blen) {
  u64 borrow = 0ULL;
  u64 s = 0ULL;
  while (s < rlen) {
    u64 la = limbs[r_off + s];
    u64 lb = 0ULL;
    if (s < blen) lb = limbs[boff + s];
    u64 nd = lb + borrow;
    u64 la_hi = la + BREP_VKALG_LIMB_BASE;
    if (la >= nd) {
      limbs[r_off + s] = la - nd;
      borrow = 0ULL;
    } else {
      limbs[r_off + s] = la_hi - nd;
      borrow = 1ULL;
    }
    s = s + 1ULL;
  }
  while (rlen > 0ULL && limbs[r_off + rlen - 1ULL] == 0ULL) {
    rlen = rlen - 1ULL;
  }
  return rlen;
}

/* 6a2. Internal helper: zero q/r workspace and run bit-by-bit restoring division loop. */
u64 brep_vkalg_divrem_core_loop(u64 *limbs, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                                u64 q_off, u64 r_off) {
  u64 aoff = a->off;
  u64 alen = a->len;
  u64 boff = b->off;
  u64 blen = b->len;
  u64 need = alen + blen + 1ULL;
  u64 z = 0ULL;
  while (z < need) {
    limbs[q_off + z] = 0ULL;
    z = z + 1ULL;
  }
  u64 rlen = 0ULL;
  u64 pos = alen * 32ULL;
  while (pos > 0ULL) {
    pos = pos - 1ULL;
    u64 li = pos >> 5ULL;
    u64 bi = pos & 31ULL;
    u64 bit = (limbs[aoff + li] >> bi) & 1ULL;
    rlen = brep_vkalg_divrem_shl1(limbs, r_off, rlen, bit);
    i64 rc = brep_vkalg_bi_cmp_mag(limbs, r_off, rlen, boff, blen);
    if (rc >= 0LL) {
      rlen = brep_vkalg_divrem_sub_trim(limbs, r_off, rlen, boff, blen);
      limbs[q_off + li] = limbs[q_off + li] | (1ULL << bi);
    }
  }
  return rlen;
}

/* 6a. Internal helper: exact unsigned multi-limb division |a| = q * |b| + r (0 <= r < |b|). */
u64 brep_vkalg_bi_divrem_mag(BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                             BrepVkAlgNum *out_q, BrepVkAlgNum *out_r) {
  u64 alen = a->len;
  u64 blen = b->len;
  if (blen == 0ULL) return BREP_ERR_DEGENERATE;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (alen == 0ULL) {
    out_q->off = base; out_q->len = 0ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = base; out_r->len = 0ULL; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  u64 aoff = a->off;
  u64 boff = b->off;
  i64 cmp = brep_vkalg_bi_cmp_mag(limbs, aoff, alen, boff, blen);
  if (cmp < 0LL) {
    out_q->off = base; out_q->len = 0ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = aoff; out_r->len = alen; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  if (cmp == 0LL) {
    if (1ULL > cap - base) return BREP_ERR_CAPACITY;
    limbs[base] = 1ULL;
    arena->len = base + 1ULL;
    out_q->off = base; out_q->len = 1ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = base + 1ULL; out_r->len = 0ULL; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  if (alen > BREP_VKALG_MAX_COUNT || blen > BREP_VKALG_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 need = alen + blen + 1ULL;
  if (need > cap - base) return BREP_ERR_CAPACITY;
  u64 q_off = base;
  u64 r_off = base + alen;
  u64 rlen = brep_vkalg_divrem_core_loop(limbs, a, b, q_off, r_off);
  u64 qlen = alen;
  while (qlen > 0ULL && limbs[q_off + qlen - 1ULL] == 0ULL) {
    qlen = qlen - 1ULL;
  }
  out_q->off = q_off; out_q->len = qlen; out_q->neg = 0ULL; out_q->pad = 0ULL;
  out_r->off = r_off; out_r->len = rlen; out_r->neg = 0ULL; out_r->pad = 0ULL;
  if (rlen == 0ULL) {
    arena->len = q_off + qlen;
    out_r->off = q_off + qlen;
  } else {
    arena->len = r_off + rlen;
  }
  return BREP_OK;
}

/* 6. Exact signed arbitrary-precision division a / b (fails closed if b==0 or b does not div a). */
u64 brep_vkalg_bi_div_exact(BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                            BrepVkAlgNum *out_q) {
  if (b->len == 0ULL) return BREP_ERR_DEGENERATE;
  BrepVkAlgNum *t = arena->tmp;
  u64 rc = brep_vkalg_bi_divrem_mag(arena, a, b, &t[0], &t[1]);
  if (rc != BREP_OK) return rc;
  if (t[1].len != 0ULL) return BREP_ERR_CERT_FAIL;
  out_q->off = t[0].off;
  out_q->len = t[0].len;
  if (t[0].len == 0ULL) {
    out_q->neg = 0ULL;
  } else {
    out_q->neg = a->neg ^ b->neg;
  }
  out_q->pad = 0ULL;
  return BREP_OK;
}

/* 7. Exact arbitrary-precision non-negative Euclidean GCD(a, b) (with u64 fast-path). */
u64 brep_vkalg_bi_gcd(BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
                      BrepVkAlgNum *out_g) {
  if (a->len == 0ULL && b->len == 0ULL) {
    out_g->off = arena->len; out_g->len = 0ULL; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  if (a->len == 0ULL) {
    out_g->off = b->off; out_g->len = b->len; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  if (b->len == 0ULL) {
    out_g->off = a->off; out_g->len = a->len; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  BrepVkAlgNum *t = arena->tmp;
  t[0].off = a->off; t[0].len = a->len; t[0].neg = 0ULL; t[0].pad = 0ULL;
  t[1].off = b->off; t[1].len = b->len; t[1].neg = 0ULL; t[1].pad = 0ULL;
  u64 iter = 0ULL;
  while (t[1].len > 0ULL) {
    if (t[0].len <= 2ULL && t[1].len <= 2ULL) {
      u64 *limbs = arena->limbs;
      u64 va = limbs[t[0].off];
      if (t[0].len == 2ULL) va = va | (limbs[t[0].off + 1ULL] << 32ULL);
      u64 vb = limbs[t[1].off];
      if (t[1].len == 2ULL) vb = vb | (limbs[t[1].off + 1ULL] << 32ULL);
      u64 g = brep_vkalg_bi_gcd_u64(va, vb);
      u64 base = arena->len;
      u64 cap = arena->cap;
      if (g == 0ULL) {
        out_g->off = base; out_g->len = 0ULL; out_g->neg = 0ULL; out_g->pad = 0ULL;
        return BREP_OK;
      }
      u64 hi = g >> 32ULL;
      u64 need = (hi != 0ULL) ? 2ULL : 1ULL;
      if (need > cap - base) return BREP_ERR_CAPACITY;
      limbs[base] = g & BREP_VKALG_LIMB_MASK;
      if (hi != 0ULL) limbs[base + 1ULL] = hi;
      arena->len = base + need;
      out_g->off = base; out_g->len = need; out_g->neg = 0ULL; out_g->pad = 0ULL;
      return BREP_OK;
    }
    if (iter >= 4096ULL) return BREP_ERR_BUDGET;
    u64 rc = brep_vkalg_bi_divrem_mag(arena, &t[0], &t[1], &t[2], &t[3]);
    if (rc != BREP_OK) return rc;
    t[0].off = t[1].off; t[0].len = t[1].len; t[0].neg = 0ULL; t[0].pad = 0ULL;
    t[1].off = t[3].off; t[1].len = t[3].len; t[1].neg = 0ULL; t[1].pad = 0ULL;
    iter = iter + 1ULL;
  }
  out_g->off = t[0].off; out_g->len = t[0].len; out_g->neg = 0ULL; out_g->pad = 0ULL;
  return BREP_OK;
}

/* 8a. Internal helper: exact halving shift count s in [0..34] for dyadic-ball normalization. */
u64 brep_vkalg_ball_norm_k(i64 m, u64 r) {
  i64 mmax = (i64)BREP_VKALG_BALL_MANT_MAX;
  u64 s = 0ULL;
  while (m < (0LL - mmax) || m > mmax || r > BREP_VKALG_BALL_MANT_MAX) {
    m = m >> 1LL;
    r = (r + 2ULL) >> 1ULL;
    s = s + 1ULL;
  }
  return s;
}

/* 8b. Internal helpers: exact dyadic-ball + bounded-integer raw components (5-way align). */
i64 brep_vkalg_ball_add_m(i64 m, i64 e, i64 ck) {
  if (e == 0LL) return m + ck;
  if (e > 0LL) {
    if (e <= 29LL) return m * (i64)(1ULL << (u64)e) + ck;
    return m;
  }
  i64 d = 0LL - e;
  if (d <= 29LL) return m + ck * (i64)(1ULL << (u64)d);
  return ck;
}

u64 brep_vkalg_ball_add_r(u64 r, i64 e) {
  if (e == 0LL) return r;
  if (e > 0LL) {
    if (e <= 29LL) return r << (u64)e;
    return r + 1ULL;
  }
  i64 d = 0LL - e;
  if (d <= 29LL) return r;
  return 1ULL;
}

i64 brep_vkalg_ball_add_e(i64 e) {
  if (e >= 0LL && e <= 29LL) return 0LL;
  if (e < (0LL - 29LL)) return 0LL;
  return e;
}

/* 8. Certified Arb-style pure-GPR dyadic-ball Horner sign filter on VkPoly1. */
u64 brep_vkalg_ball_eval_poly1(const u64 *limbs, const BrepVkAlgPoly1 *p,
                               const BrepVkAlgBall *ball, i64 *sgn_out) {
  if ((u64)limbs == 0ULL || (u64)p == 0ULL || (u64)ball == 0ULL || (u64)sgn_out == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 plen = p->len;
  if (plen > BREP_VKALG_MAX_POLY1_LEN || plen > p->cap) return BREP_ERR_CERT_FAIL;
  if (plen == 0ULL) {
    *sgn_out = 0LL;
    return BREP_OK;
  }
  i64 xm = ball->mid;
  u64 xr = ball->rad;
  i64 xe = ball->exp;
  i64 mmax = (i64)BREP_VKALG_BALL_MANT_MAX;
  if (xm < (0LL - mmax) || xm > mmax || xr > BREP_VKALG_BALL_MANT_MAX ||
      xe < (0LL - BREP_VKALG_BALL_EXP_MAX) || xe > BREP_VKALG_BALL_EXP_MAX) {
    *sgn_out = 0LL;
    return BREP_OK;
  }
  u64 abs_xm = (xm < 0LL) ? (u64)(0LL - xm) : (u64)xm;
  i64 acc_m = 0LL;
  u64 acc_r = 0ULL;
  i64 acc_e = 0LL;
  u64 k = plen;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 clen = p->c[k].len;
    i64 ck = 0LL;
    if (clen > 1ULL) {
      *sgn_out = 0LL;
      return BREP_OK;
    }
    if (clen == 1ULL) {
      u64 mag = limbs[p->c[k].off];
      if (mag > BREP_VKALG_BALL_MANT_MAX) {
        *sgn_out = 0LL;
        return BREP_OK;
      }
      if (p->c[k].neg == 1ULL) ck = 0LL - (i64)mag;
      else ck = (i64)mag;
    }
    if (k + 1ULL == plen) {
      acc_m = ck;
      acc_r = 0ULL;
      acc_e = 0LL;
    } else {
      u64 abs_am = (acc_m < 0LL) ? (u64)(0LL - acc_m) : (u64)acc_m;
      acc_m = acc_m * xm;
      acc_r = abs_am * xr + abs_xm * acc_r + acc_r * xr;
      acc_e = acc_e + xe;
      u64 s1 = brep_vkalg_ball_norm_k(acc_m, acc_r);
      acc_m = acc_m >> (i64)s1;
      acc_r = (acc_r + (2ULL << s1) - 2ULL) >> s1;
      acc_e = acc_e + (i64)s1;
      if (acc_e < (0LL - BREP_VKALG_BALL_EXP_MAX) || acc_e > BREP_VKALG_BALL_EXP_MAX) {
        *sgn_out = 0LL;
        return BREP_OK;
      }
      if (ck != 0LL) {
        i64 am2 = brep_vkalg_ball_add_m(acc_m, acc_e, ck);
        u64 ar2 = brep_vkalg_ball_add_r(acc_r, acc_e);
        i64 ae2 = brep_vkalg_ball_add_e(acc_e);
        u64 s2 = brep_vkalg_ball_norm_k(am2, ar2);
        acc_m = am2 >> (i64)s2;
        acc_r = (ar2 + (2ULL << s2) - 2ULL) >> s2;
        acc_e = ae2 + (i64)s2;
      }
    }
  }
  i64 rs = (i64)acc_r;
  if (acc_m > rs) {
    *sgn_out = 1LL;
  } else if (acc_m < (0LL - rs)) {
    *sgn_out = 0LL - 1LL;
  } else {
    *sgn_out = 0LL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Layer 2: Exact Univariate Polynomials, PRS GCD, Square-Free, Sturm, & AlgReal
 * ============================================================================ */

/* 9a. Internal helper: exact rational comparison a.num/a.den vs b.num/b.den (-1/0/+1). */
u64 brep_vkalg_rat_cmp(BrepVkAlgArena *arena, const BrepVkAlgRat *a, const BrepVkAlgRat *b,
                       i64 *cmp_out) {
  if (a->den.len == 0ULL || a->den.neg != 0ULL || b->den.len == 0ULL || b->den.neg != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  BrepVkAlgNum *t = arena->tmp;
  u64 rc = brep_vkalg_bi_mul(arena, &a->num, &b->den, &t[4]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_mul(arena, &b->num, &a->den, &t[5]);
  if (rc != BREP_OK) return rc;
  *cmp_out = brep_vkalg_bi_cmp(arena->limbs, &t[4], &t[5]);
  return BREP_OK;
}

/* 9. Exact sign {-1, 0, +1} of P(p/q) (q > 0) via homogeneous Horner sum c_k p^k q^{d-k}. */
u64 brep_vkalg_poly1_eval_rat_sgn(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p,
                                  const BrepVkAlgRat *x, i64 *sgn_out) {
  if ((u64)arena == 0ULL || (u64)p == 0ULL || (u64)x == 0ULL || (u64)sgn_out == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (x->den.len == 0ULL || x->den.neg != 0ULL) return BREP_ERR_DEGENERATE;
  u64 plen = p->len;
  if (plen > BREP_VKALG_MAX_POLY1_LEN || plen > p->cap) return BREP_ERR_CERT_FAIL;
  if (plen == 0ULL) {
    *sgn_out = 0LL;
    return BREP_OK;
  }
  BrepVkAlgNum *t = arena->tmp;
  brep_vkalg_copy_num(&t[4], &p->c[plen - 1ULL]);
  if (plen == 1ULL) {
    if (t[4].len == 0ULL) *sgn_out = 0LL;
    else if (t[4].neg == 1ULL) *sgn_out = 0LL - 1LL;
    else *sgn_out = 1LL;
    return BREP_OK;
  }
  u64 base = arena->len;
  if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
  arena->limbs[base] = 1ULL;
  arena->len = base + 1ULL;
  t[5].off = base; t[5].len = 1ULL; t[5].neg = 0ULL; t[5].pad = 0ULL;
  u64 k = plen - 1ULL;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 rc = brep_vkalg_bi_mul(arena, &t[5], &x->den, &t[6]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&t[5], &t[6]);
    rc = brep_vkalg_bi_mul(arena, &t[4], &x->num, &t[6]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &p->c[k], &t[5], &t[7]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &t[6], &t[7], 0ULL, &t[4]);
    if (rc != BREP_OK) return rc;
  }
  if (t[4].len == 0ULL) *sgn_out = 0LL;
  else if (t[4].neg == 1ULL) *sgn_out = 0LL - 1LL;
  else *sgn_out = 1LL;
  return BREP_OK;
}

/* 10. Exact formal derivative P'(x) in Z[x]. */
u64 brep_vkalg_poly1_deriv(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p,
                           BrepVkAlgPoly1 *out_dp) {
  if ((u64)arena == 0ULL || (u64)p == 0ULL || (u64)out_dp == 0ULL) return BREP_ERR_DEGENERATE;
  u64 plen = p->len;
  if (plen > BREP_VKALG_MAX_POLY1_LEN || plen > p->cap) return BREP_ERR_CERT_FAIL;
  if (plen <= 1ULL) {
    out_dp->len = 0ULL;
    return BREP_OK;
  }
  u64 dlen = plen - 1ULL;
  if (dlen > out_dp->cap) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *t = arena->tmp;
  u64 k = 1ULL;
  while (k < plen) {
    u64 base = arena->len;
    if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
    arena->limbs[base] = k;
    arena->len = base + 1ULL;
    t[4].off = base; t[4].len = 1ULL; t[4].neg = 0ULL; t[4].pad = 0ULL;
    u64 rc = brep_vkalg_bi_mul(arena, &p->c[k], &t[4], &out_dp->c[k - 1ULL]);
    if (rc != BREP_OK) return rc;
    k = k + 1ULL;
  }
  while (dlen > 0ULL && out_dp->c[dlen - 1ULL].len == 0ULL) {
    dlen = dlen - 1ULL;
  }
  out_dp->len = dlen;
  return BREP_OK;
}

/* 11a. Internal helper: divide P by positive integer content gcd(|c_k|) (sign-preserving!). */
u64 brep_vkalg_poly1_prim_part(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p,
                               BrepVkAlgPoly1 *out_prim) {
  u64 plen = p->len;
  if (plen > BREP_VKALG_MAX_POLY1_LEN || plen > p->cap) return BREP_ERR_CERT_FAIL;
  if (plen == 0ULL) {
    out_prim->len = 0ULL;
    return BREP_OK;
  }
  if (plen > out_prim->cap) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *t = arena->tmp;
  t[4].off = 0ULL; t[4].len = 0ULL; t[4].neg = 0ULL; t[4].pad = 0ULL;
  u64 k = 0ULL;
  while (k < plen) {
    if (p->c[k].len > 0ULL) {
      u64 rc = brep_vkalg_bi_gcd(arena, &t[4], &p->c[k], &t[5]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&t[4], &t[5]);
      if (t[4].len == 1ULL && arena->limbs[t[4].off] == 1ULL) break;
    }
    k = k + 1ULL;
  }
  u64 is_one = (t[4].len == 1ULL && arena->limbs[t[4].off] == 1ULL) ? 1ULL : 0ULL;
  k = 0ULL;
  while (k < plen) {
    if (is_one == 1ULL || p->c[k].len == 0ULL) {
      brep_vkalg_copy_num(&out_prim->c[k], &p->c[k]);
    } else {
      u64 rc = brep_vkalg_bi_div_exact(arena, &p->c[k], &t[4], &out_prim->c[k]);
      if (rc != BREP_OK) return rc;
    }
    k = k + 1ULL;
  }
  while (plen > 0ULL && out_prim->c[plen - 1ULL].len == 0ULL) {
    plen = plen - 1ULL;
  }
  out_prim->len = plen;
  return BREP_OK;
}

/* 11. Exact positive-multiplier integer pseudo-remainder |lc(B)|^s * A = Q*B + R in Z[x]. */
u64 brep_vkalg_poly1_pseudo_rem(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *a,
                                const BrepVkAlgPoly1 *b, BrepVkAlgPoly1 *out_r,
                                BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)a == 0ULL || (u64)b == 0ULL ||
      (u64)out_r == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN) return BREP_ERR_CAPACITY;
  u64 alen = a->len;
  u64 blen = b->len;
  if (alen > BREP_VKALG_MAX_POLY1_LEN || alen > a->cap ||
      blen > BREP_VKALG_MAX_POLY1_LEN || blen > b->cap) return BREP_ERR_CERT_FAIL;
  if (blen == 0ULL || b->c[blen - 1ULL].len == 0ULL) return BREP_ERR_DEGENERATE;
  if (alen < blen) {
    if (alen > out_r->cap) return BREP_ERR_CAPACITY;
    u64 i = 0ULL;
    while (i < alen) {
      brep_vkalg_copy_num(&out_r->c[i], &a->c[i]);
      i = i + 1ULL;
    }
    while (alen > 0ULL && out_r->c[alen - 1ULL].len == 0ULL) {
      alen = alen - 1ULL;
    }
    out_r->len = alen;
    return BREP_OK;
  }
  BrepVkAlgNum *rem = &scr->poly_nums[0];
  u64 i = 0ULL;
  while (i < alen) {
    brep_vkalg_copy_num(&rem[i], &a->c[i]);
    i = i + 1ULL;
  }
  BrepVkAlgNum *t = arena->tmp;
  t[4].off = b->c[blen - 1ULL].off;
  t[4].len = b->c[blen - 1ULL].len;
  t[4].neg = 0ULL;
  t[4].pad = 0ULL;
  u64 b_lneg = b->c[blen - 1ULL].neg;
  u64 rlen = alen;
  while (rlen >= blen) {
    u64 top_idx = rlen - 1ULL;
    if (rem[top_idx].len > 0ULL) {
      u64 sh = rlen - blen;
      t[5].off = rem[top_idx].off;
      t[5].len = rem[top_idx].len;
      t[5].neg = rem[top_idx].neg ^ b_lneg;
      t[5].pad = 0ULL;
      u64 j = 0ULL;
      while (j < top_idx) {
        u64 rc = brep_vkalg_bi_mul(arena, &t[4], &rem[j], &t[6]);
        if (rc != BREP_OK) return rc;
        if (j >= sh) {
          rc = brep_vkalg_bi_mul(arena, &t[5], &b->c[j - sh], &t[7]);
          if (rc != BREP_OK) return rc;
          rc = brep_vkalg_bi_add_sub(arena, &t[6], &t[7], 1ULL, &rem[j]);
          if (rc != BREP_OK) return rc;
        } else {
          brep_vkalg_copy_num(&rem[j], &t[6]);
        }
        j = j + 1ULL;
      }
      rem[top_idx].len = 0ULL;
      rem[top_idx].neg = 0ULL;
    }
    rlen = rlen - 1ULL;
    while (rlen > 0ULL && rem[rlen - 1ULL].len == 0ULL) {
      rlen = rlen - 1ULL;
    }
  }
  if (rlen > out_r->cap) return BREP_ERR_CAPACITY;
  i = 0ULL;
  while (i < rlen) {
    brep_vkalg_copy_num(&out_r->c[i], &rem[i]);
    i = i + 1ULL;
  }
  out_r->len = rlen;
  return BREP_OK;
}

/* 12a. Internal helper: exact polynomial division A / B in Z[x] (fails closed if rem != 0). */
u64 brep_vkalg_poly1_div_exact(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *a,
                               const BrepVkAlgPoly1 *b, BrepVkAlgPoly1 *out_q,
                               BrepVkAlgScratch *scr) {
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN) return BREP_ERR_CAPACITY;
  u64 alen = a->len;
  u64 blen = b->len;
  if (blen == 0ULL || b->c[blen - 1ULL].len == 0ULL) return BREP_ERR_DEGENERATE;
  if (alen == 0ULL) {
    out_q->len = 0ULL;
    return BREP_OK;
  }
  if (alen < blen) return BREP_ERR_CERT_FAIL;
  u64 qlen = alen - blen + 1ULL;
  if (qlen > out_q->cap) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *rem = &scr->poly_nums[0];
  u64 i = 0ULL;
  while (i < alen) {
    brep_vkalg_copy_num(&rem[i], &a->c[i]);
    i = i + 1ULL;
  }
  BrepVkAlgNum *t = arena->tmp;
  u64 k = qlen;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 hi_idx = k + blen - 1ULL;
    if (rem[hi_idx].len == 0ULL) {
      out_q->c[k].off = arena->len; out_q->c[k].len = 0ULL;
      out_q->c[k].neg = 0ULL; out_q->c[k].pad = 0ULL;
    } else {
      u64 rc = brep_vkalg_bi_div_exact(arena, &rem[hi_idx], &b->c[blen - 1ULL], &out_q->c[k]);
      if (rc != BREP_OK) return rc;
      u64 j = 0ULL;
      while (j < blen) {
        if (b->c[j].len > 0ULL) {
          rc = brep_vkalg_bi_mul(arena, &out_q->c[k], &b->c[j], &t[4]);
          if (rc != BREP_OK) return rc;
          rc = brep_vkalg_bi_add_sub(arena, &rem[k + j], &t[4], 1ULL, &t[5]);
          if (rc != BREP_OK) return rc;
          brep_vkalg_copy_num(&rem[k + j], &t[5]);
        }
        j = j + 1ULL;
      }
    }
  }
  i = 0ULL;
  while (i < blen - 1ULL) {
    if (rem[i].len != 0ULL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  while (qlen > 0ULL && out_q->c[qlen - 1ULL].len == 0ULL) {
    qlen = qlen - 1ULL;
  }
  out_q->len = qlen;
  return BREP_OK;
}

/* 12. Exact primitive PRS GCD(A, B) in Z[x] with lc(G) > 0 (or 0 if A == B == 0). */
u64 brep_vkalg_poly1_gcd_prs(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *a,
                             const BrepVkAlgPoly1 *b, BrepVkAlgPoly1 *out_g,
                             BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)a == 0ULL || (u64)b == 0ULL ||
      (u64)out_g == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN) {
    return BREP_ERR_CAPACITY;
  }
  BrepVkAlgPoly1 *pa = &scr->polys[2];
  BrepVkAlgPoly1 *pb = &scr->polys[3];
  BrepVkAlgPoly1 *pr = &scr->polys[4];
  pa->c = &scr->poly_nums[66];  pa->cap = BREP_VKALG_MAX_POLY1_LEN; pa->len = 0ULL; pa->pad = 0ULL;
  pb->c = &scr->poly_nums[99];  pb->cap = BREP_VKALG_MAX_POLY1_LEN; pb->len = 0ULL; pb->pad = 0ULL;
  pr->c = &scr->poly_nums[132]; pr->cap = BREP_VKALG_MAX_POLY1_LEN; pr->len = 0ULL; pr->pad = 0ULL;
  u64 rc = brep_vkalg_poly1_prim_part(arena, a, pa);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly1_prim_part(arena, b, pb);
  if (rc != BREP_OK) return rc;
  u64 iter = 0ULL;
  while (pb->len > 0ULL) {
    if (iter >= 64ULL) return BREP_ERR_BUDGET;
    rc = brep_vkalg_poly1_pseudo_rem(arena, pa, pb, pr, scr);
    if (rc != BREP_OK) return rc;
    u64 j = 0ULL;
    while (j < pb->len) {
      brep_vkalg_copy_num(&pa->c[j], &pb->c[j]);
      j = j + 1ULL;
    }
    pa->len = pb->len;
    rc = brep_vkalg_poly1_prim_part(arena, pr, pb);
    if (rc != BREP_OK) return rc;
    iter = iter + 1ULL;
  }
  if (pa->len > out_g->cap) return BREP_ERR_CAPACITY;
  u64 flip = (pa->len > 0ULL && pa->c[pa->len - 1ULL].neg == 1ULL) ? 1ULL : 0ULL;
  u64 k = 0ULL;
  while (k < pa->len) {
    out_g->c[k].off = pa->c[k].off;
    out_g->c[k].len = pa->c[k].len;
    if (pa->c[k].len == 0ULL) out_g->c[k].neg = 0ULL;
    else out_g->c[k].neg = pa->c[k].neg ^ flip;
    out_g->c[k].pad = 0ULL;
    k = k + 1ULL;
  }
  out_g->len = pa->len;
  return BREP_OK;
}

/* 13. Exact square-free part sf(P) = prim(P) / gcd(prim(P), prim(P)') in Z[x]. */
u64 brep_vkalg_poly1_squarefree(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p,
                                BrepVkAlgPoly1 *out_sf, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)p == 0ULL || (u64)out_sf == 0ULL || (u64)scr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN) {
    return BREP_ERR_CAPACITY;
  }
  if (p->len == 0ULL) {
    out_sf->len = 0ULL;
    return BREP_OK;
  }
  BrepVkAlgPoly1 *pp = &scr->polys[5];
  BrepVkAlgPoly1 *dp = &scr->polys[6];
  BrepVkAlgPoly1 *gg = &scr->polys[7];
  pp->c = &scr->poly_nums[165]; pp->cap = BREP_VKALG_MAX_POLY1_LEN; pp->len = 0ULL; pp->pad = 0ULL;
  dp->c = &scr->poly_nums[198]; dp->cap = BREP_VKALG_MAX_POLY1_LEN; dp->len = 0ULL; dp->pad = 0ULL;
  gg->c = &scr->poly_nums[231]; gg->cap = BREP_VKALG_MAX_POLY1_LEN; gg->len = 0ULL; gg->pad = 0ULL;
  u64 rc = brep_vkalg_poly1_prim_part(arena, p, pp);
  if (rc != BREP_OK) return rc;
  if (pp->len <= 2ULL) {
    if (pp->len > out_sf->cap) return BREP_ERR_CAPACITY;
    u64 i = 0ULL;
    while (i < pp->len) {
      brep_vkalg_copy_num(&out_sf->c[i], &pp->c[i]);
      i = i + 1ULL;
    }
    out_sf->len = pp->len;
    return BREP_OK;
  }
  rc = brep_vkalg_poly1_deriv(arena, pp, dp);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly1_gcd_prs(arena, pp, dp, gg, scr);
  if (rc != BREP_OK) return rc;
  if (gg->len <= 1ULL) {
    if (pp->len > out_sf->cap) return BREP_ERR_CAPACITY;
    u64 i = 0ULL;
    while (i < pp->len) {
      brep_vkalg_copy_num(&out_sf->c[i], &pp->c[i]);
      i = i + 1ULL;
    }
    out_sf->len = pp->len;
    return BREP_OK;
  }
  return brep_vkalg_poly1_div_exact(arena, pp, gg, out_sf, scr);
}

/* 14. Exact Sturm distinct real-root count V(a)-V(b) in (a, b] (or (-inf,+inf) if a==b==NULL). */
u64 brep_vkalg_poly1_sturm_count(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p,
                                 const BrepVkAlgRat *a_rat, const BrepVkAlgRat *b_rat,
                                 u64 *count_out, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)p == 0ULL || (u64)count_out == 0ULL || (u64)scr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN) {
    return BREP_ERR_CAPACITY;
  }
  u64 all_r = 0ULL;
  if ((u64)a_rat == 0ULL && (u64)b_rat == 0ULL) {
    all_r = 1ULL;
  } else if ((u64)a_rat == 0ULL || (u64)b_rat == 0ULL) {
    return BREP_ERR_DEGENERATE;
  } else {
    i64 ab_cmp = 0LL;
    u64 rc_c = brep_vkalg_rat_cmp(arena, a_rat, b_rat, &ab_cmp);
    if (rc_c != BREP_OK) return rc_c;
    if (ab_cmp > 0LL) return BREP_ERR_DEGENERATE;
    if (ab_cmp == 0LL) {
      *count_out = 0ULL;
      return BREP_OK;
    }
  }
  BrepVkAlgPoly1 *s0 = &scr->polys[8];
  BrepVkAlgPoly1 *s1 = &scr->polys[9];
  BrepVkAlgPoly1 *sn = &scr->polys[10];
  BrepVkAlgPoly1 *sp = &scr->polys[11];
  s0->c = &scr->poly_nums[264]; s0->cap = BREP_VKALG_MAX_POLY1_LEN; s0->len = 0ULL; s0->pad = 0ULL;
  s1->c = &scr->poly_nums[297]; s1->cap = BREP_VKALG_MAX_POLY1_LEN; s1->len = 0ULL; s1->pad = 0ULL;
  sn->c = &scr->poly_nums[330]; sn->cap = BREP_VKALG_MAX_POLY1_LEN; sn->len = 0ULL; sn->pad = 0ULL;
  sp->c = &scr->poly_nums[363]; sp->cap = BREP_VKALG_MAX_POLY1_LEN; sp->len = 0ULL; sp->pad = 0ULL;
  u64 rc = brep_vkalg_poly1_squarefree(arena, p, s0, scr);
  if (rc != BREP_OK) return rc;
  if (s0->len <= 1ULL) {
    *count_out = 0ULL;
    return BREP_OK;
  }
  rc = brep_vkalg_poly1_deriv(arena, s0, sp);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly1_prim_part(arena, sp, s1);
  if (rc != BREP_OK) return rc;
  i64 last_a = 0LL;
  i64 last_b = 0LL;
  u64 va = 0ULL;
  u64 vb = 0ULL;
  u64 step = 0ULL;
  while (s0->len > 0ULL) {
    if (step >= 64ULL) return BREP_ERR_BUDGET;
    i64 sa = 0LL;
    i64 sb = 0LL;
    if (all_r == 1ULL) {
      u64 d = s0->len - 1ULL;
      i64 lcs = (s0->c[d].neg == 1ULL) ? (0LL - 1LL) : 1LL;
      sb = lcs;
      if ((d & 1ULL) == 1ULL) sa = 0LL - lcs;
      else sa = lcs;
    } else {
      rc = brep_vkalg_poly1_eval_rat_sgn(arena, s0, a_rat, &sa);
      if (rc != BREP_OK) return rc;
      rc = brep_vkalg_poly1_eval_rat_sgn(arena, s0, b_rat, &sb);
      if (rc != BREP_OK) return rc;
    }
    if (sa != 0LL) {
      if (last_a != 0LL && last_a != sa) va = va + 1ULL;
      last_a = sa;
    }
    if (sb != 0LL) {
      if (last_b != 0LL && last_b != sb) vb = vb + 1ULL;
      last_b = sb;
    }
    if (s0->len <= 1ULL || s1->len == 0ULL) break;
    rc = brep_vkalg_poly1_pseudo_rem(arena, s0, s1, sp, scr);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_poly1_prim_part(arena, sp, sn);
    if (rc != BREP_OK) return rc;
    u64 j = 0ULL;
    while (j < sn->len) {
      if (sn->c[j].len > 0ULL) sn->c[j].neg = sn->c[j].neg ^ 1ULL;
      j = j + 1ULL;
    }
    j = 0ULL;
    while (j < s1->len) {
      brep_vkalg_copy_num(&s0->c[j], &s1->c[j]);
      j = j + 1ULL;
    }
    s0->len = s1->len;
    j = 0ULL;
    while (j < sn->len) {
      brep_vkalg_copy_num(&s1->c[j], &sn->c[j]);
      j = j + 1ULL;
    }
    s1->len = sn->len;
    step = step + 1ULL;
  }
  if (va >= vb) *count_out = va - vb;
  else *count_out = 0ULL;
  return BREP_OK;
}

/* 15a. Internal helper: one exact rational midpoint bisection step on [lo, hi]. */
u64 brep_vkalg_bisect_rat_step(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *poly,
                               BrepVkAlgRat *lo, BrepVkAlgRat *hi, i64 slo,
                               BrepVkAlgRat *mid) {
  BrepVkAlgNum *t = arena->tmp;
  i64 dcmp = brep_vkalg_bi_cmp(arena->limbs, &lo->den, &hi->den);
  u64 rc = BREP_OK;
  if (dcmp != 0LL) {
    rc = brep_vkalg_bi_mul(arena, &lo->num, &hi->den, &t[12]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &hi->num, &lo->den, &t[13]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lo->den, &hi->den, &t[14]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&lo->num, &t[12]);
    brep_vkalg_copy_num(&lo->den, &t[14]);
    brep_vkalg_copy_num(&hi->num, &t[13]);
    brep_vkalg_copy_num(&hi->den, &t[14]);
  }
  rc = brep_vkalg_bi_add_sub(arena, &lo->num, &hi->num, 0ULL, &mid->num);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_add_sub(arena, &lo->den, &lo->den, 0ULL, &mid->den);
  if (rc != BREP_OK) return rc;
  i64 sm = 0LL;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, poly, mid, &sm);
  if (rc != BREP_OK) return rc;
  if (sm == 0LL) {
    brep_vkalg_copy_rat(lo, mid);
    brep_vkalg_copy_rat(hi, mid);
  } else if (sm == slo) {
    brep_vkalg_copy_rat(lo, mid);
    rc = brep_vkalg_bi_add_sub(arena, &hi->num, &hi->num, 0ULL, &t[12]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&hi->num, &t[12]);
    brep_vkalg_copy_num(&hi->den, &mid->den);
  } else {
    brep_vkalg_copy_rat(hi, mid);
    rc = brep_vkalg_bi_add_sub(arena, &lo->num, &lo->num, 0ULL, &t[12]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&lo->num, &t[12]);
    brep_vkalg_copy_num(&lo->den, &mid->den);
  }
  return BREP_OK;
}

/* 15. Exact rational/dyadic bisection refinement of a real algebraic number BrepVkAlgReal. */
u64 brep_vkalg_algreal_refine(BrepVkAlgArena *arena, BrepVkAlgReal *x, u64 steps,
                              BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)x == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->rats_cap < BREP_VKALG_SCR_RATS_MIN) return BREP_ERR_CAPACITY;
  if (x->poly.len < 2ULL || x->poly.len > BREP_VKALG_MAX_POLY1_LEN) return BREP_ERR_DEGENERATE;
  if (steps > 256ULL) return BREP_ERR_CAPACITY;
  i64 slo = 0LL;
  u64 rc = brep_vkalg_poly1_eval_rat_sgn(arena, &x->poly, &x->lo, &slo);
  if (rc != BREP_OK) return rc;
  BrepVkAlgRat *mid = &scr->rats[0];
  u64 it = 0ULL;
  while (it < steps) {
    i64 c = 0LL;
    rc = brep_vkalg_rat_cmp(arena, &x->lo, &x->hi, &c);
    if (rc != BREP_OK) return rc;
    if (c > 0LL) return BREP_ERR_CERT_FAIL;
    if (c == 0LL) return BREP_OK;
    if (slo == 0LL) {
      brep_vkalg_copy_rat(&x->hi, &x->lo);
      return BREP_OK;
    }
    rc = brep_vkalg_bisect_rat_step(arena, &x->poly, &x->lo, &x->hi, slo, mid);
    if (rc != BREP_OK) return rc;
    it = it + 1ULL;
  }
  return BREP_OK;
}

/* 16. Exact comparison cmp(alpha, beta) in {-1, 0, +1} for real algebraic numbers. */
u64 brep_vkalg_algreal_cmp(BrepVkAlgArena *arena, const BrepVkAlgReal *a, const BrepVkAlgReal *b,
                           i64 *cmp_out, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)a == 0ULL || (u64)b == 0ULL ||
      (u64)cmp_out == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN ||
      scr->rats_cap < BREP_VKALG_SCR_RATS_MIN) return BREP_ERR_CAPACITY;
  if (a->poly.len < 2ULL || b->poly.len < 2ULL) return BREP_ERR_DEGENERATE;
  i64 c1 = 0LL;
  u64 rc = brep_vkalg_rat_cmp(arena, &a->hi, &b->lo, &c1);
  if (rc != BREP_OK) return rc;
  if (c1 < 0LL) { *cmp_out = 0LL - 1LL; return BREP_OK; }
  i64 c2 = 0LL;
  rc = brep_vkalg_rat_cmp(arena, &b->hi, &a->lo, &c2);
  if (rc != BREP_OK) return rc;
  if (c2 < 0LL) { *cmp_out = 1LL; return BREP_OK; }
  BrepVkAlgRat *ov_lo = &scr->rats[4];
  BrepVkAlgRat *ov_hi = &scr->rats[5];
  i64 cl = 0LL;
  rc = brep_vkalg_rat_cmp(arena, &a->lo, &b->lo, &cl);
  if (rc != BREP_OK) return rc;
  if (cl >= 0LL) brep_vkalg_copy_rat(ov_lo, &a->lo);
  else brep_vkalg_copy_rat(ov_lo, &b->lo);
  i64 ch = 0LL;
  rc = brep_vkalg_rat_cmp(arena, &a->hi, &b->hi, &ch);
  if (rc != BREP_OK) return rc;
  if (ch <= 0LL) brep_vkalg_copy_rat(ov_hi, &a->hi);
  else brep_vkalg_copy_rat(ov_hi, &b->hi);
  BrepVkAlgPoly1 *g = &scr->polys[12];
  g->c = &scr->poly_nums[396]; g->cap = BREP_VKALG_MAX_POLY1_LEN; g->len = 0ULL; g->pad = 0ULL;
  rc = brep_vkalg_poly1_gcd_prs(arena, &a->poly, &b->poly, g, scr);
  if (rc != BREP_OK) return rc;
  if (g->len >= 2ULL) {
    i64 glo = 0LL;
    rc = brep_vkalg_poly1_eval_rat_sgn(arena, g, ov_lo, &glo);
    if (rc != BREP_OK) return rc;
    if (glo == 0LL) { *cmp_out = 0LL; return BREP_OK; }
    i64 ov_c = 0LL;
    rc = brep_vkalg_rat_cmp(arena, ov_lo, ov_hi, &ov_c);
    if (rc != BREP_OK) return rc;
    if (ov_c < 0LL) {
      u64 cnt = 0ULL;
      rc = brep_vkalg_poly1_sturm_count(arena, g, ov_lo, ov_hi, &cnt, scr);
      if (rc != BREP_OK) return rc;
      if (cnt > 0ULL) { *cmp_out = 0LL; return BREP_OK; }
    }
  }
  BrepVkAlgRat *alo = &scr->rats[6];
  BrepVkAlgRat *ahi = &scr->rats[7];
  BrepVkAlgRat *blo = &scr->rats[8];
  BrepVkAlgRat *bhi = &scr->rats[9];
  brep_vkalg_copy_rat(alo, &a->lo);
  brep_vkalg_copy_rat(ahi, &a->hi);
  brep_vkalg_copy_rat(blo, &b->lo);
  brep_vkalg_copy_rat(bhi, &b->hi);
  i64 salo = 0LL;
  i64 sblo = 0LL;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, &a->poly, alo, &salo);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, &b->poly, blo, &sblo);
  if (rc != BREP_OK) return rc;
  BrepVkAlgRat *mid = &scr->rats[0];
  u64 it = 0ULL;
  while (it < 256ULL) {
    rc = brep_vkalg_rat_cmp(arena, ahi, blo, &c1);
    if (rc != BREP_OK) return rc;
    if (c1 < 0LL) { *cmp_out = 0LL - 1LL; return BREP_OK; }
    rc = brep_vkalg_rat_cmp(arena, bhi, alo, &c2);
    if (rc != BREP_OK) return rc;
    if (c2 < 0LL) { *cmp_out = 1LL; return BREP_OK; }
    i64 ca = 0LL;
    rc = brep_vkalg_rat_cmp(arena, alo, ahi, &ca);
    if (rc != BREP_OK) return rc;
    if (ca < 0LL) {
      rc = brep_vkalg_bisect_rat_step(arena, &a->poly, alo, ahi, salo, mid);
      if (rc != BREP_OK) return rc;
    }
    i64 cb = 0LL;
    rc = brep_vkalg_rat_cmp(arena, blo, bhi, &cb);
    if (rc != BREP_OK) return rc;
    if (cb < 0LL) {
      rc = brep_vkalg_bisect_rat_step(arena, &b->poly, blo, bhi, sblo, mid);
      if (rc != BREP_OK) return rc;
    }
    if (ca == 0LL && cb == 0LL) {
      return brep_vkalg_rat_cmp(arena, alo, blo, cmp_out);
    }
    it = it + 1ULL;
  }
  return BREP_ERR_BUDGET;
}

/* ============================================================================
 * Layer 3: Exact Bivariate Polynomials, Bareiss Sylvester Resultant, & Curves
 * ============================================================================ */

/* 17. Extract leading v-coefficient lc_v(F)(u) in Z[u] (normalized). */
u64 brep_vkalg_poly2_lc_v(const BrepVkAlgPoly2 *f, BrepVkAlgPoly1 *out_lc) {
  if ((u64)f == 0ULL || (u64)out_lc == 0ULL) return BREP_ERR_DEGENERATE;
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN || f->len_v > BREP_VKALG_MAX_BIV_LEN ||
      f->len_u > f->stride_u || f->stride_u > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (f->len_v == 0ULL || f->len_u == 0ULL) {
    out_lc->len = 0ULL;
    return BREP_OK;
  }
  if (f->len_u > out_lc->cap) return BREP_ERR_CAPACITY;
  u64 row = (f->len_v - 1ULL) * f->stride_u;
  u64 i = 0ULL;
  while (i < f->len_u) {
    brep_vkalg_copy_num(&out_lc->c[i], &f->c[row + i]);
    i = i + 1ULL;
  }
  u64 l = f->len_u;
  while (l > 0ULL && out_lc->c[l - 1ULL].len == 0ULL) {
    l = l - 1ULL;
  }
  out_lc->len = l;
  return BREP_OK;
}

/* 18. Exact partial derivative: axis == 0 => dF/du, axis == 1 => dF/dv. */
u64 brep_vkalg_poly2_deriv_uv(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, u64 axis,
                              BrepVkAlgPoly2 *out_df) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)out_df == 0ULL || axis > 1ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN || f->len_v > BREP_VKALG_MAX_BIV_LEN ||
      f->len_u > f->stride_u || f->stride_u > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out_df->stride_u > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CERT_FAIL;
  BrepVkAlgNum *t = arena->tmp;
  if (axis == 0ULL) {
    if (f->len_u <= 1ULL || f->len_v == 0ULL) {
      out_df->len_u = 0ULL; out_df->len_v = 0ULL;
      return BREP_OK;
    }
    u64 nu = f->len_u - 1ULL;
    if (nu > out_df->stride_u) return BREP_ERR_CAPACITY;
    u64 j = 0ULL;
    while (j < f->len_v) {
      u64 i = 1ULL;
      while (i < f->len_u) {
        u64 base = arena->len;
        if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
        arena->limbs[base] = i;
        arena->len = base + 1ULL;
        t[4].off = base; t[4].len = 1ULL; t[4].neg = 0ULL; t[4].pad = 0ULL;
        u64 rc = brep_vkalg_bi_mul(arena, &f->c[j * f->stride_u + i], &t[4],
                                   &out_df->c[j * out_df->stride_u + (i - 1ULL)]);
        if (rc != BREP_OK) return rc;
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
    u64 max_u = 0ULL;
    u64 max_v = 0ULL;
    j = 0ULL;
    while (j < f->len_v) {
      u64 i = 0ULL;
      while (i < nu) {
        if (out_df->c[j * out_df->stride_u + i].len > 0ULL) {
          if (i + 1ULL > max_u) max_u = i + 1ULL;
          if (j + 1ULL > max_v) max_v = j + 1ULL;
        }
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
    out_df->len_u = max_u;
    out_df->len_v = max_v;
    return BREP_OK;
  }
  if (f->len_v <= 1ULL || f->len_u == 0ULL) {
    out_df->len_u = 0ULL; out_df->len_v = 0ULL;
    return BREP_OK;
  }
  if (f->len_u > out_df->stride_u) return BREP_ERR_CAPACITY;
  u64 nv = f->len_v - 1ULL;
  u64 j = 1ULL;
  while (j < f->len_v) {
    u64 base = arena->len;
    if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
    arena->limbs[base] = j;
    arena->len = base + 1ULL;
    t[4].off = base; t[4].len = 1ULL; t[4].neg = 0ULL; t[4].pad = 0ULL;
    u64 i = 0ULL;
    while (i < f->len_u) {
      u64 rc = brep_vkalg_bi_mul(arena, &f->c[j * f->stride_u + i], &t[4],
                                 &out_df->c[(j - 1ULL) * out_df->stride_u + i]);
      if (rc != BREP_OK) return rc;
      i = i + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 max_u = 0ULL;
  u64 max_v = 0ULL;
  j = 0ULL;
  while (j < nv) {
    u64 i = 0ULL;
    while (i < f->len_u) {
      if (out_df->c[j * out_df->stride_u + i].len > 0ULL) {
        if (i + 1ULL > max_u) max_u = i + 1ULL;
        if (j + 1ULL > max_v) max_v = j + 1ULL;
      }
      i = i + 1ULL;
    }
    j = j + 1ULL;
  }
  out_df->len_u = max_u;
  out_df->len_v = max_v;
  return BREP_OK;
}

/* 19. Exact homogeneous specialization q^{deg_u} * F(p/q, v) in Z[v] (q > 0). */
u64 brep_vkalg_poly2_eval_u_rat(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                                const BrepVkAlgRat *u_rat, BrepVkAlgPoly1 *out_pv,
                                BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)u_rat == 0ULL ||
      (u64)out_pv == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (u_rat->den.len == 0ULL || u_rat->den.neg != 0ULL) return BREP_ERR_DEGENERATE;
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN || f->len_v > BREP_VKALG_MAX_BIV_LEN ||
      f->len_u > f->stride_u || f->stride_u > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (f->len_v == 0ULL || f->len_u == 0ULL) {
    out_pv->len = 0ULL;
    return BREP_OK;
  }
  if (f->len_v > out_pv->cap) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *t = arena->tmp;
  u64 j = 0ULL;
  while (j < f->len_v) {
    u64 row = j * f->stride_u;
    brep_vkalg_copy_num(&t[4], &f->c[row + f->len_u - 1ULL]);
    if (f->len_u > 1ULL) {
      u64 base = arena->len;
      if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
      arena->limbs[base] = 1ULL;
      arena->len = base + 1ULL;
      t[5].off = base; t[5].len = 1ULL; t[5].neg = 0ULL; t[5].pad = 0ULL;
      u64 i = f->len_u - 1ULL;
      while (i > 0ULL) {
        i = i - 1ULL;
        u64 rc = brep_vkalg_bi_mul(arena, &t[5], &u_rat->den, &t[6]);
        if (rc != BREP_OK) return rc;
        brep_vkalg_copy_num(&t[5], &t[6]);
        rc = brep_vkalg_bi_mul(arena, &t[4], &u_rat->num, &t[6]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_mul(arena, &f->c[row + i], &t[5], &t[7]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_add_sub(arena, &t[6], &t[7], 0ULL, &t[4]);
        if (rc != BREP_OK) return rc;
      }
    }
    brep_vkalg_copy_num(&out_pv->c[j], &t[4]);
    j = j + 1ULL;
  }
  u64 l = f->len_v;
  while (l > 0ULL && out_pv->c[l - 1ULL].len == 0ULL) {
    l = l - 1ULL;
  }
  out_pv->len = l;
  return BREP_OK;
}

/* 20a. Internal helper: exact Bareiss fraction-free integer determinant of n x n mat (n <= 24). */
u64 brep_vkalg_mat_det_bareiss(BrepVkAlgArena *arena, BrepVkAlgNum *mat, u64 n,
                               BrepVkAlgNum *out_det) {
  if (n > BREP_VKALG_MAX_SYLV_N) return BREP_ERR_CAPACITY;
  if (n == 0ULL) {
    u64 base = arena->len;
    if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
    arena->limbs[base] = 1ULL;
    arena->len = base + 1ULL;
    out_det->off = base; out_det->len = 1ULL; out_det->neg = 0ULL; out_det->pad = 0ULL;
    return BREP_OK;
  }
  BrepVkAlgNum *t = arena->tmp;
  u64 base = arena->len;
  if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
  arena->limbs[base] = 1ULL;
  arena->len = base + 1ULL;
  t[4].off = base; t[4].len = 1ULL; t[4].neg = 0ULL; t[4].pad = 0ULL;
  u64 sign_neg = 0ULL;
  u64 k = 0ULL;
  while (k < n) {
    u64 piv = k;
    while (piv < n && mat[piv * n + k].len == 0ULL) {
      piv = piv + 1ULL;
    }
    if (piv == n) {
      out_det->off = arena->len; out_det->len = 0ULL; out_det->neg = 0ULL; out_det->pad = 0ULL;
      return BREP_OK;
    }
    if (piv != k) {
      sign_neg = sign_neg ^ 1ULL;
      u64 c = k;
      while (c < n) {
        u64 o = mat[k * n + c].off; u64 l = mat[k * n + c].len; u64 ng = mat[k * n + c].neg;
        brep_vkalg_copy_num(&mat[k * n + c], &mat[piv * n + c]);
        mat[piv * n + c].off = o; mat[piv * n + c].len = l;
        mat[piv * n + c].neg = ng; mat[piv * n + c].pad = 0ULL;
        c = c + 1ULL;
      }
    }
    u64 i = k + 1ULL;
    while (i < n) {
      u64 j = k + 1ULL;
      while (j < n) {
        u64 rc = brep_vkalg_bi_mul(arena, &mat[k * n + k], &mat[i * n + j], &t[5]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_mul(arena, &mat[i * n + k], &mat[k * n + j], &t[6]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_add_sub(arena, &t[5], &t[6], 1ULL, &t[7]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_div_exact(arena, &t[7], &t[4], &mat[i * n + j]);
        if (rc != BREP_OK) return rc;
        j = j + 1ULL;
      }
      i = i + 1ULL;
    }
    brep_vkalg_copy_num(&t[4], &mat[k * n + k]);
    k = k + 1ULL;
  }
  u64 last = (n - 1ULL) * n + (n - 1ULL);
  out_det->off = mat[last].off;
  out_det->len = mat[last].len;
  if (out_det->len == 0ULL) out_det->neg = 0ULL;
  else out_det->neg = mat[last].neg ^ sign_neg;
  out_det->pad = 0ULL;
  return BREP_OK;
}

/* 20b. Internal helper: exact Newton forward-difference integer interpolation on x0..x0+deg. */
u64 brep_vkalg_newton_interp(BrepVkAlgArena *arena, BrepVkAlgNum *y, u64 deg, u64 x0,
                             BrepVkAlgPoly1 *out_p, BrepVkAlgScratch *scr) {
  if (deg > BREP_VKALG_MAX_DEG || deg + 1ULL > out_p->cap) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *t = arena->tmp;
  u64 k = 1ULL;
  while (k <= deg) {
    u64 j = deg;
    while (j >= k) {
      u64 rc = brep_vkalg_bi_add_sub(arena, &y[j], &y[j - 1ULL], 1ULL, &t[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&y[j], &t[12]);
      j = j - 1ULL;
    }
    k = k + 1ULL;
  }
  u64 base = arena->len;
  if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
  arena->limbs[base] = 1ULL;
  arena->len = base + 1ULL;
  t[12].off = base; t[12].len = 1ULL; t[12].neg = 0ULL; t[12].pad = 0ULL;
  k = 1ULL;
  while (k <= deg) {
    u64 b2 = arena->len;
    if (1ULL > arena->cap - b2) return BREP_ERR_CAPACITY;
    arena->limbs[b2] = k;
    arena->len = b2 + 1ULL;
    t[13].off = b2; t[13].len = 1ULL; t[13].neg = 0ULL; t[13].pad = 0ULL;
    u64 rc = brep_vkalg_bi_mul(arena, &t[12], &t[13], &t[14]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&t[12], &t[14]);
    rc = brep_vkalg_bi_div_exact(arena, &y[k], &t[12], &t[14]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&y[k], &t[14]);
    k = k + 1ULL;
  }
  BrepVkAlgNum *acc = &scr->poly_nums[1104];
  BrepVkAlgNum *nxt = &scr->poly_nums[1137];
  u64 plen = 1ULL;
  brep_vkalg_copy_num(&acc[0], &y[deg]);
  k = deg;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 node = x0 + k;
    u64 b3 = arena->len;
    if (1ULL > arena->cap - b3) return BREP_ERR_CAPACITY;
    if (node == 0ULL) {
      t[12].off = b3; t[12].len = 0ULL; t[12].neg = 0ULL; t[12].pad = 0ULL;
    } else {
      arena->limbs[b3] = node;
      arena->len = b3 + 1ULL;
      t[12].off = b3; t[12].len = 1ULL; t[12].neg = 0ULL; t[12].pad = 0ULL;
    }
    u64 i = 0ULL;
    while (i <= plen) {
      nxt[i].off = arena->len; nxt[i].len = 0ULL; nxt[i].neg = 0ULL; nxt[i].pad = 0ULL;
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < plen) {
      brep_vkalg_copy_num(&nxt[i + 1ULL], &acc[i]);
      i = i + 1ULL;
    }
    if (t[12].len > 0ULL) {
      i = 0ULL;
      while (i < plen) {
        u64 rc = brep_vkalg_bi_mul(arena, &acc[i], &t[12], &t[13]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkalg_bi_add_sub(arena, &nxt[i], &t[13], 1ULL, &t[14]);
        if (rc != BREP_OK) return rc;
        brep_vkalg_copy_num(&nxt[i], &t[14]);
        i = i + 1ULL;
      }
    }
    u64 rc = brep_vkalg_bi_add_sub(arena, &nxt[0], &y[k], 0ULL, &t[14]);
    if (rc != BREP_OK) return rc;
    brep_vkalg_copy_num(&nxt[0], &t[14]);
    plen = plen + 1ULL;
    i = 0ULL;
    while (i < plen) {
      brep_vkalg_copy_num(&acc[i], &nxt[i]);
      i = i + 1ULL;
    }
  }
  while (plen > 0ULL && acc[plen - 1ULL].len == 0ULL) {
    plen = plen - 1ULL;
  }
  u64 i = 0ULL;
  while (i < plen) {
    brep_vkalg_copy_num(&out_p->c[i], &acc[i]);
    i = i + 1ULL;
  }
  out_p->len = plen;
  return BREP_OK;
}

/* 20. Exact bivariate Sylvester resultant Res_v(F, G) in Z[u] via Bareiss + Newton interp. */
u64 brep_vkalg_poly2_resultant_v(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                                 const BrepVkAlgPoly2 *g, BrepVkAlgPoly1 *out_res,
                                 BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)g == 0ULL ||
      (u64)out_res == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN ||
      scr->rats_cap < BREP_VKALG_SCR_RATS_MIN) return BREP_ERR_CAPACITY;
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN || f->len_v > BREP_VKALG_MAX_BIV_LEN ||
      g->len_u > BREP_VKALG_MAX_BIV_LEN || g->len_v > BREP_VKALG_MAX_BIV_LEN ||
      f->len_u > f->stride_u || g->len_u > g->stride_u) return BREP_ERR_CERT_FAIL;
  if (f->len_v == 0ULL || f->len_u == 0ULL || g->len_v == 0ULL || g->len_u == 0ULL) {
    out_res->len = 0ULL;
    return BREP_OK;
  }
  u64 dv1 = f->len_v - 1ULL;
  u64 dv2 = g->len_v - 1ULL;
  u64 n = dv1 + dv2;
  if (n == 0ULL) {
    if (out_res->cap < 1ULL) return BREP_ERR_CAPACITY;
    u64 base = arena->len;
    if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
    arena->limbs[base] = 1ULL;
    arena->len = base + 1ULL;
    out_res->c[0].off = base; out_res->c[0].len = 1ULL;
    out_res->c[0].neg = 0ULL; out_res->c[0].pad = 0ULL;
    out_res->len = 1ULL;
    return BREP_OK;
  }
  u64 du1 = f->len_u - 1ULL;
  u64 du2 = g->len_u - 1ULL;
  u64 deg_bound = du1 * dv2 + du2 * dv1;
  if (n > BREP_VKALG_MAX_SYLV_N || deg_bound > BREP_VKALG_MAX_DEG) return BREP_ERR_CAPACITY;
  BrepVkAlgNum *mat = &scr->poly_nums[462];
  BrepVkAlgPoly1 *fm = &scr->polys[14];
  BrepVkAlgPoly1 *gm = &scr->polys[15];
  fm->c = &scr->poly_nums[1038]; fm->cap = BREP_VKALG_MAX_POLY1_LEN; fm->len = 0ULL; fm->pad = 0ULL;
  gm->c = &scr->poly_nums[1071]; gm->cap = BREP_VKALG_MAX_POLY1_LEN; gm->len = 0ULL; gm->pad = 0ULL;
  BrepVkAlgNum *y = &scr->poly_nums[1170];
  BrepVkAlgRat *um = &scr->rats[1];
  u64 base1 = arena->len;
  if (1ULL > arena->cap - base1) return BREP_ERR_CAPACITY;
  arena->limbs[base1] = 1ULL;
  arena->len = base1 + 1ULL;
  um->den.off = base1; um->den.len = 1ULL; um->den.neg = 0ULL; um->den.pad = 0ULL;
  u64 m = 0ULL;
  while (m <= deg_bound) {
    if (m == 0ULL) {
      um->num.off = base1; um->num.len = 0ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    } else {
      u64 bm = arena->len;
      if (1ULL > arena->cap - bm) return BREP_ERR_CAPACITY;
      arena->limbs[bm] = m;
      arena->len = bm + 1ULL;
      um->num.off = bm; um->num.len = 1ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    }
    u64 rc = brep_vkalg_poly2_eval_u_rat(arena, f, um, fm, scr);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_poly2_eval_u_rat(arena, g, um, gm, scr);
    if (rc != BREP_OK) return rc;
    u64 idx = 0ULL;
    while (idx < n * n) {
      mat[idx].off = base1; mat[idx].len = 0ULL; mat[idx].neg = 0ULL; mat[idx].pad = 0ULL;
      idx = idx + 1ULL;
    }
    u64 r = 0ULL;
    while (r < dv2) {
      u64 j = 0ULL;
      while (j <= dv1) {
        u64 col = r + dv1 - j;
        if (j < fm->len) brep_vkalg_copy_num(&mat[r * n + col], &fm->c[j]);
        j = j + 1ULL;
      }
      r = r + 1ULL;
    }
    r = 0ULL;
    while (r < dv1) {
      u64 j = 0ULL;
      while (j <= dv2) {
        u64 col = r + dv2 - j;
        if (j < gm->len) brep_vkalg_copy_num(&mat[(dv2 + r) * n + col], &gm->c[j]);
        j = j + 1ULL;
      }
      r = r + 1ULL;
    }
    rc = brep_vkalg_mat_det_bareiss(arena, mat, n, &y[m]);
    if (rc != BREP_OK) return rc;
    m = m + 1ULL;
  }
  return brep_vkalg_newton_interp(arena, y, deg_bound, 0ULL, out_res, scr);
}

/* 21a0. Internal helper: sample L(u)-monic square-free slices; stores d_max/x0 in scr->bivs[1]. */
u64 brep_vkalg_poly2_vsf_sample(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                                const BrepVkAlgPoly1 *lc_v, u64 deg_h, BrepVkAlgScratch *scr) {
  BrepVkAlgPoly1 *pv = &scr->polys[19];
  BrepVkAlgPoly1 *sfv = &scr->polys[20];
  pv->c = &scr->poly_nums[2588];  pv->cap = BREP_VKALG_MAX_POLY1_LEN;  pv->len = 0ULL;
  sfv->c = &scr->poly_nums[2621]; sfv->cap = BREP_VKALG_MAX_POLY1_LEN; sfv->len = 0ULL;
  BrepVkAlgNum *samp = &scr->poly_nums[1541];
  BrepVkAlgRat *um = &scr->rats[1];
  u64 base1 = arena->len;
  if (1ULL > arena->cap - base1) return BREP_ERR_CAPACITY;
  arena->limbs[base1] = 1ULL;
  arena->len = base1 + 1ULL;
  um->den.off = base1; um->den.len = 1ULL; um->den.neg = 0ULL; um->den.pad = 0ULL;
  u64 d_max = 0ULL;
  u64 probes = 0ULL;
  u64 probe_m = 0ULL;
  u64 want_probes = deg_h + 4ULL;
  while (probes < want_probes && probe_m < 128ULL) {
    if (probe_m == 0ULL) {
      um->num.off = base1; um->num.len = 0ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    } else {
      u64 bm = arena->len;
      if (1ULL > arena->cap - bm) return BREP_ERR_CAPACITY;
      arena->limbs[bm] = probe_m; arena->len = bm + 1ULL;
      um->num.off = bm; um->num.len = 1ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    }
    i64 lcs = 0LL;
    u64 rc = brep_vkalg_poly1_eval_rat_sgn(arena, lc_v, um, &lcs);
    if (rc != BREP_OK) return rc;
    if (lcs != 0LL) {
      rc = brep_vkalg_poly2_eval_u_rat(arena, f, um, pv, scr);
      if (rc != BREP_OK) return rc;
      rc = brep_vkalg_poly1_squarefree(arena, pv, sfv, scr);
      if (rc != BREP_OK) return rc;
      if (sfv->len > d_max) d_max = sfv->len;
      probes = probes + 1ULL;
    }
    probe_m = probe_m + 1ULL;
  }
  if (d_max < 2ULL || d_max > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CERT_FAIL;
  u64 x0 = 0ULL;
  u64 run = 0ULL;
  u64 m = 0ULL;
  BrepVkAlgNum *t = arena->tmp;
  while (run <= deg_h && m < 256ULL) {
    if (m == 0ULL) {
      um->num.off = base1; um->num.len = 0ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    } else {
      u64 bm = arena->len;
      if (1ULL > arena->cap - bm) return BREP_ERR_CAPACITY;
      arena->limbs[bm] = m; arena->len = bm + 1ULL;
      um->num.off = bm; um->num.len = 1ULL; um->num.neg = 0ULL; um->num.pad = 0ULL;
    }
    u64 rc = brep_vkalg_poly2_eval_u_rat(arena, f, um, pv, scr);
    if (rc != BREP_OK) return rc;
    u64 ok_pt = 0ULL;
    if (pv->len == f->len_v) {
      rc = brep_vkalg_poly1_squarefree(arena, pv, sfv, scr);
      if (rc != BREP_OK) return rc;
      if (sfv->len == d_max) ok_pt = 1ULL;
    }
    if (ok_pt == 1ULL) {
      if (run == 0ULL) x0 = m;
      rc = brep_vkalg_bi_div_exact(arena, &pv->c[f->len_v - 1ULL],
                                   &sfv->c[d_max - 1ULL], &t[12]);
      if (rc != BREP_OK) return rc;
      u64 j = 0ULL;
      while (j < d_max) {
        rc = brep_vkalg_bi_mul(arena, &sfv->c[j], &t[12], &samp[j * 13ULL + run]);
        if (rc != BREP_OK) return rc;
        j = j + 1ULL;
      }
      run = run + 1ULL;
    } else {
      run = 0ULL;
    }
    m = m + 1ULL;
  }
  if (run <= deg_h) return BREP_ERR_BUDGET;
  scr->bivs[1].len_v = d_max;
  scr->bivs[1].len_u = x0;
  return BREP_OK;
}

/* 21a1. Internal helper: Newton-interpolate sampled v-slices into scr->bivs[1]. */
u64 brep_vkalg_poly2_vsf_interp(BrepVkAlgArena *arena, u64 deg_h, u64 x0, BrepVkAlgScratch *scr) {
  BrepVkAlgPoly2 *h = &scr->bivs[1];
  u64 d_max = h->len_v;
  h->c = &scr->poly_nums[1372];
  h->stride_u = BREP_VKALG_MAX_BIV_LEN;
  BrepVkAlgPoly1 *pv = &scr->polys[19];
  pv->c = &scr->poly_nums[2588]; pv->cap = BREP_VKALG_MAX_POLY1_LEN; pv->len = 0ULL;
  BrepVkAlgNum *samp = &scr->poly_nums[1541];
  BrepVkAlgNum *y_row = &scr->poly_nums[1170];
  u64 z0 = arena->len;
  u64 j = 0ULL;
  u64 h_max_u = 0ULL;
  while (j < d_max) {
    u64 k = 0ULL;
    while (k <= deg_h) { brep_vkalg_copy_num(&y_row[k], &samp[j * 13ULL + k]); k = k + 1ULL; }
    u64 rc = brep_vkalg_newton_interp(arena, y_row, deg_h, x0, pv, scr);
    if (rc != BREP_OK) return rc;
    if (pv->len > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CAPACITY;
    if (pv->len > h_max_u) h_max_u = pv->len;
    k = 0ULL;
    while (k < BREP_VKALG_MAX_BIV_LEN) {
      if (k < pv->len) brep_vkalg_copy_num(&h->c[j * BREP_VKALG_MAX_BIV_LEN + k], &pv->c[k]);
      else {
        h->c[j * BREP_VKALG_MAX_BIV_LEN + k].off = z0;
        h->c[j * BREP_VKALG_MAX_BIV_LEN + k].len = 0ULL;
        h->c[j * BREP_VKALG_MAX_BIV_LEN + k].neg = 0ULL;
        h->c[j * BREP_VKALG_MAX_BIV_LEN + k].pad = 0ULL;
      }
      k = k + 1ULL;
    }
    j = j + 1ULL;
  }
  h->len_u = h_max_u;
  return BREP_OK;
}

/* 21a2. Internal helper: strip u-content from scr->bivs[1] into out_sf. */
u64 brep_vkalg_poly2_vsf_ucontent(BrepVkAlgArena *arena, BrepVkAlgPoly2 *out_sf,
                                  BrepVkAlgScratch *scr) {
  BrepVkAlgPoly2 *h = &scr->bivs[1];
  u64 d_max = h->len_v;
  u64 h_max_u = h->len_u;
  BrepVkAlgPoly1 *pv = &scr->polys[19];
  BrepVkAlgPoly1 *sfv = &scr->polys[20];
  BrepVkAlgPoly1 *ucont = &scr->polys[21];
  pv->c = &scr->poly_nums[2588];    pv->cap = BREP_VKALG_MAX_POLY1_LEN;    pv->len = 0ULL;
  sfv->c = &scr->poly_nums[2621];   sfv->cap = BREP_VKALG_MAX_POLY1_LEN;   sfv->len = 0ULL;
  ucont->c = &scr->poly_nums[2654]; ucont->cap = BREP_VKALG_MAX_POLY1_LEN; ucont->len = 0ULL;
  u64 j = 0ULL;
  while (j < d_max) {
    u64 rl = h_max_u;
    while (rl > 0ULL && h->c[j * BREP_VKALG_MAX_BIV_LEN + rl - 1ULL].len == 0ULL) rl = rl - 1ULL;
    if (rl > 0ULL) {
      u64 k = 0ULL;
      while (k < rl) {
        brep_vkalg_copy_num(&pv->c[k], &h->c[j * BREP_VKALG_MAX_BIV_LEN + k]);
        k = k + 1ULL;
      }
      pv->len = rl;
      if (ucont->len == 0ULL) {
        u64 rc = brep_vkalg_poly1_prim_part(arena, pv, ucont);
        if (rc != BREP_OK) return rc;
      } else {
        u64 rc = brep_vkalg_poly1_gcd_prs(arena, ucont, pv, sfv, scr);
        if (rc != BREP_OK) return rc;
        k = 0ULL;
        while (k < sfv->len) { brep_vkalg_copy_num(&ucont->c[k], &sfv->c[k]); k = k + 1ULL; }
        ucont->len = sfv->len;
      }
    }
    j = j + 1ULL;
  }
  u64 z0 = arena->len;
  u64 out_max_u = 0ULL;
  j = 0ULL;
  while (j < d_max) {
    u64 rl = h_max_u;
    while (rl > 0ULL && h->c[j * BREP_VKALG_MAX_BIV_LEN + rl - 1ULL].len == 0ULL) rl = rl - 1ULL;
    if (rl == 0ULL) {
      sfv->len = 0ULL;
    } else {
      u64 k = 0ULL;
      while (k < rl) {
        brep_vkalg_copy_num(&pv->c[k], &h->c[j * BREP_VKALG_MAX_BIV_LEN + k]);
        k = k + 1ULL;
      }
      pv->len = rl;
      u64 rc = brep_vkalg_poly1_div_exact(arena, pv, ucont, sfv, scr);
      if (rc != BREP_OK) return rc;
    }
    if (sfv->len > out_sf->stride_u) return BREP_ERR_CAPACITY;
    if (sfv->len > out_max_u) out_max_u = sfv->len;
    u64 k = 0ULL;
    while (k < out_sf->stride_u) {
      if (k < sfv->len) brep_vkalg_copy_num(&out_sf->c[j * out_sf->stride_u + k], &sfv->c[k]);
      else {
        out_sf->c[j * out_sf->stride_u + k].off = z0;
        out_sf->c[j * out_sf->stride_u + k].len = 0ULL;
        out_sf->c[j * out_sf->stride_u + k].neg = 0ULL;
        out_sf->c[j * out_sf->stride_u + k].pad = 0ULL;
      }
      k = k + 1ULL;
    }
    j = j + 1ULL;
  }
  out_sf->len_u = out_max_u;
  out_sf->len_v = d_max;
  return BREP_OK;
}

/* 21a. Internal helper: automatic v-squarefree stripping of F(u,v) in Z[u,v]. */
u64 brep_vkalg_poly2_v_squarefree(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                                  BrepVkAlgPoly2 *out_sf, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)out_sf == 0ULL || (u64)scr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN || f->len_v > BREP_VKALG_MAX_BIV_LEN ||
      f->len_u > f->stride_u || out_sf->stride_u > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CERT_FAIL;
  }
  if (f->len_v == 0ULL || f->len_u == 0ULL) {
    out_sf->len_u = 0ULL; out_sf->len_v = 0ULL;
    return BREP_OK;
  }
  if (f->len_v <= 2ULL) {
    if (f->len_u > out_sf->stride_u) return BREP_ERR_CAPACITY;
    u64 j = 0ULL;
    while (j < f->len_v) {
      u64 i = 0ULL;
      while (i < f->len_u) {
        brep_vkalg_copy_num(&out_sf->c[j * out_sf->stride_u + i], &f->c[j * f->stride_u + i]);
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
    out_sf->len_u = f->len_u; out_sf->len_v = f->len_v;
    return BREP_OK;
  }
  BrepVkAlgPoly2 *dfv = &scr->bivs[0];
  dfv->c = &scr->poly_nums[1203]; dfv->len_u = 0ULL; dfv->len_v = 0ULL;
  dfv->stride_u = BREP_VKALG_MAX_BIV_LEN;
  u64 rc = brep_vkalg_poly2_deriv_uv(arena, f, 1ULL, dfv);
  if (rc != BREP_OK) return rc;
  BrepVkAlgPoly1 *disc = &scr->polys[18];
  disc->c = &scr->poly_nums[2555]; disc->cap = BREP_VKALG_MAX_POLY1_LEN; disc->len = 0ULL;
  rc = brep_vkalg_poly2_resultant_v(arena, f, dfv, disc, scr);
  if (rc != BREP_OK) return rc;
  if (disc->len > 0ULL) {
    if (f->len_u > out_sf->stride_u) return BREP_ERR_CAPACITY;
    u64 j = 0ULL;
    while (j < f->len_v) {
      u64 i = 0ULL;
      while (i < f->len_u) {
        brep_vkalg_copy_num(&out_sf->c[j * out_sf->stride_u + i], &f->c[j * f->stride_u + i]);
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
    out_sf->len_u = f->len_u; out_sf->len_v = f->len_v;
    return BREP_OK;
  }
  BrepVkAlgPoly1 *lc_v = &scr->polys[18];
  rc = brep_vkalg_poly2_lc_v(f, lc_v);
  if (rc != BREP_OK) return rc;
  if (lc_v->len == 0ULL) return BREP_ERR_DEGENERATE;
  u64 deg_h = (lc_v->len - 1ULL) + (f->len_u - 1ULL);
  if (deg_h > BREP_VKALG_MAX_BIV_DEG) return BREP_ERR_CAPACITY;
  rc = brep_vkalg_poly2_vsf_sample(arena, f, lc_v, deg_h, scr);
  if (rc != BREP_OK) return rc;
  u64 x0 = scr->bivs[1].len_u;
  rc = brep_vkalg_poly2_vsf_interp(arena, deg_h, x0, scr);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly2_vsf_ucontent(arena, out_sf, scr);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly2_deriv_uv(arena, out_sf, 1ULL, dfv);
  if (rc != BREP_OK) return rc;
  BrepVkAlgPoly1 *pv = &scr->polys[19];
  pv->c = &scr->poly_nums[2588]; pv->cap = BREP_VKALG_MAX_POLY1_LEN; pv->len = 0ULL;
  rc = brep_vkalg_poly2_resultant_v(arena, out_sf, dfv, pv, scr);
  if (rc != BREP_OK) return rc;
  if (pv->len == 0ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 21. Exact v-discriminant Disc_v(F) = Res_v(F_sf, dF_sf/dv) after automatic v-squarefree. */
u64 brep_vkalg_poly2_disc_v(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                            BrepVkAlgPoly1 *out_disc, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)out_disc == 0ULL || (u64)scr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->bivs_cap < BREP_VKALG_SCR_BIVS_MIN) {
    return BREP_ERR_CAPACITY;
  }
  BrepVkAlgPoly2 *fsf = &scr->bivs[3];
  BrepVkAlgPoly2 *dfv = &scr->bivs[4];
  fsf->c = &scr->poly_nums[1710]; fsf->len_u = 0ULL; fsf->len_v = 0ULL;
  fsf->stride_u = BREP_VKALG_MAX_BIV_LEN;
  dfv->c = &scr->poly_nums[1879]; dfv->len_u = 0ULL; dfv->len_v = 0ULL;
  dfv->stride_u = BREP_VKALG_MAX_BIV_LEN;
  u64 rc = brep_vkalg_poly2_v_squarefree(arena, f, fsf, scr);
  if (rc != BREP_OK) return rc;
  if (fsf->len_v <= 1ULL) {
    out_disc->len = 0ULL;
    return BREP_OK;
  }
  rc = brep_vkalg_poly2_deriv_uv(arena, fsf, 1ULL, dfv);
  if (rc != BREP_OK) return rc;
  return brep_vkalg_poly2_resultant_v(arena, fsf, dfv, out_disc, scr);
}

/* 22a. Internal helper: check whether P(v) has 0 roots on forbidden side of v_cut. */
u64 brep_vkalg_check_fiber_side(BrepVkAlgArena *arena, const BrepVkAlgPoly1 *pv,
                                const BrepVkAlgRat *v_cut, u64 side_mode,
                                u64 *ok_out, BrepVkAlgScratch *scr) {
  if (pv->len <= 1ULL) {
    *ok_out = 1ULL;
    return BREP_OK;
  }
  BrepVkAlgNum *t = arena->tmp;
  t[12].off = 0ULL; t[12].len = 0ULL; t[12].neg = 0ULL; t[12].pad = 0ULL;
  u64 k = 0ULL;
  while (k < pv->len) {
    i64 c = brep_vkalg_bi_cmp_mag(arena->limbs, pv->c[k].off, pv->c[k].len, t[12].off, t[12].len);
    if (c > 0LL) {
      t[12].off = pv->c[k].off; t[12].len = pv->c[k].len; t[12].neg = 0ULL; t[12].pad = 0ULL;
    }
    k = k + 1ULL;
  }
  t[13].off = v_cut->num.off; t[13].len = v_cut->num.len; t[13].neg = 0ULL; t[13].pad = 0ULL;
  u64 rc = brep_vkalg_bi_add_sub(arena, &t[12], &t[13], 0ULL, &t[14]);
  if (rc != BREP_OK) return rc;
  u64 base = arena->len;
  if (1ULL > arena->cap - base) return BREP_ERR_CAPACITY;
  arena->limbs[base] = 2ULL;
  arena->len = base + 1ULL;
  t[13].off = base; t[13].len = 1ULL; t[13].neg = 0ULL; t[13].pad = 0ULL;
  BrepVkAlgRat *bnd = &scr->rats[14];
  rc = brep_vkalg_bi_add_sub(arena, &t[14], &t[13], 0ULL, &bnd->num);
  if (rc != BREP_OK) return rc;
  u64 b1 = arena->len;
  if (1ULL > arena->cap - b1) return BREP_ERR_CAPACITY;
  arena->limbs[b1] = 1ULL;
  arena->len = b1 + 1ULL;
  bnd->den.off = b1; bnd->den.len = 1ULL; bnd->den.neg = 0ULL; bnd->den.pad = 0ULL;
  i64 s_cut = 0LL;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, pv, v_cut, &s_cut);
  if (rc != BREP_OK) return rc;
  u64 cnt = 0ULL;
  if (side_mode <= 1ULL) {
    bnd->num.neg = 1ULL;
    rc = brep_vkalg_poly1_sturm_count(arena, pv, bnd, v_cut, &cnt, scr);
    if (rc != BREP_OK) return rc;
    if (side_mode == 1ULL && s_cut == 0LL && cnt > 0ULL) cnt = cnt - 1ULL;
  } else {
    bnd->num.neg = 0ULL;
    rc = brep_vkalg_poly1_sturm_count(arena, pv, v_cut, bnd, &cnt, scr);
    if (rc != BREP_OK) return rc;
    if (side_mode == 2ULL && s_cut == 0LL) cnt = cnt + 1ULL;
  }
  *ok_out = (cnt == 0ULL) ? 1ULL : 0ULL;
  return BREP_OK;
}

/* 22b. Internal helper: verify midpoint + endpoint fibers lie in A*u + B*v + C >= 0 (B != 0). */
u64 brep_vkalg_cert_curve_fibers(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *fsf,
                                 const BrepVkAlgCurveSeg *seg, const BrepVkAlgLinHalf *lin,
                                 u64 *cert_out, BrepVkAlgScratch *scr) {
  BrepVkAlgNum *t = arena->tmp;
  BrepVkAlgRat *umid = &scr->rats[10];
  u64 rc = brep_vkalg_bi_mul(arena, &seg->u0.num, &seg->u1.den, &t[12]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_mul(arena, &seg->u1.num, &seg->u0.den, &t[13]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_add_sub(arena, &t[12], &t[13], 0ULL, &umid->num);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_mul(arena, &seg->u0.den, &seg->u1.den, &t[14]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_add_sub(arena, &t[14], &t[14], 0ULL, &umid->den);
  if (rc != BREP_OK) return rc;
  BrepVkAlgPoly1 *pfib = &scr->polys[23];
  pfib->c = &scr->poly_nums[2720]; pfib->cap = BREP_VKALG_MAX_POLY1_LEN; pfib->len = 0ULL;
  BrepVkAlgRat *vcut = &scr->rats[11];
  u64 b_neg = lin->b.neg;
  u64 fi = 0ULL;
  while (fi < 3ULL) {
    const BrepVkAlgRat *uq = (fi == 0ULL) ? umid : ((fi == 1ULL) ? &seg->u0 : &seg->u1);
    rc = brep_vkalg_poly2_eval_u_rat(arena, fsf, uq, pfib, scr);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lin->a, &uq->num, &t[12]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lin->c, &uq->den, &t[13]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &t[12], &t[13], 0ULL, &vcut->num);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lin->b, &uq->den, &vcut->den);
    if (rc != BREP_OK) return rc;
    if (b_neg == 1ULL) {
      vcut->den.neg = 0ULL;
    } else {
      if (vcut->num.len > 0ULL) vcut->num.neg = vcut->num.neg ^ 1ULL;
    }
    u64 mode = (b_neg == 0ULL) ? ((fi == 0ULL) ? 0ULL : 1ULL) : ((fi == 0ULL) ? 2ULL : 3ULL);
    u64 side_ok = 0ULL;
    rc = brep_vkalg_check_fiber_side(arena, pfib, vcut, mode, &side_ok, scr);
    if (rc != BREP_OK) return rc;
    if (side_ok == 0ULL) return BREP_OK;
    fi = fi + 1ULL;
  }
  *cert_out = 1ULL;
  return BREP_OK;
}

/* 22. Exact curve-in-halfspace certifier (replaces brep_cert_live_alg.inc, ZERO doubles!). */
u64 brep_vkalg_cert_curve_in_halfspace(BrepVkAlgArena *arena, const BrepVkAlgCurveSeg *seg,
                                       const BrepVkAlgLinHalf *lin, u64 *cert_out,
                                       BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)seg == 0ULL || (u64)lin == 0ULL ||
      (u64)cert_out == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN ||
      scr->bivs_cap < BREP_VKALG_SCR_BIVS_MIN || scr->rats_cap < BREP_VKALG_SCR_RATS_MIN)
    return BREP_ERR_CAPACITY;
  *cert_out = 0ULL;
  i64 u_cmp = 0LL;
  u64 rc = brep_vkalg_rat_cmp(arena, &seg->u0, &seg->u1, &u_cmp);
  if (rc != BREP_OK) return rc;
  if (u_cmp >= 0LL) return BREP_ERR_DEGENERATE;
  if (lin->a.len == 0ULL && lin->b.len == 0ULL) return BREP_ERR_DEGENERATE;
  BrepVkAlgPoly2 *fsf = &scr->bivs[5];
  fsf->c = &scr->poly_nums[2048]; fsf->len_u = 0ULL; fsf->len_v = 0ULL;
  fsf->stride_u = BREP_VKALG_MAX_BIV_LEN;
  rc = brep_vkalg_poly2_v_squarefree(arena, &seg->curve, fsf, scr);
  if (rc != BREP_OK) return rc;
  if (fsf->len_v < 2ULL) return BREP_OK;
  BrepVkAlgPoly1 *lcv = &scr->polys[22];
  lcv->c = &scr->poly_nums[2687]; lcv->cap = BREP_VKALG_MAX_POLY1_LEN; lcv->len = 0ULL;
  i64 s_lc0 = 0LL;
  u64 pole_cnt = 0ULL;
  u64 lci = 0ULL;
  while (lci < 2ULL) {
    const BrepVkAlgPoly2 *lcp = (lci == 0ULL) ? &seg->curve : fsf;
    rc = brep_vkalg_poly2_lc_v(lcp, lcv); if (rc != BREP_OK) return rc;
    if (lcv->len == 0ULL) return BREP_OK;
    s_lc0 = 0LL;
    rc = brep_vkalg_poly1_eval_rat_sgn(arena, lcv, &seg->u0, &s_lc0); if (rc != BREP_OK) return rc;
    if (s_lc0 == 0LL) return BREP_OK;
    pole_cnt = 0ULL;
    rc = brep_vkalg_poly1_sturm_count(arena, lcv, &seg->u0, &seg->u1, &pole_cnt, scr);
    if (rc != BREP_OK) return rc;
    if (pole_cnt > 0ULL) return BREP_OK;
    lci = lci + 1ULL;
  }
  BrepVkAlgNum *t = arena->tmp;
  if (lin->b.len == 0ULL) {
    rc = brep_vkalg_bi_mul(arena, &lin->a, &seg->u0.num, &t[12]); if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lin->c, &seg->u0.den, &t[13]); if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &t[12], &t[13], 0ULL, &t[14]); if (rc != BREP_OK) return rc;
    if (t[14].len > 0ULL && t[14].neg == 1ULL) return BREP_OK;
    rc = brep_vkalg_bi_mul(arena, &lin->a, &seg->u1.num, &t[12]); if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &lin->c, &seg->u1.den, &t[13]); if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &t[12], &t[13], 0ULL, &t[14]); if (rc != BREP_OK) return rc;
    if (t[14].len > 0ULL && t[14].neg == 1ULL) return BREP_OK;
    *cert_out = 1ULL; return BREP_OK;
  }
  BrepVkAlgPoly2 *lin_p = &scr->bivs[6];
  lin_p->c = &scr->poly_nums[2217]; lin_p->len_u = 2ULL; lin_p->len_v = 2ULL;
  lin_p->stride_u = 2ULL;
  u64 z0 = arena->len;
  brep_vkalg_copy_num(&lin_p->c[0], &lin->c);
  brep_vkalg_copy_num(&lin_p->c[1], &lin->a);
  brep_vkalg_copy_num(&lin_p->c[2], &lin->b);
  lin_p->c[3].off = z0; lin_p->c[3].len = 0ULL; lin_p->c[3].neg = 0ULL; lin_p->c[3].pad = 0ULL;
  if (lin->a.len == 0ULL) {
    lin_p->len_u = 1ULL; lin_p->stride_u = 1ULL; brep_vkalg_copy_num(&lin_p->c[1], &lin->b);
  }
  BrepVkAlgPoly1 *r_res = &scr->polys[22];
  rc = brep_vkalg_poly2_resultant_v(arena, fsf, lin_p, r_res, scr); if (rc != BREP_OK) return rc;
  if (r_res->len == 0ULL) return BREP_OK;
  u64 r_cnt = 0ULL;
  rc = brep_vkalg_poly1_sturm_count(arena, r_res, &seg->u0, &seg->u1, &r_cnt, scr);
  if (rc != BREP_OK) return rc;
  i64 s_ru1 = 0LL;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, r_res, &seg->u1, &s_ru1);
  if (rc != BREP_OK) return rc;
  if (s_ru1 == 0LL && r_cnt > 0ULL) r_cnt = r_cnt - 1ULL;
  if (r_cnt > 0ULL) return BREP_OK;
  if (fsf->len_v >= 3ULL) {
    BrepVkAlgPoly2 *dfv = &scr->bivs[6];
    dfv->c = &scr->poly_nums[2217]; dfv->len_u = 0ULL; dfv->len_v = 0ULL;
    dfv->stride_u = BREP_VKALG_MAX_BIV_LEN;
    rc = brep_vkalg_poly2_deriv_uv(arena, fsf, 1ULL, dfv); if (rc != BREP_OK) return rc;
    rc = brep_vkalg_poly2_resultant_v(arena, fsf, dfv, r_res, scr); if (rc != BREP_OK) return rc;
    if (r_res->len == 0ULL) return BREP_OK;
    r_cnt = 0ULL;
    rc = brep_vkalg_poly1_sturm_count(arena, r_res, &seg->u0, &seg->u1, &r_cnt, scr);
    if (rc != BREP_OK) return rc;
    s_ru1 = 0LL;
    rc = brep_vkalg_poly1_eval_rat_sgn(arena, r_res, &seg->u1, &s_ru1);
    if (rc != BREP_OK) return rc;
    if (s_ru1 == 0LL && r_cnt > 0ULL) r_cnt = r_cnt - 1ULL;
    if (r_cnt > 0ULL) return BREP_OK;
  }
  return brep_vkalg_cert_curve_fibers(arena, fsf, seg, lin, cert_out, scr);
}

/* 23. Exact algebraic curve disjointness certifier on (u_lo, u_hi) (replaces alg_cross.inc). */
u64 brep_vkalg_check_alg_curves_disjoint(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                                         const BrepVkAlgPoly2 *g, const BrepVkAlgRatRange *range_u,
                                         u64 *disjoint_out, BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)f == 0ULL || (u64)g == 0ULL ||
      (u64)range_u == 0ULL || (u64)disjoint_out == 0ULL || (u64)scr == 0ULL)
    return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN ||
      scr->bivs_cap < BREP_VKALG_SCR_BIVS_MIN) return BREP_ERR_CAPACITY;
  *disjoint_out = 0ULL;
  i64 u_cmp = 0LL;
  u64 rc = brep_vkalg_rat_cmp(arena, &range_u->u_lo, &range_u->u_hi, &u_cmp);
  if (rc != BREP_OK) return rc;
  if (u_cmp >= 0LL) return BREP_ERR_DEGENERATE;
  BrepVkAlgPoly2 *fsf = &scr->bivs[5]; BrepVkAlgPoly2 *gsf = &scr->bivs[6];
  fsf->c = &scr->poly_nums[2048]; fsf->len_u = 0ULL; fsf->len_v = 0ULL;
  fsf->stride_u = BREP_VKALG_MAX_BIV_LEN;
  gsf->c = &scr->poly_nums[2217]; gsf->len_u = 0ULL; gsf->len_v = 0ULL;
  gsf->stride_u = BREP_VKALG_MAX_BIV_LEN;
  rc = brep_vkalg_poly2_v_squarefree(arena, f, fsf, scr); if (rc != BREP_OK) return rc;
  rc = brep_vkalg_poly2_v_squarefree(arena, g, gsf, scr); if (rc != BREP_OK) return rc;
  if (fsf->len_v < 2ULL || gsf->len_v < 2ULL) return BREP_OK;
  BrepVkAlgPoly1 *pv = &scr->polys[19]; BrepVkAlgPoly1 *sfv = &scr->polys[20];
  BrepVkAlgPoly1 *ucont = &scr->polys[21];
  pv->c = &scr->poly_nums[2588];    pv->cap = BREP_VKALG_MAX_POLY1_LEN;    pv->len = 0ULL;
  sfv->c = &scr->poly_nums[2621];   sfv->cap = BREP_VKALG_MAX_POLY1_LEN;   sfv->len = 0ULL;
  ucont->c = &scr->poly_nums[2654]; ucont->cap = BREP_VKALG_MAX_POLY1_LEN; ucont->len = 0ULL;
  u64 cnt = 0ULL; i64 s_hi = 0LL; u64 side = 0ULL;
  while (side < 2ULL) {
    const BrepVkAlgPoly2 *cur = (side == 0ULL) ? f : g;
    ucont->len = 0ULL; u64 j = 0ULL;
    while (j < cur->len_v) {
      u64 rl = cur->len_u;
      while (rl > 0ULL && cur->c[j * cur->stride_u + rl - 1ULL].len == 0ULL) rl = rl - 1ULL;
      if (rl > 0ULL) {
        u64 k = 0ULL;
        while (k < rl) {
          brep_vkalg_copy_num(&pv->c[k], &cur->c[j * cur->stride_u + k]); k = k + 1ULL;
        }
        pv->len = rl;
        if (ucont->len == 0ULL) {
          rc = brep_vkalg_poly1_prim_part(arena, pv, ucont); if (rc != BREP_OK) return rc;
        } else {
          rc = brep_vkalg_poly1_gcd_prs(arena, ucont, pv, sfv, scr); if (rc != BREP_OK) return rc;
          k = 0ULL;
          while (k < sfv->len) { brep_vkalg_copy_num(&ucont->c[k], &sfv->c[k]); k = k + 1ULL; }
          ucont->len = sfv->len;
        }
      }
      j = j + 1ULL;
    }
    if (ucont->len > 1ULL) {
      cnt = 0ULL;
      rc = brep_vkalg_poly1_sturm_count(arena, ucont, &range_u->u_lo, &range_u->u_hi, &cnt, scr);
      if (rc != BREP_OK) return rc;
      s_hi = 0LL;
      rc = brep_vkalg_poly1_eval_rat_sgn(arena, ucont, &range_u->u_hi, &s_hi);
      if (rc != BREP_OK) return rc;
      if (s_hi == 0LL && cnt > 0ULL) cnt = cnt - 1ULL;
      if (cnt > 0ULL) return BREP_OK;
    }
    side = side + 1ULL;
  }
  BrepVkAlgPoly1 *r_res = &scr->polys[22];
  r_res->c = &scr->poly_nums[2687]; r_res->cap = BREP_VKALG_MAX_POLY1_LEN; r_res->len = 0ULL;
  rc = brep_vkalg_poly2_resultant_v(arena, fsf, gsf, r_res, scr); if (rc != BREP_OK) return rc;
  if (r_res->len == 0ULL) return BREP_OK;
  cnt = 0ULL;
  rc = brep_vkalg_poly1_sturm_count(arena, r_res, &range_u->u_lo, &range_u->u_hi, &cnt, scr);
  if (rc != BREP_OK) return rc;
  s_hi = 0LL;
  rc = brep_vkalg_poly1_eval_rat_sgn(arena, r_res, &range_u->u_hi, &s_hi);
  if (rc != BREP_OK) return rc;
  if (s_hi == 0LL && cnt > 0ULL) cnt = cnt - 1ULL;
  if (cnt == 0ULL) *disjoint_out = 1ULL;
  return BREP_OK;
}

/* === Layer 4: Exact Cyclotomic Q(cos 2pi/n) Minimal Polynomial & Polar Frame === */

/* 24a. Internal helper: build raw monic Chebyshev cyclotomic polynomial F_d(x) for 3 <= d <= 32. */
u64 brep_vkalg_build_cyclo_raw(BrepVkAlgArena *arena, u64 d, BrepVkAlgPoly1 *out_f,
                               BrepVkAlgScratch *scr) {
  BrepVkAlgPoly1 *s_prev = &scr->polys[24];
  BrepVkAlgPoly1 *s_cur = &scr->polys[25];
  BrepVkAlgPoly1 *s_nxt = &scr->polys[26];
  s_prev->c = &scr->poly_nums[2753]; s_prev->cap = BREP_VKALG_MAX_POLY1_LEN;
  s_cur->c  = &scr->poly_nums[2786]; s_cur->cap  = BREP_VKALG_MAX_POLY1_LEN;
  s_nxt->c  = &scr->poly_nums[2819]; s_nxt->cap  = BREP_VKALG_MAX_POLY1_LEN;
  u64 b1 = arena->len;
  if (1ULL > arena->cap - b1) return BREP_ERR_CAPACITY;
  arena->limbs[b1] = 1ULL;
  arena->len = b1 + 1ULL;
  s_prev->c[0].off = b1; s_prev->c[0].len = 1ULL; s_prev->c[0].neg = 0ULL; s_prev->c[0].pad = 0ULL;
  s_prev->len = 1ULL;
  s_cur->c[0].off = b1;  s_cur->c[0].len = 0ULL;  s_cur->c[0].neg = 0ULL;  s_cur->c[0].pad = 0ULL;
  s_cur->c[1].off = b1;  s_cur->c[1].len = 1ULL;  s_cur->c[1].neg = 0ULL;  s_cur->c[1].pad = 0ULL;
  s_cur->len = 2ULL;
  u64 target = ((d & 1ULL) == 0ULL) ? ((d >> 1ULL) - 1ULL) : (d >> 1ULL);
  u64 k = 1ULL;
  while (k < target) {
    s_nxt->c[0].off = b1; s_nxt->c[0].len = 0ULL; s_nxt->c[0].neg = 0ULL; s_nxt->c[0].pad = 0ULL;
    u64 i = 0ULL;
    while (i < s_cur->len) {
      brep_vkalg_copy_num(&s_nxt->c[i + 1ULL], &s_cur->c[i]);
      i = i + 1ULL;
    }
    s_nxt->len = s_cur->len + 1ULL;
    i = 0ULL;
    while (i < s_prev->len) {
      u64 rc = brep_vkalg_bi_add_sub(arena, &s_nxt->c[i], &s_prev->c[i], 1ULL, &arena->tmp[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&s_nxt->c[i], &arena->tmp[12]);
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < s_cur->len) { brep_vkalg_copy_num(&s_prev->c[i], &s_cur->c[i]); i = i + 1ULL; }
    s_prev->len = s_cur->len;
    i = 0ULL;
    while (i < s_nxt->len) { brep_vkalg_copy_num(&s_cur->c[i], &s_nxt->c[i]); i = i + 1ULL; }
    s_cur->len = s_nxt->len;
    k = k + 1ULL;
  }
  u64 i = 0ULL;
  while (i < s_cur->len) {
    brep_vkalg_copy_num(&out_f->c[i], &s_cur->c[i]);
    i = i + 1ULL;
  }
  out_f->len = s_cur->len;
  if ((d & 1ULL) == 1ULL) {
    i = 0ULL;
    while (i < s_prev->len) {
      u64 rc = brep_vkalg_bi_add_sub(arena, &out_f->c[i], &s_prev->c[i], 0ULL, &arena->tmp[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&out_f->c[i], &arena->tmp[12]);
      i = i + 1ULL;
    }
  }
  return BREP_OK;
}

/* 24b. Internal helper: 16-step dyadic bisection of sqrt(target) in [0, 1].
 * want_upper == 0 => out^2 <= target; want_upper == 1 => out^2 >= target. */
u64 brep_vkalg_bisect_sqrt_bound(BrepVkAlgArena *arena, const BrepVkAlgRat *target,
                                 u64 want_upper, BrepVkAlgRat *out_r, BrepVkAlgScratch *scr) {
  u64 b0 = arena->len;
  if (1ULL > arena->cap - b0) return BREP_ERR_CAPACITY;
  arena->limbs[b0] = 1ULL;
  arena->len = b0 + 1ULL;
  BrepVkAlgRat *lo = &scr->rats[2];
  BrepVkAlgRat *hi = &scr->rats[3];
  BrepVkAlgRat *mid = &scr->rats[15];
  lo->num.off = b0; lo->num.len = 0ULL; lo->num.neg = 0ULL; lo->num.pad = 0ULL;
  lo->den.off = b0; lo->den.len = 1ULL; lo->den.neg = 0ULL; lo->den.pad = 0ULL;
  hi->num.off = b0; hi->num.len = 1ULL; hi->num.neg = 0ULL; hi->num.pad = 0ULL;
  hi->den.off = b0; hi->den.len = 1ULL; hi->den.neg = 0ULL; hi->den.pad = 0ULL;
  BrepVkAlgNum *t = arena->tmp;
  u64 step = 0ULL;
  while (step < 16ULL) {
    u64 rc = brep_vkalg_bi_add_sub(arena, &lo->num, &hi->num, 0ULL, &mid->num);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &lo->den, &lo->den, 0ULL, &mid->den);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &mid->num, &mid->num, &t[12]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &mid->den, &mid->den, &t[13]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &t[12], &target->den, &t[14]);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_mul(arena, &target->num, &t[13], &t[15]);
    if (rc != BREP_OK) return rc;
    i64 cmp = brep_vkalg_bi_cmp(arena->limbs, &t[14], &t[15]);
    if (cmp == 0LL) {
      brep_vkalg_copy_rat(out_r, mid);
      return BREP_OK;
    }
    if (cmp < 0LL) {
      brep_vkalg_copy_rat(lo, mid);
      rc = brep_vkalg_bi_add_sub(arena, &hi->num, &hi->num, 0ULL, &t[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&hi->num, &t[12]);
      brep_vkalg_copy_num(&hi->den, &mid->den);
    } else {
      brep_vkalg_copy_rat(hi, mid);
      rc = brep_vkalg_bi_add_sub(arena, &lo->num, &lo->num, 0ULL, &t[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&lo->num, &t[12]);
      brep_vkalg_copy_num(&lo->den, &mid->den);
    }
    step = step + 1ULL;
  }
  if (want_upper == 0ULL) brep_vkalg_copy_rat(out_r, lo);
  else brep_vkalg_copy_rat(out_r, hi);
  return BREP_OK;
}

/* 24c. Internal helper: isolate cos(2pi/n) & sin(2pi/n) brackets from out_frame->psi_2cos. */
u64 brep_vkalg_cyclo_bracket_frame(BrepVkAlgArena *arena, BrepVkAlgCycloFrame *out_frame,
                                   BrepVkAlgScratch *scr) {
  u64 b0 = arena->len;
  if (2ULL > arena->cap - b0) return BREP_ERR_CAPACITY;
  arena->limbs[b0] = 1ULL;
  arena->limbs[b0 + 1ULL] = 2ULL;
  arena->len = b0 + 2ULL;
  BrepVkAlgRat *rlo = &scr->rats[10];
  BrepVkAlgRat *rhi = &scr->rats[11];
  BrepVkAlgRat *rmid = &scr->rats[12];
  rlo->num.off = b0 + 1ULL; rlo->num.len = 1ULL; rlo->num.neg = 1ULL; rlo->num.pad = 0ULL;
  rlo->den.off = b0;        rlo->den.len = 1ULL; rlo->den.neg = 0ULL; rlo->den.pad = 0ULL;
  rhi->num.off = b0 + 1ULL; rhi->num.len = 1ULL; rhi->num.neg = 0ULL; rhi->num.pad = 0ULL;
  rhi->den.off = b0;        rhi->den.len = 1ULL; rhi->den.neg = 0ULL; rhi->den.pad = 0ULL;
  u64 step = 0ULL;
  while (step < 20ULL) {
    u64 rc = brep_vkalg_bi_add_sub(arena, &rlo->num, &rhi->num, 0ULL, &rmid->num);
    if (rc != BREP_OK) return rc;
    rc = brep_vkalg_bi_add_sub(arena, &rlo->den, &rlo->den, 0ULL, &rmid->den);
    if (rc != BREP_OK) return rc;
    u64 up_cnt = 0ULL;
    rc = brep_vkalg_poly1_sturm_count(arena, &out_frame->psi_2cos, rmid, rhi, &up_cnt, scr);
    if (rc != BREP_OK) return rc;
    i64 sm = 0LL;
    rc = brep_vkalg_poly1_eval_rat_sgn(arena, &out_frame->psi_2cos, rmid, &sm);
    if (rc != BREP_OK) return rc;
    if (up_cnt > 0ULL) {
      brep_vkalg_copy_rat(rlo, rmid);
      rc = brep_vkalg_bi_add_sub(arena, &rhi->num, &rhi->num, 0ULL, &arena->tmp[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&rhi->num, &arena->tmp[12]);
      brep_vkalg_copy_num(&rhi->den, &rmid->den);
    } else if (sm == 0LL) {
      brep_vkalg_copy_rat(rlo, rmid);
      brep_vkalg_copy_rat(rhi, rmid);
      break;
    } else {
      brep_vkalg_copy_rat(rhi, rmid);
      rc = brep_vkalg_bi_add_sub(arena, &rlo->num, &rlo->num, 0ULL, &arena->tmp[12]);
      if (rc != BREP_OK) return rc;
      brep_vkalg_copy_num(&rlo->num, &arena->tmp[12]);
      brep_vkalg_copy_num(&rlo->den, &rmid->den);
    }
    step = step + 1ULL;
  }
  brep_vkalg_copy_num(&out_frame->cos_lo.num, &rlo->num);
  u64 rc = brep_vkalg_bi_add_sub(arena, &rlo->den, &rlo->den, 0ULL, &out_frame->cos_lo.den);
  if (rc != BREP_OK) return rc;
  brep_vkalg_copy_num(&out_frame->cos_hi.num, &rhi->num);
  rc = brep_vkalg_bi_add_sub(arena, &rhi->den, &rhi->den, 0ULL, &out_frame->cos_hi.den);
  if (rc != BREP_OK) return rc;
  BrepVkAlgNum *t = arena->tmp;
  BrepVkAlgRat *s2_lo = &scr->rats[13];
  BrepVkAlgRat *s2_hi = &scr->rats[14];
  rc = brep_vkalg_bi_mul(arena, &out_frame->cos_lo.den, &out_frame->cos_lo.den, &t[12]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_mul(arena, &out_frame->cos_lo.num, &out_frame->cos_lo.num, &t[13]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkalg_bi_mul(arena, &out_frame->cos_hi.num, &out_frame->cos_hi.num, &t[14]);
  if (rc != BREP_OK) return rc;
  i64 sq_cmp = brep_vkalg_bi_cmp(arena->limbs, &t[13], &t[14]);
  BrepVkAlgNum *max_sq = (sq_cmp >= 0LL) ? &t[13] : &t[14];
  BrepVkAlgNum *min_sq = (sq_cmp <= 0LL) ? &t[13] : &t[14];
  rc = brep_vkalg_bi_add_sub(arena, &t[12], max_sq, 1ULL, &s2_lo->num);
  if (rc != BREP_OK) return rc;
  brep_vkalg_copy_num(&s2_lo->den, &t[12]);
  if (out_frame->cos_lo.num.neg == 1ULL && out_frame->cos_hi.num.neg == 0ULL) {
    brep_vkalg_copy_num(&s2_hi->num, &t[12]);
  } else {
    rc = brep_vkalg_bi_add_sub(arena, &t[12], min_sq, 1ULL, &s2_hi->num);
    if (rc != BREP_OK) return rc;
  }
  brep_vkalg_copy_num(&s2_hi->den, &t[12]);
  rc = brep_vkalg_bisect_sqrt_bound(arena, s2_lo, 0ULL, &out_frame->sin_lo, scr);
  if (rc != BREP_OK) return rc;
  return brep_vkalg_bisect_sqrt_bound(arena, s2_hi, 1ULL, &out_frame->sin_hi, scr);
}

/* 24. Exact cyclotomic Q(cos 2pi/n) minimal polynomial Psi_n(x) of 2*cos(2pi/n) (3 <= n <= 32)
 * plus Sturm-certified isolating dyadic brackets for cos(2pi/n) and sin(2pi/n) > 0! */
u64 brep_vkalg_cyclotomic_cos_minpoly(BrepVkAlgArena *arena, u64 n, BrepVkAlgCycloFrame *out_frame,
                                      BrepVkAlgScratch *scr) {
  if ((u64)arena == 0ULL || (u64)out_frame == 0ULL || (u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if (n < 3ULL || n > BREP_VKALG_MAX_CYC_N) return BREP_ERR_DEGENERATE;
  if (scr->poly_cap < BREP_VKALG_SCR_NUMS_MIN || scr->polys_cap < BREP_VKALG_SCR_POLYS_MIN ||
      scr->rats_cap < BREP_VKALG_SCR_RATS_MIN) return BREP_ERR_CAPACITY;
  BrepVkAlgPoly1 *cur_f = &scr->polys[27];
  BrepVkAlgPoly1 *tmp_q = &scr->polys[28];
  BrepVkAlgPoly1 *div_p = &scr->polys[29];
  cur_f->c = &scr->poly_nums[2852]; cur_f->cap = BREP_VKALG_MAX_POLY1_LEN; cur_f->len = 0ULL;
  tmp_q->c = &scr->poly_nums[2885]; tmp_q->cap = BREP_VKALG_MAX_POLY1_LEN; tmp_q->len = 0ULL;
  div_p->c = &scr->poly_nums[2918]; div_p->cap = BREP_VKALG_MAX_POLY1_LEN; div_p->len = 0ULL;
  BrepVkAlgNum *div_meta = &scr->poly_nums[3240];
  u64 n_divs = 0ULL;
  u64 d = 3ULL;
  while (d <= n) {
    if ((n % d) == 0ULL) {
      u64 rc = brep_vkalg_build_cyclo_raw(arena, d, cur_f, scr);
      if (rc != BREP_OK) return rc;
      u64 k = 0ULL;
      while (k < n_divs) {
        u64 dk = div_meta[k].off;
        if ((d % dk) == 0ULL) {
          div_p->c = &scr->poly_nums[2951ULL + k * 33ULL];
          div_p->len = div_meta[k].len;
          div_p->cap = BREP_VKALG_MAX_POLY1_LEN;
          rc = brep_vkalg_poly1_div_exact(arena, cur_f, div_p, tmp_q, scr);
          if (rc != BREP_OK) return rc;
          u64 j = 0ULL;
          while (j < tmp_q->len) { brep_vkalg_copy_num(&cur_f->c[j], &tmp_q->c[j]); j = j + 1ULL; }
          cur_f->len = tmp_q->len;
        }
        k = k + 1ULL;
      }
      if (n_divs >= 8ULL) return BREP_ERR_CAPACITY;
      u64 dst_off = 2951ULL + n_divs * 33ULL;
      u64 j = 0ULL;
      while (j < cur_f->len) {
        brep_vkalg_copy_num(&scr->poly_nums[dst_off + j], &cur_f->c[j]);
        j = j + 1ULL;
      }
      div_meta[n_divs].off = d;
      div_meta[n_divs].len = cur_f->len;
      n_divs = n_divs + 1ULL;
    }
    d = d + 1ULL;
  }
  if (cur_f->len > out_frame->psi_2cos.cap) return BREP_ERR_CAPACITY;
  u64 j = 0ULL;
  while (j < cur_f->len) {
    brep_vkalg_copy_num(&out_frame->psi_2cos.c[j], &cur_f->c[j]);
    j = j + 1ULL;
  }
  out_frame->psi_2cos.len = cur_f->len;
  return brep_vkalg_cyclo_bracket_frame(arena, out_frame, scr);
}
"

/-- Closed `51`-function pure-GPR Stage V2 Exact Algebraic Kernel (`0` externs, `0` exits). -/
def brepVKernelAlgMod : Module :=
  { fns := brepVKernelAlg_fns }

end

end LeanQbe.T.Examples.BRep.Src.VKernelAlg
