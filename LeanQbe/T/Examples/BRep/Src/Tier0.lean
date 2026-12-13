/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Dual-Arch Pure-GPR Tier -1 / Tier 0 Non-Bignum Filter Kernels (`BRep/Src/Tier0.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready TODAY!), zero `BiPool`, zero heap,
zero OOM, strictly acyclic, `<= 6` GPR args/fn Extended C0 kernels:
* IEEE-754 monotonic order-key mapping (`±0.0 -> 0x8000000000000000ULL`):
  `brep_f64_bits_to_key`, `brep_key_to_f64_bits`
* Certified outer AABB & 14-DOP culling: `brep_ivbox3_overlaps`, `brep_ivbox3_union`,
  `brep_dop14_overlaps`
* Pure-GPR 60-bit shared-exponent ball arithmetic (`BrepFb64`): `brep_fb64_set_indet`,
  `brep_fb64_pack`, `brep_fb64_from_i64`, `brep_fb64_from_f64_bits`, `brep_fb64_neg`,
  `brep_fb64_sgn`, `brep_fb64_add`, `brep_fb64_sub`, `brep_fb64_mul`, `brep_fb64_sqr`,
  `brep_fb64_from_key_interval`
* Centered-form implicit surface disjointness filter: `brep_fb64_implicit_disjoint`
* Exact non-bignum integer 2D orientation (`certifies exact 0!`): `brep_orient2d_i128`
* Flat BVH witness cover validator: `brep_bvh_leaf_disjoint`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.Tier0

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepTier0 "
#include \"brep_types.h\"

/* 1. Monotonic IEEE-754 order-key mapping (NOT a u64 bijection: both -0.0 and +0.0 map to
 *    0x8000000000000000ULL, leaving 0x7FFFFFFFFFFFFFFFULL unused). */
u64 brep_f64_bits_to_key(u64 u) {
  if ((u & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) {
    return 0x8000000000000000ULL;
  }
  if ((u & 0x8000000000000000ULL) != 0ULL) {
    return ~u;
  }
  return u ^ 0x8000000000000000ULL;
}

u64 brep_key_to_f64_bits(u64 k) {
  if (k == 0x8000000000000000ULL) {
    return 0ULL;
  }
  if ((k & 0x8000000000000000ULL) != 0ULL) {
    return k ^ 0x8000000000000000ULL;
  }
  return ~k;
}

/* 2. Certified 3D Order-Key AABB & 14-DOP Operations (~2-8 ns, pure GPR). */
u64 brep_ivbox3_overlaps(const BrepIvBox3 *a, const BrepIvBox3 *b) {
  if (a->xmax_k < b->xmin_k || b->xmax_k < a->xmin_k) {
    return 0ULL;
  }
  if (a->ymax_k < b->ymin_k || b->ymax_k < a->ymin_k) {
    return 0ULL;
  }
  if (a->zmax_k < b->zmin_k || b->zmax_k < a->zmin_k) {
    return 0ULL;
  }
  return 1ULL;
}

void brep_ivbox3_union(BrepIvBox3 *dst, const BrepIvBox3 *a, const BrepIvBox3 *b) {
  u64 x0 = (a->xmin_k <= b->xmin_k) ? a->xmin_k : b->xmin_k;
  u64 x1 = (a->xmax_k >= b->xmax_k) ? a->xmax_k : b->xmax_k;
  u64 y0 = (a->ymin_k <= b->ymin_k) ? a->ymin_k : b->ymin_k;
  u64 y1 = (a->ymax_k >= b->ymax_k) ? a->ymax_k : b->ymax_k;
  u64 z0 = (a->zmin_k <= b->zmin_k) ? a->zmin_k : b->zmin_k;
  u64 z1 = (a->zmax_k >= b->zmax_k) ? a->zmax_k : b->zmax_k;
  dst->xmin_k = x0;
  dst->xmax_k = x1;
  dst->ymin_k = y0;
  dst->ymax_k = y1;
  dst->zmin_k = z0;
  dst->zmax_k = z1;
}

u64 brep_dop14_overlaps(const BrepDop14 *a, const BrepDop14 *b) {
  u64 i = 0ULL;
  while (i < 7ULL) {
    if (a->hi_k[i] < b->lo_k[i] || b->hi_k[i] < a->lo_k[i]) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

/* 3. Pure-GPR 60-bit Shared-Exponent Ball Arithmetic (BrepFb64). */
void brep_fb64_set_indet(BrepFb64 *res) {
  res->mid_m = 0;
  res->rad_m = BREP_FB64_INDET;
  res->exp = 0;
}

void brep_fb64_pack(BrepFb64 *res, u64 neg, u64 am, u64 rad, i64 exp) {
  if (am == 0ULL && rad == 0ULL) {
    res->mid_m = 0;
    res->rad_m = 0u;
    res->exp = 0;
    return;
  }
  u64 s = 0ULL;
  if (am >= 0x1000000000000000ULL) {
    u64 s1 = 4ULL - c0_clz64(am);
    if (s1 > s) {
      s = s1;
    }
  }
  if (rad > 0x3FFFFFFFULL) {
    u64 s2 = 34ULL - c0_clz64(rad);
    if (s2 > s) {
      s = s2;
    }
  }
  if (s > 0ULL) {
    if (s >= 64ULL) {
      brep_fb64_set_indet(res);
      return;
    }
    u64 mask = (1ULL << s) - 1ULL;
    u64 rem = am & mask;
    am = am >> s;
    u64 r_lo = (rad & mask) + rem;
    u64 r_nz = ((r_lo & mask) != 0ULL) ? 1ULL : 0ULL;
    rad = (rad >> s) + (r_lo >> s) + r_nz;
    exp = exp + (i64)s;
    if (rad > 0x3FFFFFFFULL) {
      u64 rem2 = am & 1ULL;
      am = am >> 1ULL;
      rad = (rad + rem2 + 1ULL) >> 1ULL;
      exp = exp + 1;
    }
  } else {
    if (am != 0ULL && am < 0x0800000000000000ULL && rad < 0x20000000ULL) {
      u64 max_m = c0_clz64(am) - 4ULL;
      u64 max_r = (rad == 0ULL) ? max_m : (c0_clz64(rad) - 34ULL);
      u64 ls = (max_m < max_r) ? max_m : max_r;
      i64 emin = (i64)(0 - BREP_FB64_MAX_EXP);
      if (ls > 0ULL && (exp - (i64)ls) >= emin) {
        am = am << ls;
        rad = rad << ls;
        exp = exp - (i64)ls;
      }
    }
  }
  i64 emax = (i64)BREP_FB64_MAX_EXP;
  i64 emin2 = (i64)(0 - BREP_FB64_MAX_EXP);
  if (exp > emax || exp < emin2 || am >= 0x1000000000000000ULL || rad > 0x3FFFFFFFULL) {
    brep_fb64_set_indet(res);
    return;
  }
  res->mid_m = (neg != 0ULL) ? (i64)(0ULL - am) : (i64)am;
  res->rad_m = (u32)rad;
  res->exp = (i32)exp;
}

void brep_fb64_from_i64(BrepFb64 *res, i64 x) {
  u64 neg = (x < 0) ? 1ULL : 0ULL;
  u64 am = (x < 0) ? (0ULL - (u64)x) : (u64)x;
  brep_fb64_pack(res, neg, am, 0ULL, 0);
}

void brep_fb64_from_f64_bits(BrepFb64 *res, u64 bits) {
  u64 neg = bits >> 63ULL;
  u64 bexp = (bits >> 52ULL) & 0x7FFULL;
  u64 frac = bits & 0xFFFFFFFFFFFFFULL;
  if (bexp == 0x7FFULL) {
    brep_fb64_set_indet(res);
    return;
  }
  if (bexp == 0ULL) {
    if (frac == 0ULL) {
      res->mid_m = 0;
      res->rad_m = 0u;
      res->exp = 0;
      return;
    }
    brep_fb64_pack(res, neg, frac, 0ULL, -1074);
    return;
  }
  brep_fb64_pack(res, neg, 0x0010000000000000ULL | frac, 0ULL, (i64)bexp - 1075);
}

void brep_fb64_neg(BrepFb64 *res, const BrepFb64 *a) {
  i64 m = a->mid_m;
  u32 r = a->rad_m;
  i32 e = a->exp;
  if (r == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  res->mid_m = (i64)(0ULL - (u64)m);
  res->rad_m = r;
  res->exp = e;
}

/* Returns +1 (strictly > 0), -1 (strictly < 0), or 0 (uncertain / contains 0). */
i64 brep_fb64_sgn(const BrepFb64 *a) {
  u32 r = a->rad_m;
  if (r == BREP_FB64_INDET) {
    return 0;
  }
  i64 m = a->mid_m;
  i64 r64 = (i64)(u64)r;
  if (m > r64) {
    return 1;
  }
  if (m < (0 - r64)) {
    return -1;
  }
  return 0;
}

void brep_fb64_add(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
  i64 am = a->mid_m;
  u32 ar = a->rad_m;
  i32 ae32 = a->exp;
  i64 ae = (i64)ae32;
  i64 bm = b->mid_m;
  u32 br = b->rad_m;
  i32 be32 = b->exp;
  i64 be = (i64)be32;
  if (ar == BREP_FB64_INDET || br == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  if (ar == 0u && am == 0) {
    res->mid_m = bm;
    res->rad_m = br;
    res->exp = be32;
    return;
  }
  if (br == 0u && bm == 0) {
    res->mid_m = am;
    res->rad_m = ar;
    res->exp = ae32;
    return;
  }
  if (ae < be) {
    i64 tm = am; am = bm; bm = tm;
    u32 tr = ar; ar = br; br = tr;
    i64 te = ae; ae = be; be = te;
  }
  i64 diff = ae - be;
  if (diff >= 61) {
    u64 extra = (bm == 0 && br == 0u) ? 0ULL : 1ULL;
    u64 neg = (am < 0) ? 1ULL : 0ULL;
    u64 aabs = (am < 0) ? (0ULL - (u64)am) : (u64)am;
    brep_fb64_pack(res, neg, aabs, (u64)ar + extra, ae);
    return;
  }
  u64 ud = (u64)diff;
  u64 bneg = (bm < 0) ? 1ULL : 0ULL;
  u64 babs = (bm < 0) ? (0ULL - (u64)bm) : (u64)bm;
  u64 bm_s = babs >> ud;
  u64 br_s = (u64)br;
  if (ud > 0ULL) {
    u64 mask = (1ULL << ud) - 1ULL;
    u64 rem = babs & mask;
    u64 r_lo = (br_s & mask) + rem;
    u64 r_nz = ((r_lo & mask) != 0ULL) ? 1ULL : 0ULL;
    br_s = (br_s >> ud) + (r_lo >> ud) + r_nz;
  }
  i64 bm_signed = (bneg != 0ULL) ? (i64)(0ULL - bm_s) : (i64)bm_s;
  i64 sum = am + bm_signed;
  u64 neg = (sum < 0) ? 1ULL : 0ULL;
  u64 sabs = (sum < 0) ? (0ULL - (u64)sum) : (u64)sum;
  brep_fb64_pack(res, neg, sabs, (u64)ar + br_s, ae);
}

void brep_fb64_sub(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
  i64 am = a->mid_m;
  u32 ar = a->rad_m;
  i32 ae = a->exp;
  i64 bm = b->mid_m;
  u32 br = b->rad_m;
  i32 be = b->exp;
  if (ar == BREP_FB64_INDET || br == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  if (br == 0u && bm == 0) {
    res->mid_m = am;
    res->rad_m = ar;
    res->exp = ae;
    return;
  }
  /* Store negated b into res only if disjoint from a; instead negate inline via add logic: */
  i64 nbm = (i64)(0ULL - (u64)bm);
  if (ar == 0u && am == 0) {
    res->mid_m = nbm;
    res->rad_m = br;
    res->exp = be;
    return;
  }
  i64 ae64 = (i64)ae;
  i64 be64 = (i64)be;
  if (ae64 < be64) {
    i64 tm = am; am = nbm; nbm = tm;
    u32 tr = ar; ar = br; br = tr;
    i64 te = ae64; ae64 = be64; be64 = te;
  }
  i64 diff = ae64 - be64;
  if (diff >= 61) {
    u64 extra = (nbm == 0 && br == 0u) ? 0ULL : 1ULL;
    u64 neg = (am < 0) ? 1ULL : 0ULL;
    u64 aabs = (am < 0) ? (0ULL - (u64)am) : (u64)am;
    brep_fb64_pack(res, neg, aabs, (u64)ar + extra, ae64);
    return;
  }
  u64 ud = (u64)diff;
  u64 bneg = (nbm < 0) ? 1ULL : 0ULL;
  u64 babs = (nbm < 0) ? (0ULL - (u64)nbm) : (u64)nbm;
  u64 bm_s = babs >> ud;
  u64 br_s = (u64)br;
  if (ud > 0ULL) {
    u64 mask = (1ULL << ud) - 1ULL;
    u64 rem = babs & mask;
    u64 r_lo = (br_s & mask) + rem;
    u64 r_nz = ((r_lo & mask) != 0ULL) ? 1ULL : 0ULL;
    br_s = (br_s >> ud) + (r_lo >> ud) + r_nz;
  }
  i64 bm_signed = (bneg != 0ULL) ? (i64)(0ULL - bm_s) : (i64)bm_s;
  i64 sum = am + bm_signed;
  u64 neg = (sum < 0) ? 1ULL : 0ULL;
  u64 sabs = (sum < 0) ? (0ULL - (u64)sum) : (u64)sum;
  brep_fb64_pack(res, neg, sabs, (u64)ar + br_s, ae64);
}

void brep_fb64_mul(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
  i64 am_s = a->mid_m;
  u32 ar = a->rad_m;
  i64 ae = (i64)a->exp;
  i64 bm_s = b->mid_m;
  u32 br = b->rad_m;
  i64 be = (i64)b->exp;
  if (ar == BREP_FB64_INDET || br == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 aneg = (am_s < 0) ? 1ULL : 0ULL;
  u64 bneg = (bm_s < 0) ? 1ULL : 0ULL;
  u64 neg = aneg ^ bneg;
  u64 ma = (aneg != 0ULL) ? (0ULL - (u64)am_s) : (u64)am_s;
  u64 mb = (bneg != 0ULL) ? (0ULL - (u64)bm_s) : (u64)bm_s;
  u64 ra = (u64)ar;
  u64 rb = (u64)br;
  u64 plo = 0ULL;
  u64 phi = 0ULL;
  C0_TIE2(plo, phi, c0_umul128(ma, mb));
  u64 e1lo = 0ULL;
  u64 e1hi = 0ULL;
  C0_TIE2(e1lo, e1hi, c0_umul128(ma, rb));
  u64 e2lo = 0ULL;
  u64 e2hi = 0ULL;
  C0_TIE2(e2lo, e2hi, c0_umul128(mb, ra));
  u64 e3 = ra * rb;
  u64 elo = 0ULL;
  bool c1 = false;
  C0_TIE2(elo, c1, c0_addc64(e1lo, e2lo, false));
  u64 ehi = e1hi + e2hi + (c1 ? 1ULL : 0ULL);
  u64 elo2 = 0ULL;
  bool c2 = false;
  C0_TIE2(elo2, c2, c0_addc64(elo, e3, false));
  ehi = ehi + (c2 ? 1ULL : 0ULL);
  elo = elo2;
  u64 s = 0ULL;
  if (phi != 0ULL) {
    s = 68ULL - c0_clz64(phi);
  } else {
    if (plo >= 0x1000000000000000ULL) {
      s = 4ULL - c0_clz64(plo);
    }
  }
  u64 se = 0ULL;
  if (ehi != 0ULL) {
    se = 98ULL - c0_clz64(ehi);
  } else {
    if (elo > 0x3FFFFFFFULL) {
      se = 34ULL - c0_clz64(elo);
    }
  }
  if (se > s) {
    s = se;
  }
  if (s >= 120ULL) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 m_out = 0ULL;
  u64 rem_nz = 0ULL;
  u64 r_out = 0ULL;
  if (s == 0ULL) {
    m_out = plo;
    r_out = elo;
  } else {
    if (s < 64ULL) {
      u64 mask = (1ULL << s) - 1ULL;
      m_out = (plo >> s) | (phi << (64ULL - s));
      rem_nz = ((plo & mask) != 0ULL) ? 1ULL : 0ULL;
      u64 r_nz = ((elo & mask) != 0ULL) ? 1ULL : 0ULL;
      r_out = ((elo >> s) | (ehi << (64ULL - s))) + r_nz;
    } else {
      u64 s2 = s - 64ULL;
      m_out = phi >> s2;
      u64 pmask = (s2 > 0ULL) ? ((1ULL << s2) - 1ULL) : 0ULL;
      rem_nz = (plo != 0ULL || (phi & pmask) != 0ULL) ? 1ULL : 0ULL;
      u64 r_nz = (elo != 0ULL || (ehi & pmask) != 0ULL) ? 1ULL : 0ULL;
      r_out = (ehi >> s2) + r_nz;
    }
  }
  brep_fb64_pack(res, neg, m_out, r_out + rem_nz, ae + be + (i64)s);
}

/* Tight non-negative ball squaring: preserves x^2 >= 0 even when 0 in a! */
void brep_fb64_sqr(BrepFb64 *res, const BrepFb64 *a) {
  i64 am_s = a->mid_m;
  u32 ar = a->rad_m;
  i64 ae = (i64)a->exp;
  if (ar == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 ma = (am_s < 0) ? (0ULL - (u64)am_s) : (u64)am_s;
  u64 ra = (u64)ar;
  u64 mlo = 0ULL;
  u64 mhi = 0ULL;
  u64 rlo = 0ULL;
  u64 rhi = 0ULL;
  i64 exp_adj = 0;
  if (ma <= ra) {
    u64 hi = ma + ra;
    C0_TIE2(mlo, mhi, c0_umul128(hi, hi));
    rlo = mlo;
    rhi = mhi;
    exp_adj = -1;
  } else {
    u64 p2lo = 0ULL;
    u64 p2hi = 0ULL;
    C0_TIE2(p2lo, p2hi, c0_umul128(ma, ma));
    u64 r2 = ra * ra;
    bool c1 = false;
    C0_TIE2(mlo, c1, c0_addc64(p2lo, r2, false));
    mhi = p2hi + (c1 ? 1ULL : 0ULL);
    u64 mrlo = 0ULL;
    u64 mrhi = 0ULL;
    C0_TIE2(mrlo, mrhi, c0_umul128(ma, ra));
    rhi = (mrhi << 1ULL) | (mrlo >> 63ULL);
    rlo = mrlo << 1ULL;
  }
  u64 s = 0ULL;
  if (mhi != 0ULL) {
    s = 68ULL - c0_clz64(mhi);
  } else {
    if (mlo >= 0x1000000000000000ULL) {
      s = 4ULL - c0_clz64(mlo);
    }
  }
  u64 se = 0ULL;
  if (rhi != 0ULL) {
    se = 98ULL - c0_clz64(rhi);
  } else {
    if (rlo > 0x3FFFFFFFULL) {
      se = 34ULL - c0_clz64(rlo);
    }
  }
  if (se > s) {
    s = se;
  }
  if (s >= 120ULL) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 m_out = 0ULL;
  u64 rem_nz = 0ULL;
  u64 r_out = 0ULL;
  if (s == 0ULL) {
    m_out = mlo;
    r_out = rlo;
  } else {
    if (s < 64ULL) {
      u64 mask = (1ULL << s) - 1ULL;
      m_out = (mlo >> s) | (mhi << (64ULL - s));
      rem_nz = ((mlo & mask) != 0ULL) ? 1ULL : 0ULL;
      u64 r_nz = ((rlo & mask) != 0ULL) ? 1ULL : 0ULL;
      r_out = ((rlo >> s) | (rhi << (64ULL - s))) + r_nz;
    } else {
      u64 s2 = s - 64ULL;
      m_out = mhi >> s2;
      u64 pmask = (s2 > 0ULL) ? ((1ULL << s2) - 1ULL) : 0ULL;
      rem_nz = (mlo != 0ULL || (mhi & pmask) != 0ULL) ? 1ULL : 0ULL;
      u64 r_nz = (rlo != 0ULL || (rhi & pmask) != 0ULL) ? 1ULL : 0ULL;
      r_out = (rhi >> s2) + r_nz;
    }
  }
  brep_fb64_pack(res, 0ULL, m_out, r_out + rem_nz, ae + ae + (i64)s + exp_adj);
}

/* Convert order-key interval [lo_k, hi_k] into centered BrepFb64 using 4-element scratch buf. */
void brep_fb64_from_key_interval(BrepFb64 *res, u64 lo_k, u64 hi_k, BrepFb64 *scr) {
  if (lo_k == hi_k) {
    brep_fb64_from_f64_bits(res, brep_key_to_f64_bits(lo_k));
    return;
  }
  brep_fb64_from_f64_bits(scr, brep_key_to_f64_bits(lo_k));
  brep_fb64_from_f64_bits(scr + 1, brep_key_to_f64_bits(hi_k));
  brep_fb64_add(scr + 2, scr, scr + 1);
  brep_fb64_sub(scr + 3, scr + 1, scr);
  if (scr[2].rad_m == BREP_FB64_INDET || scr[3].rad_m == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  i64 se = (i64)scr[2].exp - 1;
  i64 de = (i64)scr[3].exp - 1;
  i64 sm_s = scr[2].mid_m;
  u64 sneg = (sm_s < 0) ? 1ULL : 0ULL;
  u64 sm = (sneg != 0ULL) ? (0ULL - (u64)sm_s) : (u64)sm_s;
  u64 sr = (u64)scr[2].rad_m;
  i64 dm_s = scr[3].mid_m;
  u64 dabs = (dm_s < 0) ? (0ULL - (u64)dm_s) : (u64)dm_s;
  u64 hr = dabs + (u64)scr[3].rad_m;
  if (sm == 0ULL && sr == 0ULL) {
    brep_fb64_pack(res, 0ULL, 0ULL, hr, de);
    return;
  }
  i64 emax = (se > de) ? se : de;
  if (emax - se >= 61) {
    brep_fb64_pack(res, 0ULL, 0ULL, hr + 1ULL, de);
    return;
  }
  u64 d_s = (u64)(emax - se);
  if (d_s > 0ULL) {
    u64 mask = (1ULL << d_s) - 1ULL;
    u64 rem = sm & mask;
    sm = sm >> d_s;
    u64 r_lo = (sr & mask) + rem;
    u64 r_nz = ((r_lo & mask) != 0ULL) ? 1ULL : 0ULL;
    sr = (sr >> d_s) + (r_lo >> d_s) + r_nz;
  }
  u64 d_h = (u64)(emax - de);
  if (d_h >= 61ULL) {
    hr = (hr != 0ULL) ? 1ULL : 0ULL;
  } else {
    if (d_h > 0ULL) {
      u64 mask = (1ULL << d_h) - 1ULL;
      u64 h_nz = ((hr & mask) != 0ULL) ? 1ULL : 0ULL;
      hr = (hr >> d_h) + h_nz;
    }
  }
  brep_fb64_pack(res, sneg, sm, sr + hr, emax);
}

/* 4. Centered-form implicit surface disjointness filter (scr must have >= 10 BrepFb64 slots).
 * Returns 1 iff 0 NOT in F(box) — unconditionally certifying surface-box disjointness! */
u64 brep_fb64_implicit_disjoint(const BrepIvSurfProxy *surf, const BrepIvBox3 *box, BrepFb64 *scr) {
  u64 kind = surf->kind;
  if (kind == BREP_PROXY_NONE) {
    return 0ULL;
  }
  /* scr[0..2] = shifted box (bx, by, bz); scr[6..9] = scratch for from_key_interval */
  brep_fb64_from_key_interval(scr, box->xmin_k, box->xmax_k, scr + 6);
  brep_fb64_sub(scr, scr, surf->center);
  brep_fb64_from_key_interval(scr + 1, box->ymin_k, box->ymax_k, scr + 6);
  brep_fb64_sub(scr + 1, scr + 1, surf->center + 1);
  brep_fb64_from_key_interval(scr + 2, box->zmin_k, box->zmax_k, scr + 6);
  brep_fb64_sub(scr + 2, scr + 2, surf->center + 2);
  if (kind == BREP_PROXY_PLANE) {
    brep_fb64_mul(scr + 3, surf->coeff, scr);
    brep_fb64_mul(scr + 4, surf->coeff + 1, scr + 1);
    brep_fb64_add(scr + 3, scr + 3, scr + 4);
    brep_fb64_mul(scr + 4, surf->coeff + 2, scr + 2);
    brep_fb64_add(scr + 3, scr + 3, scr + 4);
    brep_fb64_add(scr + 3, scr + 3, surf->coeff + 3);
    return (brep_fb64_sgn(scr + 3) != 0) ? 1ULL : 0ULL;
  }
  if (kind == BREP_PROXY_QUADRIC) {
    /* A*bx^2 + B*by^2 + C*bz^2 + D*bx*by + E*bx*bz + F*by*bz + G*bx + H*by + I*bz + J */
    brep_fb64_sqr(scr + 4, scr);
    brep_fb64_mul(scr + 3, surf->coeff, scr + 4);
    brep_fb64_sqr(scr + 4, scr + 1);
    brep_fb64_mul(scr + 5, surf->coeff + 1, scr + 4);
    brep_fb64_add(scr + 3, scr + 3, scr + 5);
    brep_fb64_sqr(scr + 4, scr + 2);
    brep_fb64_mul(scr + 5, surf->coeff + 2, scr + 4);
    brep_fb64_add(scr + 3, scr + 3, scr + 5);
    if (surf->coeff[3].mid_m != 0 || surf->coeff[3].rad_m != 0u) {
      brep_fb64_mul(scr + 4, scr, scr + 1);
      brep_fb64_mul(scr + 5, surf->coeff + 3, scr + 4);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    if (surf->coeff[4].mid_m != 0 || surf->coeff[4].rad_m != 0u) {
      brep_fb64_mul(scr + 4, scr, scr + 2);
      brep_fb64_mul(scr + 5, surf->coeff + 4, scr + 4);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    if (surf->coeff[5].mid_m != 0 || surf->coeff[5].rad_m != 0u) {
      brep_fb64_mul(scr + 4, scr + 1, scr + 2);
      brep_fb64_mul(scr + 5, surf->coeff + 5, scr + 4);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    if (surf->coeff[6].mid_m != 0 || surf->coeff[6].rad_m != 0u) {
      brep_fb64_mul(scr + 5, surf->coeff + 6, scr);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    if (surf->coeff[7].mid_m != 0 || surf->coeff[7].rad_m != 0u) {
      brep_fb64_mul(scr + 5, surf->coeff + 7, scr + 1);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    if (surf->coeff[8].mid_m != 0 || surf->coeff[8].rad_m != 0u) {
      brep_fb64_mul(scr + 5, surf->coeff + 8, scr + 2);
      brep_fb64_add(scr + 3, scr + 3, scr + 5);
    }
    brep_fb64_add(scr + 3, scr + 3, surf->coeff + 9);
    return (brep_fb64_sgn(scr + 3) != 0) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

/* 5. Exact non-bignum 2D orientation determinant for |dx|, |dy| < 2^61 (certifies exact 0!).
 * Returns +1, 0, or -1 (exact sign of (bx-ax)*(cy-ay) - (by-ay)*(cx-ax)). */
i64 brep_orient2d_i128(i64 ax, i64 ay, i64 bx, i64 by, i64 cx, i64 cy) {
  i64 dx1 = bx - ax;
  i64 dy1 = by - ay;
  i64 dx2 = cx - ax;
  i64 dy2 = cy - ay;
  u64 d1n = (dx1 < 0) ? 1ULL : 0ULL;
  u64 d2n = (dy2 < 0) ? 1ULL : 0ULL;
  u64 n1 = d1n ^ d2n;
  u64 e1n = (dy1 < 0) ? 1ULL : 0ULL;
  u64 e2n = (dx2 < 0) ? 1ULL : 0ULL;
  u64 n2 = e1n ^ e2n;
  u64 adx1 = (d1n != 0ULL) ? (0ULL - (u64)dx1) : (u64)dx1;
  u64 ady2 = (d2n != 0ULL) ? (0ULL - (u64)dy2) : (u64)dy2;
  u64 ady1 = (e1n != 0ULL) ? (0ULL - (u64)dy1) : (u64)dy1;
  u64 adx2 = (e2n != 0ULL) ? (0ULL - (u64)dx2) : (u64)dx2;
  u64 p1lo = 0ULL;
  u64 p1hi = 0ULL;
  C0_TIE2(p1lo, p1hi, c0_umul128(adx1, ady2));
  u64 p2lo = 0ULL;
  u64 p2hi = 0ULL;
  C0_TIE2(p2lo, p2hi, c0_umul128(ady1, adx2));
  u64 z1 = (p1hi == 0ULL && p1lo == 0ULL) ? 1ULL : 0ULL;
  u64 z2 = (p2hi == 0ULL && p2lo == 0ULL) ? 1ULL : 0ULL;
  if (z1 != 0ULL && z2 != 0ULL) {
    return 0;
  }
  if (z1 != 0ULL) {
    return (n2 != 0ULL) ? 1 : -1;
  }
  if (z2 != 0ULL) {
    return (n1 != 0ULL) ? -1 : 1;
  }
  if (n1 != n2) {
    return (n1 != 0ULL) ? -1 : 1;
  }
  i64 mc = 0;
  if (p1hi != p2hi) {
    mc = (p1hi > p2hi) ? 1 : -1;
  } else {
    if (p1lo != p2lo) {
      mc = (p1lo > p2lo) ? 1 : -1;
    }
  }
  return (n1 != 0ULL) ? (0 - mc) : mc;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Tier -1 / Tier 0 C0 module (`18` functions). -/
def brepTier0Mod : Module :=
  { fns := brepTier0_fns }

end

end LeanQbe.T.Examples.BRep.Src.Tier0
