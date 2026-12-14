/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * slvs1_krawczyk_checker.h - Dual-compiled C0 / C11 100% pure-GPR verified
 * SLVS1 Krawczyk + Neumann rank/DOF + #certifyBox GD&T posterior certifier.
 *
 * ZERO floating-point IR ops, ZERO AVX2/AVX-512, ZERO recursion, ZERO malloc,
 * ZERO &local, ZERO local arrays, <= 6 GPR args/fn, acyclic call graph.
 * Uses 60-bit shared-exponent pure-GPR dyadic balls (`BrepFb64`, 16 bytes)
 * with exact IEEE-754 binary64 wire decoding/encoding for dual-arch
 * SysV x86-64 + AAPCS64 `Realization byteSem`.
 */
#ifndef LEANQBE_SLVS1_KRAWCZYK_CHECKER_H
#define LEANQBE_SLVS1_KRAWCZYK_CHECKER_H

#include "c0.h"

#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
#define SLVS1_FN static
#else
#define SLVS1_FN static inline
#endif

/* SLVS1 wire ABI constants (matching runtime/slvs1_krawczyk_abi.h verbatim) */
#ifndef SLVS1_MAGIC
#define SLVS1_MAGIC              0x3153564Cu
#endif
#ifndef SLVS1_VERSION
#define SLVS1_VERSION            1u
#endif
#ifndef SLVS1_MAX_VARS
#define SLVS1_MAX_VARS           2048u
#endif
#ifndef SLVS1_MAX_EQS
#define SLVS1_MAX_EQS            2048u
#endif
#ifndef SLVS1_MAX_NODES
#define SLVS1_MAX_NODES          65536u
#endif
#define SLVS1_MAX_CONSTS         65536u
#define SLVS1_MAX_GUARDS         2048u

#ifndef SLVS1_OK_KRAWCZYK
#define SLVS1_OK_KRAWCZYK        1ULL
#define SLVS1_OK_RESIDUAL        2ULL
#define SLVS1_ERR_BAD_WIRE       3ULL
#define SLVS1_ERR_RESIDUAL       4ULL
#define SLVS1_ERR_RANK           5ULL
#define SLVS1_ERR_KRAWCZYK       6ULL
#define SLVS1_ERR_DOMAIN         7ULL
#define SLVS1_ERR_SCRATCH        8ULL
#endif

#ifndef SLVS1_FLAG_RESIDUAL_ONLY
#define SLVS1_FLAG_RESIDUAL_ONLY 1u
#define SLVS1_FLAG_CHECK_BOX_GDT 2u
#endif

#define SLVS1_OP_CONST_U         0u
#define SLVS1_OP_PARAM_U         1u
#define SLVS1_OP_ADD_U           2u
#define SLVS1_OP_SUB_U           3u
#define SLVS1_OP_MUL_U           4u
#define SLVS1_OP_DIV_U           5u
#define SLVS1_OP_NEG_U           6u
#define SLVS1_OP_SQRT_U          7u
#define SLVS1_OP_SQUARE_U        8u

#define SLVS1_HDR_BYTES          64ULL
#define SLVS1_OUT_BYTES          48ULL
#define SLVS1_TMP_BALLS          10ULL
#define SLVS1_TMP_BYTES          160ULL
#define SLVS1_VAR_FIXED          0xFFFFFFFFu

/* Pure-GPR 60-bit shared-exponent ball constants (matching BRep/Src/Header.lean) */
#ifndef BREP_FB64_INDET
#define BREP_FB64_INDET          0xFFFFFFFFu
#define BREP_FB64_MAX_RAD        0x3FFFFFFFu
#define BREP_FB64_MAX_EXP        536870912

typedef struct {
  i64 mid_m;
  u32 rad_m;
  i32 exp;
} BrepFb64;
#endif

/* ============================================================================
 * 1. Alignment-safe byte/word helpers (inlined & pruned in C0)
 * ============================================================================ */

static inline u64 slvs1_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u32 slvs1_rd_u32(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u32 *q = (const u32 *)(p + off);
  return q[0ULL];
#else
  u32 v = 0u;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void slvs1_wr_u32(u8 *p, u64 off, u32 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u32 *q = (u32 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline u64 slvs1_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void slvs1_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline bool slvs1_f64_is_finite(u64 u) {
  return ((u >> 52ULL) & 0x7FFULL) < 0x7FFULL;
}

static inline bool slvs1_f64_is_zero(u64 u) {
  return (u & 0x7FFFFFFFFFFFFFFFULL) == 0ULL;
}

static inline bool slvs1_f64_is_nonneg(u64 u) {
  if (!slvs1_f64_is_finite(u)) {
    return false;
  }
  return slvs1_f64_is_zero(u) || ((u >> 63ULL) == 0ULL);
}

static inline bool slvs1_f64_is_pos(u64 u) {
  if (!slvs1_f64_is_finite(u)) {
    return false;
  }
  return ((u >> 63ULL) == 0ULL) && (u != 0ULL);
}

static inline bool slvs1_f64_lt_one(u64 u) {
  if (!slvs1_f64_is_nonneg(u)) {
    return false;
  }
  if (slvs1_f64_is_zero(u)) {
    return true;
  }
  return u < 0x3FF0000000000000ULL;
}

static inline u64 slvs1_f64_norm_nonneg(u64 u) {
  return slvs1_f64_is_zero(u) ? 0ULL : u;
}

static inline u64 slvs1_f64_max_nonneg(u64 a, u64 b) {
  u64 na = slvs1_f64_norm_nonneg(a);
  u64 nb = slvs1_f64_norm_nonneg(b);
  return (na >= nb) ? na : nb;
}

/* ============================================================================
 * 2. Core Pure-GPR 60-bit Ball Arithmetic (verbatim BRep/Src/Tier0.lean)
 * ============================================================================ */

SLVS1_FN void brep_fb64_set_indet(BrepFb64 *res) {
  res->mid_m = 0;
  res->rad_m = BREP_FB64_INDET;
  res->exp = 0;
}

SLVS1_FN void brep_fb64_pack(BrepFb64 *res, u64 neg, u64 am, u64 rad, i64 exp) {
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

SLVS1_FN void brep_fb64_from_f64_bits(BrepFb64 *res, u64 bits) {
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

SLVS1_FN void brep_fb64_neg(BrepFb64 *res, const BrepFb64 *a) {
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

SLVS1_FN i64 brep_fb64_sgn(const BrepFb64 *a) {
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

SLVS1_FN void brep_fb64_add(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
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

SLVS1_FN void brep_fb64_sub(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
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

SLVS1_FN void brep_fb64_mul(BrepFb64 *res, const BrepFb64 *a, const BrepFb64 *b) {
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

SLVS1_FN void brep_fb64_sqr(BrepFb64 *res, const BrepFb64 *a) {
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

/* ============================================================================
 * 3. Extended Pure-GPR Ball Primitives: nonneg, rad, abs_hi, inv, sqrt, f64
 * ============================================================================ */

SLVS1_FN u64 slvs_ball_nonneg(const BrepFb64 *a) {
  u32 r = a->rad_m;
  if (r == BREP_FB64_INDET) {
    return 0ULL;
  }
  i64 m = a->mid_m;
  i64 r64 = (i64)(u64)r;
  return (m >= r64) ? 1ULL : 0ULL;
}

/* Decode finite nonnegative binary64 bits as zero-centered ball [-r, +r]. */
SLVS1_FN void slvs_ball_from_f64_rad(BrepFb64 *res, u64 bits) {
  u64 neg = bits >> 63ULL;
  u64 bexp = (bits >> 52ULL) & 0x7FFULL;
  u64 frac = bits & 0xFFFFFFFFFFFFFULL;
  if (bexp == 0x7FFULL) {
    brep_fb64_set_indet(res);
    return;
  }
  if (bexp == 0ULL && frac == 0ULL) {
    res->mid_m = 0;
    res->rad_m = 0u;
    res->exp = 0;
    return;
  }
  if (neg != 0ULL) {
    brep_fb64_set_indet(res);
    return;
  }
  if (bexp == 0ULL) {
    brep_fb64_pack(res, 0ULL, 0ULL, frac, -1074);
    return;
  }
  brep_fb64_pack(res, 0ULL, 0ULL, 0x0010000000000000ULL | frac, (i64)bexp - 1075);
}

/* Sound upper-bound ball enclosing U = (|mid_m| + rad_m) * 2^exp >= sup |a|. */
SLVS1_FN void slvs_ball_abs_hi(BrepFb64 *res, const BrepFb64 *a) {
  i64 m = a->mid_m;
  u32 r = a->rad_m;
  i64 e = (i64)a->exp;
  if (r == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 am = (m < 0) ? (0ULL - (u64)m) : (u64)m;
  u64 u = am + (u64)r;
  brep_fb64_pack(res, 0ULL, u, 0ULL, e);
}

/* Exact restoring binary division of 2^(k + 56) by d (2^k <= d < 2^61, k <= 59). */
SLVS1_FN u64 slvs_div_pow2_ceil(u64 k, u64 d, u64 round_up) {
  u64 q = 0ULL;
  u64 rem = 1ULL << k;
  if (rem >= d) {
    rem = rem - d;
    q = 1ULL;
  }
  u64 t = 0ULL;
  while (t < 56ULL) {
    rem = rem << 1ULL;
    q = q << 1ULL;
    if (rem >= d) {
      rem = rem - d;
      q = q + 1ULL;
    }
    t = t + 1ULL;
  }
  if (round_up != 0ULL && rem != 0ULL) {
    q = q + 1ULL;
  }
  return q;
}

/* Pure-GPR ball reciprocal 1 / b (indeterminate if 0 in b). */
SLVS1_FN void slvs_ball_inv(BrepFb64 *res, const BrepFb64 *b) {
  i64 bm = b->mid_m;
  u32 br = b->rad_m;
  i64 be = (i64)b->exp;
  if (br == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 bneg = (bm < 0) ? 1ULL : 0ULL;
  u64 am = (bneg != 0ULL) ? (0ULL - (u64)bm) : (u64)bm;
  u64 r = (u64)br;
  if (am <= r) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 blo = am - r;
  u64 bhi = am + r;
  u64 k = 63ULL - c0_clz64(blo);
  u64 q_lo = slvs_div_pow2_ceil(k, bhi, 0ULL);
  u64 q_hi = slvs_div_pow2_ceil(k, blo, 1ULL);
  u64 mid = (q_lo + q_hi) >> 1ULL;
  u64 rad = ((q_hi - q_lo) + 1ULL) >> 1ULL;
  i64 out_e = (0 - be) - (i64)(k + 56ULL);
  brep_fb64_pack(res, bneg, mid, rad, out_e);
}

/* Exact 128-bit binary-search sqrt of x * 2^shift (x < 2^61, shift in {56, 57}). */
SLVS1_FN u64 slvs_isqrt_shl(u64 x, u64 shift, u64 round_up) {
  u64 x_hi = x >> (64ULL - shift);
  u64 x_lo = x << shift;
  u64 lo = 0ULL;
  u64 hi = 0x1000000000000000ULL;
  u64 t = 0ULL;
  while (t < 60ULL) {
    u64 mid = (lo + hi) >> 1ULL;
    u64 mlo = 0ULL;
    u64 mhi = 0ULL;
    C0_TIE2(mlo, mhi, c0_umul128(mid, mid));
    if (mhi < x_hi || (mhi == x_hi && mlo <= x_lo)) {
      lo = mid;
    } else {
      hi = mid;
    }
    t = t + 1ULL;
  }
  if (round_up != 0ULL) {
    u64 slo = 0ULL;
    u64 shi = 0ULL;
    C0_TIE2(slo, shi, c0_umul128(lo, lo));
    if (shi != x_hi || slo != x_lo) {
      return lo + 1ULL;
    }
  }
  return lo;
}

/* Pure-GPR ball square root sqrt(a) (indeterminate if lo(a) < 0). */
SLVS1_FN void slvs_ball_sqrt(BrepFb64 *res, const BrepFb64 *a) {
  i64 am_s = a->mid_m;
  u32 ar = a->rad_m;
  i64 ae = (i64)a->exp;
  if (ar == BREP_FB64_INDET) {
    brep_fb64_set_indet(res);
    return;
  }
  i64 r64 = (i64)(u64)ar;
  if (am_s < r64) {
    brep_fb64_set_indet(res);
    return;
  }
  u64 alo = (u64)am_s - (u64)ar;
  u64 ahi = (u64)am_s + (u64)ar;
  if (ahi == 0ULL) {
    res->mid_m = 0;
    res->rad_m = 0u;
    res->exp = 0;
    return;
  }
  u64 odd = ((u64)ae) & 1ULL;
  u64 shift = (odd != 0ULL) ? 57ULL : 56ULL;
  i64 diff = ae - (i64)shift;
  i64 half_e = (diff < 0)
    ? (0 - (i64)((0ULL - (u64)diff) >> 1ULL))
    : (i64)((u64)diff >> 1ULL);
  u64 s_lo = slvs_isqrt_shl(alo, shift, 0ULL);
  u64 s_hi = slvs_isqrt_shl(ahi, shift, 1ULL);
  u64 mid = (s_lo + s_hi) >> 1ULL;
  u64 rad = ((s_hi - s_lo) + 1ULL) >> 1ULL;
  brep_fb64_pack(res, 0ULL, mid, rad, half_e);
}

/* Outward-rounded (ceiling) IEEE-754 binary64 bits of U = (|mid_m| + rad_m) * 2^exp. */
SLVS1_FN u64 slvs_ball_abs_hi_f64_bits(const BrepFb64 *a) {
  u32 r = a->rad_m;
  if (r == BREP_FB64_INDET) {
    return 0x7FF0000000000000ULL;
  }
  i64 m = a->mid_m;
  i64 e = (i64)a->exp;
  u64 am = (m < 0) ? (0ULL - (u64)m) : (u64)m;
  u64 u = am + (u64)r;
  if (u == 0ULL) {
    return 0ULL;
  }
  u64 k = 63ULL - c0_clz64(u);
  i64 e_top = e + (i64)k;
  if (e_top > 1023) {
    return 0x7FF0000000000000ULL;
  }
  if (e_top < -1074) {
    return 1ULL;
  }
  if (e_top >= -1022) {
    u64 sig = 0ULL;
    if (k <= 52ULL) {
      sig = u << (52ULL - k);
    } else {
      u64 sh = k - 52ULL;
      u64 mask = (1ULL << sh) - 1ULL;
      u64 nz = ((u & mask) != 0ULL) ? 1ULL : 0ULL;
      sig = (u >> sh) + nz;
      if (sig >= 0x0020000000000000ULL) {
        sig = 0x0010000000000000ULL;
        e_top = e_top + 1;
        if (e_top > 1023) {
          return 0x7FF0000000000000ULL;
        }
      }
    }
    u64 bexp = (u64)(e_top + 1023);
    return (bexp << 52ULL) | (sig & 0xFFFFFFFFFFFFFULL);
  }
  i64 s_sub = e + 1074;
  u64 sub = 0ULL;
  if (s_sub >= 0) {
    sub = u << (u64)s_sub;
  } else {
    u64 rsh = (u64)(0 - s_sub);
    u64 mask = (1ULL << rsh) - 1ULL;
    u64 nz = ((u & mask) != 0ULL) ? 1ULL : 0ULL;
    sub = (u >> rsh) + nz;
  }
  if (sub >= 0x0010000000000000ULL) {
    return 0x0010000000000000ULL;
  }
  return sub;
}

/* ============================================================================
 * 4. SLVS1 Wire Sizing, Scratch Sizing, & Payload Validation
 * ============================================================================ */

SLVS1_FN u64 slvs1_expected_bytes(u64 flags, u64 n_vars, u64 m_eqs,
                                  u64 n_nodes, u64 n_consts, u64 n_guards) {
  if ((flags & ~3ULL) != 0ULL) {
    return 0ULL;
  }
  if (n_vars == 0ULL || n_vars > (u64)SLVS1_MAX_VARS ||
      m_eqs == 0ULL || m_eqs > (u64)SLVS1_MAX_EQS || m_eqs > n_vars ||
      n_nodes == 0ULL || n_nodes > (u64)SLVS1_MAX_NODES ||
      n_consts > (u64)SLVS1_MAX_CONSTS) {
    return 0ULL;
  }
  u64 box_gdt = (flags & (u64)SLVS1_FLAG_CHECK_BOX_GDT) != 0ULL ? 1ULL : 0ULL;
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;
  if (box_gdt != 0ULL) {
    if (n_guards > (u64)SLVS1_MAX_GUARDS) {
      return 0ULL;
    }
  } else {
    if (n_guards != 0ULL) {
      return 0ULL;
    }
  }
  u64 off = SLVS1_HDR_BYTES;
  off = off + 16ULL * n_nodes;
  off = off + 8ULL * n_consts;
  off = off + slvs1_align8(4ULL * m_eqs);
  off = off + slvs1_align8(4ULL * m_eqs);
  off = off + 8ULL * n_vars;
  off = off + 8ULL * m_eqs;
  if (res_only == 0ULL) {
    off = off + 8ULL * m_eqs * m_eqs;
  }
  if (box_gdt != 0ULL) {
    off = off + 8ULL * n_vars;
    if (n_guards > 0ULL) {
      off = off + slvs1_align8(4ULL * n_guards);
    }
  }
  return off;
}

SLVS1_FN u64 slvs1_scratch_bytes(u64 flags, u64 n_vars, u64 m_eqs, u64 n_nodes) {
  u64 off = SLVS1_TMP_BYTES;
  off = off + slvs1_align8(4ULL * n_vars);
  off = off + 16ULL * n_nodes;
  off = off + 16ULL * m_eqs;
  if ((flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) == 0ULL) {
    off = off + 16ULL * n_nodes;
    off = off + 16ULL * m_eqs * m_eqs;
  }
  return off;
}

/* Validate nodes (opcodes, strict topological indices, pad==0), consts, eq_roots, guard_roots. */
SLVS1_FN u64 slvs1_validate_dag(const u8 *in_buf) {
  u64 flags = (u64)slvs1_rd_u32(in_buf, 8ULL);
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 n_guards = (u64)slvs1_rd_u32(in_buf, 28ULL);
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;
  u64 box_gdt = (flags & (u64)SLVS1_FLAG_CHECK_BOX_GDT) != 0ULL ? 1ULL : 0ULL;

  u64 off_nodes = SLVS1_HDR_BYTES;
  u64 off_consts = off_nodes + 16ULL * n_nodes;
  u64 off_eq = off_consts + 8ULL * n_consts;

  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 noff = off_nodes + 16ULL * i;
    u32 op = slvs1_rd_u32(in_buf, noff);
    u64 a = (u64)slvs1_rd_u32(in_buf, noff + 4ULL);
    u64 b = (u64)slvs1_rd_u32(in_buf, noff + 8ULL);
    u32 pad = slvs1_rd_u32(in_buf, noff + 12ULL);
    if (pad != 0u || op > SLVS1_OP_SQUARE_U) {
      return SLVS1_ERR_BAD_WIRE;
    }
    if (op == SLVS1_OP_CONST_U) {
      if (a >= n_consts || b != 0ULL) {
        return SLVS1_ERR_BAD_WIRE;
      }
    } else if (op == SLVS1_OP_PARAM_U) {
      if (a >= n_vars || b != 0ULL) {
        return SLVS1_ERR_BAD_WIRE;
      }
    } else if (op >= SLVS1_OP_NEG_U) {
      if (a >= i || b != 0ULL) {
        return SLVS1_ERR_BAD_WIRE;
      }
    } else {
      if (a >= i || b >= i) {
        return SLVS1_ERR_BAD_WIRE;
      }
    }
    i = i + 1ULL;
  }

  u64 k = 0ULL;
  while (k < n_consts) {
    u64 cb = slvs1_rd_u64(in_buf, off_consts + 8ULL * k);
    if (!slvs1_f64_is_finite(cb)) {
      return SLVS1_ERR_BAD_WIRE;
    }
    k = k + 1ULL;
  }

  u64 r = 0ULL;
  while (r < m_eqs) {
    u64 root = (u64)slvs1_rd_u32(in_buf, off_eq + 4ULL * r);
    if (root >= n_nodes) {
      return SLVS1_ERR_BAD_WIRE;
    }
    r = r + 1ULL;
  }

  if (box_gdt != 0ULL && n_guards > 0ULL) {
    u64 off_g = off_eq + 2ULL * slvs1_align8(4ULL * m_eqs) + 8ULL * n_vars + 8ULL * m_eqs;
    if (res_only == 0ULL) {
      off_g = off_g + 8ULL * m_eqs * m_eqs;
    }
    off_g = off_g + 8ULL * n_vars;
    u64 g = 0ULL;
    while (g < n_guards) {
      u64 gr = (u64)slvs1_rd_u32(in_buf, off_g + 4ULL * g);
      if (gr >= n_nodes) {
        return SLVS1_ERR_BAD_WIRE;
      }
      g = g + 1ULL;
    }
  }
  return 0ULL;
}

/* Validate free_idx distinctness (populating var_to_free), x_star, box_rad, R_mat, x_rad. */
SLVS1_FN u64 slvs1_validate_vars(const u8 *in_buf, u8 *scr_buf) {
  u64 flags = (u64)slvs1_rd_u32(in_buf, 8ULL);
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;
  u64 box_gdt = (flags & (u64)SLVS1_FLAG_CHECK_BOX_GDT) != 0ULL ? 1ULL : 0ULL;

  u64 m_u32_bytes = slvs1_align8(4ULL * m_eqs);
  u64 off_free = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts + m_u32_bytes;
  u64 off_xstar = off_free + m_u32_bytes;
  u64 off_brad = off_xstar + 8ULL * n_vars;
  u64 off_rmat = off_brad + 8ULL * m_eqs;
  u64 off_xrad = off_rmat + ((res_only == 0ULL) ? (8ULL * m_eqs * m_eqs) : 0ULL);

  u64 v = 0ULL;
  while (v < n_vars) {
    slvs1_wr_u32(scr_buf, SLVS1_TMP_BYTES + 4ULL * v, SLVS1_VAR_FIXED);
    u64 xb = slvs1_rd_u64(in_buf, off_xstar + 8ULL * v);
    if (!slvs1_f64_is_finite(xb)) {
      return SLVS1_ERR_BAD_WIRE;
    }
    v = v + 1ULL;
  }

  u64 c = 0ULL;
  while (c < m_eqs) {
    u64 idx = (u64)slvs1_rd_u32(in_buf, off_free + 4ULL * c);
    if (idx >= n_vars) {
      return SLVS1_ERR_BAD_WIRE;
    }
    u32 prev = slvs1_rd_u32(scr_buf, SLVS1_TMP_BYTES + 4ULL * idx);
    if (prev != SLVS1_VAR_FIXED) {
      return SLVS1_ERR_BAD_WIRE;
    }
    slvs1_wr_u32(scr_buf, SLVS1_TMP_BYTES + 4ULL * idx, (u32)c);
    u64 rb = slvs1_rd_u64(in_buf, off_brad + 8ULL * c);
    if (res_only == 0ULL) {
      if (!slvs1_f64_is_pos(rb)) {
        return SLVS1_ERR_BAD_WIRE;
      }
    } else {
      if (!slvs1_f64_is_nonneg(rb)) {
        return SLVS1_ERR_BAD_WIRE;
      }
    }
    c = c + 1ULL;
  }

  if (res_only == 0ULL) {
    u64 m2 = m_eqs * m_eqs;
    u64 p = 0ULL;
    while (p < m2) {
      u64 rv = slvs1_rd_u64(in_buf, off_rmat + 8ULL * p);
      if (!slvs1_f64_is_finite(rv)) {
        return SLVS1_ERR_BAD_WIRE;
      }
      p = p + 1ULL;
    }
  }

  if (box_gdt != 0ULL) {
    u64 k = 0ULL;
    while (k < n_vars) {
      u64 xr = slvs1_rd_u64(in_buf, off_xrad + 8ULL * k);
      if (!slvs1_f64_is_nonneg(xr)) {
        return SLVS1_ERR_BAD_WIRE;
      }
      u32 tag = slvs1_rd_u32(scr_buf, SLVS1_TMP_BYTES + 4ULL * k);
      if (tag != SLVS1_VAR_FIXED && !slvs1_f64_is_zero(xr)) {
        return SLVS1_ERR_BAD_WIRE;
      }
      k = k + 1ULL;
    }
  }
  return 0ULL;
}

/* ============================================================================
 * 5. Forward Ball DAG Evaluation, Residuals, Guards, & Forward-Mode AD
 * ============================================================================ */

SLVS1_FN u64 slvs1_eval_node(const u8 *in_buf, u8 *scr_buf, u64 i, u64 use_box_rad) {
  u64 flags = (u64)slvs1_rd_u32(in_buf, 8ULL);
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;
  u64 box_gdt = (flags & (u64)SLVS1_FLAG_CHECK_BOX_GDT) != 0ULL ? 1ULL : 0ULL;

  u64 off_consts = SLVS1_HDR_BYTES + 16ULL * n_nodes;
  u64 off_xstar = off_consts + 8ULL * n_consts + 2ULL * slvs1_align8(4ULL * m_eqs);
  u64 off_brad = off_xstar + 8ULL * n_vars;
  u64 off_xrad = off_brad + 8ULL * m_eqs + ((res_only == 0ULL) ? (8ULL * m_eqs * m_eqs) : 0ULL);

  BrepFb64 *tmp = (BrepFb64 *)scr_buf;
  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));

  u64 noff = SLVS1_HDR_BYTES + 16ULL * i;
  u32 op = slvs1_rd_u32(in_buf, noff);
  u64 a = (u64)slvs1_rd_u32(in_buf, noff + 4ULL);
  u64 b = (u64)slvs1_rd_u32(in_buf, noff + 8ULL);

  if (op == SLVS1_OP_CONST_U) {
    brep_fb64_from_f64_bits(val + i, slvs1_rd_u64(in_buf, off_consts + 8ULL * a));
  } else if (op == SLVS1_OP_PARAM_U) {
    u32 c = slvs1_rd_u32(scr_buf, SLVS1_TMP_BYTES + 4ULL * a);
    u64 xb = slvs1_rd_u64(in_buf, off_xstar + 8ULL * a);
    if (use_box_rad != 0ULL && c != SLVS1_VAR_FIXED) {
      brep_fb64_from_f64_bits(tmp, xb);
      slvs_ball_from_f64_rad(tmp + 1ULL, slvs1_rd_u64(in_buf, off_brad + 8ULL * (u64)c));
      brep_fb64_add(val + i, tmp, tmp + 1ULL);
    } else if (box_gdt != 0ULL && c == SLVS1_VAR_FIXED) {
      brep_fb64_from_f64_bits(tmp, xb);
      slvs_ball_from_f64_rad(tmp + 1ULL, slvs1_rd_u64(in_buf, off_xrad + 8ULL * a));
      brep_fb64_add(val + i, tmp, tmp + 1ULL);
    } else {
      brep_fb64_from_f64_bits(val + i, xb);
    }
  } else if (op == SLVS1_OP_ADD_U) {
    brep_fb64_add(val + i, val + a, val + b);
  } else if (op == SLVS1_OP_SUB_U) {
    brep_fb64_sub(val + i, val + a, val + b);
  } else if (op == SLVS1_OP_MUL_U) {
    brep_fb64_mul(val + i, val + a, val + b);
  } else if (op == SLVS1_OP_DIV_U) {
    if (brep_fb64_sgn(val + b) == 0) {
      return SLVS1_ERR_DOMAIN;
    }
    slvs_ball_inv(tmp, val + b);
    brep_fb64_mul(val + i, val + a, tmp);
  } else if (op == SLVS1_OP_NEG_U) {
    brep_fb64_neg(val + i, val + a);
  } else if (op == SLVS1_OP_SQRT_U) {
    if (slvs_ball_nonneg(val + a) == 0ULL) {
      return SLVS1_ERR_DOMAIN;
    }
    slvs_ball_sqrt(val + i, val + a);
  } else {
    brep_fb64_sqr(val + i, val + a);
  }

  if (val[i].rad_m == BREP_FB64_INDET) {
    return SLVS1_ERR_DOMAIN;
  }
  return 0ULL;
}

SLVS1_FN u64 slvs1_eval_dag(const u8 *in_buf, u8 *scr_buf, u64 use_box_rad) {
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 err = slvs1_eval_node(in_buf, scr_buf, i, use_box_rad);
    if (err != 0ULL) {
      return err;
    }
    i = i + 1ULL;
  }
  return 0ULL;
}

/* Copy val[eq_roots[r]] -> res[r], check |res[r]| <= eps_res, record max_abs_res in out_buf. */
SLVS1_FN u64 slvs1_check_residuals(const u8 *in_buf, u8 *scr_buf, u8 *out_buf) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 eps_bits = slvs1_rd_u64(in_buf, 32ULL);

  u64 off_eq = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts;
  BrepFb64 *tmp = (BrepFb64 *)scr_buf;
  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  BrepFb64 *res = val + n_nodes;

  brep_fb64_from_f64_bits(tmp, eps_bits);
  u64 max_bits = 0ULL;
  u64 r = 0ULL;
  while (r < m_eqs) {
    u64 root = (u64)slvs1_rd_u32(in_buf, off_eq + 4ULL * r);
    res[r].mid_m = val[root].mid_m;
    res[r].rad_m = val[root].rad_m;
    res[r].exp = val[root].exp;

    slvs_ball_abs_hi(tmp + 1ULL, res + r);
    u64 abits = slvs_ball_abs_hi_f64_bits(res + r);
    if (!slvs1_f64_is_finite(abits)) {
      slvs1_wr_u64(out_buf, 16ULL, 0x7FF0000000000000ULL);
      return SLVS1_ERR_RESIDUAL;
    }
    max_bits = slvs1_f64_max_nonneg(max_bits, abits);
    brep_fb64_sub(tmp + 2ULL, tmp, tmp + 1ULL);
    if (slvs_ball_nonneg(tmp + 2ULL) == 0ULL) {
      slvs1_wr_u64(out_buf, 16ULL, max_bits);
      return SLVS1_ERR_RESIDUAL;
    }
    r = r + 1ULL;
  }
  slvs1_wr_u64(out_buf, 16ULL, max_bits);
  return 0ULL;
}

/* Verify all GD&T guard expressions val[guard_roots[g]] > 0 strictly. */
SLVS1_FN u64 slvs1_check_guards(const u8 *in_buf, const u8 *scr_buf) {
  u64 flags = (u64)slvs1_rd_u32(in_buf, 8ULL);
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 n_guards = (u64)slvs1_rd_u32(in_buf, 28ULL);
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;

  u64 off_g = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts +
              2ULL * slvs1_align8(4ULL * m_eqs) + 8ULL * n_vars + 8ULL * m_eqs;
  if (res_only == 0ULL) {
    off_g = off_g + 8ULL * m_eqs * m_eqs;
  }
  off_g = off_g + 8ULL * n_vars;

  const BrepFb64 *val = (const BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  u64 g = 0ULL;
  while (g < n_guards) {
    u64 gr = (u64)slvs1_rd_u32(in_buf, off_g + 4ULL * g);
    if (brep_fb64_sgn(val + gr) != 1) {
      return SLVS1_ERR_KRAWCZYK;
    }
    g = g + 1ULL;
  }
  return 0ULL;
}

/* Forward-mode interval-slope AD step for node i w.r.t. target_var. */
SLVS1_FN u64 slvs1_ad_node(const u8 *in_buf, u8 *scr_buf, u64 i, u64 target_var) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);

  BrepFb64 *tmp = (BrepFb64 *)scr_buf;
  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  BrepFb64 *d = val + n_nodes + m_eqs;

  u64 noff = SLVS1_HDR_BYTES + 16ULL * i;
  u32 op = slvs1_rd_u32(in_buf, noff);
  u64 a = (u64)slvs1_rd_u32(in_buf, noff + 4ULL);
  u64 b = (u64)slvs1_rd_u32(in_buf, noff + 8ULL);

  if (op == SLVS1_OP_CONST_U) {
    d[i].mid_m = 0;
    d[i].rad_m = 0u;
    d[i].exp = 0;
  } else if (op == SLVS1_OP_PARAM_U) {
    if (a == target_var) {
      brep_fb64_from_f64_bits(d + i, 0x3FF0000000000000ULL);
    } else {
      d[i].mid_m = 0;
      d[i].rad_m = 0u;
      d[i].exp = 0;
    }
  } else if (op == SLVS1_OP_ADD_U) {
    brep_fb64_add(d + i, d + a, d + b);
  } else if (op == SLVS1_OP_SUB_U) {
    brep_fb64_sub(d + i, d + a, d + b);
  } else if (op == SLVS1_OP_MUL_U) {
    brep_fb64_mul(tmp, d + a, val + b);
    brep_fb64_mul(tmp + 1ULL, val + a, d + b);
    brep_fb64_add(d + i, tmp, tmp + 1ULL);
  } else if (op == SLVS1_OP_DIV_U) {
    brep_fb64_mul(tmp, d + a, val + b);
    brep_fb64_mul(tmp + 1ULL, val + a, d + b);
    brep_fb64_sub(tmp + 2ULL, tmp, tmp + 1ULL);
    brep_fb64_sqr(tmp + 3ULL, val + b);
    if (brep_fb64_sgn(tmp + 3ULL) != 1) {
      return SLVS1_ERR_DOMAIN;
    }
    slvs_ball_inv(tmp + 4ULL, tmp + 3ULL);
    brep_fb64_mul(d + i, tmp + 2ULL, tmp + 4ULL);
  } else if (op == SLVS1_OP_NEG_U) {
    brep_fb64_neg(d + i, d + a);
  } else if (op == SLVS1_OP_SQRT_U) {
    if (brep_fb64_sgn(val + a) != 1 || brep_fb64_sgn(val + i) != 1) {
      return SLVS1_ERR_DOMAIN;
    }
    brep_fb64_add(tmp, val + i, val + i);
    if (brep_fb64_sgn(tmp) != 1) {
      return SLVS1_ERR_DOMAIN;
    }
    slvs_ball_inv(tmp + 1ULL, tmp);
    brep_fb64_mul(d + i, d + a, tmp + 1ULL);
  } else {
    brep_fb64_add(tmp, val + a, val + a);
    brep_fb64_mul(d + i, tmp, d + a);
  }

  if (d[i].rad_m == BREP_FB64_INDET) {
    return SLVS1_ERR_DOMAIN;
  }
  return 0ULL;
}

SLVS1_FN u64 slvs1_ad_column(const u8 *in_buf, u8 *scr_buf, u64 col) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);

  u64 off_eq = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts;
  u64 off_free = off_eq + slvs1_align8(4ULL * m_eqs);
  u64 target_var = (u64)slvs1_rd_u32(in_buf, off_free + 4ULL * col);

  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 err = slvs1_ad_node(in_buf, scr_buf, i, target_var);
    if (err != 0ULL) {
      return err;
    }
    i = i + 1ULL;
  }

  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  BrepFb64 *d = val + n_nodes + m_eqs;
  BrepFb64 *jmat = d + n_nodes;

  u64 row = 0ULL;
  while (row < m_eqs) {
    u64 root = (u64)slvs1_rd_u32(in_buf, off_eq + 4ULL * row);
    u64 dst = row * m_eqs + col;
    jmat[dst].mid_m = d[root].mid_m;
    jmat[dst].rad_m = d[root].rad_m;
    jmat[dst].exp = d[root].exp;
    row = row + 1ULL;
  }
  return 0ULL;
}

SLVS1_FN u64 slvs1_ad_jacobian(const u8 *in_buf, u8 *scr_buf) {
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 col = 0ULL;
  while (col < m_eqs) {
    u64 err = slvs1_ad_column(in_buf, scr_buf, col);
    if (err != 0ULL) {
      return err;
    }
    col = col + 1ULL;
  }
  return 0ULL;
}

/* ============================================================================
 * 6. Neumann Contraction & Centered Krawczyk Verification
 * ============================================================================ */

/* Compute w[row] = sum_{k=0}^{m-1} R[row, k] * res[k] into tmp[0] (uses tmp[1..2]). */
SLVS1_FN void slvs1_krawczyk_row_w(const u8 *in_buf, u8 *scr_buf, u64 row) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);

  u64 off_rmat = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts +
                 2ULL * slvs1_align8(4ULL * m_eqs) + 8ULL * n_vars + 8ULL * m_eqs;

  BrepFb64 *tmp = (BrepFb64 *)scr_buf;
  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  BrepFb64 *res = val + n_nodes;

  tmp[0ULL].mid_m = 0;
  tmp[0ULL].rad_m = 0u;
  tmp[0ULL].exp = 0;

  u64 k = 0ULL;
  while (k < m_eqs) {
    u64 rbits = slvs1_rd_u64(in_buf, off_rmat + 8ULL * (row * m_eqs + k));
    brep_fb64_from_f64_bits(tmp + 1ULL, rbits);
    brep_fb64_mul(tmp + 2ULL, tmp + 1ULL, res + k);
    brep_fb64_add(tmp, tmp, tmp + 2ULL);
    k = k + 1ULL;
  }
}

/* Compute (R * J)[row, col] = sum_k R[row, k] * J[k, col] into tmp[5] (uses tmp[6..7]). */
SLVS1_FN void slvs1_krawczyk_rj(const u8 *in_buf, u8 *scr_buf, u64 row, u64 col) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);

  u64 off_rmat = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts +
                 2ULL * slvs1_align8(4ULL * m_eqs) + 8ULL * n_vars + 8ULL * m_eqs;

  BrepFb64 *tmp = (BrepFb64 *)scr_buf;
  BrepFb64 *val = (BrepFb64 *)(scr_buf + SLVS1_TMP_BYTES + slvs1_align8(4ULL * n_vars));
  BrepFb64 *jmat = val + 2ULL * n_nodes + m_eqs;

  tmp[5ULL].mid_m = 0;
  tmp[5ULL].rad_m = 0u;
  tmp[5ULL].exp = 0;

  u64 k = 0ULL;
  while (k < m_eqs) {
    u64 rbits = slvs1_rd_u64(in_buf, off_rmat + 8ULL * (row * m_eqs + k));
    brep_fb64_from_f64_bits(tmp + 6ULL, rbits);
    brep_fb64_mul(tmp + 7ULL, tmp + 6ULL, jmat + (k * m_eqs + col));
    brep_fb64_add(tmp + 5ULL, tmp + 5ULL, tmp + 7ULL);
    k = k + 1ULL;
  }
}

/* Verify row of Neumann contraction (||E||_inf <= kappa_max < 1) and centered Krawczyk box. */
SLVS1_FN u64 slvs1_krawczyk_row_check(const u8 *in_buf, u8 *scr_buf, u64 row, u8 *out_buf) {
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 kmax_bits = slvs1_rd_u64(in_buf, 40ULL);

  u64 off_brad = SLVS1_HDR_BYTES + 16ULL * n_nodes + 8ULL * n_consts +
                 2ULL * slvs1_align8(4ULL * m_eqs) + 8ULL * n_vars;

  BrepFb64 *tmp = (BrepFb64 *)scr_buf;

  u64 row_rad_bits = slvs1_rd_u64(in_buf, off_brad + 8ULL * row);
  u64 cur_rad = slvs1_rd_u64(out_buf, 32ULL);
  slvs1_wr_u64(out_buf, 32ULL, slvs1_f64_max_nonneg(cur_rad, row_rad_bits));

  slvs1_krawczyk_row_w(in_buf, scr_buf, row);

  /* tmp[3] = row_kappa = 0, tmp[4] = row_pert = 0 */
  tmp[3ULL].mid_m = 0;
  tmp[3ULL].rad_m = 0u;
  tmp[3ULL].exp = 0;
  tmp[4ULL].mid_m = 0;
  tmp[4ULL].rad_m = 0u;
  tmp[4ULL].exp = 0;

  u64 col = 0ULL;
  while (col < m_eqs) {
    slvs1_krawczyk_rj(in_buf, scr_buf, row, col);
    if (row == col) {
      brep_fb64_from_f64_bits(tmp + 7ULL, 0x3FF0000000000000ULL);
      brep_fb64_sub(tmp + 6ULL, tmp + 7ULL, tmp + 5ULL);
    } else {
      brep_fb64_neg(tmp + 6ULL, tmp + 5ULL);
    }
    slvs_ball_abs_hi(tmp + 7ULL, tmp + 6ULL);
    brep_fb64_add(tmp + 3ULL, tmp + 3ULL, tmp + 7ULL);

    u64 col_rad_bits = slvs1_rd_u64(in_buf, off_brad + 8ULL * col);
    brep_fb64_from_f64_bits(tmp + 8ULL, col_rad_bits);
    brep_fb64_mul(tmp + 9ULL, tmp + 7ULL, tmp + 8ULL);
    brep_fb64_add(tmp + 4ULL, tmp + 4ULL, tmp + 9ULL);
    col = col + 1ULL;
  }

  /* Check row_kappa < 1.0 (Neumann rank) and row_kappa <= kappa_max */
  if (tmp[3ULL].rad_m == BREP_FB64_INDET) {
    return SLVS1_ERR_RANK;
  }
  u64 krow_bits = slvs_ball_abs_hi_f64_bits(tmp + 3ULL);
  if (!slvs1_f64_is_finite(krow_bits)) {
    return SLVS1_ERR_RANK;
  }
  u64 cur_k = slvs1_rd_u64(out_buf, 24ULL);
  slvs1_wr_u64(out_buf, 24ULL, slvs1_f64_max_nonneg(cur_k, krow_bits));
  if (krow_bits >= 0x3FF0000000000000ULL) {
    return SLVS1_ERR_RANK;
  }
  if (krow_bits > kmax_bits) {
    return SLVS1_ERR_KRAWCZYK;
  }

  /* Check centered Krawczyk inclusion: w + row_pert <= r_row AND -w + row_pert <= r_row */
  if (tmp[0ULL].rad_m == BREP_FB64_INDET || tmp[4ULL].rad_m == BREP_FB64_INDET) {
    return SLVS1_ERR_KRAWCZYK;
  }
  brep_fb64_from_f64_bits(tmp + 5ULL, row_rad_bits);
  brep_fb64_add(tmp + 6ULL, tmp + 4ULL, tmp);
  brep_fb64_sub(tmp + 7ULL, tmp + 5ULL, tmp + 6ULL);
  if (slvs_ball_nonneg(tmp + 7ULL) == 0ULL) {
    return SLVS1_ERR_KRAWCZYK;
  }
  brep_fb64_sub(tmp + 6ULL, tmp + 4ULL, tmp);
  brep_fb64_sub(tmp + 7ULL, tmp + 5ULL, tmp + 6ULL);
  if (slvs_ball_nonneg(tmp + 7ULL) == 0ULL) {
    return SLVS1_ERR_KRAWCZYK;
  }
  return 0ULL;
}

SLVS1_FN u64 slvs1_krawczyk_verify(const u8 *in_buf, u8 *scr_buf, u8 *out_buf) {
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 row = 0ULL;
  while (row < m_eqs) {
    u64 err = slvs1_krawczyk_row_check(in_buf, scr_buf, row, out_buf);
    if (err != 0ULL) {
      return err;
    }
    row = row + 1ULL;
  }
  return SLVS1_OK_KRAWCZYK;
}

/* ============================================================================
 * 7. Top-Level Verified SLVS1 Entrypoint (6-arg pure-GPR ABI)
 * ============================================================================ */

SLVS1_FN u64 slvs1_check_krawczyk_iv64(const u8 *in_buf, u64 in_len,
                                       u8 *scr_buf, u64 scr_len,
                                       u8 *out_buf, u64 out_len) {
  if (out_buf == NULL || out_len < SLVS1_OUT_BYTES) {
    return SLVS1_ERR_BAD_WIRE;
  }
  slvs1_wr_u64(out_buf, 0ULL, SLVS1_ERR_BAD_WIRE);
  slvs1_wr_u64(out_buf, 8ULL, 0ULL);
  slvs1_wr_u64(out_buf, 16ULL, 0ULL);
  slvs1_wr_u64(out_buf, 24ULL, 0ULL);
  slvs1_wr_u64(out_buf, 32ULL, 0ULL);
  slvs1_wr_u64(out_buf, 40ULL, 0ULL);

  if (in_buf == NULL || in_len < SLVS1_HDR_BYTES) {
    return SLVS1_ERR_BAD_WIRE;
  }

  u32 magic = slvs1_rd_u32(in_buf, 0ULL);
  u32 version = slvs1_rd_u32(in_buf, 4ULL);
  u64 flags = (u64)slvs1_rd_u32(in_buf, 8ULL);
  u64 n_vars = (u64)slvs1_rd_u32(in_buf, 12ULL);
  u64 m_eqs = (u64)slvs1_rd_u32(in_buf, 16ULL);
  u64 n_nodes = (u64)slvs1_rd_u32(in_buf, 20ULL);
  u64 n_consts = (u64)slvs1_rd_u32(in_buf, 24ULL);
  u64 n_guards = (u64)slvs1_rd_u32(in_buf, 28ULL);
  u64 eps_bits = slvs1_rd_u64(in_buf, 32ULL);
  u64 kmax_bits = slvs1_rd_u64(in_buf, 40ULL);
  u64 total_bytes = slvs1_rd_u64(in_buf, 48ULL);
  u64 reserved = slvs1_rd_u64(in_buf, 56ULL);

  if (magic != SLVS1_MAGIC || version != SLVS1_VERSION || reserved != 0ULL) {
    return SLVS1_ERR_BAD_WIRE;
  }
  u64 expected = slvs1_expected_bytes(flags, n_vars, m_eqs, n_nodes, n_consts, n_guards);
  if (expected == 0ULL || total_bytes != expected || in_len != expected) {
    return SLVS1_ERR_BAD_WIRE;
  }
  if (!slvs1_f64_is_nonneg(eps_bits)) {
    return SLVS1_ERR_BAD_WIRE;
  }
  u64 res_only = (flags & (u64)SLVS1_FLAG_RESIDUAL_ONLY) != 0ULL ? 1ULL : 0ULL;
  u64 box_gdt = (flags & (u64)SLVS1_FLAG_CHECK_BOX_GDT) != 0ULL ? 1ULL : 0ULL;
  if (res_only == 0ULL) {
    if (!slvs1_f64_is_pos(kmax_bits) || !slvs1_f64_lt_one(kmax_bits)) {
      return SLVS1_ERR_BAD_WIRE;
    }
  } else {
    if (!slvs1_f64_lt_one(kmax_bits)) {
      return SLVS1_ERR_BAD_WIRE;
    }
  }

  u64 scr_needed = slvs1_scratch_bytes(flags, n_vars, m_eqs, n_nodes);
  if (scr_buf == NULL || scr_len < scr_needed) {
    slvs1_wr_u64(out_buf, 0ULL, SLVS1_ERR_SCRATCH);
    return SLVS1_ERR_SCRATCH;
  }

  u64 err = slvs1_validate_dag(in_buf);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }
  err = slvs1_validate_vars(in_buf, scr_buf);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }

  /* Step 2: Residual evaluation on (y*, [P]) */
  err = slvs1_eval_dag(in_buf, scr_buf, 0ULL);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }
  err = slvs1_check_residuals(in_buf, scr_buf, out_buf);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }
  if (res_only != 0ULL) {
    if (box_gdt != 0ULL && n_guards > 0ULL) {
      err = slvs1_check_guards(in_buf, scr_buf);
      if (err != 0ULL) {
        slvs1_wr_u64(out_buf, 0ULL, err);
        return err;
      }
    }
    slvs1_wr_u64(out_buf, 0ULL, SLVS1_OK_RESIDUAL);
    return SLVS1_OK_RESIDUAL;
  }

  /* Step 3: Box evaluation on ([Y], [P]) & GD&T guards */
  err = slvs1_eval_dag(in_buf, scr_buf, 1ULL);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }
  if (box_gdt != 0ULL && n_guards > 0ULL) {
    err = slvs1_check_guards(in_buf, scr_buf);
    if (err != 0ULL) {
      slvs1_wr_u64(out_buf, 0ULL, err);
      return err;
    }
  }

  /* Step 4: Forward-mode interval-slope AD Jacobian J([Y], [P]) */
  err = slvs1_ad_jacobian(in_buf, scr_buf);
  if (err != 0ULL) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }

  /* Step 5: Neumann contraction & centered Krawczyk inclusion */
  err = slvs1_krawczyk_verify(in_buf, scr_buf, out_buf);
  if (err != SLVS1_OK_KRAWCZYK) {
    slvs1_wr_u64(out_buf, 0ULL, err);
    return err;
  }
  slvs1_wr_u64(out_buf, 0ULL, SLVS1_OK_KRAWCZYK);
  slvs1_wr_u64(out_buf, 8ULL, n_vars - m_eqs);
  return SLVS1_OK_KRAWCZYK;
}

#endif /* LEANQBE_SLVS1_KRAWCZYK_CHECKER_H */
