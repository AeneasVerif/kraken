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
# Phase 3d Pure-GPR 2D Algebraic CAD & IA Box-Exclusion Certifier
  (`BRep/Query/Src/Cad2DCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero heap writes (`ml = m` read-only!), `<= 6` GPR
args/fn Extended C0 kernel (`22` functions):
1–8c. Outward-rounded pure-GPR fixed-point dyadic interval helpers (`div_floor_2s`, `div_ceil_2s`,
      `pow_nonneg_lo`, `pow_nonneg_hi`, `pow_lo`, `pow_hi`, `iv_mul_lo`, `iv_mul_hi`,
      `acc_lo_step`, `acc_hi_step`).
9–10. `bq_cad2d_eval_biv_iv_core` & `bq_cad2d_eval_biv_iv`: certified outward-rounded interval
      evaluation of degree `<= 8` bivariate integer polynomials `P(x, y)` on a dyadic box,
      returning `STRICT_POS (+1)`, `STRICT_NEG (-1)`, or `INDET (0)` with zero false positives.
11. `bq_cad2d_check_barriers`: barrier-set pool slice, degree, coefficient, and sign-tag check.
12. `bq_cad2d_check_box_sign_inv`: certifies every barrier is strictly sign-invariant (`±1`,
    matching `req_sign`) across a 2D box cell (zero barrier crossings inside the box).
12b–14. `bq_cad2d_check_one_barrier_nz`, `bq_cad2d_check_root_span`,
        `bq_cad2d_check_one_fiber_span`, & `bq_cad2d_check_fiber_lift`: 1D vertical
        McCallum/Collins fiber-lift verifier over contiguous alternating `SECTOR` spans
        (strictly zero-free) and odd-crossing `ROOT` brackets (strict opposite endpoint signs
        certifying `∃ r ∈ (y_lo, y_hi)` root existence by IVT; `expected_roots` is a certified
        lower bound on real roots along the fiber).
15–16. `bq_cad2d_check_leaves_disjoint`, `bq_cad2d_check_invalid_leaf`, &
       `bq_cad2d_check_quadtree_cover`: exact 2D quadtree/grid partition verifier (containment +
       pairwise non-overlap + exact area sum + `VALID` sign-inv + `INVALID`/`ALL_INVALID`
       violating witness point).
17. `bq_cad2d_check_all`: composite top-level entry point combining barrier-set validation,
    fiber-lift certification, quadtree cover certification, and (in `CAD2D_MODE_ALL`) exact
    cross-linking of `fiber_hdr` (`x_sample`, `y_dom_lo`, `y_dom_hi`) to `quad_hdr.target`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "cad2d_cert_types.h" "
#ifndef LEANQBE_CAD2D_CERT_TYPES_H
#define LEANQBE_CAD2D_CERT_TYPES_H

#include \"brep_types.h\"

#define CAD2D_MAX_DEG      8ULL
#define CAD2D_MAX_SHIFT    16ULL
#define CAD2D_MAX_TERMS    64ULL
#define CAD2D_MAX_BARRIERS 256ULL
#define CAD2D_MAX_POOL     4096ULL
#define CAD2D_MAX_SPANS    256ULL
#define CAD2D_MAX_LEAVES   256ULL

#define CAD2D_MAX_COEFF    268435456LL
#define CAD2D_MAX_IV       1073741824LL
#define CAD2D_MAX_PROD     1152921504606846976LL
#define CAD2D_MAX_ACC      2305843009213693952LL
#define CAD2D_IV_ERR       4611686018427387904LL

#define CAD2D_SIGN_POS     1LL
#define CAD2D_SIGN_NEG     (-1LL)
#define CAD2D_SIGN_INDET   0LL

#define CAD2D_SPAN_SECTOR  0ULL
#define CAD2D_SPAN_ROOT    1ULL

#define CAD2D_LEAF_INVALID     0ULL
#define CAD2D_LEAF_VALID       1ULL
#define CAD2D_LEAF_ALL_INVALID 2ULL

#define CAD2D_MODE_FIBER    1ULL
#define CAD2D_MODE_QUADTREE 2ULL
#define CAD2D_MODE_ALL      3ULL

/* 32-byte LP64 ABI-locked sparse bivariate monomial term: coeff * x^ex * y^ey. */
typedef struct {
  i64 coeff; /* offset 0:  exact integer coefficient (|coeff| <= 2^28) */
  u64 ex;    /* offset 8:  exponent of x (ex + ey <= 8) */
  u64 ey;    /* offset 16: exponent of y (ex + ey <= 8) */
  u64 pad;   /* offset 24: reserved */
} Cad2DTerm;

_Static_assert(sizeof(Cad2DTerm) == 32, \"Cad2DTerm must be 32 bytes\");
_Static_assert(offsetof(Cad2DTerm, coeff) == 0, \"Cad2DTerm.coeff\");
_Static_assert(offsetof(Cad2DTerm, ex) == 8, \"Cad2DTerm.ex\");
_Static_assert(offsetof(Cad2DTerm, ey) == 16, \"Cad2DTerm.ey\");
_Static_assert(offsetof(Cad2DTerm, pad) == 24, \"Cad2DTerm.pad\");

/* 32-byte LP64 ABI-locked 2D dyadic box [x_lo/2^s, x_hi/2^s] x [y_lo/2^s, y_hi/2^s]. */
typedef struct {
  i64 x_lo; /* offset 0 */
  i64 x_hi; /* offset 8 */
  i64 y_lo; /* offset 16 */
  i64 y_hi; /* offset 24 */
} Cad2DBox;

_Static_assert(sizeof(Cad2DBox) == 32, \"Cad2DBox must be 32 bytes\");
_Static_assert(offsetof(Cad2DBox, x_lo) == 0, \"Cad2DBox.x_lo\");
_Static_assert(offsetof(Cad2DBox, x_hi) == 8, \"Cad2DBox.x_hi\");
_Static_assert(offsetof(Cad2DBox, y_lo) == 16, \"Cad2DBox.y_lo\");
_Static_assert(offsetof(Cad2DBox, y_hi) == 24, \"Cad2DBox.y_hi\");

/* 32-byte LP64 ABI-locked bivariate barrier descriptor slicing term_pool[]. */
typedef struct {
  u64 term_off; /* offset 0:  start offset in term_pool[] */
  u64 term_len; /* offset 8:  number of terms (1..64) */
  i64 req_sign; /* offset 16: -1 (STRICT_NEG), 0 (ANY NONZERO), +1 (STRICT_POS) */
  u64 flags;    /* offset 24: reserved */
} Cad2DBarrier;

_Static_assert(sizeof(Cad2DBarrier) == 32, \"Cad2DBarrier must be 32 bytes\");
_Static_assert(offsetof(Cad2DBarrier, term_off) == 0, \"Cad2DBarrier.term_off\");
_Static_assert(offsetof(Cad2DBarrier, term_len) == 8, \"Cad2DBarrier.term_len\");
_Static_assert(offsetof(Cad2DBarrier, req_sign) == 16, \"Cad2DBarrier.req_sign\");
_Static_assert(offsetof(Cad2DBarrier, flags) == 24, \"Cad2DBarrier.flags\");

/* 64-byte LP64 ABI-locked vertical fiber-lift header (1 cache line). */
typedef struct {
  i64 x_sample;       /* offset 0:  fiber sample x coordinate (scaled by 2^scale_shift) */
  i64 y_dom_lo;       /* offset 8:  vertical domain lower bound */
  i64 y_dom_hi;       /* offset 16: vertical domain upper bound (> y_dom_lo) */
  u64 scale_shift;    /* offset 24: dyadic shift s in [0, 16] */
  u64 n_spans;        /* offset 32: number of contiguous fiber spans (1..256) */
  u64 expected_roots; /* offset 40: exact number of odd-crossing ROOT brackets (lower bound) */
  u64 pad0;           /* offset 48 */
  u64 pad1;           /* offset 56 */
} Cad2DFiberHdr;

_Static_assert(sizeof(Cad2DFiberHdr) == 64, \"Cad2DFiberHdr must be 64 bytes\");
_Static_assert(offsetof(Cad2DFiberHdr, x_sample) == 0, \"Cad2DFiberHdr.x_sample\");
_Static_assert(offsetof(Cad2DFiberHdr, y_dom_lo) == 8, \"Cad2DFiberHdr.y_dom_lo\");
_Static_assert(offsetof(Cad2DFiberHdr, y_dom_hi) == 16, \"Cad2DFiberHdr.y_dom_hi\");
_Static_assert(offsetof(Cad2DFiberHdr, scale_shift) == 24, \"Cad2DFiberHdr.scale_shift\");
_Static_assert(offsetof(Cad2DFiberHdr, n_spans) == 32, \"Cad2DFiberHdr.n_spans\");
_Static_assert(offsetof(Cad2DFiberHdr, expected_roots) == 40, \"Cad2DFiberHdr.expected_roots\");

/* 64-byte LP64 ABI-locked vertical fiber span (SECTOR or ROOT bracket, 1 cache line). */
typedef struct {
  i64 y_lo;        /* offset 0:  span lower y */
  i64 y_hi;        /* offset 8:  span upper y (> y_lo) */
  u64 kind;        /* offset 16: CAD2D_SPAN_SECTOR (0) or CAD2D_SPAN_ROOT (1) */
  u64 barrier_idx; /* offset 24: for ROOT, barrier index (< n_barriers) */
  i64 lo_sign;     /* offset 32: for ROOT, strict sign at y_lo in {-1, +1} */
  i64 hi_sign;     /* offset 40: for ROOT, strict sign at y_hi == -lo_sign */
  u64 pad0;        /* offset 48 */
  u64 pad1;        /* offset 56 */
} Cad2DFiberSpan;

_Static_assert(sizeof(Cad2DFiberSpan) == 64, \"Cad2DFiberSpan must be 64 bytes\");
_Static_assert(offsetof(Cad2DFiberSpan, y_lo) == 0, \"Cad2DFiberSpan.y_lo\");
_Static_assert(offsetof(Cad2DFiberSpan, y_hi) == 8, \"Cad2DFiberSpan.y_hi\");
_Static_assert(offsetof(Cad2DFiberSpan, kind) == 16, \"Cad2DFiberSpan.kind\");
_Static_assert(offsetof(Cad2DFiberSpan, barrier_idx) == 24, \"Cad2DFiberSpan.barrier_idx\");
_Static_assert(offsetof(Cad2DFiberSpan, lo_sign) == 32, \"Cad2DFiberSpan.lo_sign\");
_Static_assert(offsetof(Cad2DFiberSpan, hi_sign) == 40, \"Cad2DFiberSpan.hi_sign\");

/* 64-byte LP64 ABI-locked 2D quadtree/grid cover header (1 cache line). */
typedef struct {
  Cad2DBox target;      /* offset 0..31: target parameter box [X0, X1] x [Y0, Y1] */
  u64      scale_shift; /* offset 32:    dyadic shift s in [0, 16] */
  u64      n_leaves;    /* offset 40:    number of leaves (1..256) */
  u64      pad0;        /* offset 48 */
  u64      pad1;        /* offset 56 */
} Cad2DQuadHdr;

_Static_assert(sizeof(Cad2DQuadHdr) == 64, \"Cad2DQuadHdr must be 64 bytes\");
_Static_assert(offsetof(Cad2DQuadHdr, target) == 0, \"Cad2DQuadHdr.target\");
_Static_assert(offsetof(Cad2DQuadHdr, scale_shift) == 32, \"Cad2DQuadHdr.scale_shift\");
_Static_assert(offsetof(Cad2DQuadHdr, n_leaves) == 40, \"Cad2DQuadHdr.n_leaves\");

/* 64-byte LP64 ABI-locked 2D quadtree/grid leaf descriptor (1 cache line). */
typedef struct {
  Cad2DBox box;         /* offset 0..31: leaf box [x_lo, x_hi] x [y_lo, y_hi] */
  i64      wit_x;       /* offset 32:    violating witness x (for INVALID / ALL_INVALID) */
  i64      wit_y;       /* offset 40:    violating witness y (for INVALID / ALL_INVALID) */
  u64      status;      /* offset 48:    0=INVALID, 1=VALID, 2=ALL_INVALID */
  u64      wit_barrier; /* offset 56:    violated barrier index (< n_barriers) */
} Cad2DQuadLeaf;

_Static_assert(sizeof(Cad2DQuadLeaf) == 64, \"Cad2DQuadLeaf must be 64 bytes\");
_Static_assert(offsetof(Cad2DQuadLeaf, box) == 0, \"Cad2DQuadLeaf.box\");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_x) == 32, \"Cad2DQuadLeaf.wit_x\");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_y) == 40, \"Cad2DQuadLeaf.wit_y\");
_Static_assert(offsetof(Cad2DQuadLeaf, status) == 48, \"Cad2DQuadLeaf.status\");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_barrier) == 56, \"Cad2DQuadLeaf.wit_barrier\");

/* 160-byte LP64 ABI-locked composite top-level 2D CAD certificate header. */
typedef struct {
  u64           n_pool_terms; /* offset 0 */
  u64           n_barriers;   /* offset 8 */
  u64           scale_shift;  /* offset 16 */
  u64           mode_flags;   /* offset 24: bit 0=fiber, bit 1=quadtree (1..3) */
  Cad2DFiberHdr fiber_hdr;    /* offset 32..95 */
  Cad2DQuadHdr  quad_hdr;     /* offset 96..159 */
} Cad2DCertHdr;

_Static_assert(sizeof(Cad2DCertHdr) == 160, \"Cad2DCertHdr must be 160 bytes\");
_Static_assert(offsetof(Cad2DCertHdr, n_pool_terms) == 0, \"Cad2DCertHdr.n_pool_terms\");
_Static_assert(offsetof(Cad2DCertHdr, n_barriers) == 8, \"Cad2DCertHdr.n_barriers\");
_Static_assert(offsetof(Cad2DCertHdr, scale_shift) == 16, \"Cad2DCertHdr.scale_shift\");
_Static_assert(offsetof(Cad2DCertHdr, mode_flags) == 24, \"Cad2DCertHdr.mode_flags\");
_Static_assert(offsetof(Cad2DCertHdr, fiber_hdr) == 32, \"Cad2DCertHdr.fiber_hdr\");
_Static_assert(offsetof(Cad2DCertHdr, quad_hdr) == 96, \"Cad2DCertHdr.quad_hdr\");

#endif
"

brep_c0! bqCad2DCert "
#include \"cad2d_cert_types.h\"

/* 1. Exact floor division floor(p / 2^shift) for |p| <= 2^60, shift <= 16. */
i64 bq_cad2d_div_floor_2s(i64 p, u64 shift) {
  if (shift > CAD2D_MAX_SHIFT || p < -CAD2D_MAX_PROD || p > CAD2D_MAX_PROD) {
    return CAD2D_IV_ERR;
  }
  if (shift == 0ULL) {
    return p;
  }
  u64 mask = (1ULL << shift) - 1ULL;
  if (p >= 0LL) {
    u64 u = (u64)p;
    return (i64)(u >> shift);
  }
  u64 mag = (u64)(-p);
  u64 q = (mag + mask) >> shift;
  return -(i64)q;
}

/* 2. Exact ceil division ceil(p / 2^shift) for |p| <= 2^60, shift <= 16. */
i64 bq_cad2d_div_ceil_2s(i64 p, u64 shift) {
  if (shift > CAD2D_MAX_SHIFT || p < -CAD2D_MAX_PROD || p > CAD2D_MAX_PROD) {
    return CAD2D_IV_ERR;
  }
  if (shift == 0ULL) {
    return p;
  }
  u64 mask = (1ULL << shift) - 1ULL;
  if (p >= 0LL) {
    u64 u = (u64)p;
    return (i64)((u + mask) >> shift);
  }
  u64 mag = (u64)(-p);
  u64 q = mag >> shift;
  return -(i64)q;
}

/* 3. Outward lower bound of (a / 2^shift)^exp for 0 <= a <= 2^30, exp <= 8, shift <= 16. */
i64 bq_cad2d_pow_nonneg_lo(i64 a, u64 exp, u64 shift) {
  if (a < 0LL || a > CAD2D_MAX_IV || exp > CAD2D_MAX_DEG || shift > CAD2D_MAX_SHIFT) {
    return CAD2D_IV_ERR;
  }
  i64 acc = (i64)(1ULL << shift);
  u64 i = 0ULL;
  while (i < exp) {
    i64 prod = acc * a;
    acc = bq_cad2d_div_floor_2s(prod, shift);
    if (acc < 0LL || acc > CAD2D_MAX_IV) {
      return CAD2D_IV_ERR;
    }
    i = i + 1ULL;
  }
  return acc;
}

/* 4. Outward upper bound of (a / 2^shift)^exp for 0 <= a <= 2^30, exp <= 8, shift <= 16. */
i64 bq_cad2d_pow_nonneg_hi(i64 a, u64 exp, u64 shift) {
  if (a < 0LL || a > CAD2D_MAX_IV || exp > CAD2D_MAX_DEG || shift > CAD2D_MAX_SHIFT) {
    return CAD2D_IV_ERR;
  }
  i64 acc = (i64)(1ULL << shift);
  u64 i = 0ULL;
  while (i < exp) {
    i64 prod = acc * a;
    acc = bq_cad2d_div_ceil_2s(prod, shift);
    if (acc < 0LL || acc > CAD2D_MAX_IV) {
      return CAD2D_IV_ERR;
    }
    i = i + 1ULL;
  }
  return acc;
}

/* 5. Tight outward lower bound of x^exp on [lo/2^shift, hi/2^shift]. */
i64 bq_cad2d_pow_lo(i64 lo, i64 hi, u64 exp, u64 shift) {
  if (lo > hi || lo < -CAD2D_MAX_IV || hi > CAD2D_MAX_IV ||
      exp > CAD2D_MAX_DEG || shift > CAD2D_MAX_SHIFT) {
    return CAD2D_IV_ERR;
  }
  if (exp == 0ULL) {
    return (i64)(1ULL << shift);
  }
  if ((exp & 1ULL) == 0ULL) {
    if (lo >= 0LL) {
      return bq_cad2d_pow_nonneg_lo(lo, exp, shift);
    }
    if (hi <= 0LL) {
      return bq_cad2d_pow_nonneg_lo(-hi, exp, shift);
    }
    return 0LL;
  }
  if (lo >= 0LL) {
    return bq_cad2d_pow_nonneg_lo(lo, exp, shift);
  }
  i64 hi_mag = bq_cad2d_pow_nonneg_hi(-lo, exp, shift);
  if (hi_mag < 0LL || hi_mag > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  return -hi_mag;
}

/* 6. Tight outward upper bound of x^exp on [lo/2^shift, hi/2^shift]. */
i64 bq_cad2d_pow_hi(i64 lo, i64 hi, u64 exp, u64 shift) {
  if (lo > hi || lo < -CAD2D_MAX_IV || hi > CAD2D_MAX_IV ||
      exp > CAD2D_MAX_DEG || shift > CAD2D_MAX_SHIFT) {
    return CAD2D_IV_ERR;
  }
  if (exp == 0ULL) {
    return (i64)(1ULL << shift);
  }
  if ((exp & 1ULL) == 0ULL) {
    if (lo >= 0LL) {
      return bq_cad2d_pow_nonneg_hi(hi, exp, shift);
    }
    if (hi <= 0LL) {
      return bq_cad2d_pow_nonneg_hi(-lo, exp, shift);
    }
    i64 mag = -lo;
    if (hi > mag) {
      mag = hi;
    }
    return bq_cad2d_pow_nonneg_hi(mag, exp, shift);
  }
  if (hi >= 0LL) {
    return bq_cad2d_pow_nonneg_hi(hi, exp, shift);
  }
  i64 lo_mag = bq_cad2d_pow_nonneg_lo(-hi, exp, shift);
  if (lo_mag < 0LL || lo_mag > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  return -lo_mag;
}

/* 7. Outward lower bound of [alo/2^s, ahi/2^s] * [blo/2^s, bhi/2^s] at scale 2^s. */
i64 bq_cad2d_iv_mul_lo(i64 alo, i64 ahi, i64 blo, i64 bhi, u64 shift) {
  if (alo > ahi || blo > bhi || shift > CAD2D_MAX_SHIFT ||
      alo < -CAD2D_MAX_IV || ahi > CAD2D_MAX_IV ||
      blo < -CAD2D_MAX_IV || bhi > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  i64 p0 = alo * blo;
  i64 p1 = alo * bhi;
  i64 p2 = ahi * blo;
  i64 p3 = ahi * bhi;
  i64 mn = p0;
  if (p1 < mn) {
    mn = p1;
  }
  if (p2 < mn) {
    mn = p2;
  }
  if (p3 < mn) {
    mn = p3;
  }
  i64 r = bq_cad2d_div_floor_2s(mn, shift);
  if (r < -CAD2D_MAX_IV || r > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  return r;
}

/* 8. Outward upper bound of [alo/2^s, ahi/2^s] * [blo/2^s, bhi/2^s] at scale 2^s. */
i64 bq_cad2d_iv_mul_hi(i64 alo, i64 ahi, i64 blo, i64 bhi, u64 shift) {
  if (alo > ahi || blo > bhi || shift > CAD2D_MAX_SHIFT ||
      alo < -CAD2D_MAX_IV || ahi > CAD2D_MAX_IV ||
      blo < -CAD2D_MAX_IV || bhi > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  i64 p0 = alo * blo;
  i64 p1 = alo * bhi;
  i64 p2 = ahi * blo;
  i64 p3 = ahi * bhi;
  i64 mx = p0;
  if (p1 > mx) {
    mx = p1;
  }
  if (p2 > mx) {
    mx = p2;
  }
  if (p3 > mx) {
    mx = p3;
  }
  i64 r = bq_cad2d_div_ceil_2s(mx, shift);
  if (r < -CAD2D_MAX_IV || r > CAD2D_MAX_IV) {
    return CAD2D_IV_ERR;
  }
  return r;
}

/* 8b. Exact term lower-bound accumulation step (4 GPR args, pure register arithmetic). */
i64 bq_cad2d_acc_lo_step(i64 acc, i64 c, i64 mlo, i64 mhi) {
  if (c >= 0LL) {
    return acc + c * mlo;
  }
  return acc + c * mhi;
}

/* 8c. Exact term upper-bound accumulation step (4 GPR args, pure register arithmetic). */
i64 bq_cad2d_acc_hi_step(i64 acc, i64 c, i64 mlo, i64 mhi) {
  if (c >= 0LL) {
    return acc + c * mhi;
  }
  return acc + c * mlo;
}

/* 9. Core outward-rounded bivariate polynomial interval evaluator (6 GPR args, read-only).
 * n_terms_shift encodes (shift << 32) | n_terms. Returns +1, -1, or 0 (INDET). */
i64 bq_cad2d_eval_biv_iv_core(const Cad2DTerm *terms, u64 n_terms_shift,
                              i64 x_lo, i64 x_hi, i64 y_lo, i64 y_hi) {
  u64 n_terms = n_terms_shift & 0xFFFFFFFFULL;
  u64 shift = n_terms_shift >> 32ULL;
  if (n_terms == 0ULL || n_terms > CAD2D_MAX_TERMS || shift > CAD2D_MAX_SHIFT ||
      x_lo > x_hi || y_lo > y_hi ||
      x_lo < -CAD2D_MAX_IV || x_hi > CAD2D_MAX_IV ||
      y_lo < -CAD2D_MAX_IV || y_hi > CAD2D_MAX_IV) {
    return CAD2D_SIGN_INDET;
  }
  i64 acc_lo = 0LL;
  i64 acc_hi = 0LL;
  u64 k = 0ULL;
  while (k < n_terms) {
    i64 c = terms[k].coeff;
    u64 ex = terms[k].ex;
    u64 ey = terms[k].ey;
    if (ex > CAD2D_MAX_DEG || ey > CAD2D_MAX_DEG || ex + ey > CAD2D_MAX_DEG ||
        c < -CAD2D_MAX_COEFF || c > CAD2D_MAX_COEFF) {
      return CAD2D_SIGN_INDET;
    }
    i64 xlp = bq_cad2d_pow_lo(x_lo, x_hi, ex, shift);
    i64 xhp = bq_cad2d_pow_hi(x_lo, x_hi, ex, shift);
    i64 ylp = bq_cad2d_pow_lo(y_lo, y_hi, ey, shift);
    i64 yhp = bq_cad2d_pow_hi(y_lo, y_hi, ey, shift);
    i64 mlo = bq_cad2d_iv_mul_lo(xlp, xhp, ylp, yhp, shift);
    i64 mhi = bq_cad2d_iv_mul_hi(xlp, xhp, ylp, yhp, shift);
    if (mlo < -CAD2D_MAX_IV || mlo > CAD2D_MAX_IV ||
        mhi < -CAD2D_MAX_IV || mhi > CAD2D_MAX_IV) {
      return CAD2D_SIGN_INDET;
    }
    acc_lo = bq_cad2d_acc_lo_step(acc_lo, c, mlo, mhi);
    acc_hi = bq_cad2d_acc_hi_step(acc_hi, c, mlo, mhi);
    if (acc_lo < -CAD2D_MAX_ACC || acc_lo > CAD2D_MAX_ACC ||
        acc_hi < -CAD2D_MAX_ACC || acc_hi > CAD2D_MAX_ACC) {
      return CAD2D_SIGN_INDET;
    }
    k = k + 1ULL;
  }
  if (acc_lo > 0LL) {
    return CAD2D_SIGN_POS;
  }
  if (acc_hi < 0LL) {
    return CAD2D_SIGN_NEG;
  }
  return CAD2D_SIGN_INDET;
}

/* 10. Public certified outward-rounded bivariate polynomial interval evaluator (4 GPR args). */
i64 bq_cad2d_eval_biv_iv(const Cad2DTerm *terms, u64 n_terms,
                         const Cad2DBox *box, u64 shift) {
  if (n_terms == 0ULL || n_terms > CAD2D_MAX_TERMS || shift > CAD2D_MAX_SHIFT) {
    return CAD2D_SIGN_INDET;
  }
  i64 x_lo = box->x_lo;
  i64 x_hi = box->x_hi;
  i64 y_lo = box->y_lo;
  i64 y_hi = box->y_hi;
  u64 packed = (shift << 32ULL) | n_terms;
  return bq_cad2d_eval_biv_iv_core(terms, packed, x_lo, x_hi, y_lo, y_hi);
}

/* 11. Barrier-set structural integrity check (slices, degree <= 8, |coeff| <= 2^28, sign tag). */
u64 bq_cad2d_check_barriers(const Cad2DTerm *term_pool, u64 n_pool_terms,
                            const Cad2DBarrier *barriers, u64 n_barriers) {
  if (n_pool_terms == 0ULL || n_pool_terms > CAD2D_MAX_POOL ||
      n_barriers == 0ULL || n_barriers > CAD2D_MAX_BARRIERS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 b = 0ULL;
  while (b < n_barriers) {
    u64 off = barriers[b].term_off;
    u64 len = barriers[b].term_len;
    i64 req = barriers[b].req_sign;
    if (len == 0ULL || len > CAD2D_MAX_TERMS ||
        off > n_pool_terms || len > n_pool_terms - off) {
      return BREP_ERR_CERT_FAIL;
    }
    if (req < -1LL || req > 1LL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 k = 0ULL;
    while (k < len) {
      i64 c = term_pool[off + k].coeff;
      u64 ex = term_pool[off + k].ex;
      u64 ey = term_pool[off + k].ey;
      if (ex > CAD2D_MAX_DEG || ey > CAD2D_MAX_DEG || ex + ey > CAD2D_MAX_DEG ||
          c < -CAD2D_MAX_COEFF || c > CAD2D_MAX_COEFF) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    b = b + 1ULL;
  }
  return BREP_OK;
}

/* 12. Certify every barrier in barriers[0..n_barriers) is strictly sign-invariant across box. */
u64 bq_cad2d_check_box_sign_inv(const Cad2DTerm *term_pool, u64 n_pool_terms,
                                const Cad2DBarrier *barriers, u64 n_barriers,
                                const Cad2DBox *box, u64 shift) {
  if (n_pool_terms == 0ULL || n_pool_terms > CAD2D_MAX_POOL ||
      n_barriers == 0ULL || n_barriers > CAD2D_MAX_BARRIERS ||
      shift > CAD2D_MAX_SHIFT) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 x_lo = box->x_lo;
  i64 x_hi = box->x_hi;
  i64 y_lo = box->y_lo;
  i64 y_hi = box->y_hi;
  if (x_lo > x_hi || y_lo > y_hi ||
      x_lo < -CAD2D_MAX_IV || x_hi > CAD2D_MAX_IV ||
      y_lo < -CAD2D_MAX_IV || y_hi > CAD2D_MAX_IV) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 k = 0ULL;
  while (k < n_barriers) {
    u64 off = barriers[k].term_off;
    u64 len = barriers[k].term_len;
    i64 req = barriers[k].req_sign;
    if (len == 0ULL || len > CAD2D_MAX_TERMS ||
        off > n_pool_terms || len > n_pool_terms - off) {
      return BREP_ERR_CERT_FAIL;
    }
    if (req < -1LL || req > 1LL) {
      return BREP_ERR_CERT_FAIL;
    }
    i64 sgn = bq_cad2d_eval_biv_iv(term_pool + off, len, box, shift);
    if (sgn == 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (req != 0LL && sgn != req) {
      return BREP_ERR_CERT_FAIL;
    }
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 12b. Helper: verify one barrier is strictly nonzero on [xs,xs] x [y_lo,y_hi] (5 args). */
u64 bq_cad2d_check_one_barrier_nz(const Cad2DTerm *term_pool, u64 n_pool_terms,
                                  const Cad2DBarrier *bar,
                                  const Cad2DFiberHdr *hdr, const Cad2DFiberSpan *sp) {
  u64 off = bar->term_off;
  u64 len = bar->term_len;
  u64 shift = hdr->scale_shift;
  if (len == 0ULL || len > CAD2D_MAX_TERMS || shift > CAD2D_MAX_SHIFT ||
      off > n_pool_terms || len > n_pool_terms - off) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 xs = hdr->x_sample;
  i64 y_lo = sp->y_lo;
  i64 y_hi = sp->y_hi;
  u64 packed = (shift << 32ULL) | len;
  if (bq_cad2d_eval_biv_iv_core(term_pool + off, packed, xs, xs, y_lo, y_hi) == 0LL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 13a. Helper: verify one ROOT fiber span (sign flip on bidx + other barriers nonzero). */
u64 bq_cad2d_check_root_span(const Cad2DTerm *term_pool, u64 n_pool_terms,
                             const Cad2DBarrier *barriers, u64 n_barriers,
                             const Cad2DFiberHdr *hdr, const Cad2DFiberSpan *sp) {
  i64 xs = hdr->x_sample;
  u64 shift = hdr->scale_shift;
  i64 y_lo = sp->y_lo;
  i64 y_hi = sp->y_hi;
  u64 bidx = sp->barrier_idx;
  i64 lo_sgn = sp->lo_sign;
  i64 hi_sgn = sp->hi_sign;
  if (n_pool_terms > CAD2D_MAX_POOL || shift > CAD2D_MAX_SHIFT ||
      n_barriers > CAD2D_MAX_BARRIERS || bidx >= n_barriers || y_lo >= y_hi) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((lo_sgn != 1LL && lo_sgn != -1LL) || hi_sgn != -lo_sgn) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 roff = barriers[bidx].term_off;
  u64 rlen = barriers[bidx].term_len;
  if (rlen == 0ULL || rlen > CAD2D_MAX_TERMS ||
      roff > n_pool_terms || rlen > n_pool_terms - roff) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 rpacked = (shift << 32ULL) | rlen;
  if (bq_cad2d_eval_biv_iv_core(term_pool + roff, rpacked, xs, xs, y_lo, y_lo) != lo_sgn) {
    return BREP_ERR_CERT_FAIL;
  }
  if (bq_cad2d_eval_biv_iv_core(term_pool + roff, rpacked, xs, xs, y_hi, y_hi) != hi_sgn) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 j = 0ULL;
  while (j < n_barriers) {
    if (j != bidx) {
      if (bq_cad2d_check_one_barrier_nz(term_pool, n_pool_terms, &barriers[j], hdr, sp) !=
          BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 13. Verify one fiber span (SECTOR: all barriers nonzero; ROOT: sign flip + others nz). */
u64 bq_cad2d_check_one_fiber_span(const Cad2DTerm *term_pool, u64 n_pool_terms,
                                  const Cad2DBarrier *barriers, u64 n_barriers,
                                  const Cad2DFiberHdr *hdr, const Cad2DFiberSpan *sp) {
  if (n_pool_terms == 0ULL || n_pool_terms > CAD2D_MAX_POOL ||
      n_barriers == 0ULL || n_barriers > CAD2D_MAX_BARRIERS) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 xs = hdr->x_sample;
  i64 yd_lo = hdr->y_dom_lo;
  i64 yd_hi = hdr->y_dom_hi;
  u64 shift = hdr->scale_shift;
  if (shift > CAD2D_MAX_SHIFT ||
      xs < -CAD2D_MAX_IV || xs > CAD2D_MAX_IV ||
      yd_lo < -CAD2D_MAX_IV || yd_lo >= yd_hi || yd_hi > CAD2D_MAX_IV) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 y_lo = sp->y_lo;
  i64 y_hi = sp->y_hi;
  u64 kind = sp->kind;
  if (y_lo < yd_lo || y_lo >= y_hi || y_hi > yd_hi) {
    return BREP_ERR_CERT_FAIL;
  }
  if (kind == CAD2D_SPAN_SECTOR) {
    u64 j = 0ULL;
    while (j < n_barriers) {
      if (bq_cad2d_check_one_barrier_nz(term_pool, n_pool_terms, &barriers[j], hdr, sp) !=
          BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
      j = j + 1ULL;
    }
    return BREP_OK;
  }
  if (kind != CAD2D_SPAN_ROOT) {
    return BREP_ERR_CERT_FAIL;
  }
  if (bq_cad2d_check_root_span(term_pool, n_pool_terms, barriers, n_barriers, hdr, sp) !=
      BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 14. Full 1D vertical McCallum/Collins CAD fiber-lift verifier (6 GPR args). */
u64 bq_cad2d_check_fiber_lift(const Cad2DTerm *term_pool, u64 n_pool_terms,
                              const Cad2DBarrier *barriers, u64 n_barriers,
                              const Cad2DFiberHdr *hdr, const Cad2DFiberSpan *spans) {
  if (n_pool_terms == 0ULL || n_pool_terms > CAD2D_MAX_POOL ||
      n_barriers == 0ULL || n_barriers > CAD2D_MAX_BARRIERS) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 xs = hdr->x_sample;
  i64 yd_lo = hdr->y_dom_lo;
  i64 yd_hi = hdr->y_dom_hi;
  u64 shift = hdr->scale_shift;
  u64 n_spans = hdr->n_spans;
  u64 exp_roots = hdr->expected_roots;
  if (shift > CAD2D_MAX_SHIFT || n_spans == 0ULL || n_spans > CAD2D_MAX_SPANS ||
      xs < -CAD2D_MAX_IV || xs > CAD2D_MAX_IV ||
      yd_lo < -CAD2D_MAX_IV || yd_lo >= yd_hi || yd_hi > CAD2D_MAX_IV) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 cur_y = yd_lo;
  u64 prev_root = 1ULL;
  u64 root_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_spans) {
    i64 y_lo = spans[i].y_lo;
    i64 y_hi = spans[i].y_hi;
    u64 kind = spans[i].kind;
    if (y_lo != cur_y || y_lo >= y_hi || y_hi > yd_hi) {
      return BREP_ERR_CERT_FAIL;
    }
    if (kind == CAD2D_SPAN_ROOT) {
      if (prev_root != 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      prev_root = 1ULL;
      root_cnt = root_cnt + 1ULL;
    } else if (kind == CAD2D_SPAN_SECTOR) {
      prev_root = 0ULL;
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    if (bq_cad2d_check_one_fiber_span(term_pool, n_pool_terms, barriers, n_barriers,
                                      hdr, &spans[i]) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    cur_y = y_hi;
    i = i + 1ULL;
  }
  if (cur_y != yd_hi || prev_root != 0ULL || root_cnt != exp_roots) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 15. Pairwise open-interior non-overlap check across all quadtree leaves (2 GPR args). */
u64 bq_cad2d_check_leaves_disjoint(const Cad2DQuadLeaf *leaves, u64 n_leaves) {
  if (n_leaves == 0ULL || n_leaves > CAD2D_MAX_LEAVES) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < n_leaves) {
    i64 xi0 = leaves[i].box.x_lo;
    i64 xi1 = leaves[i].box.x_hi;
    i64 yi0 = leaves[i].box.y_lo;
    i64 yi1 = leaves[i].box.y_hi;
    u64 j = i + 1ULL;
    while (j < n_leaves) {
      i64 xj0 = leaves[j].box.x_lo;
      i64 xj1 = leaves[j].box.x_hi;
      i64 yj0 = leaves[j].box.y_lo;
      i64 yj1 = leaves[j].box.y_hi;
      if (xi1 > xj0 && xj1 > xi0 && yi1 > yj0 && yj1 > yi0) {
        return BREP_ERR_CERT_FAIL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 15b. Helper: verify one INVALID or ALL_INVALID leaf's witness & optional box check (6 args). */
u64 bq_cad2d_check_invalid_leaf(const Cad2DTerm *term_pool, u64 n_pool_terms,
                                const Cad2DBarrier *barriers, u64 n_barriers,
                                const Cad2DQuadHdr *hdr, const Cad2DQuadLeaf *lf) {
  u64 shift = hdr->scale_shift;
  i64 lx0 = lf->box.x_lo;
  i64 lx1 = lf->box.x_hi;
  i64 ly0 = lf->box.y_lo;
  i64 ly1 = lf->box.y_hi;
  i64 wx = lf->wit_x;
  i64 wy = lf->wit_y;
  u64 st = lf->status;
  u64 wb = lf->wit_barrier;
  if (n_pool_terms > CAD2D_MAX_POOL || n_barriers > CAD2D_MAX_BARRIERS ||
      shift > CAD2D_MAX_SHIFT ||
      (st != CAD2D_LEAF_INVALID && st != CAD2D_LEAF_ALL_INVALID) ||
      wx < lx0 || wx > lx1 || wy < ly0 || wy > ly1 || wb >= n_barriers) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 off = barriers[wb].term_off;
  u64 len = barriers[wb].term_len;
  i64 req = barriers[wb].req_sign;
  if (len == 0ULL || len > CAD2D_MAX_TERMS ||
      off > n_pool_terms || len > n_pool_terms - off) {
    return BREP_ERR_CERT_FAIL;
  }
  if (req != 1LL && req != -1LL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 packed = (shift << 32ULL) | len;
  if (bq_cad2d_eval_biv_iv_core(term_pool + off, packed, wx, wx, wy, wy) != -req) {
    return BREP_ERR_CERT_FAIL;
  }
  if (st == CAD2D_LEAF_ALL_INVALID) {
    if (bq_cad2d_eval_biv_iv(term_pool + off, len, &lf->box, shift) != -req) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  return BREP_OK;
}

/* 16. Complete 2D quadtree/grid partition & barrier-exclusion cover verifier (6 GPR args). */
u64 bq_cad2d_check_quadtree_cover(const Cad2DTerm *term_pool, u64 n_pool_terms,
                                  const Cad2DBarrier *barriers, u64 n_barriers,
                                  const Cad2DQuadHdr *hdr, const Cad2DQuadLeaf *leaves) {
  if (n_pool_terms == 0ULL || n_pool_terms > CAD2D_MAX_POOL ||
      n_barriers == 0ULL || n_barriers > CAD2D_MAX_BARRIERS) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 tx0 = hdr->target.x_lo;
  i64 tx1 = hdr->target.x_hi;
  i64 ty0 = hdr->target.y_lo;
  i64 ty1 = hdr->target.y_hi;
  u64 shift = hdr->scale_shift;
  u64 n_leaves = hdr->n_leaves;
  if (shift > CAD2D_MAX_SHIFT || n_leaves == 0ULL || n_leaves > CAD2D_MAX_LEAVES ||
      tx0 < -CAD2D_MAX_IV || tx0 >= tx1 || tx1 > CAD2D_MAX_IV ||
      ty0 < -CAD2D_MAX_IV || ty0 >= ty1 || ty1 > CAD2D_MAX_IV) {
    return BREP_ERR_CERT_FAIL;
  }
  if (bq_cad2d_check_leaves_disjoint(leaves, n_leaves) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 tw = (u64)(tx1 - tx0);
  u64 th = (u64)(ty1 - ty0);
  u64 total_area = tw * th;
  u64 area_acc = 0ULL;
  u64 i = 0ULL;
  while (i < n_leaves) {
    i64 lx0 = leaves[i].box.x_lo;
    i64 lx1 = leaves[i].box.x_hi;
    i64 ly0 = leaves[i].box.y_lo;
    i64 ly1 = leaves[i].box.y_hi;
    if (lx0 < tx0 || lx0 >= lx1 || lx1 > tx1 ||
        ly0 < ty0 || ly0 >= ly1 || ly1 > ty1) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 lw = (u64)(lx1 - lx0);
    u64 lh = (u64)(ly1 - ly0);
    u64 larea = lw * lh;
    if (larea > total_area - area_acc) {
      return BREP_ERR_CERT_FAIL;
    }
    area_acc = area_acc + larea;
    u64 st = leaves[i].status;
    if (st == CAD2D_LEAF_VALID) {
      if (bq_cad2d_check_box_sign_inv(term_pool, n_pool_terms, barriers, n_barriers,
                                      &leaves[i].box, shift) != BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
    } else if (st == CAD2D_LEAF_INVALID || st == CAD2D_LEAF_ALL_INVALID) {
      if (bq_cad2d_check_invalid_leaf(term_pool, n_pool_terms, barriers, n_barriers,
                                      hdr, &leaves[i]) != BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  if (area_acc != total_area) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 17. Composite top-level 2D CAD certifier (5 GPR args). */
u64 bq_cad2d_check_all(const Cad2DCertHdr *cert,
                       const Cad2DTerm *term_pool,
                       const Cad2DBarrier *barriers,
                       const Cad2DFiberSpan *spans,
                       const Cad2DQuadLeaf *leaves) {
  u64 n_pool = cert->n_pool_terms;
  u64 n_bar = cert->n_barriers;
  u64 shift = cert->scale_shift;
  u64 mode = cert->mode_flags;
  if (shift > CAD2D_MAX_SHIFT || mode == 0ULL || mode > CAD2D_MODE_ALL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (bq_cad2d_check_barriers(term_pool, n_pool, barriers, n_bar) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((mode & CAD2D_MODE_FIBER) != 0ULL) {
    if (cert->fiber_hdr.scale_shift != shift) {
      return BREP_ERR_CERT_FAIL;
    }
    if (bq_cad2d_check_fiber_lift(term_pool, n_pool, barriers, n_bar,
                                  &cert->fiber_hdr, spans) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  if ((mode & CAD2D_MODE_QUADTREE) != 0ULL) {
    if (cert->quad_hdr.scale_shift != shift) {
      return BREP_ERR_CERT_FAIL;
    }
    if (bq_cad2d_check_quadtree_cover(term_pool, n_pool, barriers, n_bar,
                                      &cert->quad_hdr, leaves) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  if (mode == CAD2D_MODE_ALL) {
    i64 fx = cert->fiber_hdr.x_sample;
    i64 fy0 = cert->fiber_hdr.y_dom_lo;
    i64 fy1 = cert->fiber_hdr.y_dom_hi;
    i64 tx0 = cert->quad_hdr.target.x_lo;
    i64 tx1 = cert->quad_hdr.target.x_hi;
    i64 ty0 = cert->quad_hdr.target.y_lo;
    i64 ty1 = cert->quad_hdr.target.y_hi;
    if (fx < tx0 || fx > tx1 || fy0 != ty0 || fy1 != ty1) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  return BREP_OK;
}
"

def bqCad2DCertMod : Module :=
  { fns := bqCad2DCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
