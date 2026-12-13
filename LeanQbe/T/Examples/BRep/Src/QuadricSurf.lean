/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Examples.Flint.Src.ArbHeader
public import LeanQbe.T.Examples.Flint.Src.PolyHeader
public import LeanQbe.T.Examples.Flint.Src.QqbarHeader
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.Tier0
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Examples.Flint.Src.ArbHeader
meta import LeanQbe.T.Examples.Flint.Src.PolyHeader
meta import LeanQbe.T.Examples.Flint.Src.QqbarHeader
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Exact Rational Stereographic `(1,1,2)` Quadrics, Torus Inverse, & 2-ULP Fingerprint Guard
  (`BRep/Src/QuadricSurf.lean`)

Zero-`malloc`, zero-`&local`, `<= 6` GPR args/fn Extended C0 Stage-2a exact surface kernels:
* `brep_f64_ulp_within_2`: pure-GPR dual-arch exact 2-ULP IEEE-754 fingerprint guard (Mode B
  SolveSpace `SShell` quadric recognition check; rejects NaN/Inf unconditionally).
* `brep_stereo_arc90_eval_rat`: exact rational stereographic quarter-circle evaluation
  `x(t) = r*(1 - t^2)/(1 + t^2)`, `y(t) = r*(2*t)/(1 + t^2)` (certifies `x^2 + y^2 = r^2` via
  `Set3Math.stereoArc90_on_circle`!).
* `brep_plane_eval_rat`: exact rational plane frame evaluation `O + u*U + v*V`.
* `brep_torus_inv_rho_rat`: exact pure-rational torus major-radius pullback
  `rho_xy = (||P - C||^2 + R^2 - r^2) / (2 * R)` (**zero square roots!**).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.QuadricSurf

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_quadric_types.h" "
#ifndef LEANQBE_BREP_QUADRIC_TYPES_H
#define LEANQBE_BREP_QUADRIC_TYPES_H

#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

#ifndef BI_TWO
#define BI_TWO 5ULL
#endif

/* Exact rational 3D point / vector (48 bytes = 3 x BigRat). */
typedef struct {
  BigRat x; /* offset 0  */
  BigRat y; /* offset 16 */
  BigRat z; /* offset 32 */
} BrepVec3Rat;

_Static_assert(sizeof(BrepVec3Rat) == 48, \"BrepVec3Rat must be 48 bytes\");

/* Exact rational plane frame: P(u, v) = orig + u*ax_u + v*ax_v (144 bytes). */
typedef struct {
  BrepVec3Rat orig; /* offset 0  */
  BrepVec3Rat ax_u; /* offset 48 */
  BrepVec3Rat ax_v; /* offset 96 */
} BrepPlaneFrameRat;

_Static_assert(sizeof(BrepPlaneFrameRat) == 144, \"BrepPlaneFrameRat must be 144 bytes\");

/* Exact rational torus geometry: center + R_maj + r_min (80 bytes). */
typedef struct {
  BrepVec3Rat center; /* offset 0  */
  BigRat      R_maj;  /* offset 48 */
  BigRat      r_min;  /* offset 64 */
} BrepTorusGeomRat;

_Static_assert(sizeof(BrepTorusGeomRat) == 80, \"BrepTorusGeomRat must be 80 bytes\");

#endif
"

brep_c0! brepQuadricSurf "
#include \"brep_quadric_types.h\"

extern u64 brep_f64_bits_to_key(u64 u);
extern u64 br_add(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);

/* 1. Pure-GPR dual-arch exact 2-ULP IEEE-754 fingerprint guard (Mode B SShell import!).
 * Rejects NaN and +-Inf unconditionally; closes the 0x7FFFFFFFFFFFFFFF gap for negative
 * finite keys (k < 2^63 -> k + 1) so -DBL_TRUE_MIN is 1 ULP from +-0.0. */
u64 brep_f64_ulp_within_2(u64 a_bits, u64 b_bits) {
  u64 exp_mask = 0x7FF0000000000000ULL;
  if ((a_bits & exp_mask) == exp_mask || (b_bits & exp_mask) == exp_mask) {
    return 0ULL;
  }
  u64 ka = brep_f64_bits_to_key(a_bits);
  u64 kb = brep_f64_bits_to_key(b_bits);
  /* Close the 1-slot gap at 0x7FFFFFFFFFFFFFFF so negative keys are contiguous with +-0.0. */
  if (ka < 0x8000000000000000ULL) { ka = ka + 1ULL; }
  if (kb < 0x8000000000000000ULL) { kb = kb + 1ULL; }
  u64 diff = (ka >= kb) ? (ka - kb) : (kb - ka);
  return (diff <= 2ULL) ? 1ULL : 0ULL;
}

/* 2. Exact rational stereographic (1,1,2) quarter-circle evaluation:
 * x_out = r*(1 - t^2)/(1 + t^2), y_out = r*(2*t)/(1 + t^2).
 * scr must hold >= 6 BigRat slots. Returns BREP_OK (1) or BREP_ERR_OOM (0). */
u64 brep_stereo_arc90_eval_rat(BiPool *pool, BigRat *x_out, BigRat *y_out,
                               const BigRat *r, const BigRat *t, BigRat *scr) {
  /* scr[0] = 1, scr[1] = 2 */
  scr[0].num = BI_ONE; scr[0].den = BI_ONE;
  scr[1].num = BI_TWO; scr[1].den = BI_ONE; /* inline +2 = (2 << 1) | 1 = 5 */
  /* scr[2] = t^2 */
  if (br_mul(pool, scr + 2, t, t) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[3] = 1 + t^2 (strictly >= 1 > 0!) */
  if (br_add(pool, scr + 3, scr, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[4] = 1 - t^2 */
  if (br_sub(pool, scr + 4, scr, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[5] = r * (1 - t^2); x_out = scr[5] / (1 + t^2) */
  if (br_mul(pool, scr + 5, r, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, x_out, scr + 5, scr + 3) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[4] = 2 * t; scr[5] = r * (2 * t); y_out = scr[5] / (1 + t^2) */
  if (br_mul(pool, scr + 4, scr + 1, t) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 5, r, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, y_out, scr + 5, scr + 3) == 0ULL) { return BREP_ERR_OOM; }
  return BREP_OK;
}

/* 3. Exact rational plane evaluation: out = frame->orig + u*frame->ax_u + v*frame->ax_v.
 * scr must hold >= 3 BigRat slots. */
u64 brep_plane_eval_rat(BiPool *pool, BrepVec3Rat *out, const BrepPlaneFrameRat *frame,
                        const BigRat *u, const BigRat *v, BigRat *scr) {
  /* X */
  if (br_mul(pool, scr, u, &frame->ax_u.x) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, v, &frame->ax_v.x) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 2, &frame->orig.x, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, &out->x, scr + 2, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  /* Y */
  if (br_mul(pool, scr, u, &frame->ax_u.y) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, v, &frame->ax_v.y) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 2, &frame->orig.y, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, &out->y, scr + 2, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  /* Z */
  if (br_mul(pool, scr, u, &frame->ax_u.z) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, v, &frame->ax_v.z) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 2, &frame->orig.z, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, &out->z, scr + 2, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  return BREP_OK;
}

/* 4. Exact pure-rational torus inverse radius (ZERO square roots!):
 * rho_out = (||pt - center||^2 + R_maj^2 - r_min^2) / (2 * R_maj).
 * Returns BREP_ERR_DEGENERATE (3) if R_maj == 0, BREP_ERR_OOM (0), or BREP_OK (1).
 * scr must hold >= 6 BigRat slots. */
u64 brep_torus_inv_rho_rat(BiPool *pool, BigRat *rho_out, const BrepTorusGeomRat *tor,
                           const BrepVec3Rat *pt, BigRat *scr) {
  if (tor->R_maj.num == BI_ZERO) {
    return BREP_ERR_DEGENERATE;
  }
  /* d = pt - center; scr[3] = dx^2 + dy^2 + dz^2 */
  if (br_sub(pool, scr, &pt->x, &tor->center.x) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 1, scr, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr, &pt->y, &tor->center.y) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 2, scr, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 3, scr + 1, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr, &pt->z, &tor->center.z) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 2, scr, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 1, scr + 3, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[2] = R_maj^2, scr[3] = r_min^2 */
  if (br_mul(pool, scr + 2, &tor->R_maj, &tor->R_maj) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 3, &tor->r_min, &tor->r_min) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[4] = ||d||^2 + R_maj^2 - r_min^2 */
  if (br_add(pool, scr + 5, scr + 1, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_sub(pool, scr + 4, scr + 5, scr + 3) == 0ULL) { return BREP_ERR_OOM; }
  /* scr[0] = 2, scr[5] = 2 * R_maj; rho_out = scr[4] / scr[5] */
  scr[0].num = BI_TWO; scr[0].den = BI_ONE;
  if (br_mul(pool, scr + 5, scr, &tor->R_maj) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, rho_out, scr + 4, scr + 5) == 0ULL) { return BREP_ERR_OOM; }
  return BREP_OK;
}
"

end

end LeanQbe.T.Examples.BRep.Src.QuadricSurf
