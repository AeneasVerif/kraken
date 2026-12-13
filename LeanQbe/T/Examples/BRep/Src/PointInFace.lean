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
# Exact 2D UV Point-in-Polygon & Signed Moment-Curve Ray Primitives (`BRep/Src/PointInFace.lean`)

Zero-`malloc`, zero-`&local`, acyclic, `<= 6` GPR args/fn Extended C0 Stage-1 kernels:
* `brep_point_in_poly_uv_i128`: exact non-bignum 2D point-in-polygon (`OUTSIDE=0`, `INSIDE=1`,
  `ON_BOUNDARY=2`) using verified `brep_orient2d_i128` (zero epsilon heuristics!).
* `brep_ray_poly_is_simple`: exact ray-surface tangency & coplanar-generator guard
  (`h ≠ 0` and `deg gcd(h, h') = 0` via `Flint`'s `fmpz_poly_derivative` + `fmpz_poly_gcd`!).
* `brep_ray_plane_exact`: exact rational ray-plane hit along deterministic moment-curve ray
  `d_k = (1, k+1, (k+1)^2)`, returning exact `t_out` and exact outward normal sign `sgn(n · d_k)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.PointInFace

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepPointInFace "
#include \"flint_qqbar_types.h\"
#include \"brep_types.h\"

extern i64 brep_orient2d_i128(i64 ax, i64 ay, i64 bx, i64 by, i64 cx, i64 cy);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern u64 bi_is_neg(BiPool *pool, u64 h);
extern u64 br_add(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u8 *fmpz_poly_arena_alloc(FlintArena *arena, u64 bytes);
extern u64 fmpz_poly_is_zero(const fmpz_poly_t *p);
extern u64 fmpz_poly_derivative(FlintPolyCtx *ctx, fmpz_poly_t *res, const fmpz_poly_t *p);
extern u64 fmpz_poly_gcd(FlintPolyCtx *ctx, fmpz_poly_t *res,
                         const fmpz_poly_t *a, const fmpz_poly_t *b);

/* 1. Exact 2D winding-number point-in-polygon over inline 60-bit signed coords.
 * Runtime-guards |coord| < 2^60 on (px, py) and all vertices (returning BREP_ERR_CERT_FAIL = 6).
 * Returns BREP_CLASS_OUTSIDE (0), BREP_CLASS_INSIDE (1), BREP_CLASS_ON_BOUNDARY (2), or
 * BREP_ERR_CERT_FAIL (6) when any coordinate has |coord| >= 2^60. */
u64 brep_point_in_poly_uv_i128(i64 px, i64 py, const i64 *vx, const i64 *vy, u64 n_verts) {
  if (((u64)px + 0x0FFFFFFFFFFFFFFFULL) > 0x1FFFFFFFFFFFFFFEULL ||
      ((u64)py + 0x0FFFFFFFFFFFFFFFULL) > 0x1FFFFFFFFFFFFFFEULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 chk = 0ULL;
  while (chk < n_verts) {
    if (((u64)vx[chk] + 0x0FFFFFFFFFFFFFFFULL) > 0x1FFFFFFFFFFFFFFEULL ||
        ((u64)vy[chk] + 0x0FFFFFFFFFFFFFFFULL) > 0x1FFFFFFFFFFFFFFEULL) {
      return BREP_ERR_CERT_FAIL;
    }
    chk = chk + 1ULL;
  }
  if (n_verts < 3ULL) {
    return BREP_CLASS_OUTSIDE;
  }
  i64 wn = 0;
  u64 i = 0ULL;
  while (i < n_verts) {
    u64 j = (i + 1ULL < n_verts) ? (i + 1ULL) : 0ULL;
    i64 x1 = vx[i];
    i64 y1 = vy[i];
    i64 x2 = vx[j];
    i64 y2 = vy[j];
    i64 o = brep_orient2d_i128(x1, y1, x2, y2, px, py);
    if (o == 0) {
      i64 minx = (x1 < x2) ? x1 : x2;
      i64 maxx = (x1 > x2) ? x1 : x2;
      i64 miny = (y1 < y2) ? y1 : y2;
      i64 maxy = (y1 > y2) ? y1 : y2;
      if (px >= minx && px <= maxx && py >= miny && py <= maxy) {
        return BREP_CLASS_ON_BOUNDARY;
      }
    }
    if (y1 <= py) {
      if (y2 > py && o > 0) {
        wn = wn + 1;
      }
    } else {
      if (y2 <= py && o < 0) {
        wn = wn - 1;
      }
    }
    i = i + 1ULL;
  }
  return (wn != 0) ? BREP_CLASS_INSIDE : BREP_CLASS_OUTSIDE;
}

/* 2. Exact ray-surface tangency & coplanar-generator guard:
 * Sets *simple_out = 1 iff h(t) is NOT identically 0 AND gcd(h, h') has degree 0! */
u64 brep_ray_poly_is_simple(FlintPolyCtx *ctx, u64 *simple_out, const fmpz_poly_t *h) {
  *simple_out = 0ULL;
  if (fmpz_poly_is_zero(h) != 0ULL) {
    return BREP_OK;
  }
  if (h->length <= 2ULL) {
    /* Nonzero constant or linear polynomial is unconditionally squarefree! */
    *simple_out = 1ULL;
    return BREP_OK;
  }
  fmpz_poly_t *dh = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  fmpz_poly_t *g = (fmpz_poly_t *)fmpz_poly_arena_alloc(ctx->arena, sizeof(fmpz_poly_t));
  if ((u64)dh == 0ULL || (u64)g == 0ULL) {
    return BREP_ERR_OOM;
  }
  dh->coeffs = (u64 *)0ULL; dh->length = 0ULL; dh->alloc = 0ULL;
  g->coeffs = (u64 *)0ULL; g->length = 0ULL; g->alloc = 0ULL;
  if (fmpz_poly_derivative(ctx, dh, h) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (fmpz_poly_gcd(ctx, g, h, dh) == 0ULL) {
    return BREP_ERR_OOM;
  }
  if (g->length == 1ULL) {
    *simple_out = 1ULL;
  }
  return BREP_OK;
}

/* 3. Exact rational ray-plane hit along moment-curve ray d_k = (1, k+1, (k+1)^2).
 * plane4 = [a, b, c, d] representing a*x + b*y + c*z + d = 0 (outward normal (a, b, c)).
 * scr must hold >= 8 BigRat slots.
 * Returns BREP_ERR_CERT_FAIL (6) if k_raw >= 2^28, BREP_ERR_DEGENERATE (3) if n . d == 0;
 * else BREP_OK (1) with *t_out = -(n . orig + d)/(n . d), *sgn_out = sgn(n . d). */
u64 brep_ray_plane_exact(BiPool *pool, BigRat *t_out, i64 *sgn_out,
                         const BigRat *plane4, const BigRat *orig3, BigRat *scr) {
  /* Caller encodes ray_k inside scr[7].num (raw u64 < 2^28) to stay <= 6 GPR args! */
  u64 k_raw = scr[7].num;
  if (k_raw >= 268435456ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 kf = (i64)k_raw + 1;
  i64 kf2 = kf * kf;
  u64 h_kf = bi_from_i64(pool, kf);
  u64 h_kf2 = bi_from_i64(pool, kf2);
  if (h_kf == BI_OOM || h_kf2 == BI_OOM) {
    return BREP_ERR_OOM;
  }
  /* scr[0] = (kf, 1), scr[1] = (kf^2, 1) */
  scr[0].num = h_kf; scr[0].den = BI_ONE;
  scr[1].num = h_kf2; scr[1].den = BI_ONE;
  /* den = a*1 + b*kf + c*kf^2 */
  if (br_mul(pool, scr + 2, plane4 + 1, scr) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 3, plane4 + 2, scr + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 4, plane4, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 5, scr + 4, scr + 3) == 0ULL) { return BREP_ERR_OOM; }
  if (scr[5].num == BI_ZERO) {
    *sgn_out = 0;
    return BREP_ERR_DEGENERATE;
  }
  *sgn_out = (bi_is_neg(pool, scr[5].num) != 0ULL) ? -1 : 1;
  /* num = -(a*ox + b*oy + c*oz + d) */
  if (br_mul(pool, scr + 2, plane4, orig3) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 3, plane4 + 1, orig3 + 1) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 4, scr + 2, scr + 3) == 0ULL) { return BREP_ERR_OOM; }
  if (br_mul(pool, scr + 2, plane4 + 2, orig3 + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 3, scr + 4, scr + 2) == 0ULL) { return BREP_ERR_OOM; }
  if (br_add(pool, scr + 4, scr + 3, plane4 + 3) == 0ULL) { return BREP_ERR_OOM; }
  /* t = (0 - scr[4]) / scr[5] */
  scr[6].num = BI_ZERO; scr[6].den = BI_ONE;
  if (br_sub(pool, scr + 2, scr + 6, scr + 4) == 0ULL) { return BREP_ERR_OOM; }
  if (br_div(pool, t_out, scr + 2, scr + 5) == 0ULL) { return BREP_ERR_OOM; }
  return BREP_OK;
}
"

end

end LeanQbe.T.Examples.BRep.Src.PointInFace
