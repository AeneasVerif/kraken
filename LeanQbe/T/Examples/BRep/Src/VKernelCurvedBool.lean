/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBoolHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage P3a Pure-GPR General Face-Level Curved Analytic Boolean Kernel
  (`BRep/Src/VKernelCurvedBool.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 6` GPR args/fn Extended C0 module (`16` functions: `9` public exports + `7` internal helpers):
* Core 128-bit & Surface Validation (`1`–`5`):
  1–4. `umul64_hi`, `mul128_hi`, `cmp_mul128`, `store_sub_mul128`
  5. `brep_vkcb_check_surf` [EXPORT]
* Layer 1 — Exact Plane-Quadric Conic Classification & Certification (`6`):
  6. `brep_vkcb_plane_quadric_conic` [EXPORT]
* Layer 2 — Certified 3D Intersection Curve Residual Verifier Across All 25 Pairs (`7`–`10`):
  7. `brep_vkcb_eval_surf_val_q` [EXPORT]
  8. `brep_vkcb_eval_surf_sign_q` [EXPORT]
  9. `brep_vkcb_surf_tol_ok_q` (internal)
  10. `brep_vkcb_certify_curve_on_pair` [EXPORT]
* Layer 3 — UV Cell Lift/Classify, Boolean Selection, & Watertight Curved Stitch (`11`–`16`):
  11. `brep_vkcb_classify_csg_q` [EXPORT]
  12. `brep_vkcb_lift_uv_and_classify_cells` [EXPORT]
  13. `brep_vkcb_select_bool_faces` [EXPORT]
  14. `brep_vkcb_check_stitch_hes` (internal)
  15. `brep_vkcb_bfs_expand_shell` (internal)
  16. `brep_vkcb_verify_curved_stitch` [EXPORT]
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelCurvedBool "
#include \"brep_vkcb_types.h\"

/* ============================================================================
 * Core 128-Bit Exact Arithmetic & Surface Validator (Fns 1..5)
 * ============================================================================ */

/* 1. Exact unsigned 64x64 -> high 64 bits of floor((ua * ub) / 2^64). */
u64 brep_vkcb_umul64_hi(u64 ua, u64 ub) {
  u64 a0 = ua & 0xFFFFFFFFULL;
  u64 a1 = ua >> 32ULL;
  u64 b0 = ub & 0xFFFFFFFFULL;
  u64 b1 = ub >> 32ULL;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid = (p00 >> 32ULL) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  return p11 + (p01 >> 32ULL) + (p10 >> 32ULL) + (mid >> 32ULL);
}

/* 2. Exact signed 64x64 -> high 64 bits of floor((a * b) / 2^64) (Hacker's Delight). */
i64 brep_vkcb_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vkcb_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 3. Exact 128-bit comparison sign(a * b - c * d) in {-1, 0, +1}. */
i64 brep_vkcb_cmp_mul128(i64 a, i64 b, i64 c, i64 d) {
  i64 h1 = brep_vkcb_mul128_hi(a, b);
  i64 h2 = brep_vkcb_mul128_hi(c, d);
  if (h1 < h2) return 0LL - 1LL;
  if (h1 > h2) return 1LL;
  u64 l1 = (u64)(a * b);
  u64 l2 = (u64)(c * d);
  if (l1 < l2) return 0LL - 1LL;
  if (l1 > l2) return 1LL;
  return 0LL;
}

/* 4. Exact 128-bit difference *out = a * b - c * d (returns 1). */
u64 brep_vkcb_store_sub_mul128(BrepVkabI128 *out, i64 a, i64 b, i64 c, i64 d) {
  u64 l1 = (u64)(a * b);
  i64 h1 = brep_vkcb_mul128_hi(a, b);
  u64 l2 = (u64)(c * d);
  i64 h2 = brep_vkcb_mul128_hi(c, d);
  u64 lo = l1 - l2;
  i64 borrow = 0LL;
  if (l1 < l2) borrow = 1LL;
  i64 hi = h1 - h2 - borrow;
  out->lo = lo;
  out->hi = hi;
  return BREP_OK;
}

/* 5. [EXPORT] Fail-closed exact validator for 128B BrepVkabSurf. */
u64 brep_vkcb_check_surf(const BrepVkabSurf *s) {
  if ((u64)s == 0ULL) return BREP_ERR_DEGENERATE;
  u64 kind = (u64)s->kind;
  u64 sc = s->frame_scale;
  if (kind > (u64)BREP_VKAB_SURF_TORUS) return BREP_ERR_DEGENERATE;
  if (sc == 0ULL || sc > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  i64 cx = s->cx; i64 cy = s->cy; i64 cz = s->cz;
  i64 ux = s->ux; i64 uy = s->uy; i64 uz = s->uz;
  i64 vx = s->vx; i64 vy = s->vy; i64 vz = s->vz;
  i64 wx = s->wx; i64 wy = s->wy; i64 wz = s->wz;
  i64 r1 = s->r1; i64 r2 = s->r2;
  if (((u64)cx + BREP_VKCB_COORD_BOUND) > BREP_VKCB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy + BREP_VKCB_COORD_BOUND) > BREP_VKCB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz + BREP_VKCB_COORD_BOUND) > BREP_VKCB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)r1 + BREP_VKCB_COORD_BOUND) > BREP_VKCB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r2 + BREP_VKCB_COORD_BOUND) > BREP_VKCB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  i64 sci = (i64)sc;
  i64 s2 = sci * sci;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_ERR_DEGENERATE;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_ERR_DEGENERATE;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_ERR_DEGENERATE;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_ERR_DEGENERATE;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_ERR_DEGENERATE;
  if (wx * ux + wy * uy + wz * uz != 0LL) return BREP_ERR_DEGENERATE;
  i64 det = (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz;
  if (det != s2 * sci) return BREP_ERR_DEGENERATE;
  if ((kind == (u64)BREP_VKAB_SURF_CYLINDER || kind == (u64)BREP_VKAB_SURF_SPHERE) &&
      r1 <= 0LL) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == (u64)BREP_VKAB_SURF_CONE && (r1 <= 0LL || r2 <= 0LL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == (u64)BREP_VKAB_SURF_TORUS && (r2 <= 0LL || r2 >= r1)) {
    return BREP_ERR_DEGENERATE;
  }
  return BREP_OK;
}

/* ============================================================================
 * Layer 1: Exact Plane-Quadric Conic Classification & Certification (Fn 6)
 * ============================================================================ */

/* 6. [EXPORT] Exact zero-sqrt Plane-Quadric conic coefficients (i128) & Apollonius kind. */
u64 brep_vkcb_plane_quadric_conic(const BrepVkabSurf *pl, const BrepVkabSurf *q,
                                  BrepVkcbConic2D *out_conic) {
  if ((u64)pl == 0ULL || (u64)q == 0ULL || (u64)out_conic == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_vkcb_check_surf(pl) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkcb_check_surf(q) != BREP_OK) return BREP_ERR_DEGENERATE;
  if ((u64)pl->kind != (u64)BREP_VKAB_SURF_PLANE) return BREP_ERR_DEGENERATE;
  u64 qk = (u64)q->kind;
  if (qk != (u64)BREP_VKAB_SURF_CYLINDER && qk != (u64)BREP_VKAB_SURF_CONE &&
      qk != (u64)BREP_VKAB_SURF_SPHERE) {
    return BREP_ERR_DEGENERATE;
  }
  i64 dx = pl->cx - q->cx;
  i64 dy = pl->cy - q->cy;
  i64 dz = pl->cz - q->cz;
  i64 ax = pl->ux * q->ux + pl->uy * q->uy + pl->uz * q->uz;
  i64 ay = pl->ux * q->vx + pl->uy * q->vy + pl->uz * q->vz;
  i64 az = pl->ux * q->wx + pl->uy * q->wy + pl->uz * q->wz;
  i64 bx = pl->vx * q->ux + pl->vy * q->uy + pl->vz * q->uz;
  i64 by = pl->vx * q->vx + pl->vy * q->vy + pl->vz * q->vz;
  i64 bz = pl->vx * q->wx + pl->vy * q->wy + pl->vz * q->wz;
  i64 cx = dx * q->ux + dy * q->uy + dz * q->uz;
  i64 cy = dx * q->vx + dy * q->vy + dz * q->vz;
  i64 cz = dx * q->wx + dy * q->wy + dz * q->wz;
  i64 nx = pl->wx * q->ux + pl->wy * q->uy + pl->wz * q->uz;
  i64 ny = pl->wx * q->vx + pl->wy * q->vy + pl->wz * q->vz;
  i64 nz = pl->wx * q->wx + pl->wy * q->wy + pl->wz * q->wz;
  i64 hs = dx * pl->wx + dy * pl->wy + dz * pl->wz;
  u64 kind = BREP_VKCB_CONIC_EMPTY;
  i64 disc_sgn = 0LL;
  if (qk == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 r1s = (i64)q->frame_scale * q->r1;
    brep_vkcb_store_sub_mul128(&out_conic->a, 1LL, ax * ax + ay * ay, 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->b, 1LL, 2LL * (ax * bx + ay * by), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->c, 1LL, bx * bx + by * by, 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->d, 1LL, 2LL * (ax * cx + ay * cy), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->e, 1LL, 2LL * (bx * cx + by * cy), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->f, 1LL, cx * cx + cy * cy, r1s, r1s);
    if (nz != 0LL) {
      disc_sgn = 0LL - 1LL;
      if (nx == 0LL && ny == 0LL) {
        kind = BREP_VKCB_CONIC_CIRCLE;
      } else {
        kind = BREP_VKCB_CONIC_ELLIPSE;
      }
    } else {
      disc_sgn = 0LL;
      i64 pr1 = (i64)pl->frame_scale * q->r1;
      i64 h2 = hs * hs;
      i64 r2 = pr1 * pr1;
      if (h2 < r2) {
        kind = BREP_VKCB_CONIC_PAIR_OF_LINES;
      } else if (h2 == r2) {
        kind = BREP_VKCB_CONIC_LINE;
      } else {
        kind = BREP_VKCB_CONIC_EMPTY;
      }
    }
  } else if (qk == (u64)BREP_VKAB_SURF_CONE) {
    i64 r1_2 = q->r1 * q->r1;
    i64 r2_2 = q->r2 * q->r2;
    brep_vkcb_store_sub_mul128(&out_conic->a, r2_2, ax * ax + ay * ay, r1_2, az * az);
    brep_vkcb_store_sub_mul128(&out_conic->b, r2_2, 2LL * (ax * bx + ay * by),
                               r1_2, 2LL * (az * bz));
    brep_vkcb_store_sub_mul128(&out_conic->c, r2_2, bx * bx + by * by, r1_2, bz * bz);
    brep_vkcb_store_sub_mul128(&out_conic->d, r2_2, 2LL * (ax * cx + ay * cy),
                               r1_2, 2LL * (az * cz));
    brep_vkcb_store_sub_mul128(&out_conic->e, r2_2, 2LL * (bx * cx + by * cy),
                               r1_2, 2LL * (bz * cz));
    brep_vkcb_store_sub_mul128(&out_conic->f, r2_2, cx * cx + cy * cy, r1_2, cz * cz);
    i64 sig = brep_vkcb_cmp_mul128(r2_2, nz * nz, r1_2, nx * nx + ny * ny);
    disc_sgn = 0LL - sig;
    if (hs != 0LL) {
      if (sig > 0LL) {
        if (nx == 0LL && ny == 0LL) {
          kind = BREP_VKCB_CONIC_CIRCLE;
        } else {
          kind = BREP_VKCB_CONIC_ELLIPSE;
        }
      } else if (sig == 0LL) {
        kind = BREP_VKCB_CONIC_PARABOLA;
      } else {
        kind = BREP_VKCB_CONIC_HYPERBOLA;
      }
    } else {
      if (sig > 0LL) {
        kind = BREP_VKCB_CONIC_POINT;
      } else if (sig == 0LL) {
        kind = BREP_VKCB_CONIC_LINE;
      } else {
        kind = BREP_VKCB_CONIC_PAIR_OF_LINES;
      }
    }
  } else {
    i64 r1s = (i64)q->frame_scale * q->r1;
    brep_vkcb_store_sub_mul128(&out_conic->a, 1LL, ax * ax + ay * ay + az * az, 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->b, 1LL, 2LL * (ax * bx + ay * by + az * bz), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->c, 1LL, bx * bx + by * by + bz * bz, 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->d, 1LL, 2LL * (ax * cx + ay * cy + az * cz), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->e, 1LL, 2LL * (bx * cx + by * cy + bz * cz), 0LL, 0LL);
    brep_vkcb_store_sub_mul128(&out_conic->f, 1LL, cx * cx + cy * cy + cz * cz, r1s, r1s);
    disc_sgn = 0LL - 1LL;
    i64 pr1 = (i64)pl->frame_scale * q->r1;
    i64 h2 = hs * hs;
    i64 r2 = pr1 * pr1;
    if (h2 < r2) {
      kind = BREP_VKCB_CONIC_CIRCLE;
    } else if (h2 == r2) {
      kind = BREP_VKCB_CONIC_POINT;
    } else {
      kind = BREP_VKCB_CONIC_EMPTY;
    }
  }
  out_conic->kind = kind;
  out_conic->disc_sgn = disc_sgn;
  out_conic->apex_dist = hs;
  u64 fl = 0ULL;
  if (kind >= BREP_VKCB_CONIC_CIRCLE) fl = 1ULL;
  out_conic->flags = fl;
  return BREP_OK;
}

/* ============================================================================
 * Layer 2: Exact Rational 5-Surface Value & 25-Pair Curve Verifier (Fns 7..10)
 * ============================================================================ */

/* 7. [EXPORT] Exact signed 128-bit rational implicit value F_S(p/q) + sign (all 5 surfaces). */
u64 brep_vkcb_eval_surf_val_q(const BrepVkabSurf *s, i64 px, i64 py, i64 pz,
                              u64 q, BrepVkcbEvalOut *out) {
  if ((u64)s == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if (q == 0ULL || q > BREP_VKCB_MAX_Q) return BREP_ERR_DEGENERATE;
  if (brep_vkcb_check_surf(s) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 sc = s->frame_scale;
  if (q * sc > BREP_VKCB_MAX_QS) return BREP_ERR_DEGENERATE;
  u64 bnd = BREP_VKCB_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  if (((u64)px + bnd) > spn) return BREP_ERR_DEGENERATE;
  if (((u64)py + bnd) > spn) return BREP_ERR_DEGENERATE;
  if (((u64)pz + bnd) > spn) return BREP_ERR_DEGENERATE;
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)sc;
  u64 kind = (u64)s->kind;
  i64 sgn = 0LL;
  u64 qscale = q;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    brep_vkcb_store_sub_mul128(&out->val, 1LL, lz, 0LL, 0LL);
    if (lz < 0LL) { sgn = 0LL - 1LL; } else { if (lz > 0LL) sgn = 1LL; }
    qscale = q;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 qsr1 = qsc * s->r1;
    i64 rho2 = lx * lx + ly * ly;
    brep_vkcb_store_sub_mul128(&out->val, 1LL, rho2, qsr1, qsr1);
    sgn = brep_vkcb_cmp_mul128(1LL, rho2, qsr1, qsr1);
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 r1_2 = s->r1 * s->r1;
    i64 r2_2 = s->r2 * s->r2;
    brep_vkcb_store_sub_mul128(&out->val, r2_2, rho2, r1_2, lz2);
    sgn = brep_vkcb_cmp_mul128(r2_2, rho2, r1_2, lz2);
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 qsr1 = qsc * s->r1;
    i64 d2 = lx * lx + ly * ly + lz * lz;
    brep_vkcb_store_sub_mul128(&out->val, 1LL, d2, qsr1, qsr1);
    sgn = brep_vkcb_cmp_mul128(1LL, d2, qsr1, qsr1);
    qscale = q * q;
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 qsr1 = qsc * s->r1;
    i64 qsr2 = qsc * s->r2;
    i64 qsr1_2 = qsr1 * qsr1;
    i64 qsr2_2 = qsr2 * qsr2;
    i64 qv = rho2 + lz2 + qsr1_2 - qsr2_2;
    brep_vkcb_store_sub_mul128(&out->val, qv, qv, 4LL * qsr1_2, rho2);
    sgn = brep_vkcb_cmp_mul128(qv, qv, 4LL * qsr1_2, rho2);
    u64 q2 = q * q;
    qscale = q2 * q2;
  }
  out->sign = sgn;
  out->q_scale = qscale;
  return BREP_OK;
}

/* 8. [EXPORT] Exact rational 5-surface sign {-1, 0, +1} with optional inward flip (0/1). */
i64 brep_vkcb_eval_surf_sign_q(const BrepVkabSurf *s, i64 px, i64 py, i64 pz,
                               u64 q, u64 inward) {
  if ((u64)s == 0ULL || q == 0ULL || q > BREP_VKCB_MAX_Q || inward > 1ULL) {
    return BREP_VKCB_EVAL_ERR;
  }
  if (brep_vkcb_check_surf(s) != BREP_OK) return BREP_VKCB_EVAL_ERR;
  u64 sc = s->frame_scale;
  if (q * sc > BREP_VKCB_MAX_QS) return BREP_VKCB_EVAL_ERR;
  u64 bnd = BREP_VKCB_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  if (((u64)px + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  if (((u64)py + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  if (((u64)pz + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)sc;
  u64 kind = (u64)s->kind;
  i64 sgn = 0LL;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    if (lz < 0LL) { sgn = 0LL - 1LL; } else { if (lz > 0LL) sgn = 1LL; }
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 qsr1 = qsc * s->r1;
    i64 val = (lx * lx + ly * ly) - qsr1 * qsr1;
    if (val < 0LL) { sgn = 0LL - 1LL; } else { if (val > 0LL) sgn = 1LL; }
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 r1_2 = s->r1 * s->r1;
    i64 r2_2 = s->r2 * s->r2;
    sgn = brep_vkcb_cmp_mul128(r2_2, rho2, r1_2, lz2);
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 qsr1 = qsc * s->r1;
    i64 val = (lx * lx + ly * ly + lz * lz) - qsr1 * qsr1;
    if (val < 0LL) { sgn = 0LL - 1LL; } else { if (val > 0LL) sgn = 1LL; }
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 qsr1 = qsc * s->r1;
    i64 qsr2 = qsc * s->r2;
    i64 qsr1_2 = qsr1 * qsr1;
    i64 qsr2_2 = qsr2 * qsr2;
    i64 qv = rho2 + lz2 + qsr1_2 - qsr2_2;
    sgn = brep_vkcb_cmp_mul128(qv, qv, 4LL * qsr1_2, rho2);
  }
  if (inward != 0ULL) return 0LL - sgn;
  return sgn;
}

/* 9. Exact cross-multiplied integer tolerance check |F_s(pt)| <= tol_num / tol_den (1/0). */
u64 brep_vkcb_surf_tol_ok_q(const BrepVkabSurf *s, const BrepVkcbCurveSample *pt,
                            u64 tol_num, u64 tol_den) {
  u64 q = pt->q;
  if (q == 0ULL || q > BREP_VKCB_CURVE_MAX_Q) return 0ULL;
  u64 sc = s->frame_scale;
  if (q * sc > BREP_VKCB_MAX_QS) return 0ULL;
  u64 bnd = BREP_VKCB_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  i64 px = pt->x_q; i64 py = pt->y_q; i64 pz = pt->z_q;
  if (((u64)px + bnd) > spn) return 0ULL;
  if (((u64)py + bnd) > spn) return 0ULL;
  if (((u64)pz + bnd) > spn) return 0ULL;
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)sc;
  u64 kind = (u64)s->kind;
  i64 a = 1LL; i64 b = 0LL; i64 c = 0LL; i64 d = 0LL;
  u64 qscale = q;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    a = 1LL; b = lz; c = 0LL; d = 0LL;
    qscale = q;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 qsr1 = qsc * s->r1;
    a = 1LL; b = lx * lx + ly * ly; c = qsr1; d = qsr1;
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    a = s->r2 * s->r2; b = lx * lx + ly * ly;
    c = s->r1 * s->r1; d = lz * lz;
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 qsr1 = qsc * s->r1;
    a = 1LL; b = lx * lx + ly * ly + lz * lz; c = qsr1; d = qsr1;
    qscale = q * q;
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 qsr1 = qsc * s->r1;
    i64 qsr2 = qsc * s->r2;
    i64 qsr1_2 = qsr1 * qsr1;
    i64 qsr2_2 = qsr2 * qsr2;
    i64 qv = rho2 + lz2 + qsr1_2 - qsr2_2;
    a = qv; b = qv; c = 4LL * qsr1_2; d = rho2;
    u64 q2 = q * q;
    qscale = q2 * q2;
  }
  u64 l1 = (u64)(a * b);
  i64 h1 = brep_vkcb_mul128_hi(a, b);
  u64 l2 = (u64)(c * d);
  i64 h2 = brep_vkcb_mul128_hi(c, d);
  u64 lo = l1 - l2;
  i64 brw = 0LL;
  if (l1 < l2) brw = 1LL;
  i64 hi = h1 - h2 - brw;
  u64 alo = lo;
  u64 ahi = (u64)hi;
  if (hi < 0LL) {
    alo = 0ULL - lo;
    u64 cneg = 0ULL;
    if (lo != 0ULL) cneg = 1ULL;
    ahi = (0ULL - (u64)hi) - cneg;
  }
  u64 rhs = tol_num * qscale;
  if (ahi != 0ULL || alo > rhs) return 0ULL;
  if (brep_vkcb_umul64_hi(alo, tol_den) != 0ULL) return 0ULL;
  if (alo * tol_den > rhs) return 0ULL;
  return 1ULL;
}

/* 10. [EXPORT] Certify all sample points on an intersection edge for ANY of 25 surface pairs. */
u64 brep_vkcb_certify_curve_on_pair(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                    const BrepVkcbCurveSample *pts, u64 n_pts,
                                    u64 tol_num, u64 tol_den) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)pts == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_pts < 2ULL || n_pts > BREP_VKCB_MAX_SAMPLES) return BREP_ERR_CERT_FAIL;
  if (tol_num > BREP_VKCB_MAX_TOL || tol_den == 0ULL || tol_den > BREP_VKCB_MAX_TOL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_vkcb_check_surf(sa) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkcb_check_surf(sb) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < n_pts) {
    if (brep_vkcb_surf_tol_ok_q(sa, &pts[k], tol_num, tol_den) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_vkcb_surf_tol_ok_q(sb, &pts[k], tol_num, tol_den) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (k > 0ULL) {
      i64 q0 = (i64)pts[k - 1ULL].q;
      i64 q1 = (i64)pts[k].q;
      if (pts[k - 1ULL].x_q * q1 == pts[k].x_q * q0 &&
          pts[k - 1ULL].y_q * q1 == pts[k].y_q * q0 &&
          pts[k - 1ULL].z_q * q1 == pts[k].z_q * q0) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Layer 3: UV Cell Lift/Classify, Boolean Selection, & Curved Stitch (Fns 11..16)
 * ============================================================================ */

/* 11. [EXPORT] Bottom-up CSG DAG sign {-1, 0, +1} at rational (px/q, py/q, pz/q) (or 2/5 err). */
i64 brep_vkcb_classify_csg_q(const BrepVkabSolidDesc *solid, i64 px, i64 py, i64 pz,
                             u64 q, const BrepVkcbCsgScratch *scratch) {
  if ((u64)solid == 0ULL || (u64)scratch == 0ULL || (u64)scratch->buf == 0ULL) {
    return BREP_VKCB_EVAL_ERR;
  }
  u64 ns = solid->n_surfs;
  u64 nn = solid->n_nodes;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT || nn == 0ULL || nn > BREP_VKAB_MAX_NODES) {
    return BREP_VKCB_EVAL_ERR;
  }
  if ((u64)solid->surfs == 0ULL || (u64)solid->nodes == 0ULL) return BREP_VKCB_EVAL_ERR;
  if (scratch->cap < nn) return BREP_VKCB_CAP_ERR;
  if (q == 0ULL || q > BREP_VKCB_MAX_Q) return BREP_VKCB_EVAL_ERR;
  u64 bnd = BREP_VKCB_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  if (((u64)px + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  if (((u64)py + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  if (((u64)pz + bnd) > spn) return BREP_VKCB_EVAL_ERR;
  const BrepVkabSurf *surfs = solid->surfs;
  const BrepVkabCsgNode *nodes = solid->nodes;
  i64 *buf = scratch->buf;
  i64 qi = (i64)q;
  u64 i = 0ULL;
  while (i < nn) {
    u64 op = nodes[i].op;
    u64 l = nodes[i].left_idx;
    u64 r = nodes[i].right_idx;
    i64 res = 1LL;
    if (op == BREP_VKAB_CSG_LEAF) {
      if (l >= ns || r > 1ULL) return BREP_VKCB_EVAL_ERR;
      res = brep_vkcb_eval_surf_sign_q(&surfs[l], px, py, pz, q, r);
      if (res == BREP_VKCB_EVAL_ERR) return BREP_VKCB_EVAL_ERR;
      if (nodes[i].has_slab != 0ULL) {
        if (nodes[i].has_slab > 1ULL) return BREP_VKCB_EVAL_ERR;
        i64 zlo = nodes[i].z_lo;
        i64 zhi = nodes[i].z_hi;
        if (zlo >= zhi) return BREP_VKCB_EVAL_ERR;
        if (((u64)zlo + BREP_VKCB_SLAB_BOUND) > BREP_VKCB_SLAB_SPAN) return BREP_VKCB_EVAL_ERR;
        if (((u64)zhi + BREP_VKCB_SLAB_BOUND) > BREP_VKCB_SLAB_SPAN) return BREP_VKCB_EVAL_ERR;
        i64 lz = (px - qi * surfs[l].cx) * surfs[l].wx +
                 (py - qi * surfs[l].cy) * surfs[l].wy +
                 (pz - qi * surfs[l].cz) * surfs[l].wz;
        i64 qzlo = qi * zlo;
        i64 qzhi = qi * zhi;
        i64 slab_s = 0LL - 1LL;
        if (lz < qzlo || lz > qzhi) {
          slab_s = 1LL;
        } else if (lz == qzlo || lz == qzhi) {
          slab_s = 0LL;
        }
        if (res < slab_s) res = slab_s;
      }
    } else if (op == BREP_VKAB_CSG_UNION) {
      if (l >= i || r >= i) return BREP_VKCB_EVAL_ERR;
      i64 sa = buf[l]; i64 sb = buf[r];
      res = (sb < sa) ? sb : sa;
    } else if (op == BREP_VKAB_CSG_INTER) {
      if (l >= i || r >= i) return BREP_VKCB_EVAL_ERR;
      i64 sa = buf[l]; i64 sb = buf[r];
      res = (sa < sb) ? sb : sa;
    } else if (op == BREP_VKAB_CSG_DIFF) {
      if (l >= i || r >= i) return BREP_VKCB_EVAL_ERR;
      i64 sa = buf[l]; i64 nsb = 0LL - buf[r];
      res = (sa < nsb) ? nsb : sa;
    } else if (op == BREP_VKAB_CSG_COMP) {
      if (l >= i) return BREP_VKCB_EVAL_ERR;
      res = 0LL - buf[l];
    } else {
      return BREP_VKCB_EVAL_ERR;
    }
    buf[i] = res;
    i = i + 1ULL;
  }
  return buf[nn - 1ULL];
}

/* 12. [EXPORT] Lift 2D rational UV cell witnesses via exact 5-surface chart & classify. */
u64 brep_vkcb_lift_uv_and_classify_cells(const BrepVkabSurf *face_surf,
                                         const BrepVkabSolidDesc *other_sol,
                                         const BrepVkcbUvCell *cells, u64 n_cells,
                                         i64 *out_cls, const BrepVkcbCsgScratch *scratch) {
  if ((u64)face_surf == 0ULL || (u64)other_sol == 0ULL || (u64)cells == 0ULL ||
      (u64)out_cls == 0ULL || (u64)scratch == 0ULL || (u64)scratch->buf == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (n_cells == 0ULL || n_cells > BREP_VKCB_MAX_CELLS) return BREP_ERR_DEGENERATE;
  if (brep_vkcb_check_surf(face_surf) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 nn = other_sol->n_nodes;
  u64 ns = other_sol->n_surfs;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT || nn == 0ULL || nn > BREP_VKAB_MAX_NODES) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)other_sol->surfs == 0ULL || (u64)other_sol->nodes == 0ULL) return BREP_ERR_DEGENERATE;
  if (scratch->cap < nn) return BREP_ERR_CAPACITY;
  u64 kind = (u64)face_surf->kind;
  u64 sc = face_surf->frame_scale;
  u64 k = 0ULL;
  while (k < n_cells) {
    u64 quv = cells[k].q_uv;
    if (quv == 0ULL || quv > BREP_VKCB_MAX_UV_Q) return BREP_ERR_DEGENERATE;
    i64 un = cells[k].u_num;
    i64 vn = cells[k].v_num;
    i64 qi = (i64)quv;
    i64 a1 = 0LL; i64 a2 = 0LL; i64 a3 = 0LL;
    u64 w0 = 1ULL;
    if (kind == (u64)BREP_VKAB_SURF_PLANE) {
      u64 pbnd = BREP_VKCB_UV_PLANE_BOUND * quv;
      u64 pspn = pbnd * 2ULL;
      if (((u64)un + pbnd) > pspn || ((u64)vn + pbnd) > pspn) return BREP_ERR_DEGENERATE;
      a1 = un; a2 = vn; a3 = 0LL;
      w0 = quv;
    } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
      if (((u64)un + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      if (((u64)vn + BREP_VKCB_UV_AXIAL_BOUND) > 8192ULL) return BREP_ERR_DEGENERATE;
      i64 q2 = qi * qi;
      i64 u2 = un * un;
      i64 pu = q2 + u2;
      i64 mu = q2 - u2;
      a1 = face_surf->r1 * qi * mu;
      a2 = 2LL * face_surf->r1 * q2 * un;
      a3 = vn * pu;
      w0 = quv * (u64)pu;
    } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
      if (((u64)un + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      if (((u64)vn + BREP_VKCB_UV_AXIAL_BOUND) > 8192ULL) return BREP_ERR_DEGENERATE;
      i64 q2 = qi * qi;
      i64 u2 = un * un;
      i64 pu = q2 + u2;
      i64 mu = q2 - u2;
      a1 = face_surf->r1 * vn * mu;
      a2 = 2LL * face_surf->r1 * vn * qi * un;
      a3 = face_surf->r2 * vn * pu;
      w0 = quv * (u64)pu;
    } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
      if (((u64)un + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      if (((u64)vn + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      i64 q2 = qi * qi;
      i64 u2 = un * un;
      i64 v2 = vn * vn;
      a1 = 2LL * face_surf->r1 * qi * un;
      a2 = 2LL * face_surf->r1 * qi * vn;
      a3 = face_surf->r1 * (q2 - u2 - v2);
      w0 = (u64)(q2 + u2 + v2);
    } else {
      if (((u64)un + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      if (((u64)vn + BREP_VKCB_UV_ANGLE_BOUND) > 128ULL) return BREP_ERR_DEGENERATE;
      i64 q2 = qi * qi;
      i64 pu = q2 + un * un;
      i64 mu = q2 - un * un;
      i64 pv = q2 + vn * vn;
      i64 mv = q2 - vn * vn;
      i64 reff = face_surf->r1 * pv + face_surf->r2 * mv;
      a1 = reff * mu;
      a2 = reff * (2LL * qi * un);
      a3 = face_surf->r2 * (2LL * qi * vn) * pu;
      w0 = (u64)pu * (u64)pv;
    }
    u64 q3 = w0 * sc;
    if (q3 == 0ULL || q3 > BREP_VKCB_MAX_Q) return BREP_ERR_DEGENERATE;
    i64 q3i = (i64)q3;
    i64 px = q3i * face_surf->cx + a1 * face_surf->ux + a2 * face_surf->vx + a3 * face_surf->wx;
    i64 py = q3i * face_surf->cy + a1 * face_surf->uy + a2 * face_surf->vy + a3 * face_surf->wy;
    i64 pz = q3i * face_surf->cz + a1 * face_surf->uz + a2 * face_surf->vz + a3 * face_surf->wz;
    i64 cls = brep_vkcb_classify_csg_q(other_sol, px, py, pz, q3, scratch);
    if (cls == BREP_VKCB_EVAL_ERR) return BREP_ERR_DEGENERATE;
    if (cls == BREP_VKCB_CAP_ERR) return BREP_ERR_CAPACITY;
    out_cls[k] = cls;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 13. [EXPORT] Requicha Boolean face survival & orientation-flip selection (with coinc parity). */
u64 brep_vkcb_select_bool_faces(u64 op, const BrepVkcbSideBuf *side_a,
                                const BrepVkcbSideBuf *side_b) {
  if (op > BREP_VKCB_OP_DIFF || (u64)side_a == 0ULL || (u64)side_b == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 na = side_a->n_cells;
  u64 nb = side_b->n_cells;
  if (na > BREP_VKAB_MAX_COUNT || nb > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (na > 0ULL && ((u64)side_a->cells == 0ULL || (u64)side_a->out_flags == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (nb > 0ULL && ((u64)side_b->cells == 0ULL || (u64)side_b->out_flags == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  u64 i = 0ULL;
  while (i < na) {
    if (side_a->cells[i].cls > BREP_VKCB_CLS_COINC_OPP) return BREP_ERR_DEGENERATE;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < nb) {
    if (side_b->cells[j].cls > BREP_VKCB_CLS_COINC_OPP) return BREP_ERR_DEGENERATE;
    j = j + 1ULL;
  }
  i = 0ULL;
  while (i < na) {
    u64 c = side_a->cells[i].cls;
    u64 fl = 0ULL;
    if (op == BREP_VKCB_OP_UNION) {
      if (c == BREP_VKCB_CLS_OUTSIDE || c == BREP_VKCB_CLS_COINC_SAME) fl = BREP_VKCB_FLAG_KEEP;
    } else if (op == BREP_VKCB_OP_INTER) {
      if (c == BREP_VKCB_CLS_INSIDE || c == BREP_VKCB_CLS_COINC_SAME) fl = BREP_VKCB_FLAG_KEEP;
    } else {
      if (c == BREP_VKCB_CLS_OUTSIDE || c == BREP_VKCB_CLS_COINC_OPP) fl = BREP_VKCB_FLAG_KEEP;
    }
    side_a->out_flags[i] = fl;
    i = i + 1ULL;
  }
  j = 0ULL;
  while (j < nb) {
    u64 c = side_b->cells[j].cls;
    u64 fl = 0ULL;
    if (op == BREP_VKCB_OP_UNION) {
      if (c == BREP_VKCB_CLS_OUTSIDE) fl = BREP_VKCB_FLAG_KEEP;
    } else if (op == BREP_VKCB_OP_INTER) {
      if (c == BREP_VKCB_CLS_INSIDE) fl = BREP_VKCB_FLAG_KEEP;
    } else {
      if (c == BREP_VKCB_CLS_INSIDE) fl = BREP_VKCB_FLAG_KEEP | BREP_VKCB_FLAG_FLIP;
    }
    side_b->out_flags[j] = fl;
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 14. Validate curved B-Rep stitch header, twin involution, endpoints, curve edges, & loops. */
u64 brep_vkcb_check_stitch_hes(const BrepVkcbStitchHdr *hdr, const BrepVkcbStitchHe *hes) {
  if ((u64)hdr == 0ULL || (u64)hes == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 nv = hdr->n_verts;
  u64 ne = hdr->n_edges;
  u64 nh = hdr->n_hes;
  u64 nf = hdr->n_faces;
  if (nv == 0ULL || nv > BREP_VKCB_MAX_STITCH) return BREP_ERR_CERT_FAIL;
  if (ne == 0ULL || ne > BREP_VKCB_MAX_STITCH) return BREP_ERR_CERT_FAIL;
  if (nh < 2ULL || nh > BREP_VKCB_MAX_STITCH || nh != ne * 2ULL) return BREP_ERR_CERT_FAIL;
  if (nf == 0ULL || nf > BREP_VKCB_MAX_STITCH) return BREP_ERR_CERT_FAIL;
  u64 h = 0ULL;
  while (h < nh) {
    u64 v0 = hes[h].v0;
    u64 v1 = hes[h].v1;
    u64 eid = hes[h].edge_id;
    u64 fid = hes[h].face_id;
    u64 tw = hes[h].twin;
    u64 nx = hes[h].next;
    u64 pr = hes[h].prev;
    u64 sn = hes[h].sense;
    if (v0 >= nv || v1 >= nv || eid >= ne || fid >= nf) return BREP_ERR_CERT_FAIL;
    if (tw >= nh || tw == h || nx >= nh || pr >= nh || sn > 1ULL) return BREP_ERR_CERT_FAIL;
    if (hes[tw].twin != h) return BREP_ERR_CERT_FAIL;
    if (hes[tw].v0 != v1 || hes[tw].v1 != v0) return BREP_ERR_CERT_FAIL;
    if (hes[tw].edge_id != eid || hes[tw].sense != 1ULL - sn) return BREP_ERR_CERT_FAIL;
    if (hes[nx].prev != h || hes[pr].next != h) return BREP_ERR_CERT_FAIL;
    if (hes[nx].face_id != fid || hes[pr].face_id != fid) return BREP_ERR_CERT_FAIL;
    if (hes[nx].v0 != v1) return BREP_ERR_CERT_FAIL;
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* 15. Expand one connected shell component via BFS starting from bfs_queue[0] (q_tail = 1). */
u64 brep_vkcb_bfs_expand_shell(const BrepVkcbStitchHe *hes, u64 n_hes, u64 n_faces,
                               u64 shell_id, u64 *out_face_shell, u64 *bfs_queue) {
  u64 q_head = 0ULL;
  u64 q_tail = 1ULL;
  while (q_head < q_tail) {
    u64 cur_f = bfs_queue[q_head];
    q_head = q_head + 1ULL;
    u64 h = 0ULL;
    while (h < n_hes) {
      if (hes[h].face_id == cur_f) {
        u64 nb_f = hes[hes[h].twin].face_id;
        if (out_face_shell[nb_f] == n_faces) {
          out_face_shell[nb_f] = shell_id;
          bfs_queue[q_tail] = nb_f;
          q_tail = q_tail + 1ULL;
        }
      }
      h = h + 1ULL;
    }
  }
  return q_tail;
}

/* 16. [EXPORT] Verify closed oriented curved B-Rep stitch & decompose connected shells via BFS. */
u64 brep_vkcb_verify_curved_stitch(const BrepVkcbStitchHdr *hdr, const BrepVkcbStitchHe *hes,
                                   u64 *out_face_shell, u64 *bfs_queue, u64 *out_n_shells) {
  if ((u64)hdr == 0ULL || (u64)hes == 0ULL || (u64)out_face_shell == 0ULL ||
      (u64)bfs_queue == 0ULL || (u64)out_n_shells == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_vkcb_check_stitch_hes(hdr, hes) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 nf = hdr->n_faces;
  u64 nh = hdr->n_hes;
  if (hdr->queue_cap < nf) return BREP_ERR_CAPACITY;
  u64 f = 0ULL;
  while (f < nf) {
    out_face_shell[f] = nf;
    f = f + 1ULL;
  }
  u64 n_shells = 0ULL;
  u64 seed = 0ULL;
  while (seed < nf) {
    if (out_face_shell[seed] == nf) {
      out_face_shell[seed] = n_shells;
      bfs_queue[0ULL] = seed;
      brep_vkcb_bfs_expand_shell(hes, nh, nf, n_shells, out_face_shell, bfs_queue);
      n_shells = n_shells + 1ULL;
    }
    seed = seed + 1ULL;
  }
  *out_n_shells = n_shells;
  return BREP_OK;
}
"

def brepVKernelCurvedBoolMod : Module :=
  { fns := brepVKernelCurvedBool_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
