/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXformHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXformHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage P2 Pure-GPR Verified Analytic Rigid Transform & Polyhedral-to-Analytic Promotion Engine
  (`BRep/Src/VKernelAnalyticXform.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 5` GPR args/fn Extended C0 kernel (`40` functions = `6` exported public API + `34` helpers):

* Function Group 1 — Exact Orthogonal Rigid Matrix Validation & Application (`det = ±1`):
  - `brep_vkax_check_rigid_mat` (**[EXPORT 1]**)
  - `brep_vkax_xform_surf` (**[EXPORT 2]**)
  - `brep_vkax_xform_csg` (**[EXPORT 3]**)
  - `brep_vkax_xform_shell` (**[EXPORT 4]**)
* Function Group 2 — General Polyhedral-to-Analytic Promotion:
  - `brep_vkax_promote_poly_to_csg` (**[EXPORT 5]**)
  - `brep_vkax_promote_poly_shell` (**[EXPORT 6]**)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

brep_c0! brepVKernelAnalyticXform "
#include \"brep_vkax_types.h\"

/* ============================================================================
 * Internal Pure-GPR Arithmetic & Validation Helpers (1..8)
 * ============================================================================ */

/* 1. Exact Euclidean GCD on u64. */
u64 brep_vkax_gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 q = a / b;
    u64 r = a - q * b;
    a = b;
    b = r;
  }
  return a;
}

/* 1b. Exact Euclidean GCD of u64 a and |b| for |b| < 2^62. */
u64 brep_vkax_gcd_abs(u64 a, i64 b) {
  u64 ab = (u64)b;
  if (b < 0LL) ab = 0ULL - ab;
  return brep_vkax_gcd_u64(a, ab);
}

/* 2. Exact integer square root floor(sqrt(n)) for n < 2^32. */
u64 brep_vkax_isqrt_u64(u64 n) {
  if (n == 0ULL) return 0ULL;
  u64 lo = 0ULL;
  u64 hi = 65536ULL;
  while (lo + 1ULL < hi) {
    u64 mid = (lo + hi) >> 1ULL;
    if (mid * mid <= n) { lo = mid; } else { hi = mid; }
  }
  return lo;
}

/* 3. Classify exact rigid/mirror matrix: +1 (det = +s^3), -1 (det = -s^3), 0 (invalid). */
i64 brep_vkax_mat_det_sign(const BrepVkaxMat3 *mat) {
  if ((u64)mat == 0ULL) return 0LL;
  i64 s = mat->s;
  if (s < 1LL || s > 1024LL) return 0LL;
  i64 m00 = mat->m[0]; i64 m01 = mat->m[1]; i64 m02 = mat->m[2];
  i64 m10 = mat->m[3]; i64 m11 = mat->m[4]; i64 m12 = mat->m[5];
  i64 m20 = mat->m[6]; i64 m21 = mat->m[7]; i64 m22 = mat->m[8];
  i64 tx = mat->tx; i64 ty = mat->ty; i64 tz = mat->tz;
  if (((u64)m00 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m01 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m02 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m10 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m11 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m12 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m20 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m21 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)m22 + BREP_VKAX_MAT_ENTRY_BOUND) > BREP_VKAX_MAT_ENTRY_SPAN) return 0LL;
  if (((u64)tx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return 0LL;
  if (((u64)ty + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return 0LL;
  if (((u64)tz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return 0LL;
  i64 s2 = s * s;
  if (m00 * m00 + m10 * m10 + m20 * m20 != s2) return 0LL;
  if (m01 * m01 + m11 * m11 + m21 * m21 != s2) return 0LL;
  if (m02 * m02 + m12 * m12 + m22 * m22 != s2) return 0LL;
  if (m00 * m01 + m10 * m11 + m20 * m21 != 0LL) return 0LL;
  if (m00 * m02 + m10 * m12 + m20 * m22 != 0LL) return 0LL;
  if (m01 * m02 + m11 * m12 + m21 * m22 != 0LL) return 0LL;
  i64 c0 = m11 * m22 - m12 * m21;
  i64 c1 = m10 * m22 - m12 * m20;
  i64 c2 = m10 * m21 - m11 * m20;
  i64 det = m00 * c0 - m01 * c1 + m02 * c2;
  i64 s3 = s2 * s;
  if (det == s3) return 1LL;
  if (det == (0LL - s3)) return 0LL - 1LL;
  return 0LL;
}

/* 4. [EXPORT] Fail-closed orthogonal rigid/mirror matrix validator. */
u64 brep_vkax_check_rigid_mat(const BrepVkaxMat3 *mat, i64 *out_det_sign) {
  if ((u64)mat == 0ULL || (u64)out_det_sign == 0ULL) return BREP_ERR_DEGENERATE;
  i64 ds = brep_vkax_mat_det_sign(mat);
  if (ds == 0LL) return BREP_ERR_DEGENERATE;
  *out_det_sign = ds;
  return BREP_OK;
}

/* 5. Self-contained VkabSurfValid validator (exact match with brep_vkab_check_surf). */
u64 brep_vkax_check_surf(const BrepVkabSurf *s) {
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
  if (((u64)cx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)r1 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r2 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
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

/* 6. Exact signed magnitude division by positive u64 d (caller guarantees |v| < 2^62, d >= 1). */
i64 brep_vkax_sdiv_pos(i64 v, u64 d) {
  u64 av = (u64)v;
  if (v < 0LL) av = 0ULL - av;
  u64 q = av / d;
  if (v < 0LL) return 0LL - (i64)q;
  return (i64)q;
}

/* 7. Transform scaled 3D STEP point: out = (M * in_p) / s + t * coord_scale. */
u64 brep_vkax_xform_step_pt(const BrepVkaxMat3 *mat, const BrepVkabStepVec3 *in_p,
                            i64 coord_scale, BrepVkabStepVec3 *out) {
  i64 px = in_p->x_s; i64 py = in_p->y_s; i64 pz = in_p->z_s;
  if (((u64)px + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)py + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)pz + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  i64 s_i = mat->s;
  u64 us = (u64)s_i;
  i64 nx = mat->m[0] * px + mat->m[1] * py + mat->m[2] * pz;
  i64 ny = mat->m[3] * px + mat->m[4] * py + mat->m[5] * pz;
  i64 nz = mat->m[6] * px + mat->m[7] * py + mat->m[8] * pz;
  i64 qx = brep_vkax_sdiv_pos(nx, us); if (qx * s_i != nx) return BREP_ERR_DEGENERATE;
  i64 qy = brep_vkax_sdiv_pos(ny, us); if (qy * s_i != ny) return BREP_ERR_DEGENERATE;
  i64 qz = brep_vkax_sdiv_pos(nz, us); if (qz * s_i != nz) return BREP_ERR_DEGENERATE;
  i64 ox = qx + mat->tx * coord_scale;
  i64 oy = qy + mat->ty * coord_scale;
  i64 oz = qz + mat->tz * coord_scale;
  if (((u64)ox + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)oy + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)oz + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  out->x_s = ox; out->y_s = oy; out->z_s = oz;
  return BREP_OK;
}

/* 8. Transform 3D STEP direction vector: out = flip_sign * (M * in_d) / gcd. */
u64 brep_vkax_xform_dir3(const BrepVkaxMat3 *mat, const BrepVkabStepVec3 *in_d,
                         i64 flip_sign, BrepVkabStepVec3 *out) {
  i64 dx = in_d->x_s; i64 dy = in_d->y_s; i64 dz = in_d->z_s;
  if (((u64)dx + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)dy + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)dz + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  i64 nx = mat->m[0] * dx + mat->m[1] * dy + mat->m[2] * dz;
  i64 ny = mat->m[3] * dx + mat->m[4] * dy + mat->m[5] * dz;
  i64 nz = mat->m[6] * dx + mat->m[7] * dy + mat->m[8] * dz;
  if (flip_sign < 0LL) { nx = 0LL - nx; ny = 0LL - ny; nz = 0LL - nz; }
  u64 g = brep_vkax_gcd_abs(brep_vkax_gcd_abs(brep_vkax_gcd_abs(0ULL, nx), ny), nz);
  if (g > 1ULL) {
    nx = brep_vkax_sdiv_pos(nx, g);
    ny = brep_vkax_sdiv_pos(ny, g);
    nz = brep_vkax_sdiv_pos(nz, g);
  }
  if (((u64)nx + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)ny + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)nz + BREP_VKAX_STEP_DIR_BOUND) > BREP_VKAX_STEP_DIR_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  out->x_s = nx; out->y_s = ny; out->z_s = nz;
  return BREP_OK;
}

/* ============================================================================
 * Function Group 1: Analytic Surface, CSG DAG, & Shell Rigid Transform (9..12)
 * ============================================================================ */

/* 8a. Helper: multiply 3x3 matrix M by vector (x,y,z) and store 3 i64s at out3[0..2]. */
u64 brep_vkax_mat_mul_axis(const BrepVkaxMat3 *mat, i64 x, i64 y, i64 z, i64 *out3) {
  out3[0] = mat->m[0] * x + mat->m[1] * y + mat->m[2] * z;
  out3[1] = mat->m[3] * x + mat->m[4] * y + mat->m[5] * z;
  out3[2] = mat->m[6] * x + mat->m[7] * y + mat->m[8] * z;
  return BREP_OK;
}

/* 8b. Helper: transform surface frame (u,v,w), reduced frame_scale, write non-origin fields. */
u64 brep_vkax_xform_surf_frame(const BrepVkaxMat3 *mat, i64 ds,
                               const BrepVkabSurf *in_s, BrepVkabSurf *out_s) {
  u64 us = (u64)mat->s;
  brep_vkax_mat_mul_axis(mat, in_s->ux, in_s->uy, in_s->uz, &out_s->ux);
  brep_vkax_mat_mul_axis(mat, in_s->vx, in_s->vy, in_s->vz, &out_s->vx);
  brep_vkax_mat_mul_axis(mat, in_s->wx, in_s->wy, in_s->wz, &out_s->wx);
  i64 ux = out_s->ux; i64 uy = out_s->uy; i64 uz = out_s->uz;
  i64 vx = out_s->vx; i64 vy = out_s->vy; i64 vz = out_s->vz;
  if (ds < 0LL) { vx = 0LL - vx; vy = 0LL - vy; vz = 0LL - vz; }
  i64 wx = out_s->wx; i64 wy = out_s->wy; i64 wz = out_s->wz;
  u64 sfs = us * in_s->frame_scale;
  u64 g = brep_vkax_gcd_abs(sfs, ux);
  g = brep_vkax_gcd_abs(g, uy);
  g = brep_vkax_gcd_abs(g, uz);
  g = brep_vkax_gcd_abs(g, vx);
  g = brep_vkax_gcd_abs(g, vy);
  g = brep_vkax_gcd_abs(g, vz);
  g = brep_vkax_gcd_abs(g, wx);
  g = brep_vkax_gcd_abs(g, wy);
  g = brep_vkax_gcd_abs(g, wz);
  u64 ofs = sfs / g;
  if (ofs == 0ULL || ofs > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  out_s->surf_id = in_s->surf_id;
  out_s->kind = in_s->kind;
  out_s->frame_scale = ofs;
  out_s->ux = brep_vkax_sdiv_pos(ux, g);
  out_s->uy = brep_vkax_sdiv_pos(uy, g);
  out_s->uz = brep_vkax_sdiv_pos(uz, g);
  out_s->vx = brep_vkax_sdiv_pos(vx, g);
  out_s->vy = brep_vkax_sdiv_pos(vy, g);
  out_s->vz = brep_vkax_sdiv_pos(vz, g);
  out_s->wx = brep_vkax_sdiv_pos(wx, g);
  out_s->wy = brep_vkax_sdiv_pos(wy, g);
  out_s->wz = brep_vkax_sdiv_pos(wz, g);
  out_s->r1 = in_s->r1;
  out_s->r2 = in_s->r2;
  return BREP_OK;
}

/* 9. [EXPORT] Apply exact orthogonal rigid/mirror transform to any BrepVkabSurf (all 5 kinds). */
u64 brep_vkax_xform_surf(const BrepVkaxMat3 *mat, const BrepVkabSurf *in_s,
                         BrepVkabSurf *out_s) {
  if ((u64)mat == 0ULL || (u64)in_s == 0ULL || (u64)out_s == 0ULL) return BREP_ERR_DEGENERATE;
  i64 ds = brep_vkax_mat_det_sign(mat);
  if (ds == 0LL) return BREP_ERR_DEGENERATE;
  if (brep_vkax_check_surf(in_s) != BREP_OK) return BREP_ERR_DEGENERATE;
  i64 s_i = mat->s;
  u64 us = (u64)s_i;
  i64 cx = in_s->cx; i64 cy = in_s->cy; i64 cz = in_s->cz;
  i64 ncx = mat->m[0] * cx + mat->m[1] * cy + mat->m[2] * cz;
  i64 ncy = mat->m[3] * cx + mat->m[4] * cy + mat->m[5] * cz;
  i64 ncz = mat->m[6] * cx + mat->m[7] * cy + mat->m[8] * cz;
  i64 qcx = brep_vkax_sdiv_pos(ncx, us); if (qcx * s_i != ncx) return BREP_ERR_DEGENERATE;
  i64 qcy = brep_vkax_sdiv_pos(ncy, us); if (qcy * s_i != ncy) return BREP_ERR_DEGENERATE;
  i64 qcz = brep_vkax_sdiv_pos(ncz, us); if (qcz * s_i != ncz) return BREP_ERR_DEGENERATE;
  i64 ocx = qcx + mat->tx;
  i64 ocy = qcy + mat->ty;
  i64 ocz = qcz + mat->tz;
  if (((u64)ocx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ocy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ocz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  u64 frc = brep_vkax_xform_surf_frame(mat, ds, in_s, out_s);
  if (frc != BREP_OK) return frc;
  out_s->cx = ocx; out_s->cy = ocy; out_s->cz = ocz;
  return BREP_OK;
}

/* 10. [EXPORT] Apply exact orthogonal rigid/mirror transform to a complete VkabSolidDesc DAG. */
u64 brep_vkax_xform_csg(const BrepVkaxMat3 *mat, const BrepVkabSolidDesc *in_sol,
                        BrepVkaxCsgOut *out) {
  if ((u64)mat == 0ULL || (u64)in_sol == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)in_sol->surfs == 0ULL || (u64)in_sol->nodes == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->surfs == 0ULL || (u64)out->nodes == 0ULL || (u64)out->out_sol == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkax_mat_det_sign(mat) == 0LL) return BREP_ERR_DEGENERATE;
  u64 ns = in_sol->n_surfs;
  u64 nn = in_sol->n_nodes;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nn == 0ULL || nn > BREP_VKAB_MAX_NODES) return BREP_ERR_DEGENERATE;
  if (ns > out->surfs_cap || nn > out->nodes_cap) return BREP_ERR_CAPACITY;
  u64 i = 0ULL;
  while (i < ns) {
    u64 rc = brep_vkax_xform_surf(mat, &in_sol->surfs[i], &out->surfs[i]);
    if (rc != BREP_OK) return rc;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nn) {
    u64 op = in_sol->nodes[i].op;
    u64 lidx = in_sol->nodes[i].left_idx;
    u64 ridx = in_sol->nodes[i].right_idx;
    u64 hsl = in_sol->nodes[i].has_slab;
    i64 zlo = in_sol->nodes[i].z_lo;
    i64 zhi = in_sol->nodes[i].z_hi;
    if (op == BREP_VKAB_CSG_LEAF) {
      if (lidx >= ns || ridx > 1ULL || hsl > 1ULL) return BREP_ERR_DEGENERATE;
      if (hsl == 1ULL) {
        if (zlo >= zhi) return BREP_ERR_DEGENERATE;
        u64 fs_in = in_sol->surfs[lidx].frame_scale;
        u64 fs_out = out->surfs[lidx].frame_scale;
        if (fs_in != fs_out) {
          if (((u64)zlo + BREP_VKAX_SLAB_BOUND) > BREP_VKAX_SLAB_SPAN) return BREP_ERR_DEGENERATE;
          if (((u64)zhi + BREP_VKAX_SLAB_BOUND) > BREP_VKAX_SLAB_SPAN) return BREP_ERR_DEGENERATE;
          i64 nlo = zlo * (i64)fs_out;
          i64 nhi = zhi * (i64)fs_out;
          i64 qlo = brep_vkax_sdiv_pos(nlo, fs_in);
          if (qlo * (i64)fs_in != nlo) return BREP_ERR_DEGENERATE;
          i64 qhi = brep_vkax_sdiv_pos(nhi, fs_in);
          if (qhi * (i64)fs_in != nhi) return BREP_ERR_DEGENERATE;
          zlo = qlo;
          zhi = qhi;
        }
      }
    } else if (op == BREP_VKAB_CSG_UNION || op == BREP_VKAB_CSG_INTER ||
               op == BREP_VKAB_CSG_DIFF) {
      if (lidx >= i || ridx >= i) return BREP_ERR_DEGENERATE;
    } else if (op == BREP_VKAB_CSG_COMP) {
      if (lidx >= i) return BREP_ERR_DEGENERATE;
    } else {
      return BREP_ERR_DEGENERATE;
    }
    out->nodes[i].op = op;
    out->nodes[i].left_idx = lidx;
    out->nodes[i].right_idx = ridx;
    out->nodes[i].has_slab = hsl;
    out->nodes[i].z_lo = zlo;
    out->nodes[i].z_hi = zhi;
    out->nodes[i].pad0 = 0ULL;
    out->nodes[i].pad1 = 0ULL;
    i = i + 1ULL;
  }
  out->out_sol->surfs = out->surfs;
  out->out_sol->n_surfs = ns;
  out->out_sol->nodes = out->nodes;
  out->out_sol->n_nodes = nn;
  return BREP_OK;
}

/* 10b. Helper: classify surface kind of pcurve point pt_idx (0=PLANE/unowned, 1=curved, 2=OOB). */
u64 brep_vkax_pcurve_pt_kind(const BrepVkabShellHdr *in_hdr,
                             const BrepVkabShellBufs *in_bufs, u64 pt_idx) {
  u64 p = 0ULL;
  while (p < in_hdr->n_pcurves) {
    u64 pst = (u64)in_bufs->pcurves[p].pt_start;
    u64 pcnt = (u64)in_bufs->pcurves[p].pt_cnt;
    if (pt_idx >= pst && pt_idx - pst < pcnt) {
      u64 fid = (u64)in_bufs->pcurves[p].face_id;
      if (fid >= in_hdr->n_faces) return 2ULL;
      u64 sid = in_bufs->faces[fid].surf_id;
      if (sid >= in_hdr->n_surfs) return 2ULL;
      if ((u64)in_bufs->surfs[sid].kind != 0ULL) return 1ULL;
      return 0ULL;
    }
    p = p + 1ULL;
  }
  return 0ULL;
}

/* 10c. Helper: closed-form loop-slice reversal involution pi(h) = st + (st + cnt - 1 - h),
 * returning (u64)-1 if h, its loop_id, or its loop slice is out of bounds. */
u64 brep_vkax_mirror_he_idx(const BrepVkabShellHdr *in_hdr,
                            const BrepVkabShellBufs *in_bufs, u64 h) {
  u64 nhe = in_hdr->n_hes;
  if (h >= nhe) return 0ULL - 1ULL;
  u64 lid = (u64)in_bufs->hes[h].loop_id;
  if (lid >= in_hdr->n_loops) return 0ULL - 1ULL;
  u64 st = (u64)in_bufs->loops[lid].he_start;
  u64 cnt = (u64)in_bufs->loops[lid].he_cnt;
  if (cnt == 0ULL || st > nhe || cnt > nhe - st) return 0ULL - 1ULL;
  if (h < st || h >= st + cnt) return 0ULL - 1ULL;
  return st + (st + cnt - 1ULL - h);
}

/* 11a. Helper: transform verts, surfs, ctrl_pts, and knots of a VkabShellModel. */
u64 brep_vkax_xform_shell_geom1(const BrepVkaxMat3 *mat,
                                const BrepVkabShellHdr *in_hdr,
                                const BrepVkabShellBufs *in_bufs,
                                const BrepVkaxShellMutBufs *out_bufs) {
  i64 cs = (i64)in_hdr->coord_scale;
  u64 i = 0ULL;
  while (i < in_hdr->n_verts) {
    out_bufs->verts[i].geom_vert_id = in_bufs->verts[i].geom_vert_id;
    u64 rc = brep_vkax_xform_step_pt(mat, &in_bufs->verts[i].pt, cs, &out_bufs->verts[i].pt);
    if (rc != BREP_OK) return rc;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < in_hdr->n_surfs) {
    u64 rc = brep_vkax_xform_surf(mat, &in_bufs->surfs[i], &out_bufs->surfs[i]);
    if (rc != BREP_OK) return rc;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < in_hdr->n_ctrl_pts) {
    u64 rc = brep_vkax_xform_step_pt(mat, &in_bufs->ctrl_pts[i].pt, cs,
                                     &out_bufs->ctrl_pts[i].pt);
    if (rc != BREP_OK) return rc;
    out_bufs->ctrl_pts[i].w_s = in_bufs->ctrl_pts[i].w_s;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < in_hdr->n_knots) {
    out_bufs->knots[i].u_s = in_bufs->knots[i].u_s;
    out_bufs->knots[i].mult = in_bufs->knots[i].mult;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 11b0. Helper: transform or copy the 72-byte STEP frame + param0/param1 of one edge. */
u64 brep_vkax_xform_edge_frame(const BrepVkaxMat3 *mat, i64 det_sign, i64 cs,
                               const BrepVkabStepEdge *in_e, BrepVkabStepEdge *out_e) {
  u32 ck = in_e->curve_kind;
  if ((u64)ck >= (u64)BREP_VKAB_CURVE_LINE && (u64)ck <= (u64)BREP_VKAB_CURVE_ELLIPSE) {
    u64 rc0 = brep_vkax_xform_step_pt(mat, &in_e->frame.orig, cs, &out_e->frame.orig);
    if (rc0 != BREP_OK) return rc0;
    i64 ax_flip = 1LL;
    i64 ref_flip = 1LL;
    if (det_sign < 0LL) {
      if ((u64)ck == (u64)BREP_VKAB_CURVE_LINE) { ref_flip = 0LL - 1LL; }
      else { ax_flip = 0LL - 1LL; }
    }
    u64 rc1 = brep_vkax_xform_dir3(mat, &in_e->frame.ax, ax_flip, &out_e->frame.ax);
    if (rc1 != BREP_OK) return rc1;
    u64 rc2 = brep_vkax_xform_dir3(mat, &in_e->frame.ref_dir, ref_flip, &out_e->frame.ref_dir);
    if (rc2 != BREP_OK) return rc2;
  } else {
    out_e->frame.orig.x_s = in_e->frame.orig.x_s;
    out_e->frame.orig.y_s = in_e->frame.orig.y_s;
    out_e->frame.orig.z_s = in_e->frame.orig.z_s;
    out_e->frame.ax.x_s = in_e->frame.ax.x_s;
    out_e->frame.ax.y_s = in_e->frame.ax.y_s;
    out_e->frame.ax.z_s = in_e->frame.ax.z_s;
    out_e->frame.ref_dir.x_s = in_e->frame.ref_dir.x_s;
    out_e->frame.ref_dir.y_s = in_e->frame.ref_dir.y_s;
    out_e->frame.ref_dir.z_s = in_e->frame.ref_dir.z_s;
  }
  out_e->param0_s = in_e->param0_s;
  out_e->param1_s = in_e->param1_s;
  return BREP_OK;
}

/* 11b. Helper: transform STEP edges array of a VkabShellModel (with mirror HE remap). */
u64 brep_vkax_xform_shell_edges(const BrepVkaxMat3 *mat, i64 det_sign,
                                const BrepVkabShellHdr *in_hdr,
                                const BrepVkabShellBufs *in_bufs,
                                const BrepVkaxShellMutBufs *out_bufs) {
  i64 cs = (i64)in_hdr->coord_scale;
  u64 i = 0ULL;
  while (i < in_hdr->n_edges) {
    const BrepVkabStepEdge *ie = &in_bufs->edges[i];
    BrepVkabStepEdge *oe = &out_bufs->edges[i];
    u32 ck = ie->curve_kind;
    u32 hp = ie->he_pos;
    u32 hn = ie->he_neg;
    if (det_sign < 0LL) {
      u64 mpos = brep_vkax_mirror_he_idx(in_hdr, in_bufs, (u64)hn);
      u64 mneg = brep_vkax_mirror_he_idx(in_hdr, in_bufs, (u64)hp);
      if (mpos >= in_hdr->n_hes || mneg >= in_hdr->n_hes) return BREP_ERR_DEGENERATE;
      hp = (u32)mpos;
      hn = (u32)mneg;
    }
    oe->geom_edge_id = ie->geom_edge_id;
    oe->curve_kind = ck;
    oe->v_start = ie->v_start;
    oe->v_end = ie->v_end;
    oe->he_pos = hp;
    oe->he_neg = hn;
    oe->bs_deg = ie->bs_deg;
    oe->bs_ctrl_st = ie->bs_ctrl_st;
    oe->bs_ctrl_cnt = ie->bs_ctrl_cnt;
    oe->bs_knot_st = ie->bs_knot_st;
    oe->bs_knot_cnt = ie->bs_knot_cnt;
    oe->pc_start = ie->pc_start;
    oe->pc_cnt = ie->pc_cnt;
    oe->pad0 = 0u;
    u64 frc = brep_vkax_xform_edge_frame(mat, det_sign, cs, ie, oe);
    if (frc != BREP_OK) return frc;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 11. Helper: transform all geometric arrays of a VkabShellModel (verts..edges). */
u64 brep_vkax_xform_shell_geom(const BrepVkaxMat3 *mat, i64 det_sign,
                               const BrepVkabShellHdr *in_hdr,
                               const BrepVkabShellBufs *in_bufs,
                               const BrepVkaxShellMutBufs *out_bufs) {
  u64 rc1 = brep_vkax_xform_shell_geom1(mat, in_hdr, in_bufs, out_bufs);
  if (rc1 != BREP_OK) return rc1;
  u64 i = 0ULL;
  while (i < in_hdr->n_pcurve_pts) {
    i64 us = in_bufs->pcurve_pts[i].u_s;
    i64 vs = in_bufs->pcurve_pts[i].v_s;
    if (det_sign < 0LL) {
      u64 pk = brep_vkax_pcurve_pt_kind(in_hdr, in_bufs, i);
      if (pk >= 2ULL) return BREP_ERR_DEGENERATE;
      if (pk == 1ULL) {
        if (((u64)us + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
          return BREP_ERR_DEGENERATE;
        }
        us = 0LL - us;
      } else {
        if (((u64)vs + BREP_VKAX_STEP_COORD_BOUND) > BREP_VKAX_STEP_COORD_SPAN) {
          return BREP_ERR_DEGENERATE;
        }
        vs = 0LL - vs;
      }
    }
    out_bufs->pcurve_pts[i].u_s = us;
    out_bufs->pcurve_pts[i].v_s = vs;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < in_hdr->n_pcurves) {
    out_bufs->pcurves[i].face_id = in_bufs->pcurves[i].face_id;
    out_bufs->pcurves[i].deg = in_bufs->pcurves[i].deg;
    out_bufs->pcurves[i].pt_start = in_bufs->pcurves[i].pt_start;
    out_bufs->pcurves[i].pt_cnt = in_bufs->pcurves[i].pt_cnt;
    out_bufs->pcurves[i].knot_start = in_bufs->pcurves[i].knot_start;
    out_bufs->pcurves[i].knot_cnt = in_bufs->pcurves[i].knot_cnt;
    out_bufs->pcurves[i].pad = 0ULL;
    i = i + 1ULL;
  }
  return brep_vkax_xform_shell_edges(mat, det_sign, in_hdr, in_bufs, out_bufs);
}

/* 12a. Helper: transform half-edges array of a VkabShellModel (with mirror loop-slice reversal). */
u64 brep_vkax_xform_shell_hes(i64 ds, const BrepVkabShellHdr *in_hdr,
                              const BrepVkabShellBufs *in_bufs,
                              const BrepVkaxShellMutBufs *out_bufs) {
  u64 nhe = in_hdr->n_hes;
  u64 i = 0ULL;
  while (i < nhe) {
    if (ds < 0LL) {
      u64 src = brep_vkax_mirror_he_idx(in_hdr, in_bufs, i);
      if (src >= nhe) return BREP_ERR_DEGENERATE;
      u32 sns = in_bufs->hes[src].sense;
      if ((u64)sns > 1ULL) return BREP_ERR_DEGENERATE;
      u64 mtw = brep_vkax_mirror_he_idx(in_hdr, in_bufs, (u64)in_bufs->hes[src].twin);
      u64 mnx = brep_vkax_mirror_he_idx(in_hdr, in_bufs, (u64)in_bufs->hes[src].prev);
      u64 mpv = brep_vkax_mirror_he_idx(in_hdr, in_bufs, (u64)in_bufs->hes[src].next);
      if (mtw >= nhe || mnx >= nhe || mpv >= nhe) return BREP_ERR_DEGENERATE;
      out_bufs->hes[i].geom_edge_id = in_bufs->hes[src].geom_edge_id;
      out_bufs->hes[i].sense = (u32)(1ULL - (u64)sns);
      out_bufs->hes[i].loop_id = in_bufs->hes[src].loop_id;
      out_bufs->hes[i].twin = (u32)mtw;
      out_bufs->hes[i].next = (u32)mnx;
      out_bufs->hes[i].prev = (u32)mpv;
      out_bufs->hes[i].shell_id = in_bufs->hes[src].shell_id;
      out_bufs->hes[i].pad = 0u;
    } else {
      u32 sns = in_bufs->hes[i].sense;
      if ((u64)sns > 1ULL) return BREP_ERR_DEGENERATE;
      out_bufs->hes[i].geom_edge_id = in_bufs->hes[i].geom_edge_id;
      out_bufs->hes[i].sense = sns;
      out_bufs->hes[i].loop_id = in_bufs->hes[i].loop_id;
      out_bufs->hes[i].twin = in_bufs->hes[i].twin;
      out_bufs->hes[i].next = in_bufs->hes[i].next;
      out_bufs->hes[i].prev = in_bufs->hes[i].prev;
      out_bufs->hes[i].shell_id = in_bufs->hes[i].shell_id;
      out_bufs->hes[i].pad = 0u;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 12b. Helper: copy loops/faces/shells/solids arrays and write output VkabShellHdr. */
u64 brep_vkax_xform_shell_tail(const BrepVkabShellHdr *in_hdr,
                               const BrepVkabShellBufs *in_bufs,
                               const BrepVkaxShellMutBufs *out_bufs,
                               BrepVkabShellHdr *out_hdr) {
  u64 nl = in_hdr->n_loops; u64 nf = in_hdr->n_faces;
  u64 nsh = in_hdr->n_shells; u64 nso = in_hdr->n_solids;
  u64 i = 0ULL;
  while (i < nl) {
    out_bufs->loops[i].he_start = in_bufs->loops[i].he_start;
    out_bufs->loops[i].he_cnt = in_bufs->loops[i].he_cnt;
    out_bufs->loops[i].is_outer = in_bufs->loops[i].is_outer;
    out_bufs->loops[i].face_id = in_bufs->loops[i].face_id;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nf) {
    out_bufs->faces[i].face_id = in_bufs->faces[i].face_id;
    out_bufs->faces[i].shell_id = in_bufs->faces[i].shell_id;
    out_bufs->faces[i].surf_id = in_bufs->faces[i].surf_id;
    out_bufs->faces[i].orient = in_bufs->faces[i].orient;
    out_bufs->faces[i].loop_start = in_bufs->faces[i].loop_start;
    out_bufs->faces[i].loop_cnt = in_bufs->faces[i].loop_cnt;
    out_bufs->faces[i].cone_r_orig_s = in_bufs->faces[i].cone_r_orig_s;
    out_bufs->faces[i].cone_semi_s = in_bufs->faces[i].cone_semi_s;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nsh) {
    out_bufs->shells[i].shell_id = in_bufs->shells[i].shell_id;
    out_bufs->shells[i].solid_id = in_bufs->shells[i].solid_id;
    out_bufs->shells[i].is_void = in_bufs->shells[i].is_void;
    out_bufs->shells[i].face_start = in_bufs->shells[i].face_start;
    out_bufs->shells[i].face_cnt = in_bufs->shells[i].face_cnt;
    out_bufs->shells[i].pad0 = 0u;
    out_bufs->shells[i].pad1 = 0ULL;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nso) {
    out_bufs->solids[i].solid_id = in_bufs->solids[i].solid_id;
    out_bufs->solids[i].shell_start = in_bufs->solids[i].shell_start;
    out_bufs->solids[i].shell_cnt = in_bufs->solids[i].shell_cnt;
    out_bufs->solids[i].pad = 0u;
    i = i + 1ULL;
  }
  out_hdr->n_verts = in_hdr->n_verts; out_hdr->n_surfs = in_hdr->n_surfs;
  out_hdr->n_ctrl_pts = in_hdr->n_ctrl_pts; out_hdr->n_knots = in_hdr->n_knots;
  out_hdr->n_pcurve_pts = in_hdr->n_pcurve_pts; out_hdr->n_pcurves = in_hdr->n_pcurves;
  out_hdr->n_edges = in_hdr->n_edges; out_hdr->n_hes = in_hdr->n_hes;
  out_hdr->n_loops = nl; out_hdr->n_faces = nf;
  out_hdr->n_shells = nsh; out_hdr->n_solids = nso;
  out_hdr->coord_scale = in_hdr->coord_scale; out_hdr->flags = in_hdr->flags;
  return BREP_OK;
}

/* 12c. Helper: validate non-null pointers and capacities of input BrepVkabShellBufs. */
u64 brep_vkax_check_shell_in_bufs(const BrepVkabShellHdr *in_hdr,
                                  const BrepVkabShellBufs *in_bufs) {
  if ((u64)in_bufs->verts == 0ULL || (u64)in_bufs->surfs == 0ULL ||
      (u64)in_bufs->edges == 0ULL || (u64)in_bufs->hes == 0ULL ||
      (u64)in_bufs->loops == 0ULL || (u64)in_bufs->faces == 0ULL ||
      (u64)in_bufs->shells == 0ULL || (u64)in_bufs->solids == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((in_hdr->n_ctrl_pts > 0ULL && (u64)in_bufs->ctrl_pts == 0ULL) ||
      (in_hdr->n_knots > 0ULL && (u64)in_bufs->knots == 0ULL) ||
      (in_hdr->n_pcurve_pts > 0ULL && (u64)in_bufs->pcurve_pts == 0ULL) ||
      (in_hdr->n_pcurves > 0ULL && (u64)in_bufs->pcurves == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (in_hdr->n_verts > in_bufs->verts_cap || in_hdr->n_surfs > in_bufs->surfs_cap ||
      in_hdr->n_ctrl_pts > in_bufs->ctrl_cap || in_hdr->n_knots > in_bufs->knots_cap ||
      in_hdr->n_pcurve_pts > in_bufs->pcurve_pt_cap || in_hdr->n_pcurves > in_bufs->pcurves_cap ||
      in_hdr->n_edges > in_bufs->edges_cap || in_hdr->n_hes > in_bufs->hes_cap ||
      in_hdr->n_loops > in_bufs->loops_cap || in_hdr->n_faces > in_bufs->faces_cap ||
      in_hdr->n_shells > in_bufs->shells_cap || in_hdr->n_solids > in_bufs->solids_cap) {
    return BREP_ERR_CAPACITY;
  }
  return BREP_OK;
}

/* 12d. Helper: validate non-null pointers and capacities of output BrepVkaxShellMutBufs. */
u64 brep_vkax_check_shell_out_bufs(const BrepVkabShellHdr *in_hdr,
                                   const BrepVkaxShellMutBufs *out_bufs) {
  if ((u64)out_bufs->verts == 0ULL || (u64)out_bufs->surfs == 0ULL ||
      (u64)out_bufs->edges == 0ULL || (u64)out_bufs->hes == 0ULL ||
      (u64)out_bufs->loops == 0ULL || (u64)out_bufs->faces == 0ULL ||
      (u64)out_bufs->shells == 0ULL || (u64)out_bufs->solids == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((in_hdr->n_ctrl_pts > 0ULL && (u64)out_bufs->ctrl_pts == 0ULL) ||
      (in_hdr->n_knots > 0ULL && (u64)out_bufs->knots == 0ULL) ||
      (in_hdr->n_pcurve_pts > 0ULL && (u64)out_bufs->pcurve_pts == 0ULL) ||
      (in_hdr->n_pcurves > 0ULL && (u64)out_bufs->pcurves == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (in_hdr->n_verts > out_bufs->verts_cap || in_hdr->n_surfs > out_bufs->surfs_cap ||
      in_hdr->n_ctrl_pts > out_bufs->ctrl_cap || in_hdr->n_knots > out_bufs->knots_cap ||
      in_hdr->n_pcurve_pts > out_bufs->pcurve_pt_cap || in_hdr->n_pcurves > out_bufs->pcurves_cap ||
      in_hdr->n_edges > out_bufs->edges_cap || in_hdr->n_hes > out_bufs->hes_cap ||
      in_hdr->n_loops > out_bufs->loops_cap || in_hdr->n_faces > out_bufs->faces_cap ||
      in_hdr->n_shells > out_bufs->shells_cap || in_hdr->n_solids > out_bufs->solids_cap) {
    return BREP_ERR_CAPACITY;
  }
  return BREP_OK;
}

/* 12. [EXPORT] Apply exact orthogonal rigid/mirror transform to an entire VkabShellModel. */
u64 brep_vkax_xform_shell(const BrepVkaxMat3 *mat, const BrepVkabShellHdr *in_hdr,
                          const BrepVkabShellBufs *in_bufs,
                          const BrepVkaxShellMutBufs *out_bufs,
                          BrepVkabShellHdr *out_hdr) {
  if ((u64)mat == 0ULL || (u64)in_hdr == 0ULL || (u64)in_bufs == 0ULL ||
      (u64)out_bufs == 0ULL || (u64)out_hdr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  i64 ds = brep_vkax_mat_det_sign(mat);
  if (ds == 0LL) return BREP_ERR_DEGENERATE;
  u64 nv = in_hdr->n_verts; u64 nsu = in_hdr->n_surfs;
  u64 ncp = in_hdr->n_ctrl_pts; u64 nk = in_hdr->n_knots;
  u64 npp = in_hdr->n_pcurve_pts; u64 npc = in_hdr->n_pcurves;
  u64 ne = in_hdr->n_edges; u64 nhe = in_hdr->n_hes;
  u64 nl = in_hdr->n_loops; u64 nf = in_hdr->n_faces;
  u64 nsh = in_hdr->n_shells; u64 nso = in_hdr->n_solids;
  u64 cs = in_hdr->coord_scale;
  if (nv == 0ULL || nv > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nsu == 0ULL || nsu > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (ncp > BREP_VKAB_MAX_COUNT || nk > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (npp > BREP_VKAB_MAX_COUNT || npc > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (ne == 0ULL || ne > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nhe == 0ULL || nhe > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nl == 0ULL || nl > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nf == 0ULL || nf > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nsh == 0ULL || nsh > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nso == 0ULL || nso > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (cs == 0ULL || cs > BREP_VKAB_MAX_SCALE_MUL) return BREP_ERR_DEGENERATE;
  u64 irc = brep_vkax_check_shell_in_bufs(in_hdr, in_bufs);
  if (irc != BREP_OK) return irc;
  u64 orc = brep_vkax_check_shell_out_bufs(in_hdr, out_bufs);
  if (orc != BREP_OK) return orc;
  u64 grc = brep_vkax_xform_shell_geom(mat, ds, in_hdr, in_bufs, out_bufs);
  if (grc != BREP_OK) return grc;
  u64 hrc = brep_vkax_xform_shell_hes(ds, in_hdr, in_bufs, out_bufs);
  if (hrc != BREP_OK) return hrc;
  return brep_vkax_xform_shell_tail(in_hdr, in_bufs, out_bufs, out_hdr);
}

/* ============================================================================
 * Function Group 2: General Polyhedral-to-Analytic Promotion (13..18)
 * ============================================================================ */

/* 13. Helper: build exact right-handed plane frame (Householder SO(3) when Pythagorean). */
u64 brep_vkax_build_plane_frame(i64 a, i64 b, i64 c, u64 surf_id, BrepVkabSurf *out_s) {
  if (((u64)a + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)b + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)c + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (a == 0LL && b == 0LL && c == 0LL) return BREP_ERR_DEGENERATE;
  u64 gn = brep_vkax_gcd_abs(brep_vkax_gcd_abs(brep_vkax_gcd_abs(0ULL, a), b), c);
  i64 na = brep_vkax_sdiv_pos(a, gn);
  i64 nb = brep_vkax_sdiv_pos(b, gn);
  i64 nc = brep_vkax_sdiv_pos(c, gn);
  if (((u64)na + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)nb + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)nc + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  u64 n2 = (u64)(na * na + nb * nb + nc * nc);
  u64 sr = brep_vkax_isqrt_u64(n2);
  u64 ortho_ok = 0ULL;
  u64 fs_out = 1ULL;
  i64 ux = 0LL; i64 uy = 0LL; i64 uz = 0LL;
  i64 vx = 0LL; i64 vy = 0LL; i64 vz = 0LL;
  i64 wx = na; i64 wy = nb; i64 wz = nc;
  if (sr * sr == n2 && sr <= BREP_VKAB_FRAME_SCALE_MAX) {
    i64 si = (i64)sr;
    i64 pv = si + nc;
    if (nc < 0LL) pv = si - nc;
    i64 sp = si * pv;
    i64 u0x = na * na - sp; i64 u0y = na * nb; i64 u0z = na * pv;
    i64 v0x = na * nb; i64 v0y = nb * nb - sp; i64 v0z = nb * pv;
    if (nc < 0LL) {
      u0x = sp - na * na; u0y = 0LL - (na * nb); u0z = na * pv;
      v0x = na * nb; v0y = nb * nb - sp; v0z = 0LL - (nb * pv);
    }
    i64 w0x = pv * na; i64 w0y = pv * nb; i64 w0z = pv * nc;
    u64 gf = brep_vkax_gcd_abs((u64)sp, u0x);
    gf = brep_vkax_gcd_abs(gf, u0y);
    gf = brep_vkax_gcd_abs(gf, u0z);
    gf = brep_vkax_gcd_abs(gf, v0x);
    gf = brep_vkax_gcd_abs(gf, v0y);
    gf = brep_vkax_gcd_abs(gf, v0z);
    gf = brep_vkax_gcd_abs(gf, w0x);
    gf = brep_vkax_gcd_abs(gf, w0y);
    gf = brep_vkax_gcd_abs(gf, w0z);
    u64 fs_cand = (u64)sp / gf;
    if (fs_cand >= 1ULL && fs_cand <= BREP_VKAB_FRAME_SCALE_MAX) {
      ortho_ok = 1ULL;
      fs_out = fs_cand;
      ux = brep_vkax_sdiv_pos(u0x, gf);
      uy = brep_vkax_sdiv_pos(u0y, gf);
      uz = brep_vkax_sdiv_pos(u0z, gf);
      vx = brep_vkax_sdiv_pos(v0x, gf);
      vy = brep_vkax_sdiv_pos(v0y, gf);
      vz = brep_vkax_sdiv_pos(v0z, gf);
      wx = brep_vkax_sdiv_pos(w0x, gf);
      wy = brep_vkax_sdiv_pos(w0y, gf);
      wz = brep_vkax_sdiv_pos(w0z, gf);
    }
  }
  if (ortho_ok == 0ULL) {
    if (na != 0LL || nb != 0LL) {
      ux = 0LL - nb; uy = na; uz = 0LL;
    } else {
      ux = 1LL; uy = 0LL; uz = 0LL;
    }
    u64 gu = brep_vkax_gcd_abs(brep_vkax_gcd_abs(0ULL, ux), uy);
    if (gu > 1ULL) { ux = brep_vkax_sdiv_pos(ux, gu); uy = brep_vkax_sdiv_pos(uy, gu); }
    vx = nb * uz - nc * uy;
    vy = nc * ux - na * uz;
    vz = na * uy - nb * ux;
    u64 gv = brep_vkax_gcd_abs(brep_vkax_gcd_abs(brep_vkax_gcd_abs(0ULL, vx), vy), vz);
    if (gv > 1ULL) {
      vx = brep_vkax_sdiv_pos(vx, gv);
      vy = brep_vkax_sdiv_pos(vy, gv);
      vz = brep_vkax_sdiv_pos(vz, gv);
    }
  }
  out_s->surf_id = (u32)surf_id;
  out_s->kind = BREP_VKAB_SURF_PLANE;
  out_s->frame_scale = fs_out;
  out_s->ux = ux; out_s->uy = uy; out_s->uz = uz;
  out_s->vx = vx; out_s->vy = vy; out_s->vz = vz;
  out_s->wx = wx; out_s->wy = wy; out_s->wz = wz;
  out_s->r1 = 0LL; out_s->r2 = 0LL;
  return BREP_OK;
}

/* 14. Helper: find an exact bounded integer axis-intercept origin on plane a*x+b*y+c*z+d = 0. */
u64 brep_vkax_find_orig_axis(i64 a, i64 b, i64 c, i64 d, BrepVkabSurf *out_s) {
  i64 nd = 0LL - d;
  u64 and_u = (u64)nd; if (nd < 0LL) and_u = 0ULL - and_u;
  if (a != 0LL) {
    u64 aa = (u64)a; if (a < 0LL) aa = 0ULL - aa;
    u64 q = and_u / aa;
    if (q * aa == and_u && q <= BREP_VKAB_COORD_BOUND) {
      i64 ox = (i64)q;
      if ((nd < 0LL && a > 0LL) || (nd > 0LL && a < 0LL)) ox = 0LL - ox;
      out_s->cx = ox; out_s->cy = 0LL; out_s->cz = 0LL;
      return BREP_OK;
    }
  }
  if (b != 0LL) {
    u64 ab = (u64)b; if (b < 0LL) ab = 0ULL - ab;
    u64 q = and_u / ab;
    if (q * ab == and_u && q <= BREP_VKAB_COORD_BOUND) {
      i64 oy = (i64)q;
      if ((nd < 0LL && b > 0LL) || (nd > 0LL && b < 0LL)) oy = 0LL - oy;
      out_s->cx = 0LL; out_s->cy = oy; out_s->cz = 0LL;
      return BREP_OK;
    }
  }
  if (c != 0LL) {
    u64 ac = (u64)c; if (c < 0LL) ac = 0ULL - ac;
    u64 q = and_u / ac;
    if (q * ac == and_u && q <= BREP_VKAB_COORD_BOUND) {
      i64 oz = (i64)q;
      if ((nd < 0LL && c > 0LL) || (nd > 0LL && c < 0LL)) oz = 0LL - oz;
      out_s->cx = 0LL; out_s->cy = 0LL; out_s->cz = oz;
      return BREP_OK;
    }
  }
  return BREP_ERR_DEGENERATE;
}

/* 15. Helper: scan shell vertices (w==1) for exact on-plane origin, else axis intercept. */
u64 brep_vkax_find_plane_orig(const BrepVkaxPolyVert *verts, u64 n_verts,
                              const BrepVkaxBspNode *pl, BrepVkabSurf *out_s) {
  i64 a = pl->a; i64 b = pl->b; i64 c = pl->c; i64 d = pl->d;
  if ((u64)verts != 0ULL) {
    u64 i = 0ULL;
    while (i < n_verts) {
      if (verts[i].w == 1LL) {
        i64 vx = verts[i].x; i64 vy = verts[i].y; i64 vz = verts[i].z;
        if (((u64)vx + BREP_VKAB_COORD_BOUND) <= BREP_VKAB_COORD_SPAN &&
            ((u64)vy + BREP_VKAB_COORD_BOUND) <= BREP_VKAB_COORD_SPAN &&
            ((u64)vz + BREP_VKAB_COORD_BOUND) <= BREP_VKAB_COORD_SPAN) {
          if (a * vx + b * vy + c * vz + d == 0LL) {
            out_s->cx = vx; out_s->cy = vy; out_s->cz = vz;
            return BREP_OK;
          }
        }
      }
      i = i + 1ULL;
    }
  }
  return brep_vkax_find_orig_axis(a, b, c, d, out_s);
}

/* 16a. Helper: validate flat Bsp3D node array DAG + plane bounds. */
u64 brep_vkax_promote_csg_check_bsp(const BrepVkaxPromoteCsgIn *inp) {
  u64 nn = inp->n_nodes;
  u64 i = 0ULL;
  while (i < nn) {
    u64 il = inp->bsp_nodes[i].is_leaf;
    u64 sol = inp->bsp_nodes[i].solid;
    u64 cn = inp->bsp_nodes[i].child_neg;
    u64 cp = inp->bsp_nodes[i].child_pos;
    if (il == 1ULL) {
      if (sol > 1ULL || cn != 0ULL || cp != 0ULL) return BREP_ERR_DEGENERATE;
    } else if (il == 0ULL) {
      if (sol != 0ULL || cn <= i || cn >= nn || cp <= i || cp >= nn) return BREP_ERR_DEGENERATE;
      i64 pa = inp->bsp_nodes[i].a; i64 pb = inp->bsp_nodes[i].b;
      i64 pc = inp->bsp_nodes[i].c; i64 pd = inp->bsp_nodes[i].d;
      if (((u64)pa + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) {
        return BREP_ERR_DEGENERATE;
      }
      if (((u64)pb + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) {
        return BREP_ERR_DEGENERATE;
      }
      if (((u64)pc + BREP_VKAX_BSP_COORD_BOUND) > BREP_VKAX_BSP_COORD_SPAN) {
        return BREP_ERR_DEGENERATE;
      }
      if (((u64)pd + BREP_VKAX_BSP_D_BOUND) > BREP_VKAX_BSP_D_SPAN) return BREP_ERR_DEGENERATE;
      if (pa == 0LL && pb == 0LL && pc == 0LL) return BREP_ERR_DEGENERATE;
    } else {
      return BREP_ERR_DEGENERATE;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 16b0. Helper: store one zero-slab BrepVkabCsgNode entry at nodes[idx]. */
u64 brep_vkax_store_csg_node(BrepVkabCsgNode *nodes, u64 idx, u64 op, u64 lidx, u64 ridx) {
  nodes[idx].op = op;
  nodes[idx].left_idx = lidx;
  nodes[idx].right_idx = ridx;
  nodes[idx].has_slab = 0ULL;
  nodes[idx].z_lo = 0LL;
  nodes[idx].z_hi = 0LL;
  nodes[idx].pad0 = 0ULL;
  nodes[idx].pad1 = 0ULL;
  return BREP_OK;
}

/* 16b. Helper: write canonical plane surfs[0] and constant-TRUE/FALSE CSG nodes[0..3]. */
u64 brep_vkax_promote_csg_init(BrepVkaxCsgOut *out) {
  out->surfs[0].surf_id = 0u; out->surfs[0].kind = BREP_VKAB_SURF_PLANE;
  out->surfs[0].frame_scale = 1ULL;
  out->surfs[0].cx = 0LL; out->surfs[0].cy = 0LL; out->surfs[0].cz = 0LL;
  out->surfs[0].ux = 1LL; out->surfs[0].uy = 0LL; out->surfs[0].uz = 0LL;
  out->surfs[0].vx = 0LL; out->surfs[0].vy = 1LL; out->surfs[0].vz = 0LL;
  out->surfs[0].wx = 0LL; out->surfs[0].wy = 0LL; out->surfs[0].wz = 1LL;
  out->surfs[0].r1 = 0LL; out->surfs[0].r2 = 0LL;
  brep_vkax_store_csg_node(out->nodes, 0ULL, BREP_VKAB_CSG_LEAF, 0ULL, 0ULL);
  brep_vkax_store_csg_node(out->nodes, 1ULL, BREP_VKAB_CSG_LEAF, 0ULL, 1ULL);
  brep_vkax_store_csg_node(out->nodes, 2ULL, BREP_VKAB_CSG_UNION, 0ULL, 1ULL);
  brep_vkax_store_csg_node(out->nodes, 3ULL, BREP_VKAB_CSG_COMP, 2ULL, 0ULL);
  return BREP_OK;
}

/* 16c. Helper: emit dummy plane surfs[sid] and 5 constant leaf CSG nodes at base..base+4. */
u64 brep_vkax_promote_csg_leaf5(BrepVkaxCsgOut *out, u64 sid, u64 base, u64 solid) {
  out->surfs[sid].surf_id = (u32)sid; out->surfs[sid].kind = BREP_VKAB_SURF_PLANE;
  out->surfs[sid].frame_scale = 1ULL;
  out->surfs[sid].cx = 0LL; out->surfs[sid].cy = 0LL; out->surfs[sid].cz = 0LL;
  out->surfs[sid].ux = 1LL; out->surfs[sid].uy = 0LL; out->surfs[sid].uz = 0LL;
  out->surfs[sid].vx = 0LL; out->surfs[sid].vy = 1LL; out->surfs[sid].vz = 0LL;
  out->surfs[sid].wx = 0LL; out->surfs[sid].wy = 0LL; out->surfs[sid].wz = 1LL;
  out->surfs[sid].r1 = 0LL; out->surfs[sid].r2 = 0LL;
  u64 cidx = 3ULL;
  if (solid == 1ULL) cidx = 2ULL;
  u64 k = 0ULL;
  while (k < 5ULL) {
    brep_vkax_store_csg_node(out->nodes, base + k, BREP_VKAB_CSG_UNION, cidx, cidx);
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 16. [EXPORT] Promote watertight planar VkPolyShell + Bsp3D tree to VkabSolidDesc CSG DAG. */
u64 brep_vkax_promote_poly_to_csg(const BrepVkaxPromoteCsgIn *inp, BrepVkaxCsgOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)inp->bsp_nodes == 0ULL || (u64)out->surfs == 0ULL ||
      (u64)out->nodes == 0ULL || (u64)out->out_sol == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 nn = inp->n_nodes;
  if (nn == 0ULL || nn > BREP_VKAX_MAX_BSP_NODES) return BREP_ERR_DEGENERATE;
  if (inp->grid_den == 0ULL || inp->grid_den > BREP_VKAB_MAX_SCALE_MUL) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkaxPolyVert *verts = (const BrepVkaxPolyVert *)0ULL;
  u64 n_verts = 0ULL;
  if ((u64)inp->sh_hdr != 0ULL) {
    if ((u64)inp->sh_bufs == 0ULL) return BREP_ERR_DEGENERATE;
    n_verts = inp->sh_hdr->n_verts;
    if (n_verts > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
    if (n_verts > inp->sh_bufs->verts_cap) return BREP_ERR_CAPACITY;
    if (n_verts > 0ULL && (u64)inp->sh_bufs->verts == 0ULL) return BREP_ERR_DEGENERATE;
    verts = inp->sh_bufs->verts;
  }
  u64 out_ns = 1ULL + nn;
  u64 out_nn = 4ULL + 5ULL * nn;
  if (out_ns > out->surfs_cap || out_nn > out->nodes_cap) return BREP_ERR_CAPACITY;
  u64 brc = brep_vkax_promote_csg_check_bsp(inp);
  if (brc != BREP_OK) return brc;
  brep_vkax_promote_csg_init(out);
  u64 r = 0ULL;
  while (r < nn) {
    u64 bidx = (nn - 1ULL) - r;
    u64 sid = 1ULL + r;
    u64 base = 4ULL + 5ULL * r;
    if (inp->bsp_nodes[bidx].is_leaf == 1ULL) {
      brep_vkax_promote_csg_leaf5(out, sid, base, inp->bsp_nodes[bidx].solid);
    } else {
      u64 rf = brep_vkax_build_plane_frame(inp->bsp_nodes[bidx].a, inp->bsp_nodes[bidx].b,
                                           inp->bsp_nodes[bidx].c, sid, &out->surfs[sid]);
      if (rf != BREP_OK) return rf;
      u64 ro = brep_vkax_find_plane_orig(verts, n_verts, &inp->bsp_nodes[bidx], &out->surfs[sid]);
      if (ro != BREP_OK) return ro;
      u64 rneg = 8ULL + 5ULL * ((nn - 1ULL) - inp->bsp_nodes[bidx].child_neg);
      u64 rpos = 8ULL + 5ULL * ((nn - 1ULL) - inp->bsp_nodes[bidx].child_pos);
      brep_vkax_store_csg_node(out->nodes, base, BREP_VKAB_CSG_LEAF, sid, 0ULL);
      brep_vkax_store_csg_node(out->nodes, base + 1ULL, BREP_VKAB_CSG_LEAF, sid, 1ULL);
      brep_vkax_store_csg_node(out->nodes, base + 2ULL, BREP_VKAB_CSG_INTER, base, rneg);
      brep_vkax_store_csg_node(out->nodes, base + 3ULL, BREP_VKAB_CSG_INTER, base + 1ULL, rpos);
      brep_vkax_store_csg_node(out->nodes, base + 4ULL, BREP_VKAB_CSG_UNION,
                               base + 2ULL, base + 3ULL);
    }
    r = r + 1ULL;
  }
  out->out_sol->surfs = out->surfs;
  out->out_sol->n_surfs = out_ns;
  out->out_sol->nodes = out->nodes;
  out->out_sol->n_nodes = out_nn;
  return BREP_OK;
}

/* 17a. Helper: validate watertight half-edge twin/next/prev/vertex/loop invariants. */
u64 brep_vkax_promote_check_hes(const BrepVkaxPolyShellBufs *sb,
                                u64 n_verts, u64 n_hes, u64 n_loops) {
  u64 h = 0ULL;
  while (h < n_hes) {
    u64 v0 = sb->hes[h].v0; u64 v1 = sb->hes[h].v1;
    u64 tw = sb->hes[h].twin; u64 nx = sb->hes[h].next;
    u64 pv = sb->hes[h].prev; u64 lid = sb->hes[h].loop_id;
    if (v0 >= n_verts || v1 >= n_verts || v0 == v1) return BREP_ERR_CERT_FAIL;
    if (lid >= n_loops) return BREP_ERR_CERT_FAIL;
    if (tw >= n_hes || tw == h || nx >= n_hes || nx == h || pv >= n_hes || pv == h) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sb->hes[tw].twin != h || sb->hes[tw].v0 != v1 || sb->hes[tw].v1 != v0) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sb->hes[nx].prev != h || sb->hes[pv].next != h ||
        sb->hes[nx].v0 != v1 || sb->hes[nx].loop_id != lid) {
      return BREP_ERR_CERT_FAIL;
    }
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* 17b. Helper: emit VkabStepHe array from validated poly half-edges and edge scratch map. */
u64 brep_vkax_promote_emit_hes(const BrepVkaxPromoteShellIn *inp,
                               const BrepVkaxShellMutBufs *out_bufs, u64 n_hes) {
  const BrepVkaxPolyShellBufs *sb = inp->sh_bufs;
  u64 h = 0ULL;
  while (h < n_hes) {
    u64 tw = sb->hes[h].twin;
    u32 sns = 0u;
    if (h < tw) sns = 1u;
    out_bufs->hes[h].geom_edge_id = (u32)inp->he_edge_scratch[h];
    out_bufs->hes[h].sense = sns;
    out_bufs->hes[h].loop_id = (u32)sb->hes[h].loop_id;
    out_bufs->hes[h].twin = (u32)tw;
    out_bufs->hes[h].next = (u32)sb->hes[h].next;
    out_bufs->hes[h].prev = (u32)sb->hes[h].prev;
    out_bufs->hes[h].shell_id = 0u;
    out_bufs->hes[h].pad = 0u;
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* 17c. Helper: emit one canonical LINE BrepVkabStepEdge at out_bufs->edges[ne]. */
u64 brep_vkax_store_line_edge(const BrepVkaxPolyShellBufs *sb,
                              const BrepVkaxShellMutBufs *out_bufs,
                              u64 ne, u64 h, u64 tw) {
  u64 v0 = sb->hes[h].v0; u64 v1 = sb->hes[h].v1;
  i64 dx = sb->verts[v1].x - sb->verts[v0].x;
  i64 dy = sb->verts[v1].y - sb->verts[v0].y;
  i64 dz = sb->verts[v1].z - sb->verts[v0].z;
  if (dx == 0LL && dy == 0LL && dz == 0LL) return BREP_ERR_DEGENERATE;
  u64 g = brep_vkax_gcd_abs(brep_vkax_gcd_abs(brep_vkax_gcd_abs(0ULL, dx), dy), dz);
  if (g > 1ULL) {
    dx = brep_vkax_sdiv_pos(dx, g);
    dy = brep_vkax_sdiv_pos(dy, g);
    dz = brep_vkax_sdiv_pos(dz, g);
  }
  i64 rx = 1LL; i64 ry = 0LL; i64 rz = 0LL;
  if (dx != 0LL || dy != 0LL) { rx = 0LL - dy; ry = dx; rz = 0LL; }
  BrepVkabStepEdge *ed = &out_bufs->edges[ne];
  ed->geom_edge_id = (u32)ne;
  ed->curve_kind = BREP_VKAB_CURVE_LINE;
  ed->v_start = (u32)v0;
  ed->v_end = (u32)v1;
  ed->he_pos = (u32)h;
  ed->he_neg = (u32)tw;
  ed->bs_deg = 0u; ed->bs_ctrl_st = 0u;
  ed->bs_ctrl_cnt = 0u; ed->bs_knot_st = 0u;
  ed->bs_knot_cnt = 0u; ed->pc_start = 0u;
  ed->pc_cnt = 0u; ed->pad0 = 0u;
  ed->frame.orig.x_s = out_bufs->verts[v0].pt.x_s;
  ed->frame.orig.y_s = out_bufs->verts[v0].pt.y_s;
  ed->frame.orig.z_s = out_bufs->verts[v0].pt.z_s;
  ed->frame.ax.x_s = dx;
  ed->frame.ax.y_s = dy;
  ed->frame.ax.z_s = dz;
  ed->frame.ref_dir.x_s = rx;
  ed->frame.ref_dir.y_s = ry;
  ed->frame.ref_dir.z_s = rz;
  ed->param0_s = 1ULL;
  ed->param1_s = 0ULL;
  return BREP_OK;
}

/* 17. Helper: validate poly half-edges and emit canonical LINE edges + VkabStepHe array. */
u64 brep_vkax_promote_poly_edges(const BrepVkaxPromoteShellIn *inp,
                                 const BrepVkaxShellMutBufs *out_bufs,
                                 u64 n_verts, u64 n_hes, u64 n_loops) {
  const BrepVkaxPolyShellBufs *sb = inp->sh_bufs;
  u64 n_edges = n_hes >> 1ULL;
  u64 crc = brep_vkax_promote_check_hes(sb, n_verts, n_hes, n_loops);
  if (crc != BREP_OK) return crc;
  u64 ne = 0ULL;
  u64 h = 0ULL;
  while (h < n_hes) {
    u64 tw = sb->hes[h].twin;
    if (h < tw) {
      if (ne >= n_edges) return BREP_ERR_CERT_FAIL;
      u64 erc = brep_vkax_store_line_edge(sb, out_bufs, ne, h, tw);
      if (erc != BREP_OK) return erc;
      inp->he_edge_scratch[h] = ne;
      inp->he_edge_scratch[tw] = ne;
      ne = ne + 1ULL;
    }
    h = h + 1ULL;
  }
  if (ne != n_edges) return BREP_ERR_CERT_FAIL;
  return brep_vkax_promote_emit_hes(inp, out_bufs, n_hes);
}

/* 18a. Helper: validate poly loops & faces and emit out_bufs->loops / out_bufs->faces. */
u64 brep_vkax_promote_shell_topo(const BrepVkaxPolyShellHdr *sh,
                                 const BrepVkaxPolyShellBufs *sb,
                                 const BrepVkaxShellMutBufs *out_bufs) {
  u64 nsu = sh->n_surfs; u64 nf = sh->n_faces; u64 nl = sh->n_loops; u64 nhe = sh->n_hes;
  u64 cur_he = 0ULL;
  u64 i = 0ULL;
  while (i < nl) {
    u64 fid = sb->loops[i].face_id;
    u64 fhe = sb->loops[i].first_he;
    u64 nhc = sb->loops[i].n_hes;
    u64 ih = sb->loops[i].is_hole;
    if (fid >= nf || nhc < 2ULL || fhe != cur_he || nhc > nhe - cur_he || ih > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 cur = fhe;
    u64 k = 0ULL;
    while (k < nhc) {
      if (cur < fhe || cur >= fhe + nhc) return BREP_ERR_CERT_FAIL;
      if (k > 0ULL && cur == fhe) return BREP_ERR_CERT_FAIL;
      if (sb->hes[cur].loop_id != i) return BREP_ERR_CERT_FAIL;
      cur = sb->hes[cur].next;
      k = k + 1ULL;
    }
    if (cur != fhe) return BREP_ERR_CERT_FAIL;
    out_bufs->loops[i].he_start = (u32)fhe;
    out_bufs->loops[i].he_cnt = (u32)nhc;
    out_bufs->loops[i].is_outer = (u32)(1ULL - ih);
    out_bufs->loops[i].face_id = (u32)fid;
    cur_he = cur_he + nhc;
    i = i + 1ULL;
  }
  if (cur_he != nhe) return BREP_ERR_CERT_FAIL;
  u64 cur_lp = 0ULL;
  i = 0ULL;
  while (i < nf) {
    u64 sid = sb->faces[i].surf_id;
    u64 flp = sb->faces[i].first_loop;
    u64 nlc = sb->faces[i].n_loops;
    if (sid >= nsu || nlc == 0ULL || flp != cur_lp || nlc > nl - cur_lp) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sb->loops[flp].is_hole != 0ULL) return BREP_ERR_CERT_FAIL;
    u64 k = 0ULL;
    while (k < nlc) {
      if (sb->loops[flp + k].face_id != i) return BREP_ERR_CERT_FAIL;
      if (k > 0ULL && sb->loops[flp + k].is_hole != 1ULL) return BREP_ERR_CERT_FAIL;
      k = k + 1ULL;
    }
    out_bufs->faces[i].face_id = i;
    out_bufs->faces[i].shell_id = 0ULL;
    out_bufs->faces[i].surf_id = sid;
    out_bufs->faces[i].orient = 1ULL;
    out_bufs->faces[i].loop_start = flp;
    out_bufs->faces[i].loop_cnt = nlc;
    out_bufs->faces[i].cone_r_orig_s = 0ULL;
    out_bufs->faces[i].cone_semi_s = 0ULL;
    cur_lp = cur_lp + nlc;
    i = i + 1ULL;
  }
  if (cur_lp != nl) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 18b. Helper: write promoted shells[0], solids[0], and output VkabShellHdr. */
u64 brep_vkax_promote_shell_epilogue(const BrepVkaxPolyShellHdr *sh,
                                     const BrepVkaxShellMutBufs *out_bufs,
                                     BrepVkabShellHdr *out_hdr) {
  u64 nv = sh->n_verts; u64 nsu = sh->n_surfs;
  u64 nf = sh->n_faces; u64 nl = sh->n_loops; u64 nhe = sh->n_hes;
  u64 ne = nhe >> 1ULL;
  out_bufs->shells[0].shell_id = 0u;
  out_bufs->shells[0].solid_id = 0u;
  out_bufs->shells[0].is_void = 0u;
  out_bufs->shells[0].face_start = 0u;
  out_bufs->shells[0].face_cnt = (u32)nf;
  out_bufs->shells[0].pad0 = 0u;
  out_bufs->shells[0].pad1 = 0ULL;
  out_bufs->solids[0].solid_id = 0u;
  out_bufs->solids[0].shell_start = 0u;
  out_bufs->solids[0].shell_cnt = 1u;
  out_bufs->solids[0].pad = 0u;
  out_hdr->n_verts = nv; out_hdr->n_surfs = nsu;
  out_hdr->n_ctrl_pts = 0ULL; out_hdr->n_knots = 0ULL;
  out_hdr->n_pcurve_pts = 0ULL; out_hdr->n_pcurves = 0ULL;
  out_hdr->n_edges = ne; out_hdr->n_hes = nhe;
  out_hdr->n_loops = nl; out_hdr->n_faces = nf;
  out_hdr->n_shells = 1ULL; out_hdr->n_solids = 1ULL;
  out_hdr->coord_scale = (u64)sh->scale_den; out_hdr->flags = 0ULL;
  return BREP_OK;
}

/* 18c. Helper: promote poly vertices and planar surfaces into out_bufs->verts/surfs. */
u64 brep_vkax_promote_shell_vs(const BrepVkaxPolyShellHdr *sh,
                               const BrepVkaxPolyShellBufs *sb,
                               const BrepVkaxShellMutBufs *out_bufs) {
  u64 nv = sh->n_verts; u64 nsu = sh->n_surfs; i64 sd = sh->scale_den;
  u64 i = 0ULL;
  while (i < nv) {
    if (sb->verts[i].w != 1LL) return BREP_ERR_DEGENERATE;
    i64 vx = sb->verts[i].x; i64 vy = sb->verts[i].y; i64 vz = sb->verts[i].z;
    if (((u64)vx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)vy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)vz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    out_bufs->verts[i].geom_vert_id = i;
    out_bufs->verts[i].pt.x_s = vx * sd;
    out_bufs->verts[i].pt.y_s = vy * sd;
    out_bufs->verts[i].pt.z_s = vz * sd;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nsu) {
    if (sb->surfs[i].kind != 0ULL) return BREP_ERR_DEGENERATE;
    i64 ori = sb->surfs[i].orient;
    if (ori != 1LL && ori != (0LL - 1LL)) return BREP_ERR_DEGENERATE;
    i64 a = sb->surfs[i].p0; i64 b = sb->surfs[i].p1;
    i64 c = sb->surfs[i].p2; i64 d = sb->surfs[i].p3;
    if (ori < 0LL) { a = 0LL - a; b = 0LL - b; c = 0LL - c; d = 0LL - d; }
    if (((u64)d + BREP_VKAX_BSP_D_BOUND) > BREP_VKAX_BSP_D_SPAN) return BREP_ERR_DEGENERATE;
    u64 rf = brep_vkax_build_plane_frame(a, b, c, i, &out_bufs->surfs[i]);
    if (rf != BREP_OK) return rf;
    u64 found = 0ULL;
    u64 vi = 0ULL;
    while (vi < nv && found == 0ULL) {
      i64 vx = sb->verts[vi].x; i64 vy = sb->verts[vi].y; i64 vz = sb->verts[vi].z;
      if (a * vx + b * vy + c * vz + d == 0LL) {
        out_bufs->surfs[i].cx = vx; out_bufs->surfs[i].cy = vy; out_bufs->surfs[i].cz = vz;
        found = 1ULL;
      }
      vi = vi + 1ULL;
    }
    if (found == 0ULL) {
      u64 ro = brep_vkax_find_orig_axis(a, b, c, d, &out_bufs->surfs[i]);
      if (ro != BREP_OK) return ro;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 18. [EXPORT] Promote watertight planar integer-grid VkPolyShell directly into VkabShellModel. */
u64 brep_vkax_promote_poly_shell(const BrepVkaxPromoteShellIn *inp,
                                 const BrepVkaxShellMutBufs *out_bufs,
                                 BrepVkabShellHdr *out_hdr) {
  if ((u64)inp == 0ULL || (u64)out_bufs == 0ULL || (u64)out_hdr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)inp->sh_hdr == 0ULL || (u64)inp->sh_bufs == 0ULL ||
      (u64)inp->he_edge_scratch == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkaxPolyShellHdr *sh = inp->sh_hdr;
  const BrepVkaxPolyShellBufs *sb = inp->sh_bufs;
  u64 nv = sh->n_verts; u64 nsu = sh->n_surfs;
  u64 nf = sh->n_faces; u64 nl = sh->n_loops; u64 nhe = sh->n_hes;
  i64 sd = sh->scale_den;
  if (nv == 0ULL || nv > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nsu == 0ULL || nsu > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nf == 0ULL || nf > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nl == 0ULL || nl > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nhe == 0ULL || nhe > BREP_VKAB_MAX_COUNT || (nhe & 1ULL) != 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (sd < 1LL || sd > (i64)BREP_VKAX_BSP_COORD_BOUND || sh->n_shells != 1ULL || sh->flags > 1ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 ne = nhe >> 1ULL;
  if ((u64)sb->verts == 0ULL || (u64)sb->surfs == 0ULL || (u64)sb->faces == 0ULL ||
      (u64)sb->loops == 0ULL || (u64)sb->hes == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)out_bufs->verts == 0ULL || (u64)out_bufs->surfs == 0ULL ||
      (u64)out_bufs->edges == 0ULL || (u64)out_bufs->hes == 0ULL ||
      (u64)out_bufs->loops == 0ULL || (u64)out_bufs->faces == 0ULL ||
      (u64)out_bufs->shells == 0ULL || (u64)out_bufs->solids == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (nv > sb->verts_cap || nsu > sb->surfs_cap || nf > sb->faces_cap ||
      nl > sb->loops_cap || nhe > sb->hes_cap) {
    return BREP_ERR_CAPACITY;
  }
  if (nhe > inp->he_edge_cap || nv > out_bufs->verts_cap || nsu > out_bufs->surfs_cap ||
      ne > out_bufs->edges_cap || nhe > out_bufs->hes_cap || nl > out_bufs->loops_cap ||
      nf > out_bufs->faces_cap || out_bufs->shells_cap < 1ULL || out_bufs->solids_cap < 1ULL) {
    return BREP_ERR_CAPACITY;
  }
  u64 vrc = brep_vkax_promote_shell_vs(sh, sb, out_bufs);
  if (vrc != BREP_OK) return vrc;
  u64 erc = brep_vkax_promote_poly_edges(inp, out_bufs, nv, nhe, nl);
  if (erc != BREP_OK) return erc;
  u64 trc = brep_vkax_promote_shell_topo(sh, sb, out_bufs);
  if (trc != BREP_OK) return trc;
  return brep_vkax_promote_shell_epilogue(sh, out_bufs, out_hdr);
}
"

def brepVKernelAnalyticXformMod : Module :=
  { fns := brepVKernelAnalyticXform_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
