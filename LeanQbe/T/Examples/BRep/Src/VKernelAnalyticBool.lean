/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
meta import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
meta import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage V4a Pure-GPR Verified Total 3D Curved Analytic Boolean Engine
  (`BRep/Src/VKernelAnalyticBool.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 6` GPR args/fn Extended C0 engine (`26` functions: `18` public exports + `8` helpers)
covering ALL 5 analytic surfaces (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`) and ALL
regularized CSG Booleans `op ∈ {UNION, INTER, DIFF}`:
* Layer 1 (Exact `i128` Arithmetic, Analytic Surface Validation, & Point-in-Solid Classification):
  1–5. `umul64_hi`, `mul128_hi`, `mul_u64_i64_hi`, `cmp_mul128`, `i128_add_mul64`
  6. `brep_vkab_check_surf`
  7. `brep_vkab_eval_surf_sign`
  8. `brep_vkab_eval_surf_grad`
  9. `brep_vkab_classify_point_csg`
  10. `brep_vkab_ray_classify_point`
* Layer 2 (Verified 3D Face–Cell Complex Builder: Fast-Path + Total CAD Escalation):
  11. `brep_vkab_check_trim_dcel2d`
  12. `brep_vkab_detect_escalation`
  13. `brep_vkab_jet8_lt`
  14. `brep_vkab_jet8_valid`
  15. `brep_vkab_sort_jet8_sectors`
  16. `brep_vkab_fast_build_cells_and_walls`
  17. `brep_vkab_decompose_branch_pinches`
  18. `brep_vkab_cad_escalate_regularize`
  19. `brep_vkab_check_vertex_stars`
* Layer 3 (Canonical `VkAnalyticShell`, Persistent `TopoName`, Watertightness, & STEP v3 Packer):
  20. `brep_vkab_emit_toponames`
  21. `brep_vkab_check_shell_he_loops`
  22. `brep_vkab_check_shell_loops`
  23. `brep_vkab_check_shell_watertight`
  24. `brep_vkab_pack_step_v3_geom`
  25. `brep_vkab_pack_step_v3_desc`
  26. `brep_vkab_run_analytic_bool`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkab_ray_out.h" "
#ifndef LEANQBE_BREP_VKAB_RAY_OUT_H
#define LEANQBE_BREP_VKAB_RAY_OUT_H

#include \"brep_vkab_types.h\"

/* 96-byte caller-owned ray classification output & scratch (ZERO stack allocas). */
typedef struct {
  BrepVkabGradOut grad_tmp;  /* offset 0  */
  BrepVkabI128    dot_tmp;   /* offset 64 */
  u64             out_class; /* offset 80: BREP_CLASS_OUTSIDE (0) or BREP_CLASS_INSIDE (1) */
  u64             hit_count; /* offset 88: number of transverse in-trim hits */
} BrepVkabRayOut;
_Static_assert(sizeof(BrepVkabRayOut) == 96, \"BrepVkabRayOut 96B\");
_Static_assert(offsetof(BrepVkabRayOut, out_class) == 80, \"BrepVkabRayOut.out_class\");

#endif
"

brep_c0! brepVKernelAnalyticBool "
#include \"brep_vkab_ray_out.h\"

/* ============================================================================
 * Layer 1: Exact 128-bit Pure-GPR Arithmetic, Analytic Surfaces, & Point Classification
 * ============================================================================ */

/* 1. Exact unsigned 64x64 -> high 64 bits of floor((ua * ub) / 2^64). */
u64 brep_vkab_umul64_hi(u64 ua, u64 ub) {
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
i64 brep_vkab_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vkab_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 3. Exact unsigned-64 x signed-64 -> high 64 bits of floor((ux * c) / 2^64). */
i64 brep_vkab_mul_u64_i64_hi(u64 ux, i64 c) {
  u64 hi = brep_vkab_umul64_hi(ux, (u64)c);
  if (c < 0LL) hi = hi - ux;
  return (i64)hi;
}

/* 4. Exact 128-bit comparison sign(a * b - c * d) in {-1, 0, +1} (ZERO overflow for all i64). */
i64 brep_vkab_cmp_mul128(i64 a, i64 b, i64 c, i64 d) {
  i64 h1 = brep_vkab_mul128_hi(a, b);
  i64 h2 = brep_vkab_mul128_hi(c, d);
  if (h1 < h2) return 0LL - 1LL;
  if (h1 > h2) return 1LL;
  u64 l1 = (u64)(a * b);
  u64 l2 = (u64)(c * d);
  if (l1 < l2) return 0LL - 1LL;
  if (l1 > l2) return 1LL;
  return 0LL;
}

/* 5. Exact signed 128-bit FMA: acc += (alo, ahi) * c. */
u64 brep_vkab_i128_add_mul64(BrepVkabI128 *acc, u64 alo, i64 ahi, i64 c) {
  u64 plo = alo * (u64)c;
  i64 phi = ahi * c + brep_vkab_mul_u64_i64_hi(alo, c);
  u64 old_lo = acc->lo;
  u64 nlo = old_lo + plo;
  i64 carry = 0LL;
  if (nlo < old_lo) carry = 1LL;
  acc->lo = nlo;
  acc->hi = acc->hi + phi + carry;
  return BREP_OK;
}

/* 6. [EXPORT] Fail-closed exact validator for 128B BrepVkabSurf (V3 BrepVkSsiSurf ABI). */
u64 brep_vkab_check_surf(const BrepVkabSurf *s) {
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

/* 7. [EXPORT] Exact overflow-free implicit surface sign {-1, 0, +1} across all 5 surfaces. */
i64 brep_vkab_eval_surf_sign(const BrepVkabSurf *s, i64 px, i64 py, i64 pz, u64 inward) {
  if (inward > 1ULL) return BREP_VKAB_EVAL_ERR;
  if (brep_vkab_check_surf(s) != BREP_OK) return BREP_VKAB_EVAL_ERR;
  if (((u64)px + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_VKAB_EVAL_ERR;
  if (((u64)py + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_VKAB_EVAL_ERR;
  if (((u64)pz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_VKAB_EVAL_ERR;
  i64 dx = px - s->cx;
  i64 dy = py - s->cy;
  i64 dz = pz - s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 sc = (i64)s->frame_scale;
  u64 kind = (u64)s->kind;
  i64 sgn = 0LL;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    if (lz < 0LL) { sgn = 0LL - 1LL; } else { if (lz > 0LL) sgn = 1LL; }
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 sr1 = sc * s->r1;
    i64 val = (lx * lx + ly * ly) - sr1 * sr1;
    if (val < 0LL) { sgn = 0LL - 1LL; } else { if (val > 0LL) sgn = 1LL; }
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 r1_2 = s->r1 * s->r1;
    i64 r2_2 = s->r2 * s->r2;
    sgn = brep_vkab_cmp_mul128(r2_2, rho2, r1_2, lz2);
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 sr1 = sc * s->r1;
    i64 val = (lx * lx + ly * ly + lz * lz) - sr1 * sr1;
    if (val < 0LL) { sgn = 0LL - 1LL; } else { if (val > 0LL) sgn = 1LL; }
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 sr1 = sc * s->r1;
    i64 sr2 = sc * s->r2;
    i64 sr1_2 = sr1 * sr1;
    i64 sr2_2 = sr2 * sr2;
    i64 q = rho2 + lz2 + sr1_2 - sr2_2;
    sgn = brep_vkab_cmp_mul128(q, q, 4LL * sr1_2, rho2);
  }
  if (inward != 0ULL) return 0LL - sgn;
  return sgn;
}

/* 8. [EXPORT] Exact sign + exact 128-bit outward world-space gradient across all 5 surfaces. */
u64 brep_vkab_eval_surf_grad(const BrepVkabSurf *s, i64 px, i64 py, i64 pz,
                             BrepVkabGradOut *out) {
  if ((u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  i64 sgn = brep_vkab_eval_surf_sign(s, px, py, pz, 0ULL);
  if (sgn == BREP_VKAB_EVAL_ERR) return BREP_ERR_DEGENERATE;
  i64 dx = px - s->cx; i64 dy = py - s->cy; i64 dz = pz - s->cz;
  i64 ux = s->ux; i64 uy = s->uy; i64 uz = s->uz;
  i64 vx = s->vx; i64 vy = s->vy; i64 vz = s->vz;
  i64 wx = s->wx; i64 wy = s->wy; i64 wz = s->wz;
  i64 lx = dx * ux + dy * uy + dz * uz;
  i64 ly = dx * vx + dy * vy + dz * vz;
  i64 lz = dx * wx + dy * wy + dz * wz;
  u64 kind = (u64)s->kind;
  u64 glx_lo = 0ULL; i64 glx_hi = 0LL;
  u64 gly_lo = 0ULL; i64 gly_hi = 0LL;
  u64 glz_lo = 0ULL; i64 glz_hi = 0LL;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    glz_lo = 1ULL;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    glx_lo = (u64)lx; if (lx < 0LL) glx_hi = 0LL - 1LL;
    gly_lo = (u64)ly; if (ly < 0LL) gly_hi = 0LL - 1LL;
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    i64 r2_2 = s->r2 * s->r2;
    i64 r1_2 = s->r1 * s->r1;
    i64 gx0 = r2_2 * lx;
    i64 gy0 = r2_2 * ly;
    i64 gz0 = 0LL - (r1_2 * lz);
    glx_lo = (u64)gx0; if (gx0 < 0LL) glx_hi = 0LL - 1LL;
    gly_lo = (u64)gy0; if (gy0 < 0LL) gly_hi = 0LL - 1LL;
    glz_lo = (u64)gz0; if (gz0 < 0LL) glz_hi = 0LL - 1LL;
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    glx_lo = (u64)lx; if (lx < 0LL) glx_hi = 0LL - 1LL;
    gly_lo = (u64)ly; if (ly < 0LL) gly_hi = 0LL - 1LL;
    glz_lo = (u64)lz; if (lz < 0LL) glz_hi = 0LL - 1LL;
  } else {
    i64 sc = (i64)s->frame_scale;
    i64 sr1 = sc * s->r1; i64 sr2 = sc * s->r2;
    i64 sr1_2 = sr1 * sr1; i64 sr2_2 = sr2 * sr2;
    i64 d2 = lx * lx + ly * ly + lz * lz;
    i64 qxy = d2 - sr1_2 - sr2_2;
    i64 qz  = d2 + sr1_2 - sr2_2;
    glx_lo = (u64)(lx * qxy); glx_hi = brep_vkab_mul128_hi(lx, qxy);
    gly_lo = (u64)(ly * qxy); gly_hi = brep_vkab_mul128_hi(ly, qxy);
    glz_lo = (u64)(lz * qz);  glz_hi = brep_vkab_mul128_hi(lz, qz);
  }
  out->gx.lo = 0ULL; out->gx.hi = 0LL;
  out->gy.lo = 0ULL; out->gy.hi = 0LL;
  out->gz.lo = 0ULL; out->gz.hi = 0LL;
  brep_vkab_i128_add_mul64(&out->gx, glx_lo, glx_hi, ux);
  brep_vkab_i128_add_mul64(&out->gx, gly_lo, gly_hi, vx);
  brep_vkab_i128_add_mul64(&out->gx, glz_lo, glz_hi, wx);
  brep_vkab_i128_add_mul64(&out->gy, glx_lo, glx_hi, uy);
  brep_vkab_i128_add_mul64(&out->gy, gly_lo, gly_hi, vy);
  brep_vkab_i128_add_mul64(&out->gy, glz_lo, glz_hi, wy);
  brep_vkab_i128_add_mul64(&out->gz, glx_lo, glx_hi, uz);
  brep_vkab_i128_add_mul64(&out->gz, gly_lo, gly_hi, vz);
  brep_vkab_i128_add_mul64(&out->gz, glz_lo, glz_hi, wz);
  out->sign = sgn;
  u64 nz = 0ULL;
  if (out->gx.lo != 0ULL || out->gx.hi != 0LL ||
      out->gy.lo != 0ULL || out->gy.hi != 0LL ||
      out->gz.lo != 0ULL || out->gz.hi != 0LL) {
    nz = 1ULL;
  }
  out->flags = nz;
  return BREP_OK;
}

/* 9. [EXPORT] Exact non-recursive bottom-up CSG DAG point-in-solid classifier. */
u64 brep_vkab_classify_point_csg(const BrepVkabSolidDesc *solid, const BrepVkabPt3 *pt,
                                 i64 *scratch, u64 scratch_cap, u64 *out_class) {
  if ((u64)solid == 0ULL || (u64)pt == 0ULL || (u64)scratch == 0ULL || (u64)out_class == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 ns = solid->n_surfs;
  u64 nn = solid->n_nodes;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT || nn == 0ULL || nn > BREP_VKAB_MAX_NODES) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)solid->surfs == 0ULL || (u64)solid->nodes == 0ULL) return BREP_ERR_DEGENERATE;
  if (scratch_cap < nn) return BREP_ERR_CAPACITY;
  i64 px = pt->x; i64 py = pt->y; i64 pz = pt->z;
  if (((u64)px + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)py + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)pz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  const BrepVkabSurf *surfs = solid->surfs;
  const BrepVkabCsgNode *nodes = solid->nodes;
  u64 i = 0ULL;
  while (i < nn) {
    u64 op = nodes[i].op;
    u64 l = nodes[i].left_idx;
    u64 r = nodes[i].right_idx;
    i64 res = 1LL;
    if (op == BREP_VKAB_CSG_LEAF) {
      if (l >= ns || r > 1ULL) return BREP_ERR_DEGENERATE;
      res = brep_vkab_eval_surf_sign(&surfs[l], px, py, pz, r);
      if (res == BREP_VKAB_EVAL_ERR) return BREP_ERR_DEGENERATE;
      if (nodes[i].has_slab != 0ULL) {
        if (nodes[i].has_slab > 1ULL) return BREP_ERR_DEGENERATE;
        i64 zlo = nodes[i].z_lo;
        i64 zhi = nodes[i].z_hi;
        if (zlo >= zhi) return BREP_ERR_DEGENERATE;
        i64 lz = (px - surfs[l].cx) * surfs[l].wx +
                 (py - surfs[l].cy) * surfs[l].wy +
                 (pz - surfs[l].cz) * surfs[l].wz;
        i64 slab_s = 0LL - 1LL;
        if (lz < zlo || lz > zhi) { slab_s = 1LL; }
        else { if (lz == zlo || lz == zhi) slab_s = 0LL; }
        if (slab_s > res) res = slab_s;
      }
    } else if (op == BREP_VKAB_CSG_UNION) {
      if (l >= i || r >= i) return BREP_ERR_DEGENERATE;
      i64 sa = scratch[l]; i64 sb = scratch[r];
      res = sa; if (sb < res) res = sb;
    } else if (op == BREP_VKAB_CSG_INTER) {
      if (l >= i || r >= i) return BREP_ERR_DEGENERATE;
      i64 sa = scratch[l]; i64 sb = scratch[r];
      res = sa; if (sb > res) res = sb;
    } else if (op == BREP_VKAB_CSG_DIFF) {
      if (l >= i || r >= i) return BREP_ERR_DEGENERATE;
      i64 sa = scratch[l]; i64 nsb = 0LL - scratch[r];
      res = sa; if (nsb > res) res = nsb;
    } else if (op == BREP_VKAB_CSG_COMP) {
      if (l >= i) return BREP_ERR_DEGENERATE;
      res = 0LL - scratch[l];
    } else {
      return BREP_ERR_DEGENERATE;
    }
    scratch[i] = res;
    i = i + 1ULL;
  }
  i64 fin = scratch[nn - 1ULL];
  if (fin < 0LL) { *out_class = BREP_CLASS_INSIDE; }
  else if (fin > 0LL) { *out_class = BREP_CLASS_OUTSIDE; }
  else { *out_class = BREP_CLASS_ON_BOUNDARY; }
  return BREP_OK;
}

/* 10. [EXPORT] Exact algebraic ray-casting parity & 128-bit transversality classifier. */
u64 brep_vkab_ray_classify_point(const BrepVkabSurf *surfs, u64 n_surfs,
                                 const BrepVkabRayHit *hits, u64 n_hits,
                                 const BrepVkabRayQuery *ray, BrepVkabRayOut *out) {
  if ((u64)surfs == 0ULL || (u64)ray == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_surfs == 0ULL || n_surfs > BREP_VKAB_MAX_COUNT || n_hits > BREP_VKAB_MAX_HITS) {
    return BREP_ERR_DEGENERATE;
  }
  if (n_hits > 0ULL && (u64)hits == 0ULL) return BREP_ERR_DEGENERATE;
  i64 px = ray->px; i64 py = ray->py; i64 pz = ray->pz;
  i64 dx = ray->dx; i64 dy = ray->dy; i64 dz = ray->dz;
  if (((u64)px + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)py + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)pz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)dx + BREP_VKAB_RAY_DIR_BOUND) > BREP_VKAB_RAY_DIR_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)dy + BREP_VKAB_RAY_DIR_BOUND) > BREP_VKAB_RAY_DIR_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)dz + BREP_VKAB_RAY_DIR_BOUND) > BREP_VKAB_RAY_DIR_SPAN) return BREP_ERR_DEGENERATE;
  if (dx == 0LL && dy == 0LL && dz == 0LL) return BREP_ERR_DEGENERATE;
  u64 trim_cnt = 0ULL;
  i64 prev_num = 0LL;
  u64 prev_den = 1ULL;
  u64 i = 0ULL;
  while (i < n_hits) {
    u64 sid = hits[i].surf_id;
    i64 tn = hits[i].t_num;
    u64 td = hits[i].t_den;
    i64 hx = hits[i].hit_x; i64 hy = hits[i].hit_y; i64 hz = hits[i].hit_z;
    u64 it = hits[i].in_trim;
    if (sid >= n_surfs || tn <= 0LL || tn > (i64)BREP_VKAB_COORD_BOUND ||
        td == 0ULL || td > BREP_VKAB_FRAME_SCALE_MAX || it > 1ULL) {
      return BREP_ERR_DEGENERATE;
    }
    if (i > 0ULL && prev_num * (i64)td >= tn * (i64)prev_den) return BREP_ERR_DEGENERATE;
    if ((i64)td * (hx - px) != tn * dx ||
        (i64)td * (hy - py) != tn * dy ||
        (i64)td * (hz - pz) != tn * dz) {
      return BREP_ERR_DEGENERATE;
    }
    if (brep_vkab_eval_surf_grad(&surfs[sid], hx, hy, hz, &out->grad_tmp) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    if (out->grad_tmp.sign != 0LL) return BREP_ERR_DEGENERATE;
    out->dot_tmp.lo = 0ULL; out->dot_tmp.hi = 0LL;
    brep_vkab_i128_add_mul64(&out->dot_tmp, out->grad_tmp.gx.lo, out->grad_tmp.gx.hi, dx);
    brep_vkab_i128_add_mul64(&out->dot_tmp, out->grad_tmp.gy.lo, out->grad_tmp.gy.hi, dy);
    brep_vkab_i128_add_mul64(&out->dot_tmp, out->grad_tmp.gz.lo, out->grad_tmp.gz.hi, dz);
    if (out->dot_tmp.lo == 0ULL && out->dot_tmp.hi == 0LL) return BREP_ERR_DEGENERATE;
    if (it == 1ULL) trim_cnt = trim_cnt + 1ULL;
    prev_num = tn; prev_den = td;
    i = i + 1ULL;
  }
  out->hit_count = trim_cnt;
  out->out_class = trim_cnt & 1ULL;
  return BREP_OK;
}

/* ============================================================================
 * Layer 2: Verified 3D Face-Cell Complex Builder (Fast-Path + Total CAD Escalation)
 * ============================================================================ */

/* 11. [EXPORT] Validate Stage V3 / Dcel2DCert 2D face-trim DCEL arrangement. */
u64 brep_vkab_check_trim_dcel2d(const BrepVkabDcel2DView *view) {
  if ((u64)view == 0ULL || (u64)view->eu == 0ULL || (u64)view->hes == 0ULL ||
      (u64)view->cycles == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 nv = view->eu->n_verts;
  u64 nh = view->eu->n_he;
  u64 nf = view->eu->n_faces;
  u64 nc = view->eu->n_cycles;
  u64 ncomp = view->eu->n_components;
  if (nv == 0ULL || nv > BREP_VKAB_MAX_COUNT || nh == 0ULL || nh > BREP_VKAB_MAX_COUNT ||
      (nh & 1ULL) != 0ULL || nf < 2ULL || nf > BREP_VKAB_MAX_COUNT ||
      nc == 0ULL || nc > BREP_VKAB_MAX_COUNT || ncomp == 0ULL || ncomp > nv) {
    return BREP_ERR_CERT_FAIL;
  }
  if (view->he_cap < nh || view->cyc_cap < nc) return BREP_ERR_CAPACITY;
  u64 ne = nh >> 1ULL;
  if (nv + nf != ne + 1ULL + ncomp) return BREP_ERR_CERT_FAIL;
  if (nc != (nf - 1ULL) + ncomp) return BREP_ERR_CERT_FAIL;
  const BrepDcel2DHe *hes = view->hes;
  u64 h = 0ULL;
  while (h < nh) {
    u64 vf = (u64)hes[h].v_from;
    u64 vt = (u64)hes[h].v_to;
    u64 tw = (u64)hes[h].twin;
    u64 nx = (u64)hes[h].next;
    u64 pv = (u64)hes[h].prev;
    u64 fc = (u64)hes[h].face_id;
    if (vf >= nv || vt >= nv || vf == vt || tw >= nh || tw == h ||
        nx >= nh || pv >= nh || fc >= nf) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)hes[tw].twin != h || (u64)hes[tw].v_from != vt || (u64)hes[tw].v_to != vf ||
        (u64)hes[nx].prev != h || (u64)hes[nx].v_from != vt ||
        (u64)hes[pv].next != h || (u64)hes[nx].face_id != fc) {
      return BREP_ERR_CERT_FAIL;
    }
    h = h + 1ULL;
  }
  const BrepDcel2DCycle *cycles = view->cycles;
  u64 sum_len = 0ULL;
  u64 prev_rep = 0ULL;
  u64 c = 0ULL;
  while (c < nc) {
    u64 rep = (u64)cycles[c].rep_he;
    u64 clen = (u64)cycles[c].cycle_len;
    u64 fid = (u64)cycles[c].face_id;
    if (rep >= nh || clen < 2ULL || clen > nh - sum_len || fid >= nf) {
      return BREP_ERR_CERT_FAIL;
    }
    if (c > 0ULL && rep <= prev_rep) return BREP_ERR_CERT_FAIL;
    u64 cur = rep;
    u64 step = 0ULL;
    while (step < clen) {
      if ((u64)hes[cur].face_id != fid) return BREP_ERR_CERT_FAIL;
      if (step > 0ULL && cur <= rep) return BREP_ERR_CERT_FAIL;
      cur = (u64)hes[cur].next;
      step = step + 1ULL;
    }
    if (cur != rep) return BREP_ERR_CERT_FAIL;
    prev_rep = rep;
    sum_len = sum_len + clen;
    c = c + 1ULL;
  }
  if (sum_len != nh) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 12. [EXPORT] Detect Fast-Path (mask==0) vs Total CAD Escalation (mask!=0). */
u64 brep_vkab_detect_escalation(const BrepVkabSsiBranchIn *branches, u64 n_branches,
                                const BrepVkabVertIn *verts, u64 n_verts, u64 *out_mask) {
  if ((u64)out_mask == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_branches > BREP_VKAB_MAX_COUNT || n_verts > BREP_VKAB_MAX_COUNT) {
    return BREP_ERR_DEGENERATE;
  }
  if ((n_branches > 0ULL && (u64)branches == 0ULL) || (n_verts > 0ULL && (u64)verts == 0ULL)) {
    return BREP_ERR_DEGENERATE;
  }
  u64 mask = 0ULL;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 ord = branches[b].max_jet_ord;
    u64 fl = branches[b].flags;
    if (ord == 0ULL || ord > BREP_ATOTAL_MAX_JET_ORD) return BREP_ERR_DEGENERATE;
    if (ord >= 2ULL) mask = mask | BREP_VKAB_ESC_HIGHER_JET;
    if ((fl & BREP_VKAB_BR_TANGENT) != 0ULL) mask = mask | BREP_VKAB_ESC_HIGHER_JET;
    if ((fl & BREP_VKAB_BR_CUSP) != 0ULL) mask = mask | BREP_VKAB_ESC_CUSP;
    if ((fl & BREP_VKAB_BR_COINCIDENT) != 0ULL) mask = mask | BREP_VKAB_ESC_COINCIDENT;
    b = b + 1ULL;
  }
  u64 v = 0ULL;
  while (v < n_verts) {
    if (verts[v].surf_valence >= 3ULL) mask = mask | BREP_VKAB_ESC_TRIPLE_VERT;
    v = v + 1ULL;
  }
  *out_mask = mask;
  return BREP_OK;
}

/* 13. [EXPORT] Exact overflow-free arbitrary-order (K <= 8) contact-jet strict comparator. */
u64 brep_vkab_jet8_lt(const BrepAtotalJetSector *a, const BrepAtotalJetSector *b) {
  i64 ax = a->tx; i64 ay = a->ty;
  i64 bx = b->tx; i64 by = b->ty;
  u64 ha = 1ULL;
  if (ay > 0LL || (ay == 0LL && ax > 0LL)) ha = 0ULL;
  u64 hb = 1ULL;
  if (by > 0LL || (by == 0LL && bx > 0LL)) hb = 0ULL;
  if (ha < hb) return 1ULL;
  if (ha > hb) return 0ULL;
  i64 cr = ax * by - ay * bx;
  if (cr > 0LL) return 1ULL;
  if (cr < 0LL) return 0ULL;
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 ca = a->jet_c[k];
    i64 cb = b->jet_c[k];
    if (ca < cb) return 1ULL;
    if (ca > cb) return 0ULL;
    k = k + 1ULL;
  }
  return 0ULL;
}

/* 14a. Helper: validate one BrepAtotalJetSector and swap two adjacent sectors. */
u64 brep_vkab_jet8_valid(const BrepAtotalJetSector *s) {
  u64 ord = (u64)s->jet_ord;
  if (ord == 0ULL || ord > BREP_ATOTAL_MAX_JET_ORD) return 0ULL;
  i64 tx = s->tx; i64 ty = s->ty;
  if (((u64)tx + BREP_ATOTAL_SHIFT_OFF) > BREP_ATOTAL_SHIFT_MAX) return 0ULL;
  if (((u64)ty + BREP_ATOTAL_SHIFT_OFF) > BREP_ATOTAL_SHIFT_MAX) return 0ULL;
  if (tx == 0LL && ty == 0LL) return 0ULL;
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 ck = s->jet_c[k];
    if (((u64)ck + BREP_ATOTAL_SHIFT_OFF) > BREP_ATOTAL_SHIFT_MAX) return 0ULL;
    if (k >= ord && ck != 0LL) return 0ULL;
    k = k + 1ULL;
  }
  return 1ULL;
}

/* 14. [EXPORT] In-place strict arbitrary-order (K <= 8) contact-jet sorter (fail-closed on dup). */
u64 brep_vkab_sort_jet8_sectors(BrepAtotalJetSector *secs, u64 n) {
  if ((u64)secs == 0ULL || n < 2ULL || n > BREP_ATOTAL_MAX_SECTORS) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n) {
    if (brep_vkab_jet8_valid(&secs[i]) != 1ULL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  i = 1ULL;
  while (i < n) {
    u64 j = i;
    while (j > 0ULL) {
      if (brep_vkab_jet8_lt(&secs[j], &secs[j - 1ULL]) == 1ULL) {
        BrepAtotalJetSector *a = &secs[j - 1ULL];
        BrepAtotalJetSector *b = &secs[j];
        i64 t_i = a->tx; a->tx = b->tx; b->tx = t_i;
        t_i = a->ty; a->ty = b->ty; b->ty = t_i;
        u64 k = 0ULL;
        while (k < BREP_ATOTAL_MAX_JET_ORD) {
          t_i = a->jet_c[k]; a->jet_c[k] = b->jet_c[k]; b->jet_c[k] = t_i;
          k = k + 1ULL;
        }
        u32 t32 = a->jet_ord; a->jet_ord = b->jet_ord; b->jet_ord = t32;
        t32 = a->surf_id; a->surf_id = b->surf_id; b->surf_id = t32;
        t32 = a->side_flag; a->side_flag = b->side_flag; b->side_flag = t32;
        t32 = a->cell_below; a->cell_below = b->cell_below; b->cell_below = t32;
        t32 = a->cell_above; a->cell_above = b->cell_above; b->cell_above = t32;
        t32 = a->face_id; a->face_id = b->face_id; b->face_id = t32;
        t32 = a->orient_bit; a->orient_bit = b->orient_bit; b->orient_bit = t32;
        t32 = a->flags; a->flags = b->flags; b->flags = t32;
        u64 t64 = a->branch_id; a->branch_id = b->branch_id; b->branch_id = t64;
        t64 = a->pad; a->pad = b->pad; b->pad = t64;
        j = j - 1ULL;
      } else {
        break;
      }
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i + 1ULL < n) {
    if (brep_vkab_jet8_lt(&secs[i], &secs[i + 1ULL]) != 1ULL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 15. [EXPORT] Fast-Path 3D Face-Cell Complex builder, Boolean selector & wall canceller. */
u64 brep_vkab_fast_build_cells_and_walls(const BrepVkabFastIn *inp, BrepVkabFastOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  u64 nc = inp->n_cells;
  u64 np = inp->n_patches;
  u64 op = inp->op;
  if (op > BREP_OP_DIFF || nc < 2ULL || nc > BREP_QCSG_MAX_CELLS ||
      np == 0ULL || np > BREP_QCSG_MAX_FACES ||
      inp->n_surfs_all == 0ULL || inp->n_surfs_all > BREP_VKAB_MAX_COUNT) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)inp->solid_a == 0ULL || (u64)inp->solid_b == 0ULL ||
      (u64)inp->witnesses == 0ULL || (u64)inp->patches == 0ULL ||
      (u64)inp->csg_scratch == 0ULL || (u64)out->cells == 0ULL ||
      (u64)out->patches_out == 0ULL || (u64)out->bnd_faces == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (out->cells_cap < nc || out->patches_cap < np || out->bnd_cap < np) {
    return BREP_ERR_CAPACITY;
  }
  const BrepVkabCellWitness *wits = inp->witnesses;
  BrepQcsgCell *cells = out->cells;
  u64 c = 0ULL;
  while (c < nc) {
    if (wits[c].cell_id != c) return BREP_ERR_CERT_FAIL;
    u64 unb = wits[c].is_unbounded;
    if (unb > 1ULL) return BREP_ERR_CERT_FAIL;
    if (c == 0ULL && unb != 1ULL) return BREP_ERR_CERT_FAIL;
    if (c > 0ULL && unb != 0ULL) return BREP_ERR_CERT_FAIL;
    u64 in_a = 0ULL;
    u64 in_b = 0ULL;
    if (unb == 0ULL) {
      u64 rc_a = brep_vkab_classify_point_csg(inp->solid_a, &wits[c].wit,
          inp->csg_scratch, inp->scratch_cap, &cells[c].in_a);
      if (rc_a != BREP_OK) return rc_a;
      u64 rc_b = brep_vkab_classify_point_csg(inp->solid_b, &wits[c].wit,
          inp->csg_scratch, inp->scratch_cap, &cells[c].in_b);
      if (rc_b != BREP_OK) return rc_b;
      in_a = cells[c].in_a;
      in_b = cells[c].in_b;
      if (in_a == BREP_CLASS_ON_BOUNDARY || in_b == BREP_CLASS_ON_BOUNDARY) {
        return BREP_ERR_DEGENERATE;
      }
    }
    u64 kept = 0ULL;
    if (op == BREP_OP_UNION) { if (in_a == 1ULL || in_b == 1ULL) kept = 1ULL; }
    else if (op == BREP_OP_INTER) { if (in_a == 1ULL && in_b == 1ULL) kept = 1ULL; }
    else { if (in_a == 1ULL && in_b == 0ULL) kept = 1ULL; }
    cells[c].cell_id = c;
    cells[c].in_a = in_a;
    cells[c].in_b = in_b;
    cells[c].kept = kept;
    cells[c].is_unbounded = unb;
    cells[c].comp_id = wits[c].comp_id;
    cells[c].flags = 1ULL;
    cells[c].pad = 0ULL;
    c = c + 1ULL;
  }
  const BrepVkabPatchIn *pin = inp->patches;
  BrepQcsgFacePatch *pout = out->patches_out;
  BrepQcsgOutFace *bf = out->bnd_faces;
  u64 out_n = 0ULL;
  u64 canc = 0ULL;
  u64 f = 0ULL;
  while (f < np) {
    u64 cp = pin[f].cell_pos;
    u64 cn = pin[f].cell_neg;
    u64 osh = pin[f].orig_shell;
    u64 sid = pin[f].surf_id;
    i64 cs = pin[f].coinc_sense;
    u64 co = pin[f].coinc_owner;
    if (pin[f].face_id != f || cp >= nc || cn >= nc || cp == cn || osh > 1ULL ||
        sid >= inp->n_surfs_all || co > 1ULL || (cs != 0LL && cs != 1LL && cs != (0LL - 1LL))) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 kp = cells[cp].kept;
    u64 kn = cells[cn].kept;
    pout[f].face_id = f;
    pout[f].surf_id = sid;
    pout[f].cell_pos = cp;
    pout[f].cell_neg = cn;
    pout[f].orig_shell = osh;
    pout[f].uv_loop_id = pin[f].uv_loop_id;
    if (kp == kn || (cs != 0LL && co == 1ULL)) {
      pout[f].on_boundary = 0ULL;
      pout[f].out_orient = 0LL;
      canc = canc + 1ULL;
    } else {
      i64 ori = 1LL;
      u64 cin = cn;
      u64 cout = cp;
      if (kp == 1ULL) { ori = 0LL - 1LL; cin = cp; cout = cn; }
      pout[f].on_boundary = 1ULL;
      pout[f].out_orient = ori;
      bf[out_n].out_idx = out_n;
      bf[out_n].src_face_id = f;
      bf[out_n].surf_id = sid;
      bf[out_n].orig_shell = osh;
      bf[out_n].cell_in = cin;
      bf[out_n].cell_out = cout;
      bf[out_n].orient = ori;
      bf[out_n].uv_loop_id = pin[f].uv_loop_id;
      out_n = out_n + 1ULL;
    }
    f = f + 1ULL;
  }
  out->n_bnd_faces = out_n;
  out->n_cancelled = canc;
  return BREP_OK;
}

/* 16. [EXPORT] Sort arbitrary-order branch rings & decompose 2k-sheet non-manifold pinches. */
u64 brep_vkab_decompose_branch_pinches(const BrepAtotalCadCell3 *cells, u64 n_cells,
                                       const BrepAtotalBranch *branches, u64 n_branches,
                                       BrepAtotalJetSector *sectors, BrepVkabPinchOut *out) {
  if ((u64)cells == 0ULL || (u64)branches == 0ULL || (u64)sectors == 0ULL || (u64)out == 0ULL ||
      (u64)out->twins == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 n_sec = out->n_sectors;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_branches == 0ULL || n_branches > BREP_ATOTAL_MAX_BRANCHES ||
      n_sec < 2ULL || n_sec > BREP_ATOTAL_MAX_SECTORS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 total_twins = 0ULL;
  u64 sec_sum = 0ULL;
  BrepAtotalPinchTwin *tw = out->twins;
  u64 tw_cap = out->twins_cap;
  u64 b = 0ULL;
  while (b < n_branches) {
    u64 sf = (u64)branches[b].sector_first;
    u64 sd = (u64)branches[b].sector_deg;
    if ((u64)branches[b].branch_id != b || sf != sec_sum || sd < 2ULL || sd > n_sec - sf) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_vkab_sort_jet8_sectors(&sectors[sf], sd) != BREP_OK) return BREP_ERR_CERT_FAIL;
    /* Check cyclic 3-cell alternation ring and count surviving boundary sectors. */
    u64 m = 0ULL;
    u64 first_kb = 0ULL;
    u64 k = 0ULL;
    while (k < sd) {
      u64 idx = sf + k;
      u64 cb = (u64)sectors[idx].cell_below;
      u64 ca = (u64)sectors[idx].cell_above;
      if (cb >= n_cells || ca >= n_cells || cb == ca) return BREP_ERR_CERT_FAIL;
      u64 nxt_k = 0ULL;
      if (k + 1ULL < sd) nxt_k = k + 1ULL;
      if ((u64)sectors[sf + nxt_k].cell_below != ca) return BREP_ERR_CERT_FAIL;
      u64 kb = (u64)cells[cb].keep_3d;
      u64 ka = (u64)cells[ca].keep_3d;
      if (kb > 1ULL || ka > 1ULL) return BREP_ERR_CERT_FAIL;
      if (kb != ka) {
        if (m == 0ULL) first_kb = kb;
        m = m + 1ULL;
      }
      k = k + 1ULL;
    }
    if ((m & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
    if (m > tw_cap - total_twins) return BREP_ERR_CAPACITY;
    /* Pass 1: compact surviving sector indices into tw[total_twins .. total_twins + m). */
    u64 p = 0ULL;
    k = 0ULL;
    while (k < sd) {
      u64 idx = sf + k;
      u64 kb = (u64)cells[sectors[idx].cell_below].keep_3d;
      u64 ka = (u64)cells[sectors[idx].cell_above].keep_3d;
      if (kb != ka) {
        u64 slot = total_twins + p;
        tw[slot].branch_id = (u32)b;
        tw[slot].slot_idx = (u32)p;
        tw[slot].sector_idx = (u32)idx;
        tw[slot].face_id = sectors[idx].face_id;
        i32 ori = 0 - 1;
        if (kb == 1ULL) ori = 1;
        tw[slot].orient = ori;
        p = p + 1ULL;
      }
      k = k + 1ULL;
    }
    /* Pass 2: assign exact manifold solid-wedge twin involution (handles 2k-sheet pinches). */
    p = 0ULL;
    while (p < m) {
      u64 partner = 0ULL;
      u64 spair = 0ULL;
      if (first_kb == 0ULL) {
        if ((p & 1ULL) == 0ULL) { partner = p + 1ULL; } else { partner = p - 1ULL; }
        spair = p >> 1ULL;
      } else {
        if (p == 0ULL) { partner = m - 1ULL; spair = (m - 2ULL) >> 1ULL; }
        else if (p + 1ULL == m) { partner = 0ULL; spair = (m - 2ULL) >> 1ULL; }
        else if ((p & 1ULL) == 1ULL) { partner = p + 1ULL; spair = (p - 1ULL) >> 1ULL; }
        else { partner = p - 1ULL; spair = (p - 2ULL) >> 1ULL; }
      }
      tw[total_twins + p].twin_slot = (u32)partner;
      tw[total_twins + p].twin_sec = tw[total_twins + partner].sector_idx;
      tw[total_twins + p].shell_pair = (u32)spair;
      p = p + 1ULL;
    }
    total_twins = total_twins + m;
    sec_sum = sec_sum + sd;
    b = b + 1ULL;
  }
  if (sec_sum != n_sec) return BREP_ERR_CERT_FAIL;
  out->n_twins = total_twins;
  return BREP_OK;
}

/* 17. [EXPORT] Total CAD Escalation: 3D Collins CAD stack builder + Requicha regularization. */
u64 brep_vkab_cad_escalate_regularize(const BrepVkabCadIn *inp, BrepVkabCadOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  u64 nb = inp->n_base;
  u64 nc = inp->n_cells;
  u64 na = inp->n_adjs;
  u64 nsh = inp->n_sheets;
  u64 op = inp->op;
  if (op > BREP_OP_DIFF || nb == 0ULL || nb > BREP_ATOTAL_MAX_BASE ||
      nc == 0ULL || nc > BREP_ATOTAL_MAX_CELLS || na > BREP_ATOTAL_MAX_ADJS ||
      nsh > BREP_ATOTAL_MAX_SHEETS) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((u64)inp->solid_a == 0ULL || (u64)inp->solid_b == 0ULL || (u64)inp->base == 0ULL ||
      (u64)inp->witnesses == 0ULL || (u64)inp->csg_scratch == 0ULL ||
      (u64)out->cells3 == 0ULL || (u64)out->bnd_faces == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((na > 0ULL && (u64)inp->adjs == 0ULL) || (nsh > 0ULL && (u64)inp->sheets == 0ULL)) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out->cells_cap < nc || out->bnd_cap < nsh) return BREP_ERR_CAPACITY;
  const BrepAtotalBaseCell2D *base = inp->base;
  const BrepVkabCellWitness *wits = inp->witnesses;
  BrepAtotalCadCell3 *c3 = out->cells3;
  /* Validate base stacks & classify open 3D cells via exact witness CSG evaluation. */
  u64 sum_st = 0ULL;
  u64 b = 0ULL;
  while (b < nb) {
    u64 sf = (u64)base[b].stack_first;
    u64 sl = (u64)base[b].stack_len;
    u64 d2 = (u64)base[b].dim2;
    if ((u64)base[b].base_id != b || d2 > 2ULL || sl == 0ULL || (sl & 1ULL) == 0ULL ||
        sf != sum_st || sl > nc - sf) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 p = 0ULL;
    while (p < sl) {
      u64 cid = sf + p;
      u64 is_sec = p & 1ULL;
      u64 unb = 0ULL;
      if (p == 0ULL || p + 1ULL == sl) unb = 1ULL;
      if (wits[cid].cell_id != cid || wits[cid].is_unbounded != unb) return BREP_ERR_CERT_FAIL;
      u64 in_a = 0ULL;
      u64 in_b = 0ULL;
      u64 keep = 0ULL;
      if (d2 == 2ULL && is_sec == 0ULL && unb == 0ULL) {
        u64 cls_a = 0ULL;
        u64 cls_b = 0ULL;
        u64 rca = brep_vkab_classify_point_csg(inp->solid_a, &wits[cid].wit,
            inp->csg_scratch, inp->scratch_cap, &out->n_bnd_faces);
        if (rca != BREP_OK) return rca;
        cls_a = out->n_bnd_faces;
        u64 rcb = brep_vkab_classify_point_csg(inp->solid_b, &wits[cid].wit,
            inp->csg_scratch, inp->scratch_cap, &out->n_killed_low);
        if (rcb != BREP_OK) return rcb;
        cls_b = out->n_killed_low;
        if (cls_a == BREP_CLASS_ON_BOUNDARY || cls_b == BREP_CLASS_ON_BOUNDARY) {
          return BREP_ERR_DEGENERATE;
        }
        in_a = cls_a; in_b = cls_b;
        if (op == BREP_OP_UNION) { if (in_a == 1ULL || in_b == 1ULL) keep = 1ULL; }
        else if (op == BREP_OP_INTER) { if (in_a == 1ULL && in_b == 1ULL) keep = 1ULL; }
        else { if (in_a == 1ULL && in_b == 0ULL) keep = 1ULL; }
      }
      c3[cid].cell_id = (u32)cid;
      c3[cid].base_id = (u32)b;
      c3[cid].stack_pos = (u32)p;
      c3[cid].is_section = (u32)is_sec;
      c3[cid].in_a = (u32)in_a;
      c3[cid].in_b = (u32)in_b;
      c3[cid].keep_3d = (u32)keep;
      c3[cid].in_closure = (u32)keep;
      u32 cfl = BREP_ATOTAL_FLAG_ACTIVE;
      if (unb == 1ULL) cfl = BREP_ATOTAL_FLAG_UNBOUNDED;
      c3[cid].flags = cfl;
      p = p + 1ULL;
    }
    sum_st = sum_st + sl;
    b = b + 1ULL;
  }
  if (sum_st != nc) return BREP_ERR_CERT_FAIL;
  /* Propagate Requicha closure cl(int(RawOp op A B)) along lower->open3D adjacencies. */
  const BrepAtotalCadAdj *adjs = inp->adjs;
  u64 a = 0ULL;
  while (a < na) {
    u64 lo = (u64)adjs[a].low_cell;
    u64 op_c = (u64)adjs[a].open_cell;
    if (lo >= nc || op_c >= nc) return BREP_ERR_CERT_FAIL;
    u64 lo_b = (u64)c3[lo].base_id;
    if ((u64)base[lo_b].dim2 == 2ULL && (u64)c3[lo].is_section == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 op_b = (u64)c3[op_c].base_id;
    if ((u64)base[op_b].dim2 != 2ULL || (u64)c3[op_c].is_section != 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (c3[op_c].keep_3d == 1u) c3[lo].in_closure = 1u;
    a = a + 1ULL;
  }
  /* Count zero-measure lower-dim artifacts killed by Requicha regularization. */
  u64 killed = 0ULL;
  u64 c = 0ULL;
  while (c < nc) {
    u64 cb = (u64)c3[c].base_id;
    if (((u64)base[cb].dim2 < 2ULL || (u64)c3[c].is_section == 1ULL) &&
        c3[c].in_closure == 0u) {
      killed = killed + 1ULL;
    }
    c = c + 1ULL;
  }
  /* Extract regularized boundary sheets, cancelling all internal osculating membranes. */
  const BrepAtotalSheet *shs = inp->sheets;
  BrepAtotalBndFace *bf = out->bnd_faces;
  u64 n_out = 0ULL;
  u64 s = 0ULL;
  while (s < nsh) {
    u64 cb = (u64)shs[s].cell_below;
    u64 ca = (u64)shs[s].cell_above;
    if ((u64)shs[s].sheet_id != s || cb >= nc || ca >= nc || cb == ca) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 kb = (u64)c3[cb].keep_3d;
    u64 ka = (u64)c3[ca].keep_3d;
    if (kb != ka) {
      bf[n_out].out_id = (u32)n_out;
      bf[n_out].sheet_id = (u32)s;
      bf[n_out].surf_id = shs[s].surf_id;
      if (kb == 1ULL) {
        bf[n_out].cell_in = (u32)cb;
        bf[n_out].cell_out = (u32)ca;
        bf[n_out].orient = 1;
      } else {
        bf[n_out].cell_in = (u32)ca;
        bf[n_out].cell_out = (u32)cb;
        bf[n_out].orient = 0 - 1;
      }
      bf[n_out].uv_loop_id = shs[s].uv_loop_id;
      bf[n_out].flags = BREP_ATOTAL_FLAG_ACTIVE;
      n_out = n_out + 1ULL;
    }
    s = s + 1ULL;
  }
  out->n_bnd_faces = n_out;
  out->n_killed_low = killed;
  return BREP_OK;
}

/* 18. [EXPORT] Triple/high-valence vertex-star link-sphere balance verifier (d(dC) = 0). */
u64 brep_vkab_check_vertex_stars(const BrepAtotalCadCell3 *cells, u64 n_cells,
                                 const BrepAtotalSheet *sheets, u64 n_sheets,
                                 const BrepVkabStarView *sv) {
  if ((u64)cells == 0ULL || (u64)sheets == 0ULL || (u64)sv == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 nv = sv->n_verts;
  u64 ni = sv->n_incids;
  u64 nb = sv->n_branches;
  if (n_cells == 0ULL || n_cells > BREP_ATOTAL_MAX_CELLS ||
      n_sheets == 0ULL || n_sheets > BREP_ATOTAL_MAX_SHEETS ||
      nv > BREP_ATOTAL_MAX_VERTS || ni > BREP_ATOTAL_MAX_INCIDS) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((nv > 0ULL && (u64)sv->verts == 0ULL) || (ni > 0ULL && (u64)sv->incids == 0ULL)) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepAtotalVertStar *verts = sv->verts;
  const BrepAtotalVertIncid *incids = sv->incids;
  u64 sum_inc = 0ULL;
  u64 v = 0ULL;
  while (v < nv) {
    u64 ifirst = (u64)verts[v].inc_first;
    u64 icnt = (u64)verts[v].inc_count;
    if ((u64)verts[v].vert_id != v || (u64)verts[v].surf_valence < 2ULL ||
        ifirst != sum_inc || icnt > ni - ifirst) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 j = 0ULL;
    while (j < icnt) {
      u64 idx = ifirst + j;
      u64 sh = (u64)incids[idx].sheet_id;
      u64 br = (u64)incids[idx].branch_id;
      u64 dir = (u64)incids[idx].dir_in;
      u64 pr = (u64)incids[idx].pair_idx;
      if ((u64)incids[idx].vert_id != v || br >= nb || sh >= n_sheets || dir > 1ULL ||
          pr >= icnt || pr == j) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 cb = (u64)sheets[sh].cell_below;
      u64 ca = (u64)sheets[sh].cell_above;
      if (cb >= n_cells || ca >= n_cells) return BREP_ERR_CERT_FAIL;
      if (cells[cb].keep_3d != cells[ca].keep_3d) {
        u64 pidx = ifirst + pr;
        if ((u64)incids[pidx].pair_idx != j || (u64)incids[pidx].sheet_id != sh ||
            (u64)incids[pidx].dir_in != 1ULL - dir) {
          return BREP_ERR_CERT_FAIL;
        }
      }
      j = j + 1ULL;
    }
    sum_inc = sum_inc + icnt;
    v = v + 1ULL;
  }
  if (sum_inc != ni) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* ============================================================================
 * Layer 3: Persistent TopoName, Watertightness Validator, & StepExportV3 Packer
 * ============================================================================ */

/* 19. [EXPORT] Emit persistent TopoName lineage (DIFF/WR5 flip parity & unique patch_id). */
u64 brep_vkab_emit_toponames(const BrepVkabLineageIn *lin, u64 op,
                             BrepVkabTopoName *out_names, u64 cap, u64 *out_cnt) {
  if ((u64)lin == 0ULL || (u64)out_names == 0ULL || (u64)out_cnt == 0ULL || op > BREP_OP_DIFF) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 n = lin->n_entries;
  if (n > BREP_VKAB_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (cap < n) return BREP_ERR_CAPACITY;
  if (n > 0ULL && ((u64)lin->src_entries == 0ULL || (u64)lin->is_void_arr == 0ULL)) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepVkabTopoName *src = lin->src_entries;
  const u64 *v_arr = lin->is_void_arr;
  u64 i = 0ULL;
  while (i < n) {
    u64 ss = src[i].src_solid;
    u64 sf = src[i].src_face;
    u64 sp = src[i].ssi_partner;
    u64 br = src[i].branch_id;
    u64 pid = src[i].patch_id;
    u64 ob = src[i].orient_bit;
    u64 iv = v_arr[i];
    if (ss > 2ULL || ob > 1ULL || iv > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 j = 0ULL;
    while (j < i) {
      if (src[j].src_solid == ss && src[j].src_face == sf && src[j].patch_id == pid) {
        return BREP_ERR_CERT_FAIL;
      }
      j = j + 1ULL;
    }
    u64 diff_flip = 0ULL;
    if (op == BREP_OP_DIFF && ss == 1ULL) diff_flip = 1ULL;
    out_names[i].src_solid = ss;
    out_names[i].src_face = sf;
    out_names[i].ssi_partner = sp;
    out_names[i].branch_id = br;
    out_names[i].patch_id = pid;
    out_names[i].orient_bit = ob ^ diff_flip ^ iv;
    i = i + 1ULL;
  }
  *out_cnt = n;
  return BREP_OK;
}

/* 20a. Helper: face-to-loop partition, <= 1 outer loop, single-cycle & vertex continuity. */
u64 brep_vkab_check_shell_he_loops(const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs) {
  u64 ns = hdr->n_surfs; u64 ne = hdr->n_edges; u64 nh = hdr->n_hes;
  u64 nl = hdr->n_loops; u64 nf = hdr->n_faces;
  const BrepVkabFace *fcs = bufs->faces;
  const BrepVkabStepLoop *lps = bufs->loops;
  const BrepVkabStepHe *hes = bufs->hes;
  const BrepVkabStepEdge *eds = bufs->edges;
  u64 sum_l = 0ULL;
  u64 f = 0ULL;
  while (f < nf) {
    u64 ls = fcs[f].loop_start;
    u64 lc = fcs[f].loop_cnt;
    if (fcs[f].face_id != f || fcs[f].surf_id >= ns || fcs[f].orient > 1ULL ||
        lc == 0ULL || ls != sum_l || lc > nl - ls) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 out_cnt = 0ULL;
    u64 k = 0ULL;
    while (k < lc) {
      u64 io = (u64)lps[ls + k].is_outer;
      if ((u64)lps[ls + k].face_id != f || io > 1ULL) return BREP_ERR_CERT_FAIL;
      if (io == 1ULL) out_cnt = out_cnt + 1ULL;
      k = k + 1ULL;
    }
    if (out_cnt > 1ULL) return BREP_ERR_CERT_FAIL;
    sum_l = sum_l + lc;
    f = f + 1ULL;
  }
  if (sum_l != nl) return BREP_ERR_CERT_FAIL;
  u64 sum_h = 0ULL;
  u64 l = 0ULL;
  while (l < nl) {
    u64 hs = (u64)lps[l].he_start;
    u64 hc = (u64)lps[l].he_cnt;
    u64 fid = (u64)lps[l].face_id;
    if (hc == 0ULL || hs != sum_h || hc > nh - hs || fid >= nf) return BREP_ERR_CERT_FAIL;
    u64 sh_exp = fcs[fid].shell_id;
    u64 cur = hs;
    u64 k = 0ULL;
    while (k < hc) {
      if (cur < hs || cur >= hs + hc) return BREP_ERR_CERT_FAIL;
      if (k > 0ULL && cur == hs) return BREP_ERR_CERT_FAIL;
      u64 nx = (u64)hes[cur].next;
      u64 pv = (u64)hes[cur].prev;
      if (nx >= nh || pv >= nh || (u64)hes[cur].loop_id != l ||
          (u64)hes[cur].shell_id != sh_exp || (u64)hes[nx].prev != cur ||
          (u64)hes[pv].next != cur) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 e0 = (u64)hes[cur].geom_edge_id; u64 s0 = (u64)hes[cur].sense;
      u64 e1 = (u64)hes[nx].geom_edge_id;  u64 s1 = (u64)hes[nx].sense;
      if (e0 >= ne || e1 >= ne || s0 > 1ULL || s1 > 1ULL) return BREP_ERR_CERT_FAIL;
      u64 end0 = (u64)eds[e0].v_start; if (s0 != 0ULL) end0 = (u64)eds[e0].v_end;
      u64 st1 = (u64)eds[e1].v_end;    if (s1 != 0ULL) st1 = (u64)eds[e1].v_start;
      if (end0 != st1) return BREP_ERR_CERT_FAIL;
      cur = nx;
      k = k + 1ULL;
    }
    if (cur != hs) return BREP_ERR_CERT_FAIL;
    sum_h = sum_h + hc;
    l = l + 1ULL;
  }
  if (sum_h != nh) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 20b. [EXPORT] Capacity-guarded solid/shell/face/loop single-cycle & partition validator. */
u64 brep_vkab_check_shell_loops(const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs) {
  if ((u64)hdr == 0ULL || (u64)bufs == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 nv = hdr->n_verts; u64 ns = hdr->n_surfs; u64 ne = hdr->n_edges;
  u64 nh = hdr->n_hes; u64 nl = hdr->n_loops; u64 nf = hdr->n_faces;
  u64 nsh = hdr->n_shells; u64 nsol = hdr->n_solids;
  if (nv == 0ULL || nv > BREP_VKAB_MAX_COUNT || ns == 0ULL || ns > BREP_VKAB_MAX_COUNT ||
      hdr->n_ctrl_pts > BREP_VKAB_MAX_COUNT || hdr->n_knots > BREP_VKAB_MAX_COUNT ||
      hdr->n_pcurve_pts > BREP_VKAB_MAX_COUNT || hdr->n_pcurves > BREP_VKAB_MAX_COUNT ||
      ne == 0ULL || ne > BREP_VKAB_MAX_COUNT || nh == 0ULL || nh > BREP_VKAB_MAX_COUNT ||
      nh != ne * 2ULL || nl == 0ULL || nl > BREP_VKAB_MAX_COUNT ||
      nf == 0ULL || nf > BREP_VKAB_MAX_COUNT || nsh == 0ULL || nsh > BREP_VKAB_MAX_COUNT ||
      nsol == 0ULL || nsol > BREP_VKAB_MAX_COUNT ||
      hdr->coord_scale == 0ULL || hdr->coord_scale > BREP_VKAB_MAX_SCALE_MUL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (bufs->verts_cap < nv || bufs->surfs_cap < ns || bufs->ctrl_cap < hdr->n_ctrl_pts ||
      bufs->knots_cap < hdr->n_knots || bufs->pcurve_pt_cap < hdr->n_pcurve_pts ||
      bufs->pcurves_cap < hdr->n_pcurves || bufs->edges_cap < ne || bufs->hes_cap < nh ||
      bufs->loops_cap < nl || bufs->faces_cap < nf || bufs->shells_cap < nsh ||
      bufs->solids_cap < nsol) {
    return BREP_ERR_CAPACITY;
  }
  if ((u64)bufs->verts == 0ULL || (u64)bufs->surfs == 0ULL || (u64)bufs->edges == 0ULL ||
      (u64)bufs->hes == 0ULL || (u64)bufs->loops == 0ULL || (u64)bufs->faces == 0ULL ||
      (u64)bufs->shells == 0ULL || (u64)bufs->solids == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepVkabStepSolid *sols = bufs->solids;
  const BrepVkabStepShell *shs = bufs->shells;
  const BrepVkabFace *fcs = bufs->faces;
  u64 sum_sh = 0ULL;
  u64 sol = 0ULL;
  while (sol < nsol) {
    u64 ss = (u64)sols[sol].shell_start;
    u64 sc = (u64)sols[sol].shell_cnt;
    if ((u64)sols[sol].solid_id != sol || sc == 0ULL || ss != sum_sh || sc > nsh - ss) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)shs[ss].solid_id != sol || (u64)shs[ss].is_void != 0ULL) return BREP_ERR_CERT_FAIL;
    u64 k = 1ULL;
    while (k < sc) {
      if ((u64)shs[ss + k].solid_id != sol || (u64)shs[ss + k].is_void != 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    sum_sh = sum_sh + sc;
    sol = sol + 1ULL;
  }
  if (sum_sh != nsh) return BREP_ERR_CERT_FAIL;
  u64 sum_f = 0ULL;
  u64 sh = 0ULL;
  while (sh < nsh) {
    u64 fs = (u64)shs[sh].face_start;
    u64 fc = (u64)shs[sh].face_cnt;
    if ((u64)shs[sh].shell_id != sh || fc == 0ULL || fs != sum_f || fc > nf - fs) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 k = 0ULL;
    while (k < fc) {
      if (fcs[fs + k].shell_id != sh) return BREP_ERR_CERT_FAIL;
      k = k + 1ULL;
    }
    sum_f = sum_f + fc;
    sh = sh + 1ULL;
  }
  if (sum_f != nf) return BREP_ERR_CERT_FAIL;
  return brep_vkab_check_shell_he_loops(hdr, bufs);
}

/* 21. [EXPORT] Full post-production watertight, twin involution, no-slit & surf validator. */
u64 brep_vkab_check_shell_watertight(const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs) {
  u64 rc = brep_vkab_check_shell_loops(hdr, bufs);
  if (rc != BREP_OK) return rc;
  u64 nv = hdr->n_verts; u64 ns = hdr->n_surfs; u64 ne = hdr->n_edges; u64 nh = hdr->n_hes;
  const BrepVkabSurf *surfs = bufs->surfs;
  u64 s = 0ULL;
  while (s < ns) {
    if (brep_vkab_check_surf(&surfs[s]) != BREP_OK) return BREP_ERR_CERT_FAIL;
    s = s + 1ULL;
  }
  const BrepVkabStepEdge *eds = bufs->edges;
  const BrepVkabStepHe *hes = bufs->hes;
  u64 e = 0ULL;
  while (e < ne) {
    u64 vs = (u64)eds[e].v_start; u64 ve = (u64)eds[e].v_end;
    u64 hp = (u64)eds[e].he_pos;  u64 hn = (u64)eds[e].he_neg;
    u64 ck = (u64)eds[e].curve_kind;
    if ((u64)eds[e].geom_edge_id != e || vs >= nv || ve >= nv ||
        hp >= nh || hn >= nh || hp == hn ||
        ck < (u64)BREP_VKAB_CURVE_LINE || ck > (u64)BREP_VKAB_CURVE_RAT_BSPLINE) {
      return BREP_ERR_CERT_FAIL;
    }
    if (ck == (u64)BREP_VKAB_CURVE_LINE && vs == ve) return BREP_ERR_CERT_FAIL;
    if ((u64)hes[hp].geom_edge_id != e || (u64)hes[hp].sense != 1ULL ||
        (u64)hes[hp].twin != hn || (u64)hes[hn].geom_edge_id != e ||
        (u64)hes[hn].sense != 0ULL || (u64)hes[hn].twin != hp ||
        (u64)hes[hp].shell_id != (u64)hes[hn].shell_id) {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  u64 h = 0ULL;
  while (h < nh) {
    u64 tw = (u64)hes[h].twin;
    u64 ge = (u64)hes[h].geom_edge_id;
    u64 sn = (u64)hes[h].sense;
    if (tw >= nh || tw == h || ge >= ne || sn > 1ULL ||
        (u64)hes[tw].twin != h || (u64)hes[tw].geom_edge_id != ge ||
        (u64)hes[tw].sense != 1ULL - sn || (u64)hes[tw].shell_id != (u64)hes[h].shell_id) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sn == 1ULL) {
      if (h != (u64)eds[ge].he_pos) return BREP_ERR_CERT_FAIL;
    } else {
      if (h != (u64)eds[ge].he_neg) return BREP_ERR_CERT_FAIL;
    }
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* 22. Helper: pack vertices, B-spline pools, pcurves, and edges into StepExportV3 buffers. */
u64 brep_vkab_pack_step_v3_geom(const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs,
                                BrepVkabStepV3Bufs *sbufs) {
  u64 nv = hdr->n_verts; u64 nc = hdr->n_ctrl_pts; u64 nk = hdr->n_knots;
  u64 np2 = hdr->n_pcurve_pts; u64 npc = hdr->n_pcurves; u64 ne = hdr->n_edges;
  if (sbufs->verts_cap < nv || sbufs->ctrl_cap < nc || sbufs->knots_cap < nk ||
      sbufs->pcurve_pt_cap < np2 || sbufs->pcurves_cap < npc || sbufs->edges_cap < ne) {
    return BREP_ERR_CAPACITY;
  }
  if ((u64)sbufs->verts == 0ULL || (u64)sbufs->edges == 0ULL ||
      (nc > 0ULL && ((u64)bufs->ctrl_pts == 0ULL || (u64)sbufs->ctrl_pts == 0ULL)) ||
      (nk > 0ULL && ((u64)bufs->knots == 0ULL || (u64)sbufs->knots == 0ULL)) ||
      (np2 > 0ULL && ((u64)bufs->pcurve_pts == 0ULL || (u64)sbufs->pcurve_pts == 0ULL)) ||
      (npc > 0ULL && ((u64)bufs->pcurves == 0ULL || (u64)sbufs->pcurves == 0ULL))) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 i = 0ULL;
  while (i < nv) {
    sbufs->verts[i].geom_vert_id = i;
    sbufs->verts[i].pt.x_s = bufs->verts[i].pt.x_s;
    sbufs->verts[i].pt.y_s = bufs->verts[i].pt.y_s;
    sbufs->verts[i].pt.z_s = bufs->verts[i].pt.z_s;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nc) {
    sbufs->ctrl_pts[i].pt.x_s = bufs->ctrl_pts[i].pt.x_s;
    sbufs->ctrl_pts[i].pt.y_s = bufs->ctrl_pts[i].pt.y_s;
    sbufs->ctrl_pts[i].pt.z_s = bufs->ctrl_pts[i].pt.z_s;
    sbufs->ctrl_pts[i].w_s = bufs->ctrl_pts[i].w_s;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nk) {
    sbufs->knots[i].u_s = bufs->knots[i].u_s;
    sbufs->knots[i].mult = bufs->knots[i].mult;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < np2) {
    sbufs->pcurve_pts[i].u_s = bufs->pcurve_pts[i].u_s;
    sbufs->pcurve_pts[i].v_s = bufs->pcurve_pts[i].v_s;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < npc) {
    sbufs->pcurves[i].face_id = bufs->pcurves[i].face_id;
    sbufs->pcurves[i].deg = bufs->pcurves[i].deg;
    sbufs->pcurves[i].pt_start = bufs->pcurves[i].pt_start;
    sbufs->pcurves[i].pt_cnt = bufs->pcurves[i].pt_cnt;
    sbufs->pcurves[i].knot_start = bufs->pcurves[i].knot_start;
    sbufs->pcurves[i].knot_cnt = bufs->pcurves[i].knot_cnt;
    sbufs->pcurves[i].pad = 0ULL;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < ne) {
    const BrepVkabStepEdge *se = &bufs->edges[i];
    BrepVkabStepEdge *de = &sbufs->edges[i];
    de->geom_edge_id = (u32)i; de->curve_kind = se->curve_kind;
    de->v_start = se->v_start; de->v_end = se->v_end;
    de->he_pos = se->he_pos;   de->he_neg = se->he_neg;
    de->bs_deg = se->bs_deg;   de->bs_ctrl_st = se->bs_ctrl_st;
    de->bs_ctrl_cnt = se->bs_ctrl_cnt; de->bs_knot_st = se->bs_knot_st;
    de->bs_knot_cnt = se->bs_knot_cnt; de->pc_start = se->pc_start;
    de->pc_cnt = se->pc_cnt;   de->pad0 = 0u;
    de->frame.orig.x_s = se->frame.orig.x_s;
    de->frame.orig.y_s = se->frame.orig.y_s;
    de->frame.orig.z_s = se->frame.orig.z_s;
    de->frame.ax.x_s = se->frame.ax.x_s;
    de->frame.ax.y_s = se->frame.ax.y_s;
    de->frame.ax.z_s = se->frame.ax.z_s;
    de->frame.ref_dir.x_s = se->frame.ref_dir.x_s;
    de->frame.ref_dir.y_s = se->frame.ref_dir.y_s;
    de->frame.ref_dir.z_s = se->frame.ref_dir.z_s;
    de->param0_s = se->param0_s;
    de->param1_s = se->param1_s;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 23. [EXPORT] Pack verified watertight VkAnalyticShell directly into Stage V4b BrepStepV3Desc. */
u64 brep_vkab_pack_step_v3_desc(const BrepVkabShellHdr *hdr, const BrepVkabShellBufs *bufs,
                                BrepVkabStepV3Bufs *sbufs, u64 step_flags,
                                BrepVkabStepV3Desc *out_desc) {
  if ((u64)sbufs == 0ULL || (u64)out_desc == 0ULL || step_flags > BREP_VKAB_STEP_MAX_FLAGS) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 rc = brep_vkab_check_shell_watertight(hdr, bufs);
  if (rc != BREP_OK) return rc;
  u64 nh = hdr->n_hes; u64 nl = hdr->n_loops; u64 nf = hdr->n_faces;
  u64 nsh = hdr->n_shells; u64 nsol = hdr->n_solids;
  if (sbufs->hes_cap < nh || sbufs->loops_cap < nl || sbufs->faces_cap < nf ||
      sbufs->shells_cap < nsh || sbufs->solids_cap < nsol) {
    return BREP_ERR_CAPACITY;
  }
  if ((u64)sbufs->hes == 0ULL || (u64)sbufs->loops == 0ULL || (u64)sbufs->faces == 0ULL ||
      (u64)sbufs->shells == 0ULL || (u64)sbufs->solids == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  rc = brep_vkab_pack_step_v3_geom(hdr, bufs, sbufs);
  if (rc != BREP_OK) return rc;
  u64 i = 0ULL;
  while (i < nh) {
    sbufs->hes[i].geom_edge_id = bufs->hes[i].geom_edge_id;
    sbufs->hes[i].sense = bufs->hes[i].sense;
    sbufs->hes[i].loop_id = bufs->hes[i].loop_id;
    sbufs->hes[i].twin = bufs->hes[i].twin;
    sbufs->hes[i].next = bufs->hes[i].next;
    sbufs->hes[i].prev = bufs->hes[i].prev;
    sbufs->hes[i].shell_id = bufs->hes[i].shell_id;
    sbufs->hes[i].pad = 0u;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nl) {
    sbufs->loops[i].he_start = bufs->loops[i].he_start;
    sbufs->loops[i].he_cnt = bufs->loops[i].he_cnt;
    sbufs->loops[i].is_outer = bufs->loops[i].is_outer;
    sbufs->loops[i].face_id = bufs->loops[i].face_id;
    i = i + 1ULL;
  }
  u64 cone_max = BREP_VKAB_STEP_CONE_MAX_6;
  if ((step_flags & 2ULL) != 0ULL) cone_max = BREP_VKAB_STEP_CONE_MAX_3;
  i64 cs = (i64)hdr->coord_scale;
  i = 0ULL;
  while (i < nf) {
    const BrepVkabFace *sf = &bufs->faces[i];
    const BrepVkabSurf *su = &bufs->surfs[sf->surf_id];
    BrepVkabStepFace *df = &sbufs->faces[i];
    u64 k = (u64)su->kind;
    u32 sk = BREP_VKAB_STEPV3_PLANE;
    u64 rmaj = 0ULL;
    u64 rmin = 0ULL;
    if (k == (u64)BREP_VKAB_SURF_PLANE) {
      sk = BREP_VKAB_STEPV3_PLANE;
    } else if (k == (u64)BREP_VKAB_SURF_CYLINDER) {
      sk = BREP_VKAB_STEPV3_CYLINDER;
      rmaj = (u64)(su->r1 * cs);
    } else if (k == (u64)BREP_VKAB_SURF_SPHERE) {
      sk = BREP_VKAB_STEPV3_SPHERE;
      rmaj = (u64)(su->r1 * cs);
    } else if (k == (u64)BREP_VKAB_SURF_CONE) {
      sk = BREP_VKAB_STEPV3_CONE;
      rmaj = sf->cone_r_orig_s;
      rmin = sf->cone_semi_s;
      if (rmin == 0ULL || rmin > cone_max) return BREP_ERR_CERT_FAIL;
    } else {
      sk = BREP_VKAB_STEPV3_TORUS;
      rmaj = (u64)(su->r1 * cs);
      rmin = (u64)(su->r2 * cs);
    }
    df->face_id = (u32)i;
    df->shell_id = (u32)sf->shell_id;
    df->surf_kind = sk;
    df->orient = (u32)sf->orient;
    df->loop_start = (u32)sf->loop_start;
    df->loop_cnt = (u32)sf->loop_cnt;
    df->frame.orig.x_s = su->cx * cs;
    df->frame.orig.y_s = su->cy * cs;
    df->frame.orig.z_s = su->cz * cs;
    df->frame.ax.x_s = su->wx;
    df->frame.ax.y_s = su->wy;
    df->frame.ax.z_s = su->wz;
    df->frame.ref_dir.x_s = su->ux;
    df->frame.ref_dir.y_s = su->uy;
    df->frame.ref_dir.z_s = su->uz;
    df->r_major_s = rmaj;
    df->r_minor_s = rmin;
    df->pad0 = 0ULL; df->pad1 = 0ULL;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nsh) {
    sbufs->shells[i].shell_id = bufs->shells[i].shell_id;
    sbufs->shells[i].solid_id = bufs->shells[i].solid_id;
    sbufs->shells[i].is_void = bufs->shells[i].is_void;
    sbufs->shells[i].face_start = bufs->shells[i].face_start;
    sbufs->shells[i].face_cnt = bufs->shells[i].face_cnt;
    sbufs->shells[i].pad0 = 0u; sbufs->shells[i].pad1 = 0ULL;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < nsol) {
    sbufs->solids[i].solid_id = bufs->solids[i].solid_id;
    sbufs->solids[i].shell_start = bufs->solids[i].shell_start;
    sbufs->solids[i].shell_cnt = bufs->solids[i].shell_cnt;
    sbufs->solids[i].pad = 0u;
    i = i + 1ULL;
  }
  out_desc->verts = sbufs->verts;           out_desc->n_verts = hdr->n_verts;
  out_desc->ctrl_pts = sbufs->ctrl_pts;     out_desc->n_ctrl_pts = hdr->n_ctrl_pts;
  out_desc->knots = sbufs->knots;           out_desc->n_knots = hdr->n_knots;
  out_desc->pcurve_pts = sbufs->pcurve_pts; out_desc->n_pcurve_pts = hdr->n_pcurve_pts;
  out_desc->pcurves = sbufs->pcurves;       out_desc->n_pcurves = hdr->n_pcurves;
  out_desc->edges = sbufs->edges;           out_desc->n_edges = hdr->n_edges;
  out_desc->hes = sbufs->hes;               out_desc->n_hes = nh;
  out_desc->loops = sbufs->loops;           out_desc->n_loops = nl;
  out_desc->faces = sbufs->faces;           out_desc->n_faces = nf;
  out_desc->shells = sbufs->shells;         out_desc->n_shells = nsh;
  out_desc->solids = sbufs->solids;         out_desc->n_solids = nsol;
  out_desc->flags = step_flags;             out_desc->pad = 0ULL;
  return BREP_OK;
}

/* 24. [EXPORT] Top-level 1-GPR-arg verified total 3D curved analytic Boolean orchestrator. */
u64 brep_vkab_run_analytic_bool(const BrepVkabPipelineCtx *ctx) {
  if ((u64)ctx == 0ULL || ctx->op > BREP_OP_DIFF ||
      (u64)ctx->out_esc_mask == 0ULL || (u64)ctx->out_topo_cnt == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 rc = brep_vkab_detect_escalation(ctx->ssi_branches, ctx->n_ssi_branches,
      ctx->ssi_verts, ctx->n_ssi_verts, ctx->out_esc_mask);
  if (rc != BREP_OK) return rc;
  u64 esc = *ctx->out_esc_mask;
  if (esc == 0ULL) {
    if ((u64)ctx->fast_in != 0ULL && ctx->fast_in->op != ctx->op) return BREP_ERR_CERT_FAIL;
    rc = brep_vkab_fast_build_cells_and_walls(ctx->fast_in, ctx->fast_out);
    if (rc != BREP_OK) return rc;
  } else {
    if ((u64)ctx->cad_in != 0ULL && ctx->cad_in->op != ctx->op) return BREP_ERR_CERT_FAIL;
    rc = brep_vkab_cad_escalate_regularize(ctx->cad_in, ctx->cad_out);
    if (rc != BREP_OK) return rc;
    if (ctx->n_at_branches > 0ULL) {
      rc = brep_vkab_decompose_branch_pinches(ctx->cad_out->cells3, ctx->cad_in->n_cells,
          ctx->at_branches, ctx->n_at_branches, ctx->at_sectors, ctx->pinch_out);
      if (rc != BREP_OK) return rc;
    }
    if ((u64)ctx->star_view != 0ULL && ctx->cad_in->n_sheets > 0ULL) {
      rc = brep_vkab_check_vertex_stars(ctx->cad_out->cells3, ctx->cad_in->n_cells,
          ctx->cad_in->sheets, ctx->cad_in->n_sheets, ctx->star_view);
      if (rc != BREP_OK) return rc;
    }
  }
  if ((u64)ctx->lineage_in != 0ULL) {
    rc = brep_vkab_emit_toponames(ctx->lineage_in, ctx->op,
        ctx->topo_out, ctx->topo_cap, ctx->out_topo_cnt);
    if (rc != BREP_OK) return rc;
  } else {
    *ctx->out_topo_cnt = 0ULL;
  }
  return brep_vkab_pack_step_v3_desc(ctx->shell_hdr, ctx->shell_bufs,
      ctx->step_bufs, ctx->step_flags, ctx->step_desc);
}
"

def brepVKernelAnalyticBoolMod : Module :=
  { fns := brepVKernelAnalyticBool_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
