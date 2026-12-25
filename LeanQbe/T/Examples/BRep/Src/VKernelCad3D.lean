/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.VKernelCad3DHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.VKernelCad3DHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Wave G4 Pure-GPR Constructive 3D Collins CAD Constructor & Verified Host-Glue Replacements
  (`BRep/Src/VKernelCad3D.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 6` GPR args/fn Extended C0 module (`29` functions: `16` public exports + `13` internal helpers):
* Group 1 (Exact 128-bit & 5-Surface / CSG Core):
  1–3. `umul64_hi`, `mul128_hi`, `cmp_mul128`
  4. `brep_vkcad3d_check_surf`
  5. `brep_vkcad3d_eval_surf_sign_q` (exact scaled rational `(px/q, py/q, pz/q)`, `1 <= q <= 4`)
  6. `brep_vkcad3d_classify_csg_q`
* Group 2 (Stage 1 `3D->2D->1D` Projection/Event Sort & Stage 2 `1D->2D` Base Cell Complex):
  7. `brep_vkcad3d_project_z_pair`
  8. `brep_vkcad3d_collect_x_events`
  9. `brep_vkcad3d_sort_dedup_events`
  10. `brep_vkcad3d_build_base_2d`
* Group 3 (Stage 3 `2D->3D` Cylindrical Stack Lifting, Adjacencies/Sheets, & Stage 4 Pipeline):
  11. `brep_vkcad3d_lift_one_stack`
  12. `brep_vkcad3d_build_adjs_and_sheets`
  13. `brep_vkcad3d_regularize_and_extract`
  14. `brep_vkcad3d_jet_lt`
  15. `brep_vkcad3d_verify_pinch_and_stars`
  16. `brep_vkcad3d_build_and_regularize`
* Group 4 (Gap-4a Verified Host-Glue Replacements):
  17–18. `pt_in_convex_prim`, `brep_vkcad3d_check_convex_containment`
  19–20. `pbt_push_i64`, `brep_vkcad3d_promote_poly_to_pbt`
  21–22. `seg2d_pair_ok`, `brep_vkcad3d_check_2d_loop_simple`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCad3D

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelCad3D "
#include \"brep_vkcad3d_types.h\"

/* ============================================================================
 * Group 1: Exact 128-bit Arithmetic, 5-Surface Evaluator (q in [1,4]), & CSG DAG
 * ============================================================================ */

/* 1. Exact unsigned 64x64 -> high 64 bits of floor((ua * ub) / 2^64). */
u64 brep_vkcad3d_umul64_hi(u64 ua, u64 ub) {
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
i64 brep_vkcad3d_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vkcad3d_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 3. [EXPORT] Exact 128-bit comparison sign(a * b - c * d) in {-1, 0, +1}. */
i64 brep_vkcad3d_cmp_mul128(i64 a, i64 b, i64 c, i64 d) {
  i64 h1 = brep_vkcad3d_mul128_hi(a, b);
  i64 h2 = brep_vkcad3d_mul128_hi(c, d);
  if (h1 < h2) return 0LL - 1LL;
  if (h1 > h2) return 1LL;
  u64 l1 = (u64)(a * b);
  u64 l2 = (u64)(c * d);
  if (l1 < l2) return 0LL - 1LL;
  if (l1 > l2) return 1LL;
  return 0LL;
}

/* 4. [EXPORT] Fail-closed exact validator for 128B BrepVkabSurf. */
u64 brep_vkcad3d_check_surf(const BrepVkabSurf *s) {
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

/* 5. [EXPORT] Exact surface sign {-1, 0, +1} at rational (px/q, py/q, pz/q), q in [1,4]. */
i64 brep_vkcad3d_eval_surf_sign_q(const BrepVkabSurf *s, i64 px, i64 py, i64 pz,
                                  u64 q, u64 inward) {
  if (q == 0ULL || q > BREP_VKCAD3D_MAX_Q || inward > 1ULL) return BREP_VKCAD3D_EVAL_ERR;
  if (brep_vkcad3d_check_surf(s) != BREP_OK) return BREP_VKCAD3D_EVAL_ERR;
  u64 bnd = BREP_VKCAD3D_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  if (((u64)px + bnd) > spn) return BREP_VKCAD3D_EVAL_ERR;
  if (((u64)py + bnd) > spn) return BREP_VKCAD3D_EVAL_ERR;
  if (((u64)pz + bnd) > spn) return BREP_VKCAD3D_EVAL_ERR;
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)s->frame_scale;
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
    sgn = brep_vkcad3d_cmp_mul128(r2_2, rho2, r1_2, lz2);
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
    sgn = brep_vkcad3d_cmp_mul128(qv, qv, 4LL * qsr1_2, rho2);
  }
  if (inward != 0ULL) return 0LL - sgn;
  return sgn;
}

/* 6. [EXPORT] Exact bottom-up CSG DAG sign {-1, 0, +1} at rational point pt. */
u64 brep_vkcad3d_classify_csg_q(const BrepVkabSolidDesc *solid, const BrepVkcad3dRatPt3 *pt,
                                i64 *scratch, u64 scratch_cap, i64 *out_sign) {
  if ((u64)solid == 0ULL || (u64)pt == 0ULL || (u64)scratch == 0ULL || (u64)out_sign == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 ns = solid->n_surfs;
  u64 nn = solid->n_nodes;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT || nn == 0ULL || nn > BREP_VKAB_MAX_NODES) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)solid->surfs == 0ULL || (u64)solid->nodes == 0ULL) return BREP_ERR_DEGENERATE;
  if (scratch_cap < nn) return BREP_ERR_CAPACITY;
  u64 q = pt->q;
  if (q == 0ULL || q > BREP_VKCAD3D_MAX_Q) return BREP_ERR_DEGENERATE;
  u64 bnd = BREP_VKCAD3D_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  i64 px = pt->x_q; i64 py = pt->y_q; i64 pz = pt->z_q;
  if (((u64)px + bnd) > spn) return BREP_ERR_DEGENERATE;
  if (((u64)py + bnd) > spn) return BREP_ERR_DEGENERATE;
  if (((u64)pz + bnd) > spn) return BREP_ERR_DEGENERATE;
  const BrepVkabSurf *surfs = solid->surfs;
  const BrepVkabCsgNode *nodes = solid->nodes;
  i64 qi = (i64)q;
  u64 i = 0ULL;
  while (i < nn) {
    u64 op = nodes[i].op;
    u64 l = nodes[i].left_idx;
    u64 r = nodes[i].right_idx;
    i64 res = 1LL;
    if (op == BREP_VKAB_CSG_LEAF) {
      if (l >= ns || r > 1ULL) return BREP_ERR_DEGENERATE;
      res = brep_vkcad3d_eval_surf_sign_q(&surfs[l], px, py, pz, q, r);
      if (res == BREP_VKCAD3D_EVAL_ERR) return BREP_ERR_DEGENERATE;
      if (nodes[i].has_slab != 0ULL) {
        if (nodes[i].has_slab > 1ULL) return BREP_ERR_DEGENERATE;
        i64 zlo = nodes[i].z_lo;
        i64 zhi = nodes[i].z_hi;
        if (zlo >= zhi) return BREP_ERR_DEGENERATE;
        if (((u64)zlo + BREP_VKCAD3D_SLAB_BOUND) > BREP_VKCAD3D_SLAB_SPAN) {
          return BREP_ERR_DEGENERATE;
        }
        if (((u64)zhi + BREP_VKCAD3D_SLAB_BOUND) > BREP_VKCAD3D_SLAB_SPAN) {
          return BREP_ERR_DEGENERATE;
        }
        i64 lz = (px - qi * surfs[l].cx) * surfs[l].wx +
                 (py - qi * surfs[l].cy) * surfs[l].wy +
                 (pz - qi * surfs[l].cz) * surfs[l].wz;
        i64 qzlo = qi * zlo;
        i64 qzhi = qi * zhi;
        i64 slab_s = 0LL - 1LL;
        if (lz < qzlo || lz > qzhi) { slab_s = 1LL; }
        else { if (lz == qzlo || lz == qzhi) slab_s = 0LL; }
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
  *out_sign = scratch[nn - 1ULL];
  return BREP_OK;
}

/* ============================================================================
 * Group 2: Stage 1 (3D->2D->1D Projection & Event Sort) & Stage 2 (1D->2D Base)
 * ============================================================================ */

/* 7. [EXPORT] Exact pairwise z-projection leading coeffs & critical rational x-events. */
u64 brep_vkcad3d_project_z_pair(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                BrepVkcad3dRatEvent *out_ev, u64 ev_cap,
                                BrepVkcad3dProjInfo *out_info) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)out_ev == 0ULL || (u64)out_info == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkcad3d_check_surf(sa) != BREP_OK || brep_vkcad3d_check_surf(sb) != BREP_OK) {
    return BREP_ERR_DEGENERATE;
  }
  u64 ka = (u64)sa->kind;
  u64 kb = (u64)sb->kind;
  u64 na = 1ULL;
  if (ka == (u64)BREP_VKAB_SURF_CYLINDER || ka == (u64)BREP_VKAB_SURF_SPHERE) na = 3ULL;
  if (ka == (u64)BREP_VKAB_SURF_TORUS) na = 5ULL;
  u64 nb = 1ULL;
  if (kb == (u64)BREP_VKAB_SURF_CYLINDER || kb == (u64)BREP_VKAB_SURF_SPHERE) nb = 3ULL;
  if (kb == (u64)BREP_VKAB_SURF_TORUS) nb = 5ULL;
  u64 has_rad = 0ULL;
  i64 rad_num = 0LL;
  u64 rad_den = 1ULL;
  if ((ka == (u64)BREP_VKAB_SURF_SPHERE || ka == (u64)BREP_VKAB_SURF_CYLINDER) &&
      (kb == (u64)BREP_VKAB_SURF_SPHERE || kb == (u64)BREP_VKAB_SURF_CYLINDER) &&
      sa->cx != sb->cx) {
    has_rad = 1ULL;
    i64 dx = sb->cx - sa->cx;
    i64 raw_n = sb->cx * sb->cx - sa->cx * sa->cx + sa->r1 * sa->r1 - sb->r1 * sb->r1;
    if (dx > 0LL) {
      rad_num = raw_n;
      rad_den = (u64)(2LL * dx);
    } else {
      rad_num = 0LL - raw_n;
      rad_den = (u64)(2LL * (0LL - dx));
    }
  }
  u64 need = na + nb + has_rad;
  if (ev_cap < need) return BREP_ERR_CAPACITY;
  i64 a2 = 0LL;
  if (ka == (u64)BREP_VKAB_SURF_CYLINDER) {
    a2 = sa->uz * sa->uz + sa->vz * sa->vz;
  } else if (ka == (u64)BREP_VKAB_SURF_CONE) {
    a2 = (sa->r2 * sa->r2) * (sa->uz * sa->uz + sa->vz * sa->vz) -
         (sa->r1 * sa->r1) * (sa->wz * sa->wz);
  } else if (ka == (u64)BREP_VKAB_SURF_SPHERE || ka == (u64)BREP_VKAB_SURF_TORUS) {
    a2 = (i64)(sa->frame_scale * sa->frame_scale);
  }
  i64 b2 = 0LL;
  if (kb == (u64)BREP_VKAB_SURF_CYLINDER) {
    b2 = sb->uz * sb->uz + sb->vz * sb->vz;
  } else if (kb == (u64)BREP_VKAB_SURF_CONE) {
    b2 = (sb->r2 * sb->r2) * (sb->uz * sb->uz + sb->vz * sb->vz) -
         (sb->r1 * sb->r1) * (sb->wz * sb->wz);
  } else if (kb == (u64)BREP_VKAB_SURF_SPHERE || kb == (u64)BREP_VKAB_SURF_TORUS) {
    b2 = (i64)(sb->frame_scale * sb->frame_scale);
  }
  u64 pos = 0ULL;
  out_ev[pos].num = sa->cx; out_ev[pos].den = 1ULL;
  out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 0ULL;
  pos = pos + 1ULL;
  if (ka == (u64)BREP_VKAB_SURF_CYLINDER || ka == (u64)BREP_VKAB_SURF_SPHERE) {
    out_ev[pos].num = sa->cx - sa->r1; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL;
    pos = pos + 1ULL;
    out_ev[pos].num = sa->cx + sa->r1; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL;
    pos = pos + 1ULL;
  } else if (ka == (u64)BREP_VKAB_SURF_TORUS) {
    i64 ro = sa->r1 + sa->r2; i64 ri = sa->r1 - sa->r2;
    out_ev[pos].num = sa->cx - ro; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sa->cx - ri; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sa->cx + ri; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sa->cx + ro; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 1ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
  }
  out_ev[pos].num = sb->cx; out_ev[pos].den = 1ULL;
  out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 0ULL;
  pos = pos + 1ULL;
  if (kb == (u64)BREP_VKAB_SURF_CYLINDER || kb == (u64)BREP_VKAB_SURF_SPHERE) {
    out_ev[pos].num = sb->cx - sb->r1; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL;
    pos = pos + 1ULL;
    out_ev[pos].num = sb->cx + sb->r1; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL;
    pos = pos + 1ULL;
  } else if (kb == (u64)BREP_VKAB_SURF_TORUS) {
    i64 ro = sb->r1 + sb->r2; i64 ri = sb->r1 - sb->r2;
    out_ev[pos].num = sb->cx - ro; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sb->cx - ri; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sb->cx + ri; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
    out_ev[pos].num = sb->cx + ro; out_ev[pos].den = 1ULL;
    out_ev[pos].src_mask = 2ULL; out_ev[pos].kind = 1ULL; pos = pos + 1ULL;
  }
  if (has_rad != 0ULL) {
    out_ev[pos].num = rad_num; out_ev[pos].den = rad_den;
    out_ev[pos].src_mask = 3ULL; out_ev[pos].kind = 2ULL;
    pos = pos + 1ULL;
  }
  out_info->a2 = a2;
  out_info->b2 = b2;
  out_info->n_emitted = pos;
  out_info->has_rad_plane = has_rad;
  out_info->rad_num = rad_num;
  out_info->rad_den = rad_den;
  return BREP_OK;
}

/* 8. [EXPORT] Collect pairwise projection x-events for (sol_a, sol_b) + optional extra_ev. */
u64 brep_vkcad3d_collect_x_events(const BrepVkabSolidDesc *sol_a, const BrepVkabSolidDesc *sol_b,
                                  const BrepVkcad3dRatEvent *extra_ev, u64 n_extra,
                                  BrepVkcad3dEventBuf *out_buf) {
  if ((u64)sol_a == 0ULL || (u64)sol_b == 0ULL || (u64)out_buf == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)sol_a->surfs == 0ULL || (u64)sol_b->surfs == 0ULL ||
      (u64)out_buf->events == 0ULL || (u64)out_buf->proj_tmp == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (n_extra > 0ULL && (u64)extra_ev == 0ULL) return BREP_ERR_DEGENERATE;
  u64 nsa = sol_a->n_surfs;
  u64 nsb = sol_b->n_surfs;
  u64 cap = out_buf->cap;
  if (nsa == 0ULL || nsa > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      nsb == 0ULL || nsb > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      n_extra > BREP_VKCAD3D_MAX_EVENTS || cap > BREP_VKCAD3D_MAX_EVENTS) {
    return BREP_ERR_DEGENERATE;
  }
  BrepVkcad3dRatEvent *evs = out_buf->events;
  BrepVkcad3dProjInfo *ptmp = out_buf->proj_tmp;
  const BrepVkabSurf *sa_arr = sol_a->surfs;
  const BrepVkabSurf *sb_arr = sol_b->surfs;
  u64 cnt = 0ULL;
  u64 i = 0ULL;
  while (i < nsa) {
    u64 j = 0ULL;
    while (j < nsb) {
      u64 rc = brep_vkcad3d_project_z_pair(&sa_arr[i], &sb_arr[j], &evs[cnt], cap - cnt, ptmp);
      if (rc != BREP_OK) return rc;
      cnt = cnt + ptmp->n_emitted;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  if (n_extra > cap - cnt) return BREP_ERR_CAPACITY;
  u64 k = 0ULL;
  while (k < n_extra) {
    i64 num = extra_ev[k].num;
    u64 den = extra_ev[k].den;
    if (den == 0ULL || den > BREP_VKCAD3D_MAX_DEN ||
        ((u64)num + BREP_VKCAD3D_MAX_NUM) > 2ULL * BREP_VKCAD3D_MAX_NUM) {
      return BREP_ERR_DEGENERATE;
    }
    evs[cnt].num = num;
    evs[cnt].den = den;
    evs[cnt].src_mask = extra_ev[k].src_mask;
    evs[cnt].kind = extra_ev[k].kind;
    cnt = cnt + 1ULL;
    k = k + 1ULL;
  }
  out_buf->count = cnt;
  return BREP_OK;
}

/* 9. [EXPORT] Exact 128-bit in-place sort & deduplication of rational x-events. */
u64 brep_vkcad3d_sort_dedup_events(BrepVkcad3dEventBuf *buf) {
  if ((u64)buf == 0ULL || (u64)buf->events == 0ULL) return BREP_ERR_DEGENERATE;
  u64 n = buf->count;
  u64 cap = buf->cap;
  if (n == 0ULL || n > cap || cap > BREP_VKCAD3D_MAX_EVENTS) return BREP_ERR_DEGENERATE;
  BrepVkcad3dRatEvent *evs = buf->events;
  u64 i = 0ULL;
  while (i < n) {
    i64 num = evs[i].num;
    u64 den = evs[i].den;
    if (den == 0ULL || den > BREP_VKCAD3D_MAX_DEN ||
        ((u64)num + BREP_VKCAD3D_MAX_NUM) > 2ULL * BREP_VKCAD3D_MAX_NUM) {
      return BREP_ERR_DEGENERATE;
    }
    i = i + 1ULL;
  }
  i = 1ULL;
  while (i < n) {
    u64 j = i;
    while (j > 0ULL) {
      i64 c = brep_vkcad3d_cmp_mul128(evs[j - 1ULL].num, (i64)evs[j].den,
                                      evs[j].num, (i64)evs[j - 1ULL].den);
      if (c > 0LL) {
        i64 tn = evs[j - 1ULL].num; u64 td = evs[j - 1ULL].den;
        u64 tm = evs[j - 1ULL].src_mask; u64 tk = evs[j - 1ULL].kind;
        evs[j - 1ULL].num = evs[j].num; evs[j - 1ULL].den = evs[j].den;
        evs[j - 1ULL].src_mask = evs[j].src_mask; evs[j - 1ULL].kind = evs[j].kind;
        evs[j].num = tn; evs[j].den = td; evs[j].src_mask = tm; evs[j].kind = tk;
        j = j - 1ULL;
      } else {
        j = 0ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 w = 1ULL;
  i = 1ULL;
  while (i < n) {
    i64 c = brep_vkcad3d_cmp_mul128(evs[w - 1ULL].num, (i64)evs[i].den,
                                    evs[i].num, (i64)evs[w - 1ULL].den);
    if (c == 0LL) {
      evs[w - 1ULL].src_mask = evs[w - 1ULL].src_mask | evs[i].src_mask;
    } else {
      evs[w].num = evs[i].num;
      evs[w].den = evs[i].den;
      evs[w].src_mask = evs[i].src_mask;
      evs[w].kind = evs[i].kind;
      w = w + 1ULL;
    }
    i = i + 1ULL;
  }
  buf->count = w;
  return BREP_OK;
}

/* 10. [EXPORT] Stage-2 1D->2D Base Cell Complex & exact q=2 sample constructor. */
u64 brep_vkcad3d_build_base_2d(const BrepVkcad3dFiber2DIn *fibers, u64 n_fibers,
                               BrepAtotalBaseCell2D *base_out,
                               BrepVkcad3dBaseSample2D *samp_out,
                               u64 cap, u64 *out_n_base) {
  if ((u64)fibers == 0ULL || (u64)base_out == 0ULL || (u64)samp_out == 0ULL ||
      (u64)out_n_base == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (n_fibers == 0ULL || n_fibers > BREP_VKCAD3D_MAX_FIBERS || (n_fibers & 1ULL) == 0ULL ||
      cap > BREP_VKCAD3D_MAX_BASE) {
    return BREP_ERR_DEGENERATE;
  }
  u64 tot = 0ULL;
  u64 f = 0ULL;
  while (f < n_fibers) {
    i64 sx = fibers[f].sx_q;
    u64 dx = fibers[f].dim_x;
    u64 ny = fibers[f].n_y;
    const i64 *yv = fibers[f].y_vals;
    if (((u64)sx + 32768ULL) > 65536ULL) return BREP_ERR_DEGENERATE;
    if (dx != (1ULL - (f & 1ULL))) return BREP_ERR_DEGENERATE;
    if (f > 0ULL && fibers[f - 1ULL].sx_q >= sx) return BREP_ERR_DEGENERATE;
    if (ny > BREP_VKCAD3D_MAX_Y_PER_FIBER) return BREP_ERR_DEGENERATE;
    if (ny > 0ULL && (u64)yv == 0ULL) return BREP_ERR_DEGENERATE;
    u64 k = 0ULL;
    while (k < ny) {
      i64 yk = yv[k];
      if (((u64)yk + BREP_VKCAD3D_Z_ROOT_BOUND) > BREP_VKCAD3D_Z_ROOT_SPAN) {
        return BREP_ERR_DEGENERATE;
      }
      if (k > 0ULL && yv[k - 1ULL] >= yk) return BREP_ERR_DEGENERATE;
      k = k + 1ULL;
    }
    u64 cells_f = 2ULL * ny + 1ULL;
    if (cells_f > BREP_VKCAD3D_MAX_BASE - tot) return BREP_ERR_CAPACITY;
    tot = tot + cells_f;
    f = f + 1ULL;
  }
  if (tot > cap) return BREP_ERR_CAPACITY;
  u64 b = 0ULL;
  f = 0ULL;
  while (f < n_fibers) {
    i64 sx = fibers[f].sx_q;
    u64 dx = fibers[f].dim_x;
    u64 ny = fibers[f].n_y;
    const i64 *yv = fibers[f].y_vals;
    u64 n_pos = 2ULL * ny + 1ULL;
    u64 j = 0ULL;
    while (j < n_pos) {
      u64 dy = 1ULL - (j & 1ULL);
      u64 d2 = dx + dy;
      i64 sy = 0LL;
      if (ny > 0ULL) {
        if (j == 0ULL) {
          sy = 2LL * yv[0ULL] - 2LL;
        } else if (j + 1ULL == n_pos) {
          sy = 2LL * yv[ny - 1ULL] + 2LL;
        } else if ((j & 1ULL) == 1ULL) {
          sy = 2LL * yv[j >> 1ULL];
        } else {
          u64 idx = (j >> 1ULL) - 1ULL;
          sy = yv[idx] + yv[idx + 1ULL];
        }
      }
      base_out[b].base_id = (u32)b;
      base_out[b].dim2 = (u32)d2;
      base_out[b].stack_first = 0u;
      base_out[b].stack_len = 1u;
      base_out[b].cad2d_cell = (u32)b;
      base_out[b].flags = BREP_ATOTAL_FLAG_ACTIVE;
      base_out[b].pad = 0ULL;
      samp_out[b].sx_q = sx;
      samp_out[b].sy_q = sy;
      samp_out[b].q = 2ULL;
      samp_out[b].fiber_idx = f;
      samp_out[b].y_pos = j;
      samp_out[b].dim2 = d2;
      b = b + 1ULL;
      j = j + 1ULL;
    }
    f = f + 1ULL;
  }
  *out_n_base = b;
  return BREP_OK;
}

/* ============================================================================
 * Group 3: Stage 3 (2D->3D Stack Lifting, Adjs/Sheets) & Stage 4 Pipeline
 * ============================================================================ */

/* 11. [EXPORT] Lift one 2D base cell into exact alternating 3D CAD stack & classify signs. */
u64 brep_vkcad3d_lift_one_stack(BrepVkcad3dLiftCtx *ctx, u64 base_idx, u64 stack_first) {
  if ((u64)ctx == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)ctx->solid_a == 0ULL || (u64)ctx->solid_b == 0ULL || (u64)ctx->base == 0ULL ||
      (u64)ctx->samples == 0ULL || (u64)ctx->z_stacks == 0ULL || (u64)ctx->cells3 == 0ULL ||
      (u64)ctx->csg_scratch == 0ULL || (u64)ctx->pt_tmp == 0ULL || (u64)ctx->sgn_tmp == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 nb = ctx->n_base;
  u64 ccap = ctx->cells_cap;
  if (nb == 0ULL || nb > BREP_VKCAD3D_MAX_BASE || base_idx >= nb ||
      ccap > BREP_VKCAD3D_MAX_CELLS) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkcad3dBaseSample2D *sm = &ctx->samples[base_idx];
  if (sm->q != 2ULL || ((u64)sm->sx_q + 32768ULL) > 65536ULL ||
      ((u64)sm->sy_q + 32768ULL) > 65536ULL) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkcad3dZStackIn *zs = &ctx->z_stacks[base_idx];
  u64 nr = zs->n_roots;
  const BrepVkcad3dZRoot *rts = zs->roots;
  if (nr > BREP_VKCAD3D_MAX_ZROOTS) return BREP_ERR_DEGENERATE;
  if (nr > 0ULL && (u64)rts == 0ULL) return BREP_ERR_DEGENERATE;
  u64 i = 0ULL;
  while (i < nr) {
    i64 zv = rts[i].z_val;
    if (((u64)zv + BREP_VKCAD3D_Z_ROOT_BOUND) > BREP_VKCAD3D_Z_ROOT_SPAN ||
        rts[i].surf_id >= 4294967296ULL) {
      return BREP_ERR_DEGENERATE;
    }
    if (i > 0ULL && rts[i - 1ULL].z_val >= zv) return BREP_ERR_DEGENERATE;
    i = i + 1ULL;
  }
  u64 sl = 2ULL * nr + 1ULL;
  if (stack_first > ccap || sl > ccap - stack_first) return BREP_ERR_CAPACITY;
  BrepAtotalCadCell3 *c3 = ctx->cells3;
  BrepVkcad3dRatPt3 *pt = ctx->pt_tmp;
  i64 *stmp = ctx->sgn_tmp;
  pt->x_q = sm->sx_q;
  pt->y_q = sm->sy_q;
  pt->q = 2ULL;
  u64 k = 0ULL;
  while (k < sl) {
    u64 cid = stack_first + k;
    u64 is_sec = k & 1ULL;
    i64 zlo = 0LL - BREP_VKCAD3D_Z_INF;
    i64 zhi = BREP_VKCAD3D_Z_INF;
    u64 sid = 0ULL;
    i64 sa = 1LL;
    i64 sb = 1LL;
    u64 ina = 0ULL;
    u64 inb = 0ULL;
    u32 fl = BREP_ATOTAL_FLAG_UNBOUNDED;
    if (k == 0ULL) {
      if (nr > 0ULL) zhi = rts[0ULL].z_val;
    } else if (k + 1ULL == sl) {
      zlo = rts[nr - 1ULL].z_val;
    } else if (is_sec == 1ULL) {
      u64 ri = k >> 1ULL;
      zlo = rts[ri].z_val;
      zhi = zlo;
      sid = rts[ri].surf_id;
      fl = BREP_ATOTAL_FLAG_ACTIVE;
      pt->z_q = 2LL * zlo;
      u64 rca = brep_vkcad3d_classify_csg_q(ctx->solid_a, pt, ctx->csg_scratch,
                                            ctx->scratch_cap, &stmp[0ULL]);
      if (rca != BREP_OK) return rca;
      u64 rcb = brep_vkcad3d_classify_csg_q(ctx->solid_b, pt, ctx->csg_scratch,
                                            ctx->scratch_cap, &stmp[1ULL]);
      if (rcb != BREP_OK) return rcb;
      sa = stmp[0ULL];
      sb = stmp[1ULL];
      if (sa <= 0LL) ina = 1ULL;
      if (sb <= 0LL) inb = 1ULL;
    } else {
      u64 ri = (k >> 1ULL) - 1ULL;
      zlo = rts[ri].z_val;
      zhi = rts[ri + 1ULL].z_val;
      fl = BREP_ATOTAL_FLAG_ACTIVE;
      pt->z_q = zlo + zhi;
      u64 rca = brep_vkcad3d_classify_csg_q(ctx->solid_a, pt, ctx->csg_scratch,
                                            ctx->scratch_cap, &stmp[0ULL]);
      if (rca != BREP_OK) return rca;
      u64 rcb = brep_vkcad3d_classify_csg_q(ctx->solid_b, pt, ctx->csg_scratch,
                                            ctx->scratch_cap, &stmp[1ULL]);
      if (rcb != BREP_OK) return rcb;
      sa = stmp[0ULL];
      sb = stmp[1ULL];
      if (sa == 0LL || sb == 0LL) return BREP_ERR_CERT_FAIL;
      if (sa < 0LL) ina = 1ULL;
      if (sb < 0LL) inb = 1ULL;
    }
    c3[cid].cell_id = (u32)cid;
    c3[cid].base_id = (u32)base_idx;
    c3[cid].stack_pos = (u32)k;
    c3[cid].is_section = (u32)is_sec;
    c3[cid].sigma_a = (i32)sa;
    c3[cid].sigma_b = (i32)sb;
    c3[cid].in_a = (u32)ina;
    c3[cid].in_b = (u32)inb;
    c3[cid].z_lo = zlo;
    c3[cid].z_hi = zhi;
    c3[cid].surf_id = (u32)sid;
    c3[cid].keep_3d = 0u;
    c3[cid].in_closure = 0u;
    c3[cid].flags = fl;
    k = k + 1ULL;
  }
  ctx->base[base_idx].stack_first = (u32)stack_first;
  ctx->base[base_idx].stack_len = (u32)sl;
  ctx->last_stack_len = sl;
  return BREP_OK;
}

/* 12a. Internal read-only validator for base stack partition, extra adjs/sheets & caps. */
u64 brep_vkcad3d_validate_adjs_sheets(const BrepAtotalBaseCell2D *base, u64 n_base,
                                      const BrepAtotalCadCell3 *cells, u64 n_cells,
                                      const BrepVkcad3dAdjSheetOut *out) {
  if ((u64)base == 0ULL || (u64)cells == 0ULL || (u64)out == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_base == 0ULL || n_base > BREP_VKCAD3D_MAX_BASE ||
      n_cells == 0ULL || n_cells > BREP_VKCAD3D_MAX_CELLS ||
      out->adjs_cap > BREP_VKCAD3D_MAX_ADJS || out->sheets_cap > BREP_VKCAD3D_MAX_SHEETS ||
      out->n_extra_adjs > BREP_VKCAD3D_MAX_ADJS ||
      out->n_extra_sheets > BREP_VKCAD3D_MAX_SHEETS) {
    return BREP_ERR_CERT_FAIL;
  }
  if (out->n_extra_adjs > 0ULL && (u64)out->extra_adjs == 0ULL) return BREP_ERR_CERT_FAIL;
  if (out->n_extra_sheets > 0ULL && (u64)out->extra_sheets == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 cur = 0ULL;
  u64 n_sec2 = 0ULL;
  u64 b = 0ULL;
  while (b < n_base) {
    u64 sf = (u64)base[b].stack_first;
    u64 sl = (u64)base[b].stack_len;
    u64 d2 = (u64)base[b].dim2;
    if ((u64)base[b].base_id != b || d2 > 2ULL || base[b].flags != BREP_ATOTAL_FLAG_ACTIVE ||
        sf != cur || sl == 0ULL || (sl & 1ULL) == 0ULL || sl > n_cells - cur) {
      return BREP_ERR_CERT_FAIL;
    }
    if (d2 == 2ULL) n_sec2 = n_sec2 + (sl >> 1ULL);
    cur = cur + sl;
    b = b + 1ULL;
  }
  if (cur != n_cells) return BREP_ERR_CERT_FAIL;
  u64 ea = 0ULL;
  while (ea < out->n_extra_adjs) {
    u64 lc = (u64)out->extra_adjs[ea].low_cell;
    u64 oc = (u64)out->extra_adjs[ea].open_cell;
    u64 ak = (u64)out->extra_adjs[ea].adj_kind;
    if (lc >= n_cells || oc >= n_cells || ak > 5ULL ||
        out->extra_adjs[ea].flags != BREP_ATOTAL_FLAG_ACTIVE) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 lb = (u64)cells[lc].base_id;
    u64 ob = (u64)cells[oc].base_id;
    if (lb >= n_base || ob >= n_base) return BREP_ERR_CERT_FAIL;
    if ((u64)base[ob].dim2 != 2ULL || (u64)cells[oc].is_section != 0ULL) return BREP_ERR_CERT_FAIL;
    if ((u64)base[lb].dim2 == 2ULL && (u64)cells[lc].is_section == 0ULL) return BREP_ERR_CERT_FAIL;
    ea = ea + 1ULL;
  }
  u64 es = 0ULL;
  while (es < out->n_extra_sheets) {
    u64 cid = (u64)out->extra_sheets[es].cell_id;
    u64 cb = (u64)out->extra_sheets[es].cell_below;
    u64 ca = (u64)out->extra_sheets[es].cell_above;
    u32 fl = out->extra_sheets[es].flags;
    if (cid >= n_cells || cb >= n_cells || ca >= n_cells || cb == ca ||
        out->extra_sheets[es].uv_loop_id == 0u || (fl & 1u) == 0u || (u64)fl > 7ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    es = es + 1ULL;
  }
  u64 tot_a = 2ULL * n_sec2 + out->n_extra_adjs;
  u64 tot_s = n_sec2 + out->n_extra_sheets;
  if (tot_a > out->adjs_cap || tot_s > out->sheets_cap) return BREP_ERR_CAPACITY;
  if (tot_a > 0ULL && (u64)out->adjs == 0ULL) return BREP_ERR_CERT_FAIL;
  if (tot_s > 0ULL && (u64)out->sheets == 0ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 12. [EXPORT] Build exact lower-dim closure adjacencies & separating 2D sheets. */
u64 brep_vkcad3d_build_adjs_and_sheets(const BrepAtotalBaseCell2D *base, u64 n_base,
                                       const BrepAtotalCadCell3 *cells, u64 n_cells,
                                       BrepVkcad3dAdjSheetOut *out) {
  u64 vrc = brep_vkcad3d_validate_adjs_sheets(base, n_base, cells, n_cells, out);
  if (vrc != BREP_OK) return vrc;
  BrepAtotalCadAdj *adjs = out->adjs;
  BrepAtotalSheet *shs = out->sheets;
  u64 na = 0ULL;
  u64 ns = 0ULL;
  u64 b = 0ULL;
  while (b < n_base) {
    if ((u64)base[b].dim2 == 2ULL) {
      u64 sf = (u64)base[b].stack_first;
      u64 sl = (u64)base[b].stack_len;
      u64 k = 1ULL;
      while (k < sl) {
        u64 cid = sf + k;
        adjs[na].low_cell = (u32)cid;
        adjs[na].open_cell = (u32)(cid - 1ULL);
        adjs[na].adj_kind = 0u;
        adjs[na].flags = BREP_ATOTAL_FLAG_ACTIVE;
        adjs[na].pad0 = 0ULL; adjs[na].pad1 = 0ULL;
        na = na + 1ULL;
        adjs[na].low_cell = (u32)cid;
        adjs[na].open_cell = (u32)(cid + 1ULL);
        adjs[na].adj_kind = 1u;
        adjs[na].flags = BREP_ATOTAL_FLAG_ACTIVE;
        adjs[na].pad0 = 0ULL; adjs[na].pad1 = 0ULL;
        na = na + 1ULL;
        shs[ns].sheet_id = (u32)ns;
        shs[ns].cell_id = (u32)cid;
        shs[ns].surf_id = cells[cid].surf_id;
        shs[ns].cell_below = (u32)(cid - 1ULL);
        shs[ns].cell_above = (u32)(cid + 1ULL);
        shs[ns].uv_loop_id = (u32)(ns + 1ULL);
        shs[ns].flags = BREP_ATOTAL_FLAG_ACTIVE;
        shs[ns].pad = 0u;
        ns = ns + 1ULL;
        k = k + 2ULL;
      }
    }
    b = b + 1ULL;
  }
  u64 ea = 0ULL;
  while (ea < out->n_extra_adjs) {
    adjs[na].low_cell = out->extra_adjs[ea].low_cell;
    adjs[na].open_cell = out->extra_adjs[ea].open_cell;
    adjs[na].adj_kind = out->extra_adjs[ea].adj_kind;
    adjs[na].flags = BREP_ATOTAL_FLAG_ACTIVE;
    adjs[na].pad0 = 0ULL; adjs[na].pad1 = 0ULL;
    na = na + 1ULL;
    ea = ea + 1ULL;
  }
  u64 es = 0ULL;
  while (es < out->n_extra_sheets) {
    shs[ns].sheet_id = (u32)ns;
    shs[ns].cell_id = out->extra_sheets[es].cell_id;
    shs[ns].surf_id = out->extra_sheets[es].surf_id;
    shs[ns].cell_below = out->extra_sheets[es].cell_below;
    shs[ns].cell_above = out->extra_sheets[es].cell_above;
    shs[ns].uv_loop_id = out->extra_sheets[es].uv_loop_id;
    shs[ns].flags = out->extra_sheets[es].flags;
    shs[ns].pad = 0u;
    ns = ns + 1ULL;
    es = es + 1ULL;
  }
  out->n_adjs = na;
  out->n_sheets = ns;
  return BREP_OK;
}

/* 13. [EXPORT] Requicha cl(int(RawOp)) regularization & oriented 2-chain boundary extraction. */
u64 brep_vkcad3d_regularize_and_extract(const BrepAtotalBaseCell2D *base, u64 n_base,
                                        BrepAtotalCadCell3 *cells, u64 n_cells,
                                        const BrepVkcad3dRegIn *rin, BrepVkcad3dRegOut *rout) {
  if ((u64)base == 0ULL || (u64)cells == 0ULL || (u64)rin == 0ULL || (u64)rout == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 op = rin->op;
  u64 na = rin->n_adjs;
  u64 nsh = rin->n_sheets;
  u64 bcap = rout->bnd_cap;
  if (op > 2ULL || n_base == 0ULL || n_base > BREP_VKCAD3D_MAX_BASE ||
      n_cells == 0ULL || n_cells > BREP_VKCAD3D_MAX_CELLS ||
      na > BREP_VKCAD3D_MAX_ADJS || nsh > BREP_VKCAD3D_MAX_SHEETS ||
      bcap > BREP_VKCAD3D_MAX_SHEETS) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((na > 0ULL && (u64)rin->adjs == 0ULL) || (nsh > 0ULL && (u64)rin->sheets == 0ULL)) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 c = 0ULL;
  while (c < n_cells) {
    u64 bid = (u64)cells[c].base_id;
    u64 ia = (u64)cells[c].in_a;
    u64 ib = (u64)cells[c].in_b;
    if (bid >= n_base || ia > 1ULL || ib > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 kp = 0ULL;
    if ((u64)base[bid].dim2 == 2ULL && (u64)cells[c].is_section == 0ULL) {
      if (op == 0ULL) kp = ia | ib;
      else if (op == 1ULL) kp = ia & ib;
      else kp = ia & (1ULL - ib);
    }
    cells[c].keep_3d = (u32)kp;
    cells[c].in_closure = (u32)kp;
    c = c + 1ULL;
  }
  u64 a = 0ULL;
  while (a < na) {
    u64 lc = (u64)rin->adjs[a].low_cell;
    u64 oc = (u64)rin->adjs[a].open_cell;
    if (lc >= n_cells || oc >= n_cells) return BREP_ERR_CERT_FAIL;
    if (cells[oc].keep_3d != 0u) cells[lc].in_closure = 1u;
    a = a + 1ULL;
  }
  u64 killed = 0ULL;
  c = 0ULL;
  while (c < n_cells) {
    u64 bid = (u64)cells[c].base_id;
    if (((u64)base[bid].dim2 < 2ULL || (u64)cells[c].is_section != 0ULL) &&
        cells[c].in_closure == 0u) {
      killed = killed + 1ULL;
    }
    c = c + 1ULL;
  }
  u64 need_bnd = 0ULL;
  u64 s = 0ULL;
  while (s < nsh) {
    u64 cb = (u64)rin->sheets[s].cell_below;
    u64 ca = (u64)rin->sheets[s].cell_above;
    u32 fl = rin->sheets[s].flags;
    if ((u64)rin->sheets[s].sheet_id != s || (u64)rin->sheets[s].cell_id >= n_cells ||
        cb >= n_cells || ca >= n_cells || cb == ca || rin->sheets[s].uv_loop_id == 0u ||
        (fl & 1u) == 0u || (u64)fl > 7ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (cells[cb].keep_3d != cells[ca].keep_3d) need_bnd = need_bnd + 1ULL;
    s = s + 1ULL;
  }
  if (need_bnd > bcap) return BREP_ERR_CAPACITY;
  if (need_bnd > 0ULL && (u64)rout->bnd_faces == 0ULL) return BREP_ERR_CERT_FAIL;
  BrepAtotalBndFace *bf = rout->bnd_faces;
  u64 out_i = 0ULL;
  s = 0ULL;
  while (s < nsh) {
    u64 cb = (u64)rin->sheets[s].cell_below;
    u64 ca = (u64)rin->sheets[s].cell_above;
    u64 kb = (u64)cells[cb].keep_3d;
    u64 ka = (u64)cells[ca].keep_3d;
    if (kb != ka) {
      bf[out_i].out_id = (u32)out_i;
      bf[out_i].sheet_id = rin->sheets[s].sheet_id;
      bf[out_i].surf_id = rin->sheets[s].surf_id;
      if (kb == 1ULL) {
        bf[out_i].cell_in = (u32)cb;
        bf[out_i].cell_out = (u32)ca;
        bf[out_i].orient = (i32)1;
      } else {
        bf[out_i].cell_in = (u32)ca;
        bf[out_i].cell_out = (u32)cb;
        bf[out_i].orient = (i32)(0LL - 1LL);
      }
      bf[out_i].uv_loop_id = rin->sheets[s].uv_loop_id;
      bf[out_i].flags = BREP_ATOTAL_FLAG_ACTIVE;
      out_i = out_i + 1ULL;
    }
    s = s + 1ULL;
  }
  rout->n_bnd = out_i;
  rout->n_killed_low = killed;
  return BREP_OK;
}

/* 14. Exact arbitrary-order (K <= 8) local contact-jet comparator (AtotalJetSector). */
u64 brep_vkcad3d_jet_lt(const BrepAtotalJetSector *a, const BrepAtotalJetSector *b) {
  i64 ax = a->tx; i64 ay = a->ty;
  i64 bx = b->tx; i64 by = b->ty;
  u64 ha = 1ULL;
  if (ay > 0LL || (ay == 0LL && ax > 0LL)) ha = 0ULL;
  u64 hb = 1ULL;
  if (by > 0LL || (by == 0LL && bx > 0LL)) hb = 0ULL;
  if (ha != hb) {
    if (ha < hb) return 1ULL;
    return 0ULL;
  }
  i64 cross = ax * by - ay * bx;
  if (cross > 0LL) return 1ULL;
  if (cross < 0LL) return 0ULL;
  u64 k = 0ULL;
  while (k < BREP_ATOTAL_MAX_JET_ORD) {
    i64 va = a->jet_c[k];
    i64 vb = b->jet_c[k];
    if (va < vb) return 1ULL;
    if (va > vb) return 0ULL;
    k = k + 1ULL;
  }
  return 0ULL;
}

/* 15a. Internal read-only validator for branch sector rings & pinch-twin capacity. */
u64 brep_vkcad3d_check_branch_rings(const BrepAtotalCadCell3 *cells, u64 n_cells,
                                    const BrepVkcad3dRegIn *rin, u64 tcap, u64 tw_ptr_u64) {
  u64 nsh = rin->n_sheets;
  u64 nbr = rin->n_branches;
  u64 nsec = rin->n_sectors;
  u64 nvt = rin->n_verts;
  u64 ninc = rin->n_incids;
  if (n_cells == 0ULL || n_cells > BREP_VKCAD3D_MAX_CELLS ||
      nsh > BREP_VKCAD3D_MAX_SHEETS || nbr > BREP_VKCAD3D_MAX_BRANCHES ||
      nsec > BREP_VKCAD3D_MAX_SECTORS || nvt > BREP_VKCAD3D_MAX_VERTS ||
      ninc > BREP_VKCAD3D_MAX_INCIDS || tcap > BREP_VKCAD3D_MAX_SECTORS) {
    return BREP_ERR_CERT_FAIL;
  }
  if (nsh > 0ULL && (u64)rin->sheets == 0ULL) return BREP_ERR_CERT_FAIL;
  if (nbr > 0ULL && (u64)rin->branches == 0ULL) return BREP_ERR_CERT_FAIL;
  if (nsec > 0ULL && (u64)rin->sectors == 0ULL) return BREP_ERR_CERT_FAIL;
  if (nvt > 0ULL && (u64)rin->verts == 0ULL) return BREP_ERR_CERT_FAIL;
  if (ninc > 0ULL && (u64)rin->incids == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 cur_sec = 0ULL;
  u64 tot_tw = 0ULL;
  u64 b = 0ULL;
  while (b < nbr) {
    u64 sf = (u64)rin->branches[b].sector_first;
    u64 sd = (u64)rin->branches[b].sector_deg;
    u32 bfl = rin->branches[b].flags;
    if ((u64)rin->branches[b].branch_id != b || sf != cur_sec || sd < 2ULL ||
        sd > nsec - cur_sec || (u64)rin->branches[b].v0 >= nvt ||
        (u64)rin->branches[b].v1 >= nvt || (bfl & 1u) == 0u || (u64)bfl > 7ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 m = 0ULL;
    u64 k = 0ULL;
    while (k < sd) {
      u64 idx = sf + k;
      const BrepAtotalJetSector *sc = &rin->sectors[idx];
      u64 cb = (u64)sc->cell_below; u64 ca = (u64)sc->cell_above;
      u64 jo = (u64)sc->jet_ord;
      if (cb >= n_cells || ca >= n_cells || cb == ca || jo == 0ULL || jo > 8ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if ((u64)sc->tx + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
          (u64)sc->ty + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX ||
          ((u64)sc->tx | (u64)sc->ty) == 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 jk = 0ULL;
      while (jk < 8ULL) {
        i64 cv = sc->jet_c[jk];
        if ((u64)cv + BREP_ATOTAL_SHIFT_OFF > BREP_ATOTAL_SHIFT_MAX) return BREP_ERR_CERT_FAIL;
        if (jk >= jo && cv != 0LL) return BREP_ERR_CERT_FAIL;
        jk = jk + 1ULL;
      }
      if ((u64)cells[cb].keep_3d > 1ULL || (u64)cells[ca].keep_3d > 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (k > 0ULL) {
        if (brep_vkcad3d_jet_lt(&rin->sectors[idx - 1ULL], sc) != 1ULL) return BREP_ERR_CERT_FAIL;
        if ((u64)rin->sectors[idx - 1ULL].cell_above != cb) return BREP_ERR_CERT_FAIL;
      }
      if (cells[cb].keep_3d != cells[ca].keep_3d) m = m + 1ULL;
      k = k + 1ULL;
    }
    if ((u64)rin->sectors[sf + sd - 1ULL].cell_above != (u64)rin->sectors[sf].cell_below) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((m & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
    tot_tw = tot_tw + m;
    cur_sec = cur_sec + sd;
    b = b + 1ULL;
  }
  if (cur_sec != nsec) return BREP_ERR_CERT_FAIL;
  if (tot_tw > tcap) return BREP_ERR_CAPACITY;
  if (tot_tw > 0ULL && tw_ptr_u64 == 0ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 15b. Internal read-only validator for d>=3 vertex-star link-sphere balance. */
u64 brep_vkcad3d_check_vert_stars(const BrepAtotalCadCell3 *cells, u64 n_cells,
                                  const BrepVkcad3dRegIn *rin) {
  u64 nsh = rin->n_sheets;
  u64 nbr = rin->n_branches;
  u64 nvt = rin->n_verts;
  u64 ninc = rin->n_incids;
  u64 cur_inc = 0ULL;
  u64 v = 0ULL;
  while (v < nvt) {
    u64 inc_f = (u64)rin->verts[v].inc_first;
    u64 inc_c = (u64)rin->verts[v].inc_count;
    if ((u64)rin->verts[v].vert_id != v || (u64)rin->verts[v].surf_valence < 2ULL ||
        (u64)rin->verts[v].vert_kind > 3ULL || rin->verts[v].flags != BREP_ATOTAL_FLAG_ACTIVE ||
        inc_f != cur_inc || inc_c > ninc - cur_inc) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 j = 0ULL;
    while (j < inc_c) {
      const BrepAtotalVertIncid *inc = &rin->incids[inc_f + j];
      u64 sid = (u64)inc->sheet_id;
      u64 dir = (u64)inc->dir_in;
      if ((u64)inc->vert_id != v || (u64)inc->branch_id >= nbr || sid >= nsh ||
          dir > 1ULL || inc->flags != BREP_ATOTAL_FLAG_ACTIVE) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 cb = (u64)rin->sheets[sid].cell_below;
      u64 ca = (u64)rin->sheets[sid].cell_above;
      if (cb >= n_cells || ca >= n_cells || cb == ca ||
          (u64)cells[cb].keep_3d > 1ULL || (u64)cells[ca].keep_3d > 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (cells[cb].keep_3d != cells[ca].keep_3d) {
        u64 pidx = (u64)inc->pair_idx;
        if (pidx >= inc_c || pidx == j) return BREP_ERR_CERT_FAIL;
        const BrepAtotalVertIncid *pr = &rin->incids[inc_f + pidx];
        if ((u64)pr->vert_id != v || (u64)pr->sheet_id != sid ||
            (u64)pr->dir_in != 1ULL - dir || (u64)pr->pair_idx != j) {
          return BREP_ERR_CERT_FAIL;
        }
      }
      j = j + 1ULL;
    }
    cur_inc = cur_inc + inc_c;
    v = v + 1ULL;
  }
  if (cur_inc != ninc) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 15. [EXPORT] Decompose 2k-sheet branch pinches & verify d>=3 vertex-star link balance. */
u64 brep_vkcad3d_verify_pinch_and_stars(const BrepAtotalCadCell3 *cells, u64 n_cells,
                                        const BrepVkcad3dRegIn *rin, BrepVkcad3dRegOut *rout) {
  if ((u64)cells == 0ULL || (u64)rin == 0ULL || (u64)rout == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 rrc = brep_vkcad3d_check_branch_rings(cells, n_cells, rin, rout->twins_cap, (u64)rout->twins);
  if (rrc != BREP_OK) return rrc;
  u64 vrc = brep_vkcad3d_check_vert_stars(cells, n_cells, rin);
  if (vrc != BREP_OK) return vrc;
  u64 nbr = rin->n_branches;
  BrepAtotalPinchTwin *tws = rout->twins;
  u64 base_out = 0ULL;
  u64 b = 0ULL;
  while (b < nbr) {
    u64 sf = (u64)rin->branches[b].sector_first;
    u64 sd = (u64)rin->branches[b].sector_deg;
    u64 p = 0ULL;
    u64 first_kb = 0ULL;
    u64 k = 0ULL;
    while (k < sd) {
      u64 idx = sf + k;
      u64 kb = (u64)cells[rin->sectors[idx].cell_below].keep_3d;
      u64 ka = (u64)cells[rin->sectors[idx].cell_above].keep_3d;
      if (kb != ka) {
        if (p == 0ULL) first_kb = kb;
        u64 dst = base_out + p;
        tws[dst].branch_id = (u32)rin->sectors[idx].branch_id;
        tws[dst].slot_idx = (u32)p;
        tws[dst].sector_idx = (u32)idx;
        tws[dst].face_id = rin->sectors[idx].face_id;
        tws[dst].twin_slot = 0u;
        tws[dst].twin_sec = 0u;
        tws[dst].shell_pair = 0u;
        if (kb == 1ULL) { tws[dst].orient = (i32)1; }
        else { tws[dst].orient = (i32)(0LL - 1LL); }
        p = p + 1ULL;
      }
      k = k + 1ULL;
    }
    u64 half = p >> 1ULL;
    u64 pr = 0ULL;
    while (pr < half) {
      u64 pa = pr * 2ULL;
      u64 pb = pa + 1ULL;
      if (first_kb != 0ULL) {
        pa = pr * 2ULL + 1ULL;
        pb = pa + 1ULL;
        if (pb == p) pb = 0ULL;
      }
      u64 da = base_out + pa;
      u64 db = base_out + pb;
      u32 sa = tws[da].sector_idx;
      u32 sb = tws[db].sector_idx;
      tws[da].twin_slot = (u32)pb; tws[da].twin_sec = sb; tws[da].shell_pair = (u32)pr;
      tws[db].twin_slot = (u32)pa; tws[db].twin_sec = sa; tws[db].shell_pair = (u32)pr;
      pr = pr + 1ULL;
    }
    base_out = base_out + p;
    b = b + 1ULL;
  }
  rout->n_twins = base_out;
  return BREP_OK;
}

/* 16. [EXPORT] Top-level 1-arg Constructive 3D Collins CAD Build & Regularize Orchestrator. */
u64 brep_vkcad3d_build_and_regularize(BrepVkcad3dPipelineCtx *ctx) {
  if ((u64)ctx == 0ULL) return BREP_ERR_DEGENERATE;
  if (ctx->flags != BREP_VKCAD3D_CTX_ACTIVE || ctx->op > 2ULL) return BREP_ERR_CERT_FAIL;
  if ((u64)ctx->lift_ctx == 0ULL || (u64)ctx->as_out == 0ULL ||
      (u64)ctx->reg_in == 0ULL || (u64)ctx->reg_out == 0ULL ||
      (u64)ctx->samples_buf == 0ULL || (u64)ctx->lift_ctx->base == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  BrepVkcad3dLiftCtx *lctx = ctx->lift_ctx;
  if ((u64)ctx->ev_buf != 0ULL) {
    u64 rc0 = brep_vkcad3d_collect_x_events(lctx->solid_a, lctx->solid_b,
                                            ctx->extra_ev, ctx->n_extra_ev, ctx->ev_buf);
    if (rc0 != BREP_OK) return rc0;
    u64 rc1 = brep_vkcad3d_sort_dedup_events(ctx->ev_buf);
    if (rc1 != BREP_OK) return rc1;
  }
  u64 rc2 = brep_vkcad3d_build_base_2d(ctx->fibers, ctx->n_fibers, lctx->base,
                                       ctx->samples_buf, ctx->base_cap, &ctx->n_base_out);
  if (rc2 != BREP_OK) return rc2;
  u64 nb = ctx->n_base_out;
  lctx->samples = ctx->samples_buf;
  lctx->n_base = nb;
  u64 cur_cells = 0ULL;
  u64 b = 0ULL;
  while (b < nb) {
    u64 rc3 = brep_vkcad3d_lift_one_stack(lctx, b, cur_cells);
    if (rc3 != BREP_OK) return rc3;
    cur_cells = cur_cells + lctx->last_stack_len;
    b = b + 1ULL;
  }
  ctx->n_cells_out = cur_cells;
  u64 rc4 = brep_vkcad3d_build_adjs_and_sheets(lctx->base, nb, lctx->cells3, cur_cells,
                                               ctx->as_out);
  if (rc4 != BREP_OK) return rc4;
  ctx->reg_in->adjs = ctx->as_out->adjs;
  ctx->reg_in->n_adjs = ctx->as_out->n_adjs;
  ctx->reg_in->sheets = ctx->as_out->sheets;
  ctx->reg_in->n_sheets = ctx->as_out->n_sheets;
  ctx->reg_in->op = ctx->op;
  u64 rc5 = brep_vkcad3d_regularize_and_extract(lctx->base, nb, lctx->cells3, cur_cells,
                                                ctx->reg_in, ctx->reg_out);
  if (rc5 != BREP_OK) return rc5;
  return brep_vkcad3d_verify_pinch_and_stars(lctx->cells3, cur_cells, ctx->reg_in, ctx->reg_out);
}

/* ============================================================================
 * Group 4: Gap-4a Verified Host-Glue Replacements
 * ============================================================================ */

/* 17. Exact zero-sqrt 128-bit-safe point-in-convex-primitive check (BOX/CYL/SPHERE). */
u64 brep_vkcad3d_pt_in_convex_prim(const BrepVkcad3dPrimDesc *a,
                                   i64 px, i64 py, i64 pz, i64 margin, u64 sc_pt) {
  if (sc_pt == 0ULL || sc_pt > BREP_VKAB_FRAME_SCALE_MAX || margin < 0LL || margin > 16384LL) {
    return 0ULL;
  }
  i64 sp = (i64)sc_pt;
  u64 kind = a->kind;
  if (kind == BREP_VKCAD3D_PRIM_BOX) {
    if (px <= sp * (a->bmin_x + margin) || px >= sp * (a->bmax_x - margin)) return 0ULL;
    if (py <= sp * (a->bmin_y + margin) || py >= sp * (a->bmax_y - margin)) return 0ULL;
    if (pz <= sp * (a->bmin_z + margin) || pz >= sp * (a->bmax_z - margin)) return 0ULL;
    return 1ULL;
  }
  i64 dx = px - sp * a->cx;
  i64 dy = py - sp * a->cy;
  i64 dz = pz - sp * a->cz;
  if (kind == BREP_VKCAD3D_PRIM_SPHERE) {
    if (margin >= a->r1) return 0ULL;
    i64 lim = sp * (a->r1 - margin);
    i64 d2 = dx * dx + dy * dy + dz * dz;
    if (d2 < lim * lim) return 1ULL;
    return 0ULL;
  }
  if (kind == BREP_VKCAD3D_PRIM_CYLINDER) {
    if (margin >= a->r1) return 0ULL;
    i64 sa = (i64)a->frame_scale;
    i64 spsa = sp * sa;
    i64 lz = dx * a->wx + dy * a->wy + dz * a->wz;
    if (lz <= spsa * (a->z0 + margin) || lz >= spsa * (a->z1 - margin)) return 0ULL;
    i64 lx = dx * a->ux + dy * a->uy + dz * a->uz;
    i64 ly = dx * a->vx + dy * a->vy + dz * a->vz;
    u64 ax = (u64)lx; if (lx < 0LL) ax = (u64)(0LL - lx);
    u64 ay = (u64)ly; if (ly < 0LL) ay = (u64)(0LL - ly);
    u64 ar = (u64)(spsa * (a->r1 - margin));
    if (ax >= ar || ay >= ar) return 0ULL;
    u64 p1_lo = ax * ax; u64 p1_hi = brep_vkcad3d_umul64_hi(ax, ax);
    u64 p2_lo = ay * ay; u64 p2_hi = brep_vkcad3d_umul64_hi(ay, ay);
    u64 slo = p1_lo + p2_lo;
    u64 cry = 0ULL; if (slo < p1_lo) cry = 1ULL;
    u64 shi = p1_hi + p2_hi + cry;
    u64 rlo = ar * ar; u64 rhi = brep_vkcad3d_umul64_hi(ar, ar);
    if (shi < rhi || (shi == rhi && slo < rlo)) return 1ULL;
    return 0ULL;
  }
  return 0ULL;
}

/* 18a0. Internal read-only validator for one primitive's scale & 13 scalar coords. */
u64 brep_vkcad3d_check_prim_coords(const BrepVkcad3dPrimDesc *p) {
  if ((u64)p == 0ULL) return BREP_ERR_DEGENERATE;
  if (p->frame_scale == 0ULL || p->frame_scale > BREP_VKAB_FRAME_SCALE_MAX) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p->cx + 16384ULL) > 32768ULL || ((u64)p->cy + 16384ULL) > 32768ULL ||
      ((u64)p->cz + 16384ULL) > 32768ULL || ((u64)p->r1 + 16384ULL) > 32768ULL ||
      ((u64)p->r2 + 16384ULL) > 32768ULL || ((u64)p->z0 + 16384ULL) > 32768ULL ||
      ((u64)p->z1 + 16384ULL) > 32768ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)p->bmin_x + 16384ULL) > 32768ULL || ((u64)p->bmax_x + 16384ULL) > 32768ULL ||
      ((u64)p->bmin_y + 16384ULL) > 32768ULL || ((u64)p->bmax_y + 16384ULL) > 32768ULL ||
      ((u64)p->bmin_z + 16384ULL) > 32768ULL || ((u64)p->bmax_z + 16384ULL) > 32768ULL) {
    return BREP_ERR_DEGENERATE;
  }
  return BREP_OK;
}

/* 18a. Internal read-only validator for convex containment primitive bounds & ortho frame. */
u64 brep_vkcad3d_check_prim_bounds(const BrepVkcad3dPrimDesc *a,
                                   const BrepVkcad3dPrimDesc *b, i64 eps) {
  if ((u64)a == 0ULL || (u64)b == 0ULL || eps < 0LL || eps > 16384LL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 ka = a->kind; u64 kb = b->kind;
  if (ka != BREP_VKCAD3D_PRIM_BOX && ka != BREP_VKCAD3D_PRIM_CYLINDER &&
      ka != BREP_VKCAD3D_PRIM_SPHERE) {
    return BREP_ERR_DEGENERATE;
  }
  if (kb > BREP_VKCAD3D_PRIM_TORUS) return BREP_ERR_DEGENERATE;
  if (brep_vkcad3d_check_prim_coords(a) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkcad3d_check_prim_coords(b) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (ka == BREP_VKCAD3D_PRIM_BOX &&
      (a->bmin_x >= a->bmax_x || a->bmin_y >= a->bmax_y || a->bmin_z >= a->bmax_z)) {
    return BREP_ERR_DEGENERATE;
  }
  if (ka == BREP_VKCAD3D_PRIM_SPHERE && a->r1 <= 0LL) return BREP_ERR_DEGENERATE;
  if (ka == BREP_VKCAD3D_PRIM_CYLINDER) {
    i64 sa = (i64)a->frame_scale; i64 sa2 = sa * sa;
    if (a->r1 <= 0LL || a->z0 >= a->z1) return BREP_ERR_DEGENERATE;
    if (((u64)a->ux + 1024ULL) > 2048ULL || ((u64)a->uy + 1024ULL) > 2048ULL ||
        ((u64)a->uz + 1024ULL) > 2048ULL || ((u64)a->vx + 1024ULL) > 2048ULL ||
        ((u64)a->vy + 1024ULL) > 2048ULL || ((u64)a->vz + 1024ULL) > 2048ULL ||
        ((u64)a->wx + 1024ULL) > 2048ULL || ((u64)a->wy + 1024ULL) > 2048ULL ||
        ((u64)a->wz + 1024ULL) > 2048ULL) {
      return BREP_ERR_DEGENERATE;
    }
    if (a->ux * a->ux + a->uy * a->uy + a->uz * a->uz != sa2 ||
        a->vx * a->vx + a->vy * a->vy + a->vz * a->vz != sa2 ||
        a->wx * a->wx + a->wy * a->wy + a->wz * a->wz != sa2 ||
        a->ux * a->vx + a->uy * a->vy + a->uz * a->vz != 0LL ||
        a->vx * a->wx + a->vy * a->wy + a->vz * a->wz != 0LL ||
        a->wx * a->ux + a->wy * a->uy + a->wz * a->uz != 0LL) {
      return BREP_ERR_DEGENERATE;
    }
  }
  return BREP_OK;
}

/* 18. [EXPORT] Exact closed-form strict containment B subset int(A) for convex A. */
u64 brep_vkcad3d_check_convex_containment(const BrepVkcad3dPrimDesc *a,
                                          const BrepVkcad3dPrimDesc *b, i64 eps) {
  if (brep_vkcad3d_check_prim_bounds(a, b, eps) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 ka = a->kind; u64 kb = b->kind;
  if (kb == BREP_VKCAD3D_PRIM_BOX &&
      (b->bmin_x >= b->bmax_x || b->bmin_y >= b->bmax_y || b->bmin_z >= b->bmax_z)) {
    return BREP_ERR_DEGENERATE;
  }
  if (kb == BREP_VKCAD3D_PRIM_SPHERE) {
    if (b->r1 <= 0LL) return BREP_ERR_DEGENERATE;
    if (brep_vkcad3d_pt_in_convex_prim(a, b->cx, b->cy, b->cz, b->r1 + eps, 1ULL) == 1ULL) {
      return BREP_OK;
    }
    return BREP_ERR_DEGENERATE;
  }
  if (kb == BREP_VKCAD3D_PRIM_TORUS) {
    if (b->r2 <= 0LL || b->r2 >= b->r1) return BREP_ERR_DEGENERATE;
    if (ka == BREP_VKCAD3D_PRIM_SPHERE) {
      i64 m = b->r1 + b->r2 + eps;
      if (m <= 16384LL &&
          brep_vkcad3d_pt_in_convex_prim(a, b->cx, b->cy, b->cz, m, 1ULL) == 1ULL) {
        return BREP_OK;
      }
      return BREP_ERR_DEGENERATE;
    }
    i64 rad = b->r1 + b->r2;
    if (b->bmin_x > b->cx - rad || b->bmax_x < b->cx + rad ||
        b->bmin_y > b->cy - rad || b->bmax_y < b->cy + rad ||
        b->bmin_z > b->cz - rad || b->bmax_z < b->cz + rad) {
      return BREP_ERR_DEGENERATE;
    }
  }
  if (kb == BREP_VKCAD3D_PRIM_CYLINDER || kb == BREP_VKCAD3D_PRIM_CONE) {
    i64 sb = (i64)b->frame_scale; i64 sb2 = sb * sb;
    if (b->r1 <= 0LL || b->z0 >= b->z1) return BREP_ERR_DEGENERATE;
    if (kb == BREP_VKCAD3D_PRIM_CONE && b->r2 <= 0LL) return BREP_ERR_DEGENERATE;
    if (((u64)b->wx + 1024ULL) > 2048ULL || ((u64)b->wy + 1024ULL) > 2048ULL ||
        ((u64)b->wz + 1024ULL) > 2048ULL ||
        b->wx * b->wx + b->wy * b->wy + b->wz * b->wz != sb2) {
      return BREP_ERR_DEGENERATE;
    }
    if (kb == BREP_VKCAD3D_PRIM_CYLINDER && ka != BREP_VKCAD3D_PRIM_BOX) {
      i64 c0x = sb * b->cx + b->z0 * b->wx;
      i64 c0y = sb * b->cy + b->z0 * b->wy;
      i64 c0z = sb * b->cz + b->z0 * b->wz;
      i64 c1x = sb * b->cx + b->z1 * b->wx;
      i64 c1y = sb * b->cy + b->z1 * b->wy;
      i64 c1z = sb * b->cz + b->z1 * b->wz;
      i64 m = b->r1 + eps;
      if (m <= 16384LL &&
          brep_vkcad3d_pt_in_convex_prim(a, c0x, c0y, c0z, m, b->frame_scale) == 1ULL &&
          brep_vkcad3d_pt_in_convex_prim(a, c1x, c1y, c1z, m, b->frame_scale) == 1ULL) {
        return BREP_OK;
      }
      return BREP_ERR_DEGENERATE;
    }
    i64 r_num = b->r1;
    i64 r_den = 1LL;
    if (kb == BREP_VKCAD3D_PRIM_CONE) {
      i64 az0 = b->z0; if (az0 < 0LL) az0 = 0LL - az0;
      i64 az1 = b->z1; if (az1 < 0LL) az1 = 0LL - az1;
      i64 zm = az0; if (az1 > zm) zm = az1;
      r_num = b->r1 * zm;
      r_den = b->r2;
    }
    i64 lx0 = b->z0 * b->wx; i64 lx1 = b->z1 * b->wx;
    i64 lxmin = lx0; i64 lxmax = lx1; if (lx1 < lx0) { lxmin = lx1; lxmax = lx0; }
    i64 ly0 = b->z0 * b->wy; i64 ly1 = b->z1 * b->wy;
    i64 lymin = ly0; i64 lymax = ly1; if (ly1 < ly0) { lymin = ly1; lymax = ly0; }
    i64 lz0 = b->z0 * b->wz; i64 lz1 = b->z1 * b->wz;
    i64 lzmin = lz0; i64 lzmax = lz1; if (lz1 < lz0) { lzmin = lz1; lzmax = lz0; }
    if (sb * r_den * (b->bmin_x - b->cx) > r_den * lxmin - sb * r_num ||
        sb * r_den * (b->bmax_x - b->cx) < r_den * lxmax + sb * r_num ||
        sb * r_den * (b->bmin_y - b->cy) > r_den * lymin - sb * r_num ||
        sb * r_den * (b->bmax_y - b->cy) < r_den * lymax + sb * r_num ||
        sb * r_den * (b->bmin_z - b->cz) > r_den * lzmin - sb * r_num ||
        sb * r_den * (b->bmax_z - b->cz) < r_den * lzmax + sb * r_num) {
      return BREP_ERR_DEGENERATE;
    }
  }
  u64 mask = 0ULL;
  while (mask < 8ULL) {
    i64 px = b->bmin_x; if ((mask & 1ULL) != 0ULL) px = b->bmax_x;
    i64 py = b->bmin_y; if ((mask & 2ULL) != 0ULL) py = b->bmax_y;
    i64 pz = b->bmin_z; if ((mask & 4ULL) != 0ULL) pz = b->bmax_z;
    if (brep_vkcad3d_pt_in_convex_prim(a, px, py, pz, eps, 1ULL) != 1ULL) {
      return BREP_ERR_DEGENERATE;
    }
    mask = mask + 1ULL;
  }
  return BREP_OK;
}

/* 19. Exact signed i64 base-2^32 limb encoder into monotonic BrepPbtArena. */
u64 brep_vkcad3d_pbt_push_i64(BrepVkcad3dPbtArena *ar, i64 v, BrepVkcad3dPbtNum *out) {
  u64 pos = ar->len;
  u64 cap = ar->cap;
  if (v == 0LL) {
    out->off = pos; out->len = 0ULL; out->neg = 0ULL; out->pad = 0ULL;
    return BREP_OK;
  }
  u64 neg = 0ULL;
  u64 mag = (u64)v;
  if (v < 0LL) { neg = 1ULL; mag = 0ULL - (u64)v; }
  u64 hi = mag >> 32ULL;
  u64 need = 1ULL;
  if (hi != 0ULL) need = 2ULL;
  if (pos > cap || need > cap - pos) return BREP_ERR_CAPACITY;
  ar->limbs[pos] = mag & 0xFFFFFFFFULL;
  if (hi != 0ULL) ar->limbs[pos + 1ULL] = hi;
  ar->len = pos + need;
  out->off = pos; out->len = need; out->neg = neg; out->pad = 0ULL;
  return BREP_OK;
}

/* 20a. Internal helper: validate promote headers/caps & promote Bsp3D nodes into PbtArena. */
u64 brep_vkcad3d_promote_bsp_nodes(const BrepVkcad3dPromoteIn *inp, BrepVkcad3dPromoteOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)inp->sh_hdr == 0ULL || (u64)inp->sh_bufs == 0ULL || (u64)inp->bsp_nodes == 0ULL ||
      (u64)out->ctx == 0ULL || (u64)out->planes == 0ULL || (u64)out->pbt_nodes == 0ULL ||
      (u64)out->pbt_polys == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  BrepVkcad3dPbtCtx *ctx = out->ctx;
  if ((u64)ctx->arena == 0ULL || (u64)ctx->arena->limbs == 0ULL || (u64)ctx->verts == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkcad3dPolyHdr *hdr = inp->sh_hdr;
  const BrepVkcad3dPolyBufs *bufs = inp->sh_bufs;
  if ((u64)bufs->verts == 0ULL || (u64)bufs->surfs == 0ULL || (u64)bufs->faces == 0ULL ||
      (u64)bufs->loops == 0ULL || (u64)bufs->hes == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 nn = inp->n_nodes;
  u64 nf = hdr->n_faces;
  u64 nv = hdr->n_verts;
  u64 ns = hdr->n_surfs;
  u64 nl = hdr->n_loops;
  u64 nh = hdr->n_hes;
  if (nn == 0ULL || nn > BREP_VKCAD3D_MAX_POLY || nf == 0ULL || nf > BREP_VKCAD3D_MAX_POLY ||
      nv > bufs->verts_cap || ns > bufs->surfs_cap || nf > bufs->faces_cap ||
      nl > bufs->loops_cap || nh > bufs->hes_cap || inp->solid_id > 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (nn > out->pbt_nodes_cap || nf > out->pbt_polys_cap ||
      out->n_planes > out->planes_cap || ctx->v_len > ctx->v_cap ||
      ctx->arena->len > ctx->arena->cap) {
    return BREP_ERR_CAPACITY;
  }
  BrepVkcad3dPbtArena *ar = ctx->arena;
  BrepVkcad3dPbtPlane *pls = out->planes;
  BrepVkcad3dPbtBspNode *pnds = out->pbt_nodes;
  u64 npl = out->n_planes;
  u64 i = 0ULL;
  while (i < nn) {
    u64 lf = inp->bsp_nodes[i].is_leaf;
    if (lf == 1ULL) {
      if (inp->bsp_nodes[i].solid > 1ULL) return BREP_ERR_CERT_FAIL;
      pnds[i].is_leaf = 1ULL; pnds[i].solid = inp->bsp_nodes[i].solid;
      pnds[i].plane_id = 0ULL; pnds[i].child_neg = 0ULL; pnds[i].child_pos = 0ULL;
      pnds[i].pad0 = 0ULL; pnds[i].pad1 = 0ULL; pnds[i].pad2 = 0ULL;
    } else if (lf == 0ULL) {
      if (npl >= out->planes_cap) return BREP_ERR_CAPACITY;
      if (brep_vkcad3d_pbt_push_i64(ar, inp->bsp_nodes[i].a, &pls[npl].a) != BREP_OK) {
        return BREP_ERR_CAPACITY;
      }
      if (brep_vkcad3d_pbt_push_i64(ar, inp->bsp_nodes[i].b, &pls[npl].b) != BREP_OK) {
        return BREP_ERR_CAPACITY;
      }
      if (brep_vkcad3d_pbt_push_i64(ar, inp->bsp_nodes[i].c, &pls[npl].c) != BREP_OK) {
        return BREP_ERR_CAPACITY;
      }
      if (brep_vkcad3d_pbt_push_i64(ar, inp->bsp_nodes[i].d, &pls[npl].d) != BREP_OK) {
        return BREP_ERR_CAPACITY;
      }
      pnds[i].is_leaf = 0ULL; pnds[i].solid = 0ULL; pnds[i].plane_id = npl;
      pnds[i].child_neg = inp->bsp_nodes[i].child_neg;
      pnds[i].child_pos = inp->bsp_nodes[i].child_pos;
      pnds[i].pad0 = 0ULL; pnds[i].pad1 = 0ULL; pnds[i].pad2 = 0ULL;
      npl = npl + 1ULL;
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  out->n_planes = npl;
  return BREP_OK;
}

/* 20b. Internal helper: promote one face loop's vertices into PbtCtx/PbtArena. */
u64 brep_vkcad3d_promote_loop_verts(const BrepVkcad3dPolyBufs *bufs, u64 nv, u64 nh,
                                    u64 first_he, u64 nhe, BrepVkcad3dPbtCtx *ctx) {
  if (nhe < 3ULL || nhe > BREP_VKCAD3D_MAX_POLY) return BREP_ERR_CERT_FAIL;
  if (nhe > ctx->v_cap - ctx->v_len) return BREP_ERR_CAPACITY;
  BrepVkcad3dPbtArena *ar = ctx->arena;
  u64 cur = first_he;
  u64 k = 0ULL;
  while (k < nhe) {
    if (cur >= nh) return BREP_ERR_CERT_FAIL;
    u64 vi = bufs->hes[cur].v0;
    if (vi >= nv) return BREP_ERR_CERT_FAIL;
    u64 vl = ctx->v_len;
    if (brep_vkcad3d_pbt_push_i64(ar, bufs->verts[vi].x, &ctx->verts[vl].x) != BREP_OK) {
      return BREP_ERR_CAPACITY;
    }
    if (brep_vkcad3d_pbt_push_i64(ar, bufs->verts[vi].y, &ctx->verts[vl].y) != BREP_OK) {
      return BREP_ERR_CAPACITY;
    }
    if (brep_vkcad3d_pbt_push_i64(ar, bufs->verts[vi].z, &ctx->verts[vl].z) != BREP_OK) {
      return BREP_ERR_CAPACITY;
    }
    if (brep_vkcad3d_pbt_push_i64(ar, bufs->verts[vi].w, &ctx->verts[vl].w) != BREP_OK) {
      return BREP_ERR_CAPACITY;
    }
    ctx->v_len = vl + 1ULL;
    cur = bufs->hes[cur].next;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 20. [EXPORT] Verified pure-GPR VkPolyShell + Bsp3D -> BrepPbtArena promoter. */
u64 brep_vkcad3d_promote_poly_to_pbt(const BrepVkcad3dPromoteIn *inp, BrepVkcad3dPromoteOut *out) {
  u64 rc1 = brep_vkcad3d_promote_bsp_nodes(inp, out);
  if (rc1 != BREP_OK) return rc1;
  BrepVkcad3dPbtCtx *ctx = out->ctx;
  const BrepVkcad3dPolyHdr *hdr = inp->sh_hdr;
  const BrepVkcad3dPolyBufs *bufs = inp->sh_bufs;
  u64 nn = inp->n_nodes;
  u64 nf = hdr->n_faces;
  u64 nv = hdr->n_verts;
  u64 ns = hdr->n_surfs;
  u64 nl = hdr->n_loops;
  u64 nh = hdr->n_hes;
  BrepVkcad3dPbtArena *ar = ctx->arena;
  BrepVkcad3dPbtPlane *pls = out->planes;
  BrepVkcad3dPbtBspNode *pnds = out->pbt_nodes;
  u64 npl = out->n_planes;
  u64 f = 0ULL;
  while (f < nf) {
    u64 sid = bufs->faces[f].surf_id;
    u64 flp = bufs->faces[f].first_loop;
    if (sid >= ns || flp >= nl || bufs->faces[f].n_loops == 0ULL) return BREP_ERR_CERT_FAIL;
    i64 pa = bufs->surfs[sid].p0; i64 pb = bufs->surfs[sid].p1;
    i64 pc = bufs->surfs[sid].p2; i64 pd = bufs->surfs[sid].p3;
    i64 ori = bufs->surfs[sid].orient;
    if (ori == 0LL) return BREP_ERR_CERT_FAIL;
    if (ori < 0LL) {
      i64 imin = (i64)0x8000000000000000ULL;
      if (pa == imin || pb == imin || pc == imin || pd == imin) return BREP_ERR_CERT_FAIL;
      pa = 0LL - pa; pb = 0LL - pb; pc = 0LL - pc; pd = 0LL - pd;
    }
    u64 pid = npl;
    u64 j = 0ULL;
    while (j < nn) {
      if (inp->bsp_nodes[j].is_leaf == 0ULL &&
          inp->bsp_nodes[j].a == pa && inp->bsp_nodes[j].b == pb &&
          inp->bsp_nodes[j].c == pc && inp->bsp_nodes[j].d == pd) {
        pid = pnds[j].plane_id;
        j = nn;
      } else {
        j = j + 1ULL;
      }
    }
    if (pid == npl) {
      if (npl >= out->planes_cap) return BREP_ERR_CAPACITY;
      if (brep_vkcad3d_pbt_push_i64(ar, pa, &pls[npl].a) != BREP_OK) return BREP_ERR_CAPACITY;
      if (brep_vkcad3d_pbt_push_i64(ar, pb, &pls[npl].b) != BREP_OK) return BREP_ERR_CAPACITY;
      if (brep_vkcad3d_pbt_push_i64(ar, pc, &pls[npl].c) != BREP_OK) return BREP_ERR_CAPACITY;
      if (brep_vkcad3d_pbt_push_i64(ar, pd, &pls[npl].d) != BREP_OK) return BREP_ERR_CAPACITY;
      npl = npl + 1ULL;
    }
    u64 nhe = bufs->loops[flp].n_hes;
    u64 cur = bufs->loops[flp].first_he;
    u64 vs = ctx->v_len;
    u64 rc2 = brep_vkcad3d_promote_loop_verts(bufs, nv, nh, cur, nhe, ctx);
    if (rc2 != BREP_OK) return rc2;
    out->pbt_polys[f].plane_id = pid;
    out->pbt_polys[f].v_start = vs;
    out->pbt_polys[f].v_count = nhe;
    out->pbt_polys[f].src_solid = inp->solid_id;
    out->pbt_polys[f].face_id = f;
    out->pbt_polys[f].flipped = 0ULL;
    out->pbt_polys[f].pad0 = 0ULL;
    out->pbt_polys[f].pad1 = 0ULL;
    f = f + 1ULL;
  }
  out->n_planes = npl;
  out->n_polys = nf;
  return BREP_OK;
}

/* 21. Exact integer/128-bit 2D line/arc/circle pairwise non-intersection check. */
u64 brep_vkcad3d_seg2d_pair_ok(const BrepVkcad3dSeg2D *a, const BrepVkcad3dSeg2D *b,
                               u64 adj, u64 two_seg) {
  u64 ka = a->kind; u64 kb = b->kind;
  if (ka == BREP_VKCAD3D_SEG_LINE && kb == BREP_VKCAD3D_SEG_LINE) {
    i64 adx = a->x1 - a->x0; i64 ady = a->y1 - a->y0;
    i64 bdx = b->x1 - b->x0; i64 bdy = b->y1 - b->y0;
    i64 o1 = adx * (b->y0 - a->y0) - ady * (b->x0 - a->x0);
    i64 o2 = adx * (b->y1 - a->y0) - ady * (b->x1 - a->x0);
    i64 o3 = bdx * (a->y0 - b->y0) - bdy * (a->x0 - b->x0);
    i64 o4 = bdx * (a->y1 - b->y0) - bdy * (a->x1 - b->x0);
    if (((o1 < 0LL && o2 > 0LL) || (o1 > 0LL && o2 < 0LL)) &&
        ((o3 < 0LL && o4 > 0LL) || (o3 > 0LL && o4 < 0LL))) {
      return 0ULL;
    }
    if (o1 == 0LL && o2 == 0LL) {
      if (adj != 0ULL) {
        if (two_seg != 0ULL) return 0ULL;
        if (adx * bdx + ady * bdy < 0LL) return 0ULL;
        return 1ULL;
      }
      i64 ax0 = a->x0; i64 ax1 = a->x1; if (ax1 < ax0) { ax0 = a->x1; ax1 = a->x0; }
      i64 bx0 = b->x0; i64 bx1 = b->x1; if (bx1 < bx0) { bx0 = b->x1; bx1 = b->x0; }
      i64 ay0 = a->y0; i64 ay1 = a->y1; if (ay1 < ay0) { ay0 = a->y1; ay1 = a->y0; }
      i64 by0 = b->y0; i64 by1 = b->y1; if (by1 < by0) { by0 = b->y1; by1 = b->y0; }
      if (ax1 >= bx0 && bx1 >= ax0 && ay1 >= by0 && by1 >= ay0) return 0ULL;
      return 1ULL;
    }
    if (adj != 0ULL) return 1ULL;
    i64 ax0 = a->x0; i64 ax1 = a->x1; if (ax1 < ax0) { ax0 = a->x1; ax1 = a->x0; }
    i64 ay0 = a->y0; i64 ay1 = a->y1; if (ay1 < ay0) { ay0 = a->y1; ay1 = a->y0; }
    i64 bx0 = b->x0; i64 bx1 = b->x1; if (bx1 < bx0) { bx0 = b->x1; bx1 = b->x0; }
    i64 by0 = b->y0; i64 by1 = b->y1; if (by1 < by0) { by0 = b->y1; by1 = b->y0; }
    if (o1 == 0LL && ax0 <= b->x0 && b->x0 <= ax1 && ay0 <= b->y0 && b->y0 <= ay1) return 0ULL;
    if (o2 == 0LL && ax0 <= b->x1 && b->x1 <= ax1 && ay0 <= b->y1 && b->y1 <= ay1) return 0ULL;
    if (o3 == 0LL && bx0 <= a->x0 && a->x0 <= bx1 && by0 <= a->y0 && a->y0 <= by1) return 0ULL;
    if (o4 == 0LL && bx0 <= a->x1 && a->x1 <= bx1 && by0 <= a->y1 && a->y1 <= by1) return 0ULL;
    return 1ULL;
  }
  if (ka == BREP_VKCAD3D_SEG_LINE || kb == BREP_VKCAD3D_SEG_LINE) {
    const BrepVkcad3dSeg2D *ln = a;
    const BrepVkcad3dSeg2D *ac = b;
    if (kb == BREP_VKCAD3D_SEG_LINE) { ln = b; ac = a; }
    i64 dx = ln->x1 - ln->x0; i64 dy = ln->y1 - ln->y0;
    i64 fx = ln->x0 - ac->cx; i64 fy = ln->y0 - ac->cy;
    i64 aq = dx * dx + dy * dy;
    i64 bq = fx * dx + fy * dy;
    i64 cq = fx * fx + fy * fy - ac->r * ac->r;
    if (brep_vkcad3d_cmp_mul128(bq, bq, aq, cq) < 0LL) return 1ULL;
    i64 f0 = cq;
    i64 f1 = aq + 2LL * bq + cq;
    if (f0 < 0LL && f1 < 0LL) return 1ULL;
    if (adj == 0ULL) {
      if ((f0 <= 0LL && f1 >= 0LL) || (f0 >= 0LL && f1 <= 0LL) ||
          (f0 > 0LL && f1 > 0LL && bq < 0LL && (0LL - bq) < aq)) {
        return 0ULL;
      }
      return 1ULL;
    }
    if (two_seg != 0ULL) return 1ULL;
    if (f0 == 0LL && f1 == 0LL) return 0ULL;
    if (f0 == 0LL) {
      if (bq < 0LL && (0LL - 2LL * bq) <= aq) return 0ULL;
      return 1ULL;
    }
    if (f1 == 0LL) {
      if (aq + bq > 0LL && aq + 2LL * bq <= 0LL) return 0ULL;
      return 1ULL;
    }
    return 0ULL;
  }
  i64 dx = b->cx - a->cx; i64 dy = b->cy - a->cy;
  i64 d2 = dx * dx + dy * dy;
  i64 rs = a->r + b->r; i64 rd = a->r - b->r;
  if (d2 > rs * rs || d2 < rd * rd) return 1ULL;
  if (adj != 0ULL) {
    if (d2 > 0LL && (d2 == rs * rs || d2 == rd * rd || two_seg != 0ULL)) return 1ULL;
    if (d2 == 0LL && two_seg != 0ULL && a->ccw == b->ccw) return 1ULL;
  }
  return 0ULL;
}

/* 22. [EXPORT] Exact 2D line/arc/circle loop simplicity & hole-nesting validator. */
u64 brep_vkcad3d_check_2d_loop_simple(const BrepVkcad3dLoop2D *loops, u64 n_loops,
                                      const BrepVkcad3dSeg2D *segs, u64 n_segs,
                                      u64 require_pos_area) {
  if ((u64)loops == 0ULL || (u64)segs == 0ULL || require_pos_area > 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (n_loops == 0ULL || n_loops > BREP_VKCAD3D_MAX_LOOPS2D ||
      n_segs == 0ULL || n_segs > BREP_VKCAD3D_MAX_SEGS2D) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 cur = 0ULL;
  u64 l = 0ULL;
  while (l < n_loops) {
    u64 st = loops[l].seg_start;
    u64 cnt = loops[l].seg_count;
    u64 hole = loops[l].is_hole;
    if (st != cur || cnt == 0ULL || cnt > n_segs - cur) return BREP_ERR_CERT_FAIL;
    if (l == 0ULL && hole != 0ULL) return BREP_ERR_CERT_FAIL;
    if (l > 0ULL && hole != 1ULL) return BREP_ERR_CERT_FAIL;
    i64 area2 = 0LL;
    u64 k = 0ULL;
    while (k < cnt) {
      const BrepVkcad3dSeg2D *s = &segs[st + k];
      if (s->loop_id != l || s->kind > BREP_VKCAD3D_SEG_CIRCLE || s->ccw > 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (((u64)s->x0 + 16384ULL) > 32768ULL || ((u64)s->y0 + 16384ULL) > 32768ULL ||
          ((u64)s->x1 + 16384ULL) > 32768ULL || ((u64)s->y1 + 16384ULL) > 32768ULL ||
          ((u64)s->cx + 16384ULL) > 32768ULL || ((u64)s->cy + 16384ULL) > 32768ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (s->kind == BREP_VKCAD3D_SEG_CIRCLE) {
        if (cnt != 1ULL || s->r <= 0LL || s->r > 16384LL) return BREP_ERR_CERT_FAIL;
        if (s->x0 != s->x1 || s->y0 != s->y1) return BREP_ERR_CERT_FAIL;
        i64 rx = s->x0 - s->cx; i64 ry = s->y0 - s->cy;
        if (rx * rx + ry * ry != s->r * s->r) return BREP_ERR_CERT_FAIL;
        if (s->ccw == 1ULL) area2 = 1LL; else area2 = 0LL - 1LL;
      } else {
        if (cnt < 2ULL) return BREP_ERR_CERT_FAIL;
        if (s->x0 == s->x1 && s->y0 == s->y1) return BREP_ERR_CERT_FAIL;
        u64 nk = k + 1ULL; if (nk == cnt) nk = 0ULL;
        if (s->x1 != segs[st + nk].x0 || s->y1 != segs[st + nk].y0) return BREP_ERR_CERT_FAIL;
        if (s->kind == BREP_VKCAD3D_SEG_ARC) {
          if (s->r <= 0LL || s->r > 16384LL) return BREP_ERR_CERT_FAIL;
          i64 r0x = s->x0 - s->cx; i64 r0y = s->y0 - s->cy;
          i64 r1x = s->x1 - s->cx; i64 r1y = s->y1 - s->cy;
          if (r0x * r0x + r0y * r0y != s->r * s->r || r1x * r1x + r1y * r1y != s->r * s->r) {
            return BREP_ERR_CERT_FAIL;
          }
        }
        area2 = area2 + (s->x0 * s->y1 - s->x1 * s->y0);
      }
      k = k + 1ULL;
    }
    if (l == 0ULL && require_pos_area == 1ULL && area2 <= 0LL) return BREP_ERR_CERT_FAIL;
    if (l > 0ULL && require_pos_area == 1ULL && area2 >= 0LL) return BREP_ERR_CERT_FAIL;
    cur = cur + cnt;
    l = l + 1ULL;
  }
  if (cur != n_segs) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_segs) {
    u64 j = i + 1ULL;
    while (j < n_segs) {
      u64 la = segs[i].loop_id;
      u64 lb = segs[j].loop_id;
      u64 adj = 0ULL;
      u64 two = 0ULL;
      if (la == lb) {
        u64 st = loops[la].seg_start;
        u64 cnt = loops[la].seg_count;
        if (cnt == 2ULL) two = 1ULL;
        if (cnt >= 2ULL) {
          u64 ia = i - st; u64 ib = j - st;
          if (ia + 1ULL == ib || (ia == 0ULL && ib + 1ULL == cnt)) adj = 1ULL;
        }
      }
      if (brep_vkcad3d_seg2d_pair_ok(&segs[i], &segs[j], adj, two) != 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 h = 1ULL;
  while (h < n_loops) {
    i64 px = segs[loops[h].seg_start].x0;
    i64 py = segs[loops[h].seg_start].y0;
    u64 oc = loops[0ULL].seg_count;
    if (segs[0ULL].kind == BREP_VKCAD3D_SEG_CIRCLE) {
      i64 rx = px - segs[0ULL].cx; i64 ry = py - segs[0ULL].cy;
      if (rx * rx + ry * ry >= segs[0ULL].r * segs[0ULL].r) return BREP_ERR_CERT_FAIL;
    } else {
      u64 inside = 0ULL;
      u64 k = 0ULL;
      while (k < oc) {
        i64 x0 = segs[k].x0; i64 y0 = segs[k].y0;
        i64 x1 = segs[k].x1; i64 y1 = segs[k].y1;
        if (y0 <= py && y1 > py) {
          if ((x1 - x0) * (py - y0) > (px - x0) * (y1 - y0)) inside = inside ^ 1ULL;
        } else if (y1 <= py && y0 > py) {
          if ((x0 - x1) * (py - y1) > (px - x1) * (y0 - y1)) inside = inside ^ 1ULL;
        }
        if (segs[k].kind == BREP_VKCAD3D_SEG_ARC) {
          i64 rx = px - segs[k].cx; i64 ry = py - segs[k].cy;
          if (rx * rx + ry * ry < segs[k].r * segs[k].r) {
            i64 ov = (x1 - x0) * (py - y0) - (y1 - y0) * (px - x0);
            u64 on_arc_side = 0ULL;
            if (segs[k].ccw == 1ULL) {
              if (ov < 0LL || (ov == 0LL && (y1 > y0 || (y1 == y0 && x1 < x0)))) on_arc_side = 1ULL;
            } else {
              if (ov > 0LL || (ov == 0LL && (y1 < y0 || (y1 == y0 && x1 > x0)))) on_arc_side = 1ULL;
            }
            if (on_arc_side == 1ULL) inside = inside ^ 1ULL;
          }
        }
        k = k + 1ULL;
      }
      if (inside == 0ULL) return BREP_ERR_CERT_FAIL;
    }
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Group 5: Self-Contained Autonomous Verified 3D Collins CAD (`VKernelCad3D` v2)
 * ============================================================================ */

/* 23. [EXPORT] Exact floor integer square root: s^2 <= n < (s + 1)^2 for all u64 n. */
u64 brep_vkcad3d_isqrt64(u64 n) {
  u64 res = 0ULL;
  u64 bit = 4611686018427387904ULL;
  u64 rem = n;
  while (bit > 0ULL) {
    u64 cand = res + bit;
    if (rem >= cand) {
      rem = rem - cand;
      res = (res >> 1ULL) + bit;
    } else {
      res = res >> 1ULL;
    }
    bit = bit >> 2ULL;
  }
  return res;
}

/* 24. Exact floor division floor(num / den) for den > 0, |num| < 2^62 (0 sdiv traps). */
i64 brep_vkcad3d_floor_div(i64 num, u64 den) {
  if (den == 0ULL) return 0LL;
  if (num >= 0LL) return (i64)((u64)num / den);
  u64 mag = (u64)(0LL - num);
  u64 q = mag / den;
  u64 r = mag - q * den;
  if (r != 0ULL) q = q + 1ULL;
  return 0LL - (i64)q;
}

/* 25. Exact in-place insertion sort & deduplication of i64[0..n) -> unique count w. */
u64 brep_vkcad3d_sort_dedup_i64(i64 *arr, u64 n) {
  if (n <= 1ULL) return n;
  u64 i = 1ULL;
  while (i < n) {
    u64 j = i;
    while (j > 0ULL) {
      if (arr[j - 1ULL] > arr[j]) {
        i64 tmp = arr[j - 1ULL];
        arr[j - 1ULL] = arr[j];
        arr[j] = tmp;
        j = j - 1ULL;
      } else {
        j = 0ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 w = 1ULL;
  i = 1ULL;
  while (i < n) {
    if (arr[w - 1ULL] != arr[i]) {
      arr[w] = arr[i];
      w = w + 1ULL;
    }
    i = i + 1ULL;
  }
  return w;
}

/* 26. Collect autonomous critical y-events of one solid at q=2 sx_q into y_out[cur_n..y_cap).
 * Fail-closed (returns 0xFFFFFFFFFFFFFFFEULL) on tori or tilted cones (uz != 0 || vz != 0).
 * Returns new count on success, or 0xFFFFFFFFFFFFFFFFULL on capacity overflow. */
u64 brep_vkcad3d_collect_fiber_y(const BrepVkabSolidDesc *sol, i64 sx_q,
                                 i64 *y_out, u64 y_cap, u64 cur_n) {
  u64 ns = sol->n_surfs;
  u64 nn = sol->n_nodes;
  const BrepVkabSurf *surfs = sol->surfs;
  const BrepVkabCsgNode *nodes = sol->nodes;
  u64 u = 0ULL;
  while (u < ns) {
    u64 uk = (u64)surfs[u].kind;
    if (uk >= (u64)BREP_VKAB_SURF_TORUS ||
        (uk == (u64)BREP_VKAB_SURF_CONE &&
         (surfs[u].uz != 0LL || surfs[u].vz != 0LL))) {
      return 18446744073709551614ULL;
    }
    u = u + 1ULL;
  }
  u64 cnt = cur_n;
  u64 i = 0ULL;
  while (i < ns) {
    const BrepVkabSurf *s = &surfs[i];
    u64 kind = (u64)s->kind;
    i64 dx = sx_q - 2LL * s->cx;
    if (kind == (u64)BREP_VKAB_SURF_PLANE) {
      if (s->wz == 0LL && s->wy != 0LL) {
        i64 rn = 2LL * s->wy * s->cy - s->wx * dx;
        i64 rd = 2LL * s->wy;
        i64 num = rn; u64 den = (u64)rd;
        if (rd < 0LL) { num = 0LL - rn; den = (u64)(0LL - rd); }
        i64 yv = brep_vkcad3d_floor_div(num, den);
        if (((u64)yv + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = yv; cnt = cnt + 1ULL;
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
      i64 d4 = 4LL * s->r1 * s->r1 - dx * dx;
      if (d4 == 0LL) {
        if (((u64)s->cy + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = s->cy; cnt = cnt + 1ULL;
        }
      } else if (d4 > 0LL) {
        u64 rt = brep_vkcad3d_isqrt64((u64)d4);
        u64 h = rt >> 1ULL;
        if (rt * rt != (u64)d4 || (rt & 1ULL) != 0ULL) h = (rt + 2ULL) >> 1ULL;
        i64 y0 = s->cy - (i64)h;
        i64 y1 = s->cy + (i64)h;
        if (((u64)y0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y0; cnt = cnt + 1ULL;
        }
        if (((u64)y1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y1; cnt = cnt + 1ULL;
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
      i64 az = s->uz * s->uz + s->vz * s->vz;
      if (az == 0LL) {
        i64 d4 = 4LL * s->r1 * s->r1 - dx * dx;
        if (d4 == 0LL) {
          if (((u64)s->cy + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= y_cap) return 18446744073709551615ULL;
            y_out[cnt] = s->cy; cnt = cnt + 1ULL;
          }
        } else if (d4 > 0LL) {
          u64 rt = brep_vkcad3d_isqrt64((u64)d4);
          u64 h = rt >> 1ULL;
          if (rt * rt != (u64)d4 || (rt & 1ULL) != 0ULL) h = (rt + 2ULL) >> 1ULL;
          i64 y0 = s->cy - (i64)h;
          i64 y1 = s->cy + (i64)h;
          if (((u64)y0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= y_cap) return 18446744073709551615ULL;
            y_out[cnt] = y0; cnt = cnt + 1ULL;
          }
          if (((u64)y1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= y_cap) return 18446744073709551615ULL;
            y_out[cnt] = y1; cnt = cnt + 1ULL;
          }
        }
      } else if (s->wx != 0LL) {
        i64 dval = 4LL * az * s->r1 * s->r1;
        u64 rt = brep_vkcad3d_isqrt64((u64)dval);
        i64 radj = (i64)rt;
        if (rt * rt != (u64)dval) radj = radj + 1LL;
        i64 rd = 2LL * s->wx;
        u64 den = (u64)rd;
        if (rd < 0LL) den = (u64)(0LL - rd);
        i64 n1 = 2LL * s->wx * s->cy + s->wy * dx - radj;
        i64 n2 = 2LL * s->wx * s->cy + s->wy * dx + radj;
        if (rd < 0LL) { n1 = 0LL - n1; n2 = 0LL - n2; }
        i64 y0 = brep_vkcad3d_floor_div(n1, den);
        i64 y1 = brep_vkcad3d_floor_div(n2, den);
        if (((u64)y0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y0; cnt = cnt + 1ULL;
        }
        if (((u64)y1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y1; cnt = cnt + 1ULL;
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
      if (((u64)s->cy + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
        if (cnt >= y_cap) return 18446744073709551615ULL;
        y_out[cnt] = s->cy; cnt = cnt + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < nn) {
    if (nodes[k].op == BREP_VKAB_CSG_LEAF && nodes[k].has_slab == 1ULL &&
        nodes[k].left_idx < ns) {
      const BrepVkabSurf *s = &surfs[nodes[k].left_idx];
      if (s->wz == 0LL && s->wy != 0LL) {
        i64 dx = sx_q - 2LL * s->cx;
        i64 rd = 2LL * s->wy;
        u64 den = (u64)rd;
        if (rd < 0LL) den = (u64)(0LL - rd);
        i64 n0 = 2LL * s->wy * s->cy + 2LL * nodes[k].z_lo - s->wx * dx;
        i64 n1 = 2LL * s->wy * s->cy + 2LL * nodes[k].z_hi - s->wx * dx;
        if (rd < 0LL) { n0 = 0LL - n0; n1 = 0LL - n1; }
        i64 y0 = brep_vkcad3d_floor_div(n0, den);
        i64 y1 = brep_vkcad3d_floor_div(n1, den);
        if (((u64)y0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y0; cnt = cnt + 1ULL;
        }
        if (((u64)y1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= y_cap) return 18446744073709551615ULL;
          y_out[cnt] = y1; cnt = cnt + 1ULL;
        }
      }
    }
    k = k + 1ULL;
  }
  return cnt;
}

/* 27. [EXPORT] Autonomously compute 1D x-grid & 2D y-fiber table from (sol_a, sol_b, ev_buf). */
u64 brep_vkcad3d_build_autonomous_fibers(const BrepVkabSolidDesc *sol_a,
                                         const BrepVkabSolidDesc *sol_b,
                                         const BrepVkcad3dEventBuf *ev_buf,
                                         BrepVkcad3dAutoCtx *actx,
                                         u64 *out_n_fibers) {
  if ((u64)sol_a == 0ULL || (u64)sol_b == 0ULL || (u64)ev_buf == 0ULL ||
      (u64)actx == 0ULL || (u64)out_n_fibers == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)sol_a->surfs == 0ULL || (u64)sol_a->nodes == 0ULL ||
      (u64)sol_b->surfs == 0ULL || (u64)sol_b->nodes == 0ULL ||
      (u64)ev_buf->events == 0ULL || (u64)actx->fibers_buf == 0ULL ||
      (u64)actx->y_pool == 0ULL || (u64)actx->x_ints_buf == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 nev = ev_buf->count;
  if (nev == 0ULL || nev > BREP_VKCAD3D_MAX_EVENTS ||
      sol_a->n_surfs == 0ULL || sol_a->n_surfs > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      sol_b->n_surfs == 0ULL || sol_b->n_surfs > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      sol_a->n_nodes == 0ULL || sol_a->n_nodes > BREP_VKAB_MAX_NODES ||
      sol_b->n_nodes == 0ULL || sol_b->n_nodes > BREP_VKAB_MAX_NODES ||
      actx->fibers_cap > BREP_VKCAD3D_MAX_FIBERS ||
      actx->x_ints_cap > 2ULL * BREP_VKCAD3D_MAX_EVENTS) {
    return BREP_ERR_DEGENERATE;
  }
  const BrepVkcad3dRatEvent *evs = ev_buf->events;
  i64 *xints = actx->x_ints_buf;
  u64 xcap = actx->x_ints_cap;
  u64 nx = 0ULL;
  u64 e = 0ULL;
  while (e < nev) {
    i64 num = evs[e].num;
    u64 den = evs[e].den;
    if (den == 0ULL || den > BREP_VKCAD3D_MAX_DEN ||
        ((u64)num + BREP_VKCAD3D_MAX_NUM) > 2ULL * BREP_VKCAD3D_MAX_NUM) {
      return BREP_ERR_DEGENERATE;
    }
    if (den == 1ULL) {
      if (((u64)num + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
        if (nx >= xcap) return BREP_ERR_CAPACITY;
        xints[nx] = num; nx = nx + 1ULL;
      }
    } else {
      i64 q = brep_vkcad3d_floor_div(num, den);
      i64 rem = num - q * (i64)den;
      if (((u64)q + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
        if (nx >= xcap) return BREP_ERR_CAPACITY;
        xints[nx] = q; nx = nx + 1ULL;
      }
      if (rem != 0LL) {
        i64 q1 = q + 1LL;
        if (((u64)q1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (nx >= xcap) return BREP_ERR_CAPACITY;
          xints[nx] = q1; nx = nx + 1ULL;
        }
      }
    }
    e = e + 1ULL;
  }
  if (nx == 0ULL) return BREP_ERR_DEGENERATE;
  u64 m = brep_vkcad3d_sort_dedup_i64(xints, nx);
  actx->n_x_ints_out = m;
  u64 nf = 2ULL * m + 1ULL;
  if (nf > BREP_VKCAD3D_MAX_FIBERS || nf > actx->fibers_cap) return BREP_ERR_CAPACITY;
  BrepVkcad3dFiber2DIn *fbuf = actx->fibers_buf;
  i64 *yp = actx->y_pool;
  u64 ycap = actx->y_pool_cap;
  u64 yused = 0ULL;
  u64 f = 0ULL;
  while (f < nf) {
    u64 dx = 1ULL - (f & 1ULL);
    i64 sx = 0LL;
    if (f == 0ULL) {
      sx = 2LL * xints[0ULL] - 2LL;
    } else if (f + 1ULL == nf) {
      sx = 2LL * xints[m - 1ULL] + 2LL;
    } else if ((f & 1ULL) == 1ULL) {
      sx = 2LL * xints[f >> 1ULL];
    } else {
      u64 idx = (f >> 1ULL) - 1ULL;
      sx = xints[idx] + xints[idx + 1ULL];
    }
    u64 ny = 0ULL;
    if (dx == 1ULL) {
      u64 c1 = brep_vkcad3d_collect_fiber_y(sol_a, sx, yp, ycap, yused);
      if (c1 == 18446744073709551614ULL) return BREP_ERR_DEGENERATE;
      if (c1 == 18446744073709551615ULL) return BREP_ERR_CAPACITY;
      u64 c2 = brep_vkcad3d_collect_fiber_y(sol_b, sx, yp, ycap, c1);
      if (c2 == 18446744073709551614ULL) return BREP_ERR_DEGENERATE;
      if (c2 == 18446744073709551615ULL) return BREP_ERR_CAPACITY;
      u64 raw_ny = c2 - yused;
      ny = brep_vkcad3d_sort_dedup_i64(&yp[yused], raw_ny);
      if (ny > BREP_VKCAD3D_MAX_Y_PER_FIBER) return BREP_ERR_CAPACITY;
    }
    fbuf[f].sx_q = sx;
    fbuf[f].dim_x = dx;
    fbuf[f].y_vals = &yp[yused];
    fbuf[f].n_y = ny;
    yused = yused + ny;
    f = f + 1ULL;
  }
  actx->y_pool_used = yused;
  *out_n_fibers = nf;
  return BREP_OK;
}

/* 28. Collect autonomous exact/isolated z-roots of one solid at q=2 (sx_q, sy_q) into
 * z_out[cur_n..z_cap). Fail-closed (0xFFFFFFFFFFFFFFFEULL) on tori or tilted cones.
 * Returns new count on success, or 0xFFFFFFFFFFFFFFFFULL on capacity overflow. */
u64 brep_vkcad3d_collect_cell_z(const BrepVkabSolidDesc *sol, i64 sx_q, i64 sy_q,
                                BrepVkcad3dZRoot *z_out, u64 z_cap, u64 cur_n) {
  u64 ns = sol->n_surfs;
  u64 nn = sol->n_nodes;
  const BrepVkabSurf *surfs = sol->surfs;
  const BrepVkabCsgNode *nodes = sol->nodes;
  u64 u = 0ULL;
  while (u < ns) {
    u64 uk = (u64)surfs[u].kind;
    if (uk >= (u64)BREP_VKAB_SURF_TORUS ||
        (uk == (u64)BREP_VKAB_SURF_CONE &&
         (surfs[u].uz != 0LL || surfs[u].vz != 0LL))) {
      return 18446744073709551614ULL;
    }
    u = u + 1ULL;
  }
  u64 cnt = cur_n;
  u64 i = 0ULL;
  while (i < ns) {
    const BrepVkabSurf *s = &surfs[i];
    u64 kind = (u64)s->kind;
    u64 sid = (u64)s->surf_id;
    i64 dx = sx_q - 2LL * s->cx;
    i64 dy = sy_q - 2LL * s->cy;
    i64 lx0 = dx * s->ux + dy * s->uy;
    i64 ly0 = dx * s->vx + dy * s->vy;
    i64 lz0 = dx * s->wx + dy * s->wy;
    if (kind == (u64)BREP_VKAB_SURF_PLANE) {
      if (s->wz != 0LL) {
        i64 rn = 2LL * s->cz * s->wz - lz0;
        i64 rd = 2LL * s->wz;
        i64 num = rn; u64 den = (u64)rd;
        if (rd < 0LL) { num = 0LL - rn; den = (u64)(0LL - rd); }
        i64 zv = brep_vkcad3d_floor_div(num, den);
        if (((u64)zv + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = zv; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
      i64 d = 4LL * s->r1 * s->r1 - dx * dx - dy * dy;
      if (d == 0LL) {
        if (((u64)s->cz + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = s->cz; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
      } else if (d > 0LL) {
        u64 rt = brep_vkcad3d_isqrt64((u64)d);
        u64 h = rt >> 1ULL;
        if (rt * rt != (u64)d || (rt & 1ULL) != 0ULL) h = (rt + 2ULL) >> 1ULL;
        i64 z0 = s->cz - (i64)h;
        i64 z1 = s->cz + (i64)h;
        if (((u64)z0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = z0; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
        if (((u64)z1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = z1; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
      i64 a = s->uz * s->uz + s->vz * s->vz;
      if (a > 0LL) {
        i64 bhalf = lx0 * s->uz + ly0 * s->vz;
        i64 cross = s->wx * dy - s->wy * dx;
        i64 dcyl = 4LL * a * s->r1 * s->r1 - cross * cross;
        u64 den = (u64)(2LL * a);
        if (dcyl == 0LL) {
          i64 zv = brep_vkcad3d_floor_div(2LL * a * s->cz - bhalf, den);
          if (((u64)zv + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = zv; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
        } else if (dcyl > 0LL) {
          u64 rt = brep_vkcad3d_isqrt64((u64)dcyl);
          i64 radj = (i64)rt;
          if (rt * rt != (u64)dcyl) radj = radj + 1LL;
          i64 scrt = (i64)s->frame_scale * radj;
          i64 zlo = brep_vkcad3d_floor_div(2LL * a * s->cz - bhalf - scrt, den);
          i64 nhi = 2LL * a * s->cz - bhalf + scrt;
          i64 qhi = brep_vkcad3d_floor_div(nhi, den);
          i64 zhi = qhi;
          if (qhi * (i64)den != nhi) zhi = qhi + 1LL;
          if (((u64)zlo + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = zlo; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
          if (((u64)zhi + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = zhi; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
        }
      }
    } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
      if (s->uz == 0LL && s->vz == 0LL && s->wz != 0LL && s->r1 > 0LL) {
        i64 dcone = s->r2 * s->r2 * (dx * dx + dy * dy);
        if (dcone == 0LL) {
          if (((u64)s->cz + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = s->cz; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
        } else {
          u64 rt = brep_vkcad3d_isqrt64((u64)dcone);
          u64 radj = rt;
          if (rt * rt != (u64)dcone) radj = radj + 1ULL;
          u64 den = (u64)(2LL * s->r1);
          u64 q = (radj + den - 1ULL) / den;
          i64 z0 = s->cz - (i64)q;
          i64 z1 = s->cz + (i64)q;
          if (((u64)z0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = z0; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
          if (((u64)z1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
            if (cnt >= z_cap) return 18446744073709551615ULL;
            z_out[cnt].z_val = z1; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
          }
        }
      }
    }
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < nn) {
    if (nodes[k].op == BREP_VKAB_CSG_LEAF && nodes[k].has_slab == 1ULL &&
        nodes[k].left_idx < ns) {
      const BrepVkabSurf *s = &surfs[nodes[k].left_idx];
      if (s->wz != 0LL) {
        u64 sid = (u64)s->surf_id;
        i64 dx = sx_q - 2LL * s->cx;
        i64 dy = sy_q - 2LL * s->cy;
        i64 lz0 = dx * s->wx + dy * s->wy;
        i64 rd = 2LL * s->wz;
        u64 den = (u64)rd;
        if (rd < 0LL) den = (u64)(0LL - rd);
        i64 n0 = 2LL * s->cz * s->wz + 2LL * nodes[k].z_lo - lz0;
        i64 n1 = 2LL * s->cz * s->wz + 2LL * nodes[k].z_hi - lz0;
        if (rd < 0LL) { n0 = 0LL - n0; n1 = 0LL - n1; }
        i64 z0 = brep_vkcad3d_floor_div(n0, den);
        i64 z1 = brep_vkcad3d_floor_div(n1, den);
        if (((u64)z0 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = z0; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
        if (((u64)z1 + BREP_VKCAD3D_Z_ROOT_BOUND) <= BREP_VKCAD3D_Z_ROOT_SPAN) {
          if (cnt >= z_cap) return 18446744073709551615ULL;
          z_out[cnt].z_val = z1; z_out[cnt].surf_id = sid; cnt = cnt + 1ULL;
        }
      }
    }
    k = k + 1ULL;
  }
  return cnt;
}

/* 29. [EXPORT] Autonomously solve, sort, & dedup z-roots for one 2D base cell sample. */
u64 brep_vkcad3d_solve_z_stack_autonomous(const BrepVkabSolidDesc *sol_a,
                                          const BrepVkabSolidDesc *sol_b,
                                          const BrepVkcad3dBaseSample2D *samp,
                                          BrepVkcad3dZRoot *z_out, u64 z_cap,
                                          u64 *out_n_roots) {
  if ((u64)sol_a == 0ULL || (u64)sol_b == 0ULL || (u64)samp == 0ULL ||
      (u64)out_n_roots == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)sol_a->surfs == 0ULL || (u64)sol_a->nodes == 0ULL ||
      (u64)sol_b->surfs == 0ULL || (u64)sol_b->nodes == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (z_cap > 0ULL && (u64)z_out == 0ULL) return BREP_ERR_DEGENERATE;
  if (sol_a->n_surfs == 0ULL || sol_a->n_surfs > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      sol_b->n_surfs == 0ULL || sol_b->n_surfs > BREP_VKCAD3D_MAX_SURFS_PROJ ||
      sol_a->n_nodes == 0ULL || sol_a->n_nodes > BREP_VKAB_MAX_NODES ||
      sol_b->n_nodes == 0ULL || sol_b->n_nodes > BREP_VKAB_MAX_NODES) {
    return BREP_ERR_DEGENERATE;
  }
  if (samp->q != 2ULL || ((u64)samp->sx_q + 32768ULL) > 65536ULL ||
      ((u64)samp->sy_q + 32768ULL) > 65536ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (samp->dim2 < 2ULL) {
    *out_n_roots = 0ULL;
    return BREP_OK;
  }
  u64 c1 = brep_vkcad3d_collect_cell_z(sol_a, samp->sx_q, samp->sy_q, z_out, z_cap, 0ULL);
  if (c1 == 18446744073709551614ULL) return BREP_ERR_DEGENERATE;
  if (c1 == 18446744073709551615ULL) return BREP_ERR_CAPACITY;
  u64 tot = brep_vkcad3d_collect_cell_z(sol_b, samp->sx_q, samp->sy_q, z_out, z_cap, c1);
  if (tot == 18446744073709551614ULL) return BREP_ERR_DEGENERATE;
  if (tot == 18446744073709551615ULL) return BREP_ERR_CAPACITY;
  if (tot == 0ULL) {
    *out_n_roots = 0ULL;
    return BREP_OK;
  }
  u64 i = 1ULL;
  while (i < tot) {
    u64 j = i;
    while (j > 0ULL) {
      if (z_out[j - 1ULL].z_val > z_out[j].z_val) {
        i64 tz = z_out[j - 1ULL].z_val; u64 ts = z_out[j - 1ULL].surf_id;
        z_out[j - 1ULL].z_val = z_out[j].z_val; z_out[j - 1ULL].surf_id = z_out[j].surf_id;
        z_out[j].z_val = tz; z_out[j].surf_id = ts;
        j = j - 1ULL;
      } else {
        j = 0ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 w = 1ULL;
  i = 1ULL;
  while (i < tot) {
    if (z_out[w - 1ULL].z_val != z_out[i].z_val) {
      z_out[w].z_val = z_out[i].z_val;
      z_out[w].surf_id = z_out[i].surf_id;
      w = w + 1ULL;
    }
    i = i + 1ULL;
  }
  if (w > BREP_VKCAD3D_MAX_ZROOTS) return BREP_ERR_CAPACITY;
  *out_n_roots = w;
  return BREP_OK;
}

/* 30. [EXPORT] Top-level 1-arg Self-Contained Autonomous Verified 3D Collins CAD Pipeline. */
u64 brep_vkcad3d_build_autonomous(BrepVkcad3dAutoCtx *actx) {
  if ((u64)actx == 0ULL) return BREP_ERR_DEGENERATE;
  BrepVkcad3dPipelineCtx *ctx = actx->pipe_ctx;
  if ((u64)ctx == 0ULL) return BREP_ERR_DEGENERATE;
  if (ctx->flags != BREP_VKCAD3D_CTX_ACTIVE || ctx->op > 2ULL) return BREP_ERR_CERT_FAIL;
  if ((u64)ctx->lift_ctx == 0ULL || (u64)ctx->as_out == 0ULL ||
      (u64)ctx->reg_in == 0ULL || (u64)ctx->reg_out == 0ULL ||
      (u64)ctx->samples_buf == 0ULL || (u64)ctx->ev_buf == 0ULL ||
      (u64)actx->fibers_buf == 0ULL || (u64)actx->y_pool == 0ULL ||
      (u64)actx->z_stacks_buf == 0ULL || (u64)actx->z_pool == 0ULL ||
      (u64)actx->x_ints_buf == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  BrepVkcad3dLiftCtx *lctx = ctx->lift_ctx;
  if ((u64)lctx->base == 0ULL || (u64)lctx->solid_a == 0ULL || (u64)lctx->solid_b == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 rc0 = brep_vkcad3d_collect_x_events(lctx->solid_a, lctx->solid_b,
                                          ctx->extra_ev, ctx->n_extra_ev, ctx->ev_buf);
  if (rc0 != BREP_OK) return rc0;
  u64 rc1 = brep_vkcad3d_sort_dedup_events(ctx->ev_buf);
  if (rc1 != BREP_OK) return rc1;
  u64 rc2 = brep_vkcad3d_build_autonomous_fibers(lctx->solid_a, lctx->solid_b,
                                                 ctx->ev_buf, actx, &ctx->n_fibers);
  if (rc2 != BREP_OK) return rc2;
  ctx->fibers = actx->fibers_buf;
  u64 rc3 = brep_vkcad3d_build_base_2d(actx->fibers_buf, ctx->n_fibers, lctx->base,
                                       ctx->samples_buf, ctx->base_cap, &ctx->n_base_out);
  if (rc3 != BREP_OK) return rc3;
  u64 nb = ctx->n_base_out;
  if (nb > actx->z_stacks_cap) return BREP_ERR_CAPACITY;
  lctx->samples = ctx->samples_buf;
  lctx->n_base = nb;
  lctx->z_stacks = actx->z_stacks_buf;
  BrepVkcad3dZStackIn *zs = actx->z_stacks_buf;
  BrepVkcad3dZRoot *zp = actx->z_pool;
  u64 zcap = actx->z_pool_cap;
  u64 zused = 0ULL;
  u64 cur_cells = 0ULL;
  u64 b = 0ULL;
  while (b < nb) {
    u64 rcz = brep_vkcad3d_solve_z_stack_autonomous(lctx->solid_a, lctx->solid_b,
                                                    &ctx->samples_buf[b],
                                                    &zp[zused], zcap - zused, &zs[b].n_roots);
    if (rcz != BREP_OK) return rcz;
    zs[b].roots = &zp[zused];
    zused = zused + zs[b].n_roots;
    u64 rcl = brep_vkcad3d_lift_one_stack(lctx, b, cur_cells);
    if (rcl != BREP_OK) return rcl;
    cur_cells = cur_cells + lctx->last_stack_len;
    b = b + 1ULL;
  }
  actx->z_pool_used = zused;
  ctx->n_cells_out = cur_cells;
  u64 rc4 = brep_vkcad3d_build_adjs_and_sheets(lctx->base, nb, lctx->cells3, cur_cells,
                                               ctx->as_out);
  if (rc4 != BREP_OK) return rc4;
  ctx->reg_in->adjs = ctx->as_out->adjs;
  ctx->reg_in->n_adjs = ctx->as_out->n_adjs;
  ctx->reg_in->sheets = ctx->as_out->sheets;
  ctx->reg_in->n_sheets = ctx->as_out->n_sheets;
  ctx->reg_in->op = ctx->op;
  u64 rc5 = brep_vkcad3d_regularize_and_extract(lctx->base, nb, lctx->cells3, cur_cells,
                                                ctx->reg_in, ctx->reg_out);
  if (rc5 != BREP_OK) return rc5;
  return brep_vkcad3d_verify_pinch_and_stars(lctx->cells3, cur_cells, ctx->reg_in, ctx->reg_out);
}
"

def brepVKernelCad3DMod : Module :=
  { fns := brepVKernelCad3D_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelCad3D
