/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.ShellOffsetHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.ShellOffsetHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Pure-GPR Verified Thin-Wall Shelling, 3D Analytic Offset, 2D Wire Offset, & Face Drafting
  (`BRep/Src/ShellOffset.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 5` GPR args/fn Extended C0 kernel (`19` functions = `6` exported public API + `13` helpers):
* Export 1: `brep_shoff_offset_analytic_surf`
* Export 2: `brep_shoff_offset_csg_solid`
* Export 3: `brep_shoff_offset_2d_wire_miter`
* Export 4: `brep_shoff_shell_box_wall_cavities`
* Export 5: `brep_shoff_draft_plane_face`
* Export 6: `brep_shoff_draft_cyl_to_cone`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.ShellOffset

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

brep_c0! brepShellOffset "
#include \"brep_shoff_types.h\"

/* ============================================================================
 * Internal Pure-GPR Arithmetic & Validation Helpers (1..8)
 * ============================================================================ */

/* 1. Exact Euclidean GCD on u64. */
u64 brep_shoff_gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 q = a / b;
    u64 r = a - q * b;
    a = b;
    b = r;
  }
  return a;
}

/* 2. Exact Euclidean GCD of u64 a and |b| for |b| < 2^62. */
u64 brep_shoff_gcd_abs(u64 a, i64 b) {
  u64 ab = (u64)b;
  if (b < 0LL) ab = 0ULL - ab;
  return brep_shoff_gcd_u64(a, ab);
}

/* 3. Exact integer square root floor(sqrt(n)) for n < 2^32. */
u64 brep_shoff_isqrt_u64(u64 n) {
  if (n == 0ULL) return 0ULL;
  u64 lo = 0ULL;
  u64 hi = 65536ULL;
  while (lo + 1ULL < hi) {
    u64 mid = (lo + hi) >> 1ULL;
    if (mid * mid <= n) { lo = mid; } else { hi = mid; }
  }
  return lo;
}

/* 4. Exact signed magnitude division by positive u64 d (|v| < 2^62, d >= 1). */
i64 brep_shoff_sdiv_pos(i64 v, u64 d) {
  u64 av = (u64)v;
  if (v < 0LL) av = 0ULL - av;
  u64 q = av / d;
  if (v < 0LL) return 0LL - (i64)q;
  return (i64)q;
}

/* 5. Exact unsigned 64x64 high word floor((ua * ub) / 2^64). */
u64 brep_shoff_umul64_hi(u64 ua, u64 ub) {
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

/* 6. Exact signed 64x64 high word floor((a * b) / 2^64) (Hacker's Delight). */
i64 brep_shoff_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_shoff_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 7. Self-contained VkabSurfValid validator. */
u64 brep_shoff_check_surf(const BrepVkabSurf *s) {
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

/* 8. Self-contained ShoffDraftSpecValid validator. */
u64 brep_shoff_check_draft_spec(const BrepShoffDraftSpec *dr) {
  if ((u64)dr == 0ULL) return BREP_ERR_DEGENERATE;
  i64 px = dr->part_x; i64 py = dr->part_y; i64 pz = dr->part_z;
  i64 dx = dr->pull_x; i64 dy = dr->pull_y; i64 dz = dr->pull_z;
  u64 ps = dr->pull_s;
  i64 dn = dr->d_num; i64 dd = dr->d_den;
  if (((u64)px + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)py + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)pz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)dx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)dy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)dz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (ps == 0ULL || ps > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  i64 psi = (i64)ps;
  if (dx * dx + dy * dy + dz * dz != psi * psi) return BREP_ERR_DEGENERATE;
  if (((u64)dn + BREP_SHOFF_DRAFT_BOUND) > BREP_SHOFF_DRAFT_SPAN) return BREP_ERR_DEGENERATE;
  if (dn == 0LL) return BREP_ERR_DEGENERATE;
  if (dd < 1LL || dd > (i64)BREP_SHOFF_DRAFT_BOUND) return BREP_ERR_DEGENERATE;
  return BREP_OK;
}

/* ============================================================================
 * Export 1: Exact 3D Analytic Surface Constant-Distance Offset
 * ============================================================================ */

/* 9. [EXPORT 1] Exact constant-distance t = t_num / t_den offset across all 5 surface kinds. */
u64 brep_shoff_offset_analytic_surf(const BrepVkabSurf *in_s, i64 t_num, u64 t_den,
                                    BrepVkabSurf *out_s) {
  if ((u64)in_s == 0ULL || (u64)out_s == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_shoff_check_surf(in_s) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (((u64)t_num + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (t_den == 0ULL || t_den > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  u64 kind = (u64)in_s->kind;
  u64 sc = in_s->frame_scale;
  i64 ocx = in_s->cx; i64 ocy = in_s->cy; i64 ocz = in_s->cz;
  i64 or1 = in_s->r1; i64 or2 = in_s->r2;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    u64 den = t_den * sc;
    i64 deni = (i64)den;
    i64 nx = t_num * in_s->wx;
    i64 ny = t_num * in_s->wy;
    i64 nz = t_num * in_s->wz;
    i64 dx = brep_shoff_sdiv_pos(nx, den); if (dx * deni != nx) return BREP_ERR_DEGENERATE;
    i64 dy = brep_shoff_sdiv_pos(ny, den); if (dy * deni != ny) return BREP_ERR_DEGENERATE;
    i64 dz = brep_shoff_sdiv_pos(nz, den); if (dz * deni != nz) return BREP_ERR_DEGENERATE;
    ocx = ocx + dx; ocy = ocy + dy; ocz = ocz + dz;
    if (((u64)ocx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)ocy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)ocz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER || kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 dt = brep_shoff_sdiv_pos(t_num, t_den);
    if (dt * (i64)t_den != t_num) return BREP_ERR_DEGENERATE;
    or1 = or1 + dt;
    if (or1 <= 0LL || or1 > (i64)BREP_VKAB_COORD_BOUND) return BREP_ERR_DEGENERATE;
  } else if (kind == (u64)BREP_VKAB_SURF_TORUS) {
    i64 dt = brep_shoff_sdiv_pos(t_num, t_den);
    if (dt * (i64)t_den != t_num) return BREP_ERR_DEGENERATE;
    or2 = or2 + dt;
    if (or2 <= 0LL || or2 >= or1) return BREP_ERR_DEGENERATE;
  } else {
    u64 ur1 = (u64)or1;
    u64 ur2 = (u64)or2;
    u64 h2 = ur1 * ur1 + ur2 * ur2;
    u64 h = brep_shoff_isqrt_u64(h2);
    if (h == 0ULL || h * h != h2) return BREP_ERR_DEGENERATE;
    u64 den = t_den * ur1 * sc;
    i64 deni = (i64)den;
    i64 num = 0LL - t_num * (i64)h;
    i64 nx = num * in_s->wx;
    i64 ny = num * in_s->wy;
    i64 nz = num * in_s->wz;
    i64 dx = brep_shoff_sdiv_pos(nx, den); if (dx * deni != nx) return BREP_ERR_DEGENERATE;
    i64 dy = brep_shoff_sdiv_pos(ny, den); if (dy * deni != ny) return BREP_ERR_DEGENERATE;
    i64 dz = brep_shoff_sdiv_pos(nz, den); if (dz * deni != nz) return BREP_ERR_DEGENERATE;
    ocx = ocx + dx; ocy = ocy + dy; ocz = ocz + dz;
    if (((u64)ocx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)ocy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)ocz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  }
  out_s->surf_id = in_s->surf_id;
  out_s->kind = in_s->kind;
  out_s->frame_scale = sc;
  out_s->cx = ocx; out_s->cy = ocy; out_s->cz = ocz;
  out_s->ux = in_s->ux; out_s->uy = in_s->uy; out_s->uz = in_s->uz;
  out_s->vx = in_s->vx; out_s->vy = in_s->vy; out_s->vz = in_s->vz;
  out_s->wx = in_s->wx; out_s->wy = in_s->wy; out_s->wz = in_s->wz;
  out_s->r1 = or1; out_s->r2 = or2;
  return BREP_OK;
}

/* ============================================================================
 * Export 2: Exact Bottom-Up CSG Solid DAG Offset
 * ============================================================================ */

/* 10. Validate & copy/adjust all CSG DAG nodes (including finite axial slabs). */
u64 brep_shoff_offset_csg_nodes(const BrepVkabSolidDesc *in_sol, i64 t_num, u64 t_den,
                                const BrepShoffCsgOut *out) {
  u64 ns = in_sol->n_surfs;
  u64 nn = in_sol->n_nodes;
  u64 j = 0ULL;
  while (j < nn) {
    const BrepVkabCsgNode *nd = &in_sol->nodes[j];
    u64 op = nd->op;
    u64 li = nd->left_idx;
    u64 ri = nd->right_idx;
    u64 hs = nd->has_slab;
    i64 zlo = nd->z_lo;
    i64 zhi = nd->z_hi;
    if (op == BREP_VKAB_CSG_LEAF) {
      if (li >= ns || ri > 1ULL || hs > 1ULL) return BREP_ERR_DEGENERATE;
      if (hs == 1ULL) {
        if (((u64)zlo + BREP_SHOFF_SLAB_BOUND) > BREP_SHOFF_SLAB_SPAN) return BREP_ERR_DEGENERATE;
        if (((u64)zhi + BREP_SHOFF_SLAB_BOUND) > BREP_SHOFF_SLAB_SPAN) return BREP_ERR_DEGENERATE;
        if (zlo >= zhi) return BREP_ERR_DEGENERATE;
        const BrepVkabSurf *s_in = &in_sol->surfs[li];
        const BrepVkabSurf *s_out = &out->surfs[li];
        i64 num_sc = t_num * (i64)s_in->frame_scale;
        i64 dt_sc = brep_shoff_sdiv_pos(num_sc, t_den);
        if (dt_sc * (i64)t_den != num_sc) return BREP_ERR_DEGENERATE;
        i64 eff_dt = (ri == 0ULL) ? dt_sc : (0LL - dt_sc);
        i64 shift_lz = (s_out->cx - s_in->cx) * s_in->wx +
                       (s_out->cy - s_in->cy) * s_in->wy +
                       (s_out->cz - s_in->cz) * s_in->wz;
        zlo = zlo - eff_dt - shift_lz;
        zhi = zhi + eff_dt - shift_lz;
        if (((u64)zlo + BREP_SHOFF_SLAB_BOUND) > BREP_SHOFF_SLAB_SPAN) return BREP_ERR_DEGENERATE;
        if (((u64)zhi + BREP_SHOFF_SLAB_BOUND) > BREP_SHOFF_SLAB_SPAN) return BREP_ERR_DEGENERATE;
        if (zlo >= zhi) return BREP_ERR_DEGENERATE;
      }
    } else if (op == BREP_VKAB_CSG_UNION || op == BREP_VKAB_CSG_INTER ||
               op == BREP_VKAB_CSG_DIFF) {
      if (li >= j || ri >= j) return BREP_ERR_DEGENERATE;
    } else if (op == BREP_VKAB_CSG_COMP) {
      if (li >= j) return BREP_ERR_DEGENERATE;
    } else {
      return BREP_ERR_DEGENERATE;
    }
    BrepVkabCsgNode *ond = &out->nodes[j];
    ond->op = op;
    ond->left_idx = li;
    ond->right_idx = ri;
    ond->has_slab = hs;
    ond->z_lo = zlo;
    ond->z_hi = zhi;
    ond->pad0 = 0ULL;
    ond->pad1 = 0ULL;
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 11. [EXPORT 2] Offset every surface leaf and slab in a valid BrepVkabSolidDesc CSG DAG. */
u64 brep_shoff_offset_csg_solid(const BrepVkabSolidDesc *in_sol, i64 t_num, u64 t_den,
                                const BrepShoffCsgOut *out) {
  if ((u64)in_sol == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)in_sol->surfs == 0ULL || (u64)in_sol->nodes == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->surfs == 0ULL || (u64)out->nodes == 0ULL || (u64)out->out_sol == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)t_num + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (t_den == 0ULL || t_den > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  u64 ns = in_sol->n_surfs;
  u64 nn = in_sol->n_nodes;
  if (ns == 0ULL || ns > BREP_VKAB_MAX_COUNT) return BREP_ERR_DEGENERATE;
  if (nn == 0ULL || nn > BREP_VKAB_MAX_NODES) return BREP_ERR_DEGENERATE;
  if (ns > out->surfs_cap || nn > out->nodes_cap) return BREP_ERR_CAPACITY;
  u64 i = 0ULL;
  while (i < ns) {
    u64 rc = brep_shoff_offset_analytic_surf(&in_sol->surfs[i], t_num, t_den, &out->surfs[i]);
    if (rc != BREP_OK) return rc;
    i = i + 1ULL;
  }
  u64 nrc = brep_shoff_offset_csg_nodes(in_sol, t_num, t_den, out);
  if (nrc != BREP_OK) return nrc;
  out->out_sol->surfs = out->surfs;
  out->out_sol->n_surfs = ns;
  out->out_sol->nodes = out->nodes;
  out->out_sol->n_nodes = nn;
  return BREP_OK;
}

/* ============================================================================
 * Export 3: Exact 2D Closed Polygon & Line+Arc Miter Offset
 * ============================================================================ */

/* 12. Validate 2D CCW wire input, edge normals, optional arc radii, & positive input area. */
u64 brep_shoff_wire_check_in(const BrepShoffWireSeg2D *segs, u64 n_segs, i64 t_num, u64 t_den) {
  if (n_segs < 3ULL || n_segs > BREP_SHOFF_MAX_WIRE_SEGS) return BREP_ERR_DEGENERATE;
  if (((u64)t_num + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (t_den == 0ULL || t_den > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  i64 area2 = 0LL;
  u64 i = 0ULL;
  while (i < n_segs) {
    u64 j = (i + 1ULL < n_segs) ? (i + 1ULL) : 0ULL;
    const BrepShoffWireSeg2D *si = &segs[i];
    const BrepShoffWireSeg2D *sj = &segs[j];
    i64 vx = si->vx; i64 vy = si->vy;
    i64 nx = si->nx; i64 ny = si->ny;
    u64 ns = si->n_scale;
    i64 ar = si->arc_r;
    if (((u64)vx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)vy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)nx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
    if (((u64)ny + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
    if (ns == 0ULL || ns > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
    i64 nsi = (i64)ns;
    if (nx * nx + ny * ny != nsi * nsi) return BREP_ERR_DEGENERATE;
    i64 vxj = sj->vx; i64 vyj = sj->vy;
    if (((u64)vxj + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)vyj + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
    i64 dx = vxj - vx; i64 dy = vyj - vy;
    if (dx * nx + dy * ny != 0LL) return BREP_ERR_DEGENERATE;
    if (nx * dy - ny * dx <= 0LL) return BREP_ERR_DEGENERATE;
    if (ar < 0LL || ar > (i64)BREP_VKAB_COORD_BOUND) return BREP_ERR_DEGENERATE;
    if (ar > 0LL) {
      i64 dt = brep_shoff_sdiv_pos(t_num, t_den);
      if (dt * (i64)t_den != t_num) return BREP_ERR_DEGENERATE;
      i64 nar = ar + dt;
      if (nar <= 0LL || nar > (i64)BREP_VKAB_COORD_BOUND) return BREP_ERR_DEGENERATE;
    }
    area2 = area2 + (vx * vyj - vxj * vy);
    i = i + 1ULL;
  }
  if (area2 <= 0LL) return BREP_ERR_DEGENERATE;
  return BREP_OK;
}

/* 13. Pass 1: Solve exact Cramer miter intersections, check miter bound, return common LCM L. */
u64 brep_shoff_wire_pass1(const BrepShoffWireSeg2D *segs, u64 n_segs, i64 t_num, u64 t_den,
                          BrepShoffWireOutPt *pts) {
  u64 common_l = 1ULL;
  u64 i = 0ULL;
  while (i < n_segs) {
    u64 prev = (i == 0ULL) ? (n_segs - 1ULL) : (i - 1ULL);
    const BrepShoffWireSeg2D *sp = &segs[prev];
    const BrepShoffWireSeg2D *sc = &segs[i];
    i64 d = sp->nx * sc->ny - sp->ny * sc->nx;
    if (d == 0LL) return 0ULL;
    i64 rp = (i64)t_den * (sp->nx * sp->vx + sp->ny * sp->vy) + (i64)sp->n_scale * t_num;
    i64 rc = (i64)t_den * (sc->nx * sc->vx + sc->ny * sc->vy) + (i64)sc->n_scale * t_num;
    i64 nx = rp * sc->ny - sp->ny * rc;
    i64 ny = sp->nx * rc - rp * sc->nx;
    u64 abs_d = (u64)d;
    if (d < 0LL) {
      abs_d = 0ULL - abs_d;
      nx = 0LL - nx;
      ny = 0LL - ny;
    }
    u64 qi = abs_d * t_den;
    u64 g = brep_shoff_gcd_abs(brep_shoff_gcd_abs(qi, nx), ny);
    i64 rx = brep_shoff_sdiv_pos(nx, g);
    i64 ry = brep_shoff_sdiv_pos(ny, g);
    u64 rq = qi / g;
    i64 lim = BREP_SHOFF_MITER_BOUND * (i64)rq;
    if (rx < (0LL - lim) || rx > lim || ry < (0LL - lim) || ry > lim) return 0ULL;
    u64 gl = brep_shoff_gcd_u64(common_l, rq);
    u64 qdiv = rq / gl;
    if (common_l > BREP_SHOFF_MAX_COMMON_DEN / qdiv) return 0ULL;
    common_l = common_l * qdiv;
    i64 orad = 0LL;
    if (sc->arc_r > 0LL) {
      orad = sc->arc_r + brep_shoff_sdiv_pos(t_num, t_den);
    }
    BrepShoffWireOutPt *op = &pts[i];
    op->x_num = rx;
    op->y_num = ry;
    op->den = rq;
    op->arc_r = orad;
    i = i + 1ULL;
  }
  return common_l;
}

/* 14. Pass 2: Rescale to common_l, verify strict edge non-inversion & 128-bit positive area. */
u64 brep_shoff_wire_pass2(const BrepShoffWireSeg2D *segs, u64 n_segs, u64 common_l,
                          BrepShoffWireOut *out) {
  BrepShoffWireOutPt *pts = out->pts;
  u64 i = 0ULL;
  while (i < n_segs) {
    BrepShoffWireOutPt *op = &pts[i];
    u64 mul = common_l / op->den;
    op->x_num = op->x_num * (i64)mul;
    op->y_num = op->y_num * (i64)mul;
    op->den = common_l;
    i = i + 1ULL;
  }
  u64 alo = 0ULL;
  i64 ahi = 0LL;
  i = 0ULL;
  while (i < n_segs) {
    u64 j = (i + 1ULL < n_segs) ? (i + 1ULL) : 0ULL;
    i64 dx = segs[j].vx - segs[i].vx;
    i64 dy = segs[j].vy - segs[i].vy;
    i64 xi = pts[i].x_num; i64 yi = pts[i].y_num;
    i64 xj = pts[j].x_num; i64 yj = pts[j].y_num;
    i64 odx = xj - xi; i64 ody = yj - yi;
    if (odx * dx + ody * dy <= 0LL) return BREP_ERR_DEGENERATE;
    i64 p1 = xi * yj;
    i64 h1 = brep_shoff_mul128_hi(xi, yj);
    u64 nlo = alo + (u64)p1;
    i64 carry = (nlo < alo) ? 1LL : 0LL;
    alo = nlo;
    ahi = ahi + h1 + carry;
    i64 p2 = xj * yi;
    i64 h2 = brep_shoff_mul128_hi(xj, yi);
    i64 borrow = (alo < (u64)p2) ? 1LL : 0LL;
    alo = alo - (u64)p2;
    ahi = ahi - h2 - borrow;
    i = i + 1ULL;
  }
  if (ahi < 0LL || (ahi == 0LL && alo == 0ULL)) return BREP_ERR_DEGENERATE;
  out->n_pts = n_segs;
  out->common_den = common_l;
  out->area2_lo = alo;
  out->area2_hi = ahi;
  return BREP_OK;
}

/* 15. [EXPORT 3] Exact 2D closed CCW polygon & line+arc contour miter offset. */
u64 brep_shoff_offset_2d_wire_miter(const BrepShoffWireSeg2D *segs, u64 n_segs,
                                    i64 t_num, u64 t_den, BrepShoffWireOut *out) {
  if ((u64)segs == 0ULL || (u64)out == 0ULL || (u64)out->pts == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 chk = brep_shoff_wire_check_in(segs, n_segs, t_num, t_den);
  if (chk != BREP_OK) return chk;
  if (n_segs > out->pts_cap) return BREP_ERR_CAPACITY;
  u64 common_l = brep_shoff_wire_pass1(segs, n_segs, t_num, t_den, out->pts);
  if (common_l == 0ULL) return BREP_ERR_DEGENERATE;
  return brep_shoff_wire_pass2(segs, n_segs, common_l, out);
}

/* ============================================================================
 * Export 4: Verified Constant-Thickness Thin-Wall Box Shelling
 * ============================================================================ */

/* 16. [EXPORT 4] Verified constant-thickness open-top/tube/closed hollow box shell generator. */
u64 brep_shoff_shell_box_wall_cavities(const BrepShoffBoxShellIn *inp,
                                       BrepShoffBoxShellOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  i64 x0 = inp->xmin; i64 x1 = inp->xmax;
  i64 y0 = inp->ymin; i64 y1 = inp->ymax;
  i64 z0 = inp->zmin; i64 z1 = inp->zmax;
  i64 wt = inp->wall_t;
  u64 om = inp->open_mask;
  i64 lh = inp->lip_h;
  i64 lw = inp->lip_w;
  if (((u64)x0 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)x1 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)y0 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)y1 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)z0 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)z1 + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (x0 >= x1 || y0 >= y1 || z0 >= z1) return BREP_ERR_DEGENERATE;
  if (wt <= 0LL || wt > (i64)BREP_VKAB_COORD_BOUND) return BREP_ERR_DEGENERATE;
  i64 dx = x1 - x0; i64 dy = y1 - y0; i64 dz = z1 - z0;
  i64 wt2 = wt + wt;
  if (wt2 >= dx || wt2 >= dy || wt2 >= dz) return BREP_ERR_DEGENERATE;
  if (om >= 64ULL) return BREP_ERR_DEGENERATE;
  u64 k = (om & 1ULL) + ((om >> 1ULL) & 1ULL) + ((om >> 2ULL) & 1ULL) +
          ((om >> 3ULL) & 1ULL) + ((om >> 4ULL) & 1ULL) + ((om >> 5ULL) & 1ULL);
  if (k > 2ULL) return BREP_ERR_DEGENERATE;
  if (lh < 0LL || lw < 0LL) return BREP_ERR_DEGENERATE;
  if (lh == 0LL && lw != 0LL) return BREP_ERR_DEGENERATE;
  if (lh > 0LL) {
    if (om != 32ULL) return BREP_ERR_DEGENERATE;
    if (lh >= dz - wt) return BREP_ERR_DEGENERATE;
    if (lw <= 0LL || lw >= wt) return BREP_ERR_DEGENERATE;
  }
  i64 ix0 = ((om & 1ULL) != 0ULL) ? x0 : (x0 + wt);
  i64 ix1 = (((om >> 1ULL) & 1ULL) != 0ULL) ? x1 : (x1 - wt);
  i64 iy0 = (((om >> 2ULL) & 1ULL) != 0ULL) ? y0 : (y0 + wt);
  i64 iy1 = (((om >> 3ULL) & 1ULL) != 0ULL) ? y1 : (y1 - wt);
  i64 iz0 = (((om >> 4ULL) & 1ULL) != 0ULL) ? z0 : (z0 + wt);
  i64 iz1 = (((om >> 5ULL) & 1ULL) != 0ULL) ? z1 : (z1 - wt);
  i64 lx0 = (lh > 0LL) ? (ix0 - lw) : ix0;
  i64 lx1 = (lh > 0LL) ? (ix1 + lw) : ix1;
  i64 ly0 = (lh > 0LL) ? (iy0 - lw) : iy0;
  i64 ly1 = (lh > 0LL) ? (iy1 + lw) : iy1;
  i64 lz0 = (lh > 0LL) ? (z1 - lh) : iz1;
  i64 lz1 = (lh > 0LL) ? z1 : iz1;
  u64 vo = (u64)dx * (u64)dy * (u64)dz;
  u64 idx = (u64)(ix1 - ix0);
  u64 idy = (u64)(iy1 - iy0);
  u64 idz = (u64)(iz1 - iz0);
  u64 vm = idx * idy * idz;
  u64 vl = 0ULL;
  if (lh > 0LL) {
    u64 ldx = (u64)(lx1 - lx0);
    u64 ldy = (u64)(ly1 - ly0);
    vl = (ldx * ldy - idx * idy) * (u64)lh;
  }
  u64 vi = vm + vl;
  out->in_xmin = ix0; out->in_xmax = ix1;
  out->in_ymin = iy0; out->in_ymax = iy1;
  out->in_zmin = iz0; out->in_zmax = iz1;
  out->lip_xmin = lx0; out->lip_xmax = lx1;
  out->lip_ymin = ly0; out->lip_ymax = ly1;
  out->lip_zmin = lz0; out->lip_zmax = lz1;
  out->vol_outer = vo;
  out->vol_inner = vi;
  out->vol_shell = vo - vi;
  out->min_wall_clr = (u64)(wt - lw);
  return BREP_OK;
}

/* ============================================================================
 * Exports 5 & 6: Parting-Plane Planar & Cylindrical Boss/Hole Face Drafting
 * ============================================================================ */

/* 17. Helper: compute & store reduced right-handed drafted plane frame (U', V', W', fs'). */
u64 brep_shoff_draft_plane_frame(const BrepVkabSurf *in_plane, const BrepShoffDraftSpec *dr,
                                 u64 h, BrepVkabSurf *out_plane) {
  i64 sc = (i64)in_plane->frame_scale;
  i64 ps = (i64)dr->pull_s;
  i64 hi = (i64)h;
  i64 dn = dr->d_num;
  i64 dd = dr->d_den;
  i64 ux = hi * (dr->pull_y * in_plane->wz - dr->pull_z * in_plane->wy);
  i64 uy = hi * (dr->pull_z * in_plane->wx - dr->pull_x * in_plane->wz);
  i64 uz = hi * (dr->pull_x * in_plane->wy - dr->pull_y * in_plane->wx);
  i64 vx = dd * sc * dr->pull_x - dn * ps * in_plane->wx;
  i64 vy = dd * sc * dr->pull_y - dn * ps * in_plane->wy;
  i64 vz = dd * sc * dr->pull_z - dn * ps * in_plane->wz;
  i64 wx = dn * sc * dr->pull_x + dd * ps * in_plane->wx;
  i64 wy = dn * sc * dr->pull_y + dd * ps * in_plane->wy;
  i64 wz = dn * sc * dr->pull_z + dd * ps * in_plane->wz;
  u64 sraw = h * dr->pull_s * in_plane->frame_scale;
  u64 g = brep_shoff_gcd_abs(sraw, ux);
  g = brep_shoff_gcd_abs(g, uy);
  g = brep_shoff_gcd_abs(g, uz);
  g = brep_shoff_gcd_abs(g, vx);
  g = brep_shoff_gcd_abs(g, vy);
  g = brep_shoff_gcd_abs(g, vz);
  g = brep_shoff_gcd_abs(g, wx);
  g = brep_shoff_gcd_abs(g, wy);
  g = brep_shoff_gcd_abs(g, wz);
  u64 fs = sraw / g;
  if (fs == 0ULL || fs > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  out_plane->frame_scale = fs;
  out_plane->ux = brep_shoff_sdiv_pos(ux, g);
  out_plane->uy = brep_shoff_sdiv_pos(uy, g);
  out_plane->uz = brep_shoff_sdiv_pos(uz, g);
  out_plane->vx = brep_shoff_sdiv_pos(vx, g);
  out_plane->vy = brep_shoff_sdiv_pos(vy, g);
  out_plane->vz = brep_shoff_sdiv_pos(vz, g);
  out_plane->wx = brep_shoff_sdiv_pos(wx, g);
  out_plane->wy = brep_shoff_sdiv_pos(wy, g);
  out_plane->wz = brep_shoff_sdiv_pos(wz, g);
  return BREP_OK;
}

/* 18. [EXPORT 5] Verified parting-plane planar face drafting (Plane -> oblique Plane). */
u64 brep_shoff_draft_plane_face(const BrepVkabSurf *in_plane, const BrepShoffDraftSpec *dr,
                                BrepVkabSurf *out_plane) {
  if ((u64)in_plane == 0ULL || (u64)dr == 0ULL || (u64)out_plane == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_shoff_check_surf(in_plane) != BREP_OK) return BREP_ERR_DEGENERATE;
  if ((u64)in_plane->kind != (u64)BREP_VKAB_SURF_PLANE) return BREP_ERR_DEGENERATE;
  if (brep_shoff_check_draft_spec(dr) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (in_plane->wx * dr->pull_x + in_plane->wy * dr->pull_y + in_plane->wz * dr->pull_z != 0LL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 h2 = (u64)(dr->d_num * dr->d_num + dr->d_den * dr->d_den);
  u64 h = brep_shoff_isqrt_u64(h2);
  if (h == 0ULL || h > BREP_VKAB_FRAME_SCALE_MAX || h * h != h2) return BREP_ERR_DEGENERATE;
  u64 ps2 = dr->pull_s * dr->pull_s;
  i64 ps2i = (i64)ps2;
  i64 proj = (in_plane->cx - dr->part_x) * dr->pull_x +
             (in_plane->cy - dr->part_y) * dr->pull_y +
             (in_plane->cz - dr->part_z) * dr->pull_z;
  i64 qx = brep_shoff_sdiv_pos(proj * dr->pull_x, ps2);
  if (qx * ps2i != proj * dr->pull_x) return BREP_ERR_DEGENERATE;
  i64 qy = brep_shoff_sdiv_pos(proj * dr->pull_y, ps2);
  if (qy * ps2i != proj * dr->pull_y) return BREP_ERR_DEGENERATE;
  i64 qz = brep_shoff_sdiv_pos(proj * dr->pull_z, ps2);
  if (qz * ps2i != proj * dr->pull_z) return BREP_ERR_DEGENERATE;
  i64 hx = in_plane->cx - qx;
  i64 hy = in_plane->cy - qy;
  i64 hz = in_plane->cz - qz;
  if (((u64)hx + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)hy + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)hz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  u64 frc = brep_shoff_draft_plane_frame(in_plane, dr, h, out_plane);
  if (frc != BREP_OK) return frc;
  out_plane->surf_id = in_plane->surf_id;
  out_plane->kind = BREP_VKAB_SURF_PLANE;
  out_plane->cx = hx; out_plane->cy = hy; out_plane->cz = hz;
  out_plane->r1 = 0LL; out_plane->r2 = 0LL;
  return BREP_OK;
}

/* 19. [EXPORT 6] Verified cylindrical boss/hole drafting (Cylinder -> Conical Surface). */
u64 brep_shoff_draft_cyl_to_cone(const BrepVkabSurf *in_cyl, const BrepShoffDraftSpec *dr,
                                 i64 h_bot, i64 h_top, BrepShoffDraftConeOut *out) {
  if ((u64)in_cyl == 0ULL || (u64)dr == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_shoff_check_surf(in_cyl) != BREP_OK) return BREP_ERR_DEGENERATE;
  if ((u64)in_cyl->kind != (u64)BREP_VKAB_SURF_CYLINDER) return BREP_ERR_DEGENERATE;
  if (brep_shoff_check_draft_spec(dr) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 sc = in_cyl->frame_scale;
  if (in_cyl->wx * dr->pull_x + in_cyl->wy * dr->pull_y + in_cyl->wz * dr->pull_z !=
      (i64)sc * (i64)dr->pull_s) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)h_bot + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)h_top + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (h_bot >= h_top) return BREP_ERR_DEGENERATE;
  i64 r_bot = in_cyl->r1 * dr->d_den - h_bot * dr->d_num;
  i64 r_top = in_cyl->r1 * dr->d_den - h_top * dr->d_num;
  if (r_bot <= 0LL || r_top <= 0LL) return BREP_ERR_DEGENERATE;
  u64 sc2 = sc * sc;
  i64 sc2i = (i64)sc2;
  i64 proj = (in_cyl->cx - dr->part_x) * in_cyl->wx +
             (in_cyl->cy - dr->part_y) * in_cyl->wy +
             (in_cyl->cz - dr->part_z) * in_cyl->wz;
  i64 qx = brep_shoff_sdiv_pos(proj * in_cyl->wx, sc2);
  if (qx * sc2i != proj * in_cyl->wx) return BREP_ERR_DEGENERATE;
  i64 qy = brep_shoff_sdiv_pos(proj * in_cyl->wy, sc2);
  if (qy * sc2i != proj * in_cyl->wy) return BREP_ERR_DEGENERATE;
  i64 qz = brep_shoff_sdiv_pos(proj * in_cyl->wz, sc2);
  if (qz * sc2i != proj * in_cyl->wz) return BREP_ERR_DEGENERATE;
  i64 px = in_cyl->cx - qx;
  i64 py = in_cyl->cy - qy;
  i64 pz = in_cyl->cz - qz;
  if (((u64)px + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)py + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)pz + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  i64 sgn = (dr->d_num > 0LL) ? 1LL : (0LL - 1LL);
  u64 abs_dn = (dr->d_num < 0LL) ? (0ULL - (u64)dr->d_num) : (u64)dr->d_num;
  i64 num_a = sgn * in_cyl->r1 * dr->d_den;
  u64 den_a = abs_dn * sc;
  i64 den_ai = (i64)den_a;
  i64 ax = brep_shoff_sdiv_pos(num_a * in_cyl->wx, den_a);
  if (ax * den_ai != num_a * in_cyl->wx) return BREP_ERR_DEGENERATE;
  i64 ay = brep_shoff_sdiv_pos(num_a * in_cyl->wy, den_a);
  if (ay * den_ai != num_a * in_cyl->wy) return BREP_ERR_DEGENERATE;
  i64 az = brep_shoff_sdiv_pos(num_a * in_cyl->wz, den_a);
  if (az * den_ai != num_a * in_cyl->wz) return BREP_ERR_DEGENERATE;
  i64 cx_c = px + ax;
  i64 cy_c = py + ay;
  i64 cz_c = pz + az;
  if (((u64)cx_c + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy_c + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz_c + BREP_VKAB_COORD_BOUND) > BREP_VKAB_COORD_SPAN) return BREP_ERR_DEGENERATE;
  out->cone.surf_id = in_cyl->surf_id;
  out->cone.kind = BREP_VKAB_SURF_CONE;
  out->cone.frame_scale = sc;
  out->cone.cx = cx_c; out->cone.cy = cy_c; out->cone.cz = cz_c;
  out->cone.ux = in_cyl->ux; out->cone.uy = in_cyl->uy; out->cone.uz = in_cyl->uz;
  if (dr->d_num > 0LL) {
    out->cone.vx = 0LL - in_cyl->vx;
    out->cone.vy = 0LL - in_cyl->vy;
    out->cone.vz = 0LL - in_cyl->vz;
    out->cone.wx = 0LL - in_cyl->wx;
    out->cone.wy = 0LL - in_cyl->wy;
    out->cone.wz = 0LL - in_cyl->wz;
  } else {
    out->cone.vx = in_cyl->vx; out->cone.vy = in_cyl->vy; out->cone.vz = in_cyl->vz;
    out->cone.wx = in_cyl->wx; out->cone.wy = in_cyl->wy; out->cone.wz = in_cyl->wz;
  }
  out->cone.r1 = (i64)abs_dn;
  out->cone.r2 = dr->d_den;
  out->c_part_x = px; out->c_part_y = py; out->c_part_z = pz;
  out->r_bot_num = r_bot;
  out->r_top_num = r_top;
  out->r_den = (u64)dr->d_den;
  return BREP_OK;
}
"

def brepShellOffsetMod : Module :=
  { fns := brepShellOffset_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.ShellOffset
