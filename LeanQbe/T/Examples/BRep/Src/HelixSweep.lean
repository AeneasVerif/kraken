/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.HelixSweepHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HelixSweepHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Pure-GPR Verified Helical & Twist Sweeps Engine (`BRep/Src/HelixSweep.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 5` GPR args/fn Extended C0 kernel (`16` functions = `5` exported public API + `11` helpers):

* **[EXPORT 1]** `brep_hxs_check_helix_params`: exact right-handed orthonormal frame +
  pitch/radial clearance certifier
* **[EXPORT 2]** `brep_hxs_gen_helix_quarter_arc`: exact degree-3 rational helical quarter-arc
  lying identically on the cylinder of radius `R` with strictly monotonic axial advance and
  exact `C⁰`/`C¹` quarter-turn continuity
* **[EXPORT 3]** `brep_hxs_sweep_thread_patch`: exact degree-`(3, 2)` rational helical thread
  (ISO V-thread, Acme) / circular coil-spring surface patch generator + tight convex-hull AABB
* **[EXPORT 4]** `brep_hxs_twist_extrude_patch`: exact degree-`(2, 1)` rational `SO(2)`
  twist-extruded helical gear flank patch preserving exact radial distance and bottom/top caps
* **[EXPORT 5]** `brep_hxs_eval_helix_aabb_and_seams`: whole-helix multi-turn seam, axial
  monotonicity, turn-to-turn non-overlap, convex-hull, & global 3D AABB certifier.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.HelixSweep

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepHelixSweep "
#include \"brep_hxs_types.h\"

/* ============================================================================
 * Internal Pure-GPR Helpers (1..11)
 * ============================================================================ */

/* 1. Exact right-handed scaled orthonormal frame validator. */
u64 brep_hxs_check_frame(const BrepHxsFrame *f) {
  if ((u64)f == 0ULL) return BREP_ERR_DEGENERATE;
  i64 s = f->frame_scale;
  if (s < 1LL || s > 1024LL) return BREP_ERR_DEGENERATE;
  i64 ox = f->ox; i64 oy = f->oy; i64 oz = f->oz;
  i64 ux = f->ux; i64 uy = f->uy; i64 uz = f->uz;
  i64 vx = f->vx; i64 vy = f->vy; i64 vz = f->vz;
  i64 wx = f->wx; i64 wy = f->wy; i64 wz = f->wz;
  if (((u64)ox + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)oy + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)oz + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_HXS_FRAME_SCALE_MAX) > BREP_HXS_FRAME_AXIS_SPAN) return BREP_ERR_DEGENERATE;
  i64 s2 = s * s;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_ERR_DEGENERATE;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_ERR_DEGENERATE;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_ERR_DEGENERATE;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_ERR_DEGENERATE;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_ERR_DEGENERATE;
  if (wx * ux + wy * uy + wz * uz != 0LL) return BREP_ERR_DEGENERATE;
  i64 det = (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz;
  if (det != s2 * s) return BREP_ERR_DEGENERATE;
  return BREP_OK;
}

/* 2. Exact helical sweep specification validator (frame + clearances + bounds). */
u64 brep_hxs_spec_valid(const BrepHxsSpec *spec) {
  if ((u64)spec == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_hxs_check_frame(&spec->frame) != BREP_OK) return BREP_ERR_DEGENERATE;
  i64 r = spec->radius;
  i64 p = spec->pitch;
  i64 nq = spec->n_quarters;
  i64 h = spec->handedness;
  i64 rmin = spec->profile_r_min;
  i64 rmax = spec->profile_r_max;
  i64 zh = spec->profile_z_height;
  if (r < 1LL || r > 16384LL) return BREP_ERR_DEGENERATE;
  if (p < 1LL || p > 16384LL) return BREP_ERR_DEGENERATE;
  if (nq < 1LL || nq > 128LL) return BREP_ERR_DEGENERATE;
  if (h != 1LL && h != (0LL - 1LL)) return BREP_ERR_DEGENERATE;
  if (rmin < 0LL || rmin > 16384LL) return BREP_ERR_DEGENERATE;
  if (rmax < 0LL || rmax > 16384LL) return BREP_ERR_DEGENERATE;
  if (rmin >= r) return BREP_ERR_DEGENERATE;
  if (zh < 0LL || zh > 16384LL) return BREP_ERR_DEGENERATE;
  if (zh >= p) return BREP_ERR_DEGENERATE;
  return BREP_OK;
}

/* 3. [EXPORT 1] Validate helical sweep parameters and emit clearance certificate. */
u64 brep_hxs_check_helix_params(const BrepHxsSpec *spec, BrepHxsCert *out_cert) {
  if ((u64)spec == 0ULL || (u64)out_cert == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_hxs_spec_valid(spec) != BREP_OK) return BREP_ERR_DEGENERATE;
  out_cert->r_inner = spec->radius - spec->profile_r_min;
  out_cert->r_outer = spec->radius + spec->profile_r_max;
  out_cert->pitch_clearance = spec->pitch - spec->profile_z_height;
  out_cert->total_axial_4 = spec->n_quarters * spec->pitch;
  return BREP_OK;
}

/* 4. Exact in-place homogeneous helical control-point emitter.
 * Reads (wr, wz, wp) from (io_pt->wx, io_pt->wy, io_pt->w) and overwrites io_pt with
 * the exact rational cubic helical control point for quarter q and index k in {0..3}. */
u64 brep_hxs_helix_pt(const BrepHxsSpec *spec, u64 q, u64 k, BrepHxsCtrlPt *io_pt) {
  i64 wr = io_pt->wx;
  i64 wz = io_pt->wy;
  i64 wp = io_pt->w;
  i64 h = spec->handedness;
  i64 ux = spec->frame.ux; i64 uy = spec->frame.uy; i64 uz = spec->frame.uz;
  i64 vhx = h * spec->frame.vx; i64 vhy = h * spec->frame.vy; i64 vhz = h * spec->frame.vz;
  u64 q4 = q & 3ULL;
  i64 ax = ux; i64 ay = uy; i64 az = uz;
  i64 bx = vhx; i64 by = vhy; i64 bz = vhz;
  if (q4 == 1ULL) {
    ax = vhx; ay = vhy; az = vhz;
    bx = 0LL - ux; by = 0LL - uy; bz = 0LL - uz;
  } else if (q4 == 2ULL) {
    ax = 0LL - ux; ay = 0LL - uy; az = 0LL - uz;
    bx = 0LL - vhx; by = 0LL - vhy; bz = 0LL - vhz;
  } else if (q4 == 3ULL) {
    ax = 0LL - vhx; ay = 0LL - vhy; az = 0LL - vhz;
    bx = ux; by = uy; bz = uz;
  }
  u64 odd = q & 1ULL;
  i64 wk = 3LL; i64 xk = 3LL; i64 yk = 0LL; i64 tk = 0LL;
  if (odd == 0ULL) {
    if (k == 1ULL) { wk = 3LL; xk = 3LL; yk = 2LL; tk = 1LL; }
    else if (k == 2ULL) { wk = 4LL; xk = 2LL; yk = 4LL; tk = 2LL; }
    else if (k == 3ULL) { wk = 6LL; xk = 0LL; yk = 6LL; tk = 6LL; }
  } else {
    if (k == 0ULL) { wk = 6LL; xk = 6LL; yk = 0LL; tk = 0LL; }
    else if (k == 1ULL) { wk = 4LL; xk = 4LL; yk = 2LL; tk = 2LL; }
    else if (k == 2ULL) { wk = 3LL; xk = 2LL; yk = 3LL; tk = 2LL; }
    else { wk = 3LL; xk = 0LL; yk = 3LL; tk = 3LL; }
  }
  i64 s = spec->frame.frame_scale;
  i64 p = spec->pitch;
  i64 w_out = wk * wp * 4LL * s;
  i64 zc = wk * (4LL * wz + wp * (i64)q * p) + tk * wp * p;
  io_pt->wx = w_out * spec->frame.ox + 4LL * (xk * ax + yk * bx) * wr + zc * spec->frame.wx;
  io_pt->wy = w_out * spec->frame.oy + 4LL * (xk * ay + yk * by) * wr + zc * spec->frame.wy;
  io_pt->wz = w_out * spec->frame.oz + 4LL * (xk * az + yk * bz) * wr + zc * spec->frame.wz;
  io_pt->w = w_out;
  return BREP_OK;
}

/* 5. Exact scaled convex-hull AABB accumulator (zero division). */
u64 brep_hxs_aabb_update(BrepHxsBox3 *box, const BrepHxsCtrlPt *pt, i64 mul, u64 is_first) {
  i64 sx = pt->wx * mul;
  i64 sy = pt->wy * mul;
  i64 sz = pt->wz * mul;
  if (is_first != 0ULL) {
    box->xmin = sx; box->xmax = sx;
    box->ymin = sy; box->ymax = sy;
    box->zmin = sz; box->zmax = sz;
  } else {
    if (sx < box->xmin) box->xmin = sx;
    if (sx > box->xmax) box->xmax = sx;
    if (sy < box->ymin) box->ymin = sy;
    if (sy > box->ymax) box->ymax = sy;
    if (sz < box->zmin) box->zmin = sz;
    if (sz > box->zmax) box->zmax = sz;
  }
  return BREP_OK;
}

/* 6. Exact integer multiplier 12 / wk for cubic helical basis weight wk in {3, 4, 6}. */
i64 brep_hxs_basis_mul12(u64 odd, u64 k) {
  if (odd == 0ULL) {
    if (k == 0ULL || k == 1ULL) return 4LL;
    if (k == 2ULL) return 3LL;
    return 2LL;
  }
  if (k == 0ULL) return 2LL;
  if (k == 1ULL) return 3LL;
  return 4LL;
}

/* 7. [EXPORT 2] Generate exact rational cubic Bezier helical quarter-arc on cylinder R. */
u64 brep_hxs_gen_helix_quarter_arc(const BrepHxsSpec *spec, u64 quarter_idx,
                                   BrepHxsQuarterArc *out_arc) {
  if ((u64)spec == 0ULL || (u64)out_arc == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_hxs_spec_valid(spec) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (quarter_idx >= (u64)spec->n_quarters) return BREP_ERR_DEGENERATE;
  u64 odd = quarter_idx & 1ULL;
  u64 k = 0ULL;
  while (k < 4ULL) {
    out_arc->pts[k].wx = spec->radius;
    out_arc->pts[k].wy = 0LL;
    out_arc->pts[k].wz = 0LL;
    out_arc->pts[k].w = 1LL;
    brep_hxs_helix_pt(spec, quarter_idx, k, &out_arc->pts[k]);
    i64 mul = brep_hxs_basis_mul12(odd, k);
    u64 first = 0ULL;
    if (k == 0ULL) first = 1ULL;
    brep_hxs_aabb_update(&out_arc->aabb, &out_arc->pts[k], mul, first);
    k = k + 1ULL;
  }
  out_arc->aabb.scale_den = 48LL * spec->frame.frame_scale;
  out_arc->quarter_idx = (i64)quarter_idx;
  out_arc->z_start_4 = (i64)quarter_idx * spec->pitch;
  out_arc->z_end_4 = ((i64)quarter_idx + 1LL) * spec->pitch;
  return BREP_OK;
}

/* 8. Validate one rational 2D profile control point (wr, wz, wp) against helix clearances. */
u64 brep_hxs_check_prof_pt(const BrepHxsSpec *spec, i64 wr, i64 wz, i64 wp) {
  if (wp != 1LL && wp != 2LL && wp != 3LL && wp != 4LL && wp != 6LL) return BREP_ERR_DEGENERATE;
  i64 r_lo = spec->radius - spec->profile_r_min;
  i64 r_hi = spec->radius + spec->profile_r_max;
  if (wr < r_lo * wp || wr > r_hi * wp) return BREP_ERR_DEGENERATE;
  if (wz < 0LL || wz > spec->profile_z_height * wp) return BREP_ERR_DEGENERATE;
  return BREP_OK;
}

/* 9. Exact integer multiplier 12 / wp for profile weight wp in {1, 2, 3, 4, 6}. */
i64 brep_hxs_wp_mul12(i64 wp) {
  if (wp == 1LL) return 12LL;
  if (wp == 2LL) return 6LL;
  if (wp == 3LL) return 4LL;
  if (wp == 4LL) return 3LL;
  if (wp == 6LL) return 2LL;
  return 0LL;
}

/* 10. Emit one v-column (i = 0..3) of a degree-(3,2) helical thread patch & update AABB.
 * Caller seeds (wr, wz, wp) in out_patch->pts[j].{wx, wy, w}. */
u64 brep_hxs_sweep_col(const BrepHxsSpec *spec, u64 q, u64 j, BrepHxsThreadPatch *out_patch) {
  i64 wr = out_patch->pts[j].wx;
  i64 wz = out_patch->pts[j].wy;
  i64 wp = out_patch->pts[j].w;
  i64 mul_j = brep_hxs_wp_mul12(wp);
  u64 odd = q & 1ULL;
  u64 i = 0ULL;
  while (i < 4ULL) {
    u64 idx = i * 3ULL + j;
    out_patch->pts[idx].wx = wr;
    out_patch->pts[idx].wy = wz;
    out_patch->pts[idx].wz = 0LL;
    out_patch->pts[idx].w = wp;
    brep_hxs_helix_pt(spec, q, i, &out_patch->pts[idx]);
    i64 mul = brep_hxs_basis_mul12(odd, i) * mul_j;
    u64 first = 0ULL;
    if (j == 0ULL && i == 0ULL) first = 1ULL;
    brep_hxs_aabb_update(&out_patch->aabb, &out_patch->pts[idx], mul, first);
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 11. [EXPORT 3] Sweep 2D profile segment (linear flank or rational quad arc) along quarter q. */
u64 brep_hxs_sweep_thread_patch(const BrepHxsSpec *spec, u64 quarter_idx,
                                const BrepHxsProfile *prof, BrepHxsThreadPatch *out_patch) {
  if ((u64)spec == 0ULL || (u64)prof == 0ULL || (u64)out_patch == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_hxs_spec_valid(spec) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (quarter_idx >= (u64)spec->n_quarters) return BREP_ERR_DEGENERATE;
  u64 kind = prof->profile_kind;
  i64 wr0 = 0LL; i64 wz0 = 0LL; i64 wp0 = 0LL;
  i64 wr1 = 0LL; i64 wz1 = 0LL; i64 wp1 = 0LL;
  i64 wr2 = 0LL; i64 wz2 = 0LL; i64 wp2 = 0LL;
  if (kind == BREP_HXS_PROF_LINEAR) {
    if (prof->wp0 != 1LL || prof->wp2 != 1LL) return BREP_ERR_DEGENERATE;
    if (brep_hxs_check_prof_pt(spec, prof->wr0, prof->wz0, 1LL) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    if (brep_hxs_check_prof_pt(spec, prof->wr2, prof->wz2, 1LL) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    wr0 = 2LL * prof->wr0; wz0 = 2LL * prof->wz0; wp0 = 2LL;
    wr1 = prof->wr0 + prof->wr2; wz1 = prof->wz0 + prof->wz2; wp1 = 2LL;
    wr2 = 2LL * prof->wr2; wz2 = 2LL * prof->wz2; wp2 = 2LL;
  } else if (kind == BREP_HXS_PROF_QUAD_ARC) {
    if (brep_hxs_check_prof_pt(spec, prof->wr0, prof->wz0, prof->wp0) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    if (brep_hxs_check_prof_pt(spec, prof->wr1, prof->wz1, prof->wp1) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    if (brep_hxs_check_prof_pt(spec, prof->wr2, prof->wz2, prof->wp2) != BREP_OK) {
      return BREP_ERR_DEGENERATE;
    }
    wr0 = prof->wr0; wz0 = prof->wz0; wp0 = prof->wp0;
    wr1 = prof->wr1; wz1 = prof->wz1; wp1 = prof->wp1;
    wr2 = prof->wr2; wz2 = prof->wz2; wp2 = prof->wp2;
  } else {
    return BREP_ERR_DEGENERATE;
  }
  out_patch->pts[0].wx = wr0; out_patch->pts[0].wy = wz0; out_patch->pts[0].w = wp0;
  brep_hxs_sweep_col(spec, quarter_idx, 0ULL, out_patch);
  out_patch->pts[1].wx = wr1; out_patch->pts[1].wy = wz1; out_patch->pts[1].w = wp1;
  brep_hxs_sweep_col(spec, quarter_idx, 1ULL, out_patch);
  out_patch->pts[2].wx = wr2; out_patch->pts[2].wy = wz2; out_patch->pts[2].w = wp2;
  brep_hxs_sweep_col(spec, quarter_idx, 2ULL, out_patch);
  out_patch->aabb.scale_den = 576LL * spec->frame.frame_scale;
  i64 z0_12 = wz0 * brep_hxs_wp_mul12(wp0);
  i64 z1_12 = wz1 * brep_hxs_wp_mul12(wp1);
  i64 z2_12 = wz2 * brep_hxs_wp_mul12(wp2);
  i64 zmin12 = z0_12;
  if (z1_12 < zmin12) zmin12 = z1_12;
  if (z2_12 < zmin12) zmin12 = z2_12;
  i64 zmax12 = z0_12;
  if (z1_12 > zmax12) zmax12 = z1_12;
  if (z2_12 > zmax12) zmax12 = z2_12;
  i64 qi = (i64)quarter_idx;
  i64 p = spec->pitch;
  out_patch->quarter_idx = qi;
  out_patch->z_start_48 = 4LL * zmin12 + 12LL * qi * p;
  out_patch->z_min_48 = 4LL * zmin12 + 12LL * qi * p;
  out_patch->z_max_48 = 4LL * zmax12 + 12LL * (qi + 1LL) * p;
  out_patch->pitch_clearance_48 = 48LL * p - 4LL * (zmax12 - zmin12);
  return BREP_OK;
}

/* 12. Exact degree-(2,1) rational SO(2) twist control-point emitter. */
u64 brep_hxs_twist_pt(const BrepHxsTwistSpec *spec, u64 k, i64 px, i64 py,
                      BrepHxsCtrlPt *out_pt) {
  i64 d = spec->twist_den;
  i64 a = spec->twist_num;
  i64 d2 = d * d;
  i64 a2 = a * a;
  i64 da = d * a;
  i64 wk = 2LL * d2;
  i64 ck = 2LL * d2;
  i64 sk = 0LL;
  i64 zfk = 0LL;
  if (k == 1ULL) {
    sk = 2LL * da;
    zfk = d2;
  } else if (k == 2ULL) {
    wk = 2LL * (d2 + a2);
    ck = 2LL * (d2 - a2);
    sk = 4LL * da;
    zfk = 2LL * (d2 + a2);
  }
  i64 rx = ck * px - sk * py;
  i64 ry = sk * px + ck * py;
  i64 zc = wk * spec->z_base + zfk * spec->height;
  i64 w_out = wk * spec->frame.frame_scale;
  out_pt->wx = w_out * spec->frame.ox + rx * spec->frame.ux + ry * spec->frame.vx +
               zc * spec->frame.wx;
  out_pt->wy = w_out * spec->frame.oy + rx * spec->frame.uy + ry * spec->frame.vy +
               zc * spec->frame.wy;
  out_pt->wz = w_out * spec->frame.oz + rx * spec->frame.uz + ry * spec->frame.vz +
               zc * spec->frame.wz;
  out_pt->w = w_out;
  return BREP_OK;
}

/* 13. [EXPORT 4] Twist-extrude 2D workplane segment into exact degree-(2,1) rational patch. */
u64 brep_hxs_twist_extrude_patch(const BrepHxsTwistSpec *spec, const BrepHxsSeg2 *seg,
                                 BrepHxsTwistPatch *out_patch) {
  if ((u64)spec == 0ULL || (u64)seg == 0ULL || (u64)out_patch == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_hxs_check_frame(&spec->frame) != BREP_OK) return BREP_ERR_DEGENERATE;
  i64 zb = spec->z_base;
  i64 h = spec->height;
  i64 a = spec->twist_num;
  i64 d = spec->twist_den;
  if (((u64)zb + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (h < 1LL || h > 16384LL) return BREP_ERR_DEGENERATE;
  if (d < 1LL || d > 16LL) return BREP_ERR_DEGENERATE;
  if (a < (0LL - d) || a > d) return BREP_ERR_DEGENERATE;
  i64 x0 = seg->x0; i64 y0 = seg->y0; i64 x1 = seg->x1; i64 y1 = seg->y1;
  if (((u64)x0 + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)y0 + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)x1 + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)y1 + BREP_HXS_COORD_BOUND) > BREP_HXS_COORD_SPAN) return BREP_ERR_DEGENERATE;
  i64 d2 = d * d;
  i64 d2a2 = d2 + a * a;
  u64 k = 0ULL;
  while (k < 3ULL) {
    i64 mul = d2a2;
    if (k == 2ULL) mul = d2;
    u64 idx0 = k * 2ULL;
    u64 idx1 = idx0 + 1ULL;
    brep_hxs_twist_pt(spec, k, x0, y0, &out_patch->pts[idx0]);
    u64 first = 0ULL;
    if (k == 0ULL) first = 1ULL;
    brep_hxs_aabb_update(&out_patch->aabb, &out_patch->pts[idx0], mul, first);
    brep_hxs_twist_pt(spec, k, x1, y1, &out_patch->pts[idx1]);
    brep_hxs_aabb_update(&out_patch->aabb, &out_patch->pts[idx1], mul, 0ULL);
    k = k + 1ULL;
  }
  out_patch->aabb.scale_den = 2LL * d2 * d2a2 * spec->frame.frame_scale;
  out_patch->r0_sq = x0 * x0 + y0 * y0;
  out_patch->r1_sq = x1 * x1 + y1 * y1;
  out_patch->z_top = zb + h;
  return BREP_OK;
}

/* 14. Verify one thread patch's AABB ordering, bounds, positive weights, and convex hull. */
u64 brep_hxs_check_patch_aabb(const BrepHxsThreadPatch *p, i64 scale0) {
  if (p->aabb.scale_den != scale0) return BREP_ERR_CERT_FAIL;
  i64 xlo = p->aabb.xmin; i64 xhi = p->aabb.xmax;
  i64 ylo = p->aabb.ymin; i64 yhi = p->aabb.ymax;
  i64 zlo = p->aabb.zmin; i64 zhi = p->aabb.zmax;
  if (((u64)xlo + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)xhi + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ylo + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)yhi + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)zlo + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)zhi + BREP_HXS_AABB_COORD_BOUND) > BREP_HXS_AABB_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (xlo > xhi || ylo > yhi || zlo > zhi) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < 12ULL) {
    i64 wx = p->pts[k].wx; i64 wy = p->pts[k].wy; i64 wz = p->pts[k].wz; i64 w = p->pts[k].w;
    if (w < 1LL || w > 147456LL) return BREP_ERR_CERT_FAIL;
    if (((u64)wx + BREP_HXS_PT_COORD_BOUND) > BREP_HXS_PT_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)wy + BREP_HXS_PT_COORD_BOUND) > BREP_HXS_PT_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)wz + BREP_HXS_PT_COORD_BOUND) > BREP_HXS_PT_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    i64 wxs = wx * scale0;
    i64 wys = wy * scale0;
    i64 wzs = wz * scale0;
    if (xlo * w > wxs || wxs > xhi * w) return BREP_ERR_CERT_FAIL;
    if (ylo * w > wys || wys > yhi * w) return BREP_ERR_CERT_FAIL;
    if (zlo * w > wzs || wzs > zhi * w) return BREP_ERR_CERT_FAIL;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 15. Verify exact C0 seam equality between prev.pts[9..11] and cur.pts[0..2]. */
u64 brep_hxs_check_seam(const BrepHxsThreadPatch *prev, const BrepHxsThreadPatch *cur) {
  u64 j = 0ULL;
  while (j < 3ULL) {
    u64 aidx = 9ULL + j;
    if (prev->pts[aidx].wx != cur->pts[j].wx) return BREP_ERR_CERT_FAIL;
    if (prev->pts[aidx].wy != cur->pts[j].wy) return BREP_ERR_CERT_FAIL;
    if (prev->pts[aidx].wz != cur->pts[j].wz) return BREP_ERR_CERT_FAIL;
    if (prev->pts[aidx].w  != cur->pts[j].w)  return BREP_ERR_CERT_FAIL;
    j = j + 1ULL;
  }
  return BREP_OK;
}

/* 16. [EXPORT 5] Certify whole-helix C0 seams, axial monotonicity, turn gaps, & global AABB. */
u64 brep_hxs_eval_helix_aabb_and_seams(const BrepHxsThreadPatch *patches, u64 n_patches,
                                       BrepHxsAssemblyCert *out_cert) {
  if ((u64)patches == 0ULL || (u64)out_cert == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_patches < 1ULL || n_patches > BREP_HXS_MAX_QUARTERS) return BREP_ERR_DEGENERATE;
  i64 scale0 = patches[0].aabb.scale_den;
  if (scale0 < 1LL || scale0 > 589824LL) return BREP_ERR_CERT_FAIL;
  i64 gxlo = 0LL; i64 gxhi = 0LL;
  i64 gylo = 0LL; i64 gyhi = 0LL;
  i64 gzlo = 0LL; i64 gzhi = 0LL;
  u64 q = 0ULL;
  while (q < n_patches) {
    if (brep_hxs_check_patch_aabb(&patches[q], scale0) != BREP_OK) return BREP_ERR_CERT_FAIL;
    if (q == 0ULL) {
      gxlo = patches[0].aabb.xmin; gxhi = patches[0].aabb.xmax;
      gylo = patches[0].aabb.ymin; gyhi = patches[0].aabb.ymax;
      gzlo = patches[0].aabb.zmin; gzhi = patches[0].aabb.zmax;
    } else {
      if (patches[q].aabb.xmin < gxlo) gxlo = patches[q].aabb.xmin;
      if (patches[q].aabb.xmax > gxhi) gxhi = patches[q].aabb.xmax;
      if (patches[q].aabb.ymin < gylo) gylo = patches[q].aabb.ymin;
      if (patches[q].aabb.ymax > gyhi) gyhi = patches[q].aabb.ymax;
      if (patches[q].aabb.zmin < gzlo) gzlo = patches[q].aabb.zmin;
      if (patches[q].aabb.zmax > gzhi) gzhi = patches[q].aabb.zmax;
      if (patches[q].z_start_48 <= patches[q - 1ULL].z_start_48) return BREP_ERR_CERT_FAIL;
      if (brep_hxs_check_seam(&patches[q - 1ULL], &patches[q]) != BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
      if (q >= 4ULL) {
        if (patches[q - 4ULL].z_max_48 >= patches[q].z_min_48) return BREP_ERR_CERT_FAIL;
      }
    }
    q = q + 1ULL;
  }
  out_cert->global_aabb.xmin = gxlo; out_cert->global_aabb.xmax = gxhi;
  out_cert->global_aabb.ymin = gylo; out_cert->global_aabb.ymax = gyhi;
  out_cert->global_aabb.zmin = gzlo; out_cert->global_aabb.zmax = gzhi;
  out_cert->global_aabb.scale_den = scale0;
  out_cert->n_patches = n_patches;
  out_cert->n_seams_ok = n_patches - 1ULL;
  if (n_patches > 4ULL) {
    out_cert->n_turn_gaps_ok = n_patches - 4ULL;
  } else {
    out_cert->n_turn_gaps_ok = 0ULL;
  }
  return BREP_OK;
}
"

def brepHelixSweepMod : Module :=
  { fns := brepHelixSweep_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.HelixSweep
