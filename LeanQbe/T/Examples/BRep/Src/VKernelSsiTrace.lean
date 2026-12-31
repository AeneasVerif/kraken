/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTraceHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.VKernelSsiTraceHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Extension 3 Pure-GPR Verified Curved SSI Curve Tracer Kernel
  (`BRep/Src/VKernelSsiTrace.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
every function `<= 5` GPR args, AST depth `< 250` (`19` functions: `6` public exports +
`13` internal helpers):
* Core Exact 128-Bit Arithmetic, `isqrt64`, Floor Div, Surface Validator, & Tol Check (`1`–`10`):
  1. `brep_vkst_umul64_hi`
  2. `brep_vkst_mul128_hi`
  3. `brep_vkst_add_i128`
  4. `brep_vkst_sub_i128`
  5. `brep_vkst_mul_i128_i64`
  6. `brep_vkst_div_round_i128`
  7. `brep_vkst_isqrt64`
  8. `brep_vkst_floor_div_u64`
  9. `brep_vkst_check_surf`
  10. `brep_vkst_i128_abs_le_tol`
* Layer 1 — Exact 5-Surface Value/Gradient & SSI Tangent/Singularity (`11`–`12`):
  11. `brep_vkst_eval_surf_grad_q` [EXPORT]
  12. `brep_vkst_ssi_tangent_q` [EXPORT]
* Layer 2 — Exact 2x2 Gram-Matrix Normal-Plane Newton Projector (`13`–`14`):
  13. `brep_vkst_newton_axis_delta`
  14. `brep_vkst_newton_project_step` [EXPORT]
* Layer 3 — Bounded Certified SSI Predictor-Corrector Curve Marcher (`15`–`17`):
  15. `brep_vkst_dot3_pos`
  16. `brep_vkst_predict_step`
  17. `brep_vkst_march_ssi_segment` [EXPORT]
* Layer 4 — Branch/Plane Splitter & Exact Hermite-to-Bezier Edge Fitter (`18`–`19`):
  18. `brep_vkst_detect_branch_and_split` [EXPORT]
  19. `brep_vkst_fit_hermite_bezier_seg` [EXPORT]
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelSsiTrace "
#include \"brep_vkst_types.h\"

/* ============================================================================
 * Core Exact 128-Bit Arithmetic, isqrt64, Floor Div, & Surf Check (Fns 1..10)
 * ============================================================================ */

/* 1. Exact unsigned 64x64 -> high 64 bits of floor((ua * ub) / 2^64). */
u64 brep_vkst_umul64_hi(u64 ua, u64 ub) {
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

/* 2. Exact signed 64x64 -> high 64 bits of floor((a * b) / 2^64). */
i64 brep_vkst_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vkst_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 3. Exact 128-bit in-place addition *acc += (lo, hi). */
u64 brep_vkst_add_i128(BrepVkabI128 *acc, u64 lo, i64 hi) {
  u64 old_lo = acc->lo;
  u64 new_lo = old_lo + lo;
  i64 carry = 0LL;
  if (new_lo < lo) carry = 1LL;
  acc->lo = new_lo;
  acc->hi = acc->hi + hi + carry;
  return BREP_OK;
}

/* 4. Exact 128-bit in-place subtraction *acc -= (lo, hi). */
u64 brep_vkst_sub_i128(BrepVkabI128 *acc, u64 lo, i64 hi) {
  u64 old_lo = acc->lo;
  u64 new_lo = old_lo - lo;
  i64 brw = 0LL;
  if (old_lo < lo) brw = 1LL;
  acc->lo = new_lo;
  acc->hi = acc->hi - hi - brw;
  return BREP_OK;
}

/* 5. Exact signed 128-bit * signed 64-bit -> 128-bit (out may alias a). */
u64 brep_vkst_mul_i128_i64(const BrepVkabI128 *a, i64 b, BrepVkabI128 *out) {
  u64 alo = a->lo;
  i64 ahi = a->hi;
  u64 ub = (u64)b;
  u64 lo = alo * ub;
  u64 uhi = brep_vkst_umul64_hi(alo, ub);
  i64 hi = (i64)uhi + ahi * b;
  if (b < 0LL) hi = hi - (i64)alo;
  out->lo = lo;
  out->hi = hi;
  return BREP_OK;
}

/* 6. Exact round-to-nearest signed 128-bit / pos-128-bit division (capped at DIV_CAP). */
i64 brep_vkst_div_round_i128(const BrepVkabI128 *num, const BrepVkabI128 *den) {
  u64 n_lo = num->lo;
  i64 n_hi = num->hi;
  u64 neg = 0ULL;
  u64 u_lo = n_lo;
  u64 u_hi = (u64)n_hi;
  if (n_hi < 0LL) {
    neg = 1ULL;
    u_lo = 0ULL - n_lo;
    u64 c = 0ULL;
    if (n_lo != 0ULL) c = 1ULL;
    u_hi = (0ULL - (u64)n_hi) - c;
  }
  u64 d_lo = den->lo;
  u64 d_hi = (u64)den->hi;
  u64 q_lo = 0ULL;
  u64 q_hi = 0ULL;
  u64 r_lo = 0ULL;
  u64 r_hi = 0ULL;
  u64 k = 0ULL;
  while (k < 128ULL) {
    u64 bit = u_hi >> 63ULL;
    u_hi = (u_hi << 1ULL) | (u_lo >> 63ULL);
    u_lo = u_lo << 1ULL;
    r_hi = (r_hi << 1ULL) | (r_lo >> 63ULL);
    r_lo = (r_lo << 1ULL) | bit;
    q_hi = (q_hi << 1ULL) | (q_lo >> 63ULL);
    q_lo = q_lo << 1ULL;
    if (r_hi > d_hi || (r_hi == d_hi && r_lo >= d_lo)) {
      u64 brw = 0ULL;
      if (r_lo < d_lo) brw = 1ULL;
      r_lo = r_lo - d_lo;
      r_hi = r_hi - d_hi - brw;
      q_lo = q_lo | 1ULL;
    }
    k = k + 1ULL;
  }
  if (q_hi != 0ULL || q_lo > BREP_VKST_DIV_CAP) {
    if (neg != 0ULL) return 0LL - BREP_VKST_DIV_SENTINEL;
    return BREP_VKST_DIV_SENTINEL;
  }
  u64 r2_hi = (r_hi << 1ULL) | (r_lo >> 63ULL);
  u64 r2_lo = r_lo << 1ULL;
  if (r2_hi > d_hi || (r2_hi == d_hi && r2_lo >= d_lo)) {
    q_lo = q_lo + 1ULL;
  }
  if (neg != 0ULL) return 0LL - (i64)q_lo;
  return (i64)q_lo;
}

/* 7. Exact constant-time 32-step floor integer square root: res^2 <= n < (res+1)^2. */
u64 brep_vkst_isqrt64(u64 n) {
  u64 res = 0ULL;
  u64 rem = n;
  u64 bit = 4611686018427387904ULL;
  u64 k = 0ULL;
  while (k < 32ULL) {
    u64 t = res + bit;
    if (rem >= t) {
      rem = rem - t;
      res = (res >> 1ULL) + bit;
    } else {
      res = res >> 1ULL;
    }
    bit = bit >> 2ULL;
    k = k + 1ULL;
  }
  return res;
}

/* 8. Exact signed floor division floor(num / den) for 1 <= den <= 2^30, |num| < 2^60. */
i64 brep_vkst_floor_div_u64(i64 num, u64 den) {
  if (num >= 0LL) return (i64)((u64)num / den);
  u64 mag = (u64)(0LL - num);
  u64 q = (mag + den - 1ULL) / den;
  return 0LL - (i64)q;
}

/* 9. Fail-closed exact validator for 128B BrepVkabSurf across all 5 analytic surfaces. */
u64 brep_vkst_check_surf(const BrepVkabSurf *s) {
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
  if (((u64)cx + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)r1 + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r2 + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN) return BREP_ERR_DEGENERATE;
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

/* 10. Exact residual bound check |val| * tol_den <= tol_num * q_scale (returns 1/0). */
u64 brep_vkst_i128_abs_le_tol(const BrepVkabI128 *val, u64 q_scale,
                              u64 tol_num, u64 tol_den) {
  u64 lo = val->lo;
  i64 hi = val->hi;
  u64 alo = lo;
  u64 ahi = (u64)hi;
  if (hi < 0LL) {
    alo = 0ULL - lo;
    u64 cneg = 0ULL;
    if (lo != 0ULL) cneg = 1ULL;
    ahi = (0ULL - (u64)hi) - cneg;
  }
  u64 rhs = tol_num * q_scale;
  if (ahi != 0ULL || alo > rhs) return 0ULL;
  if (brep_vkst_umul64_hi(alo, tol_den) != 0ULL) return 0ULL;
  if (alo * tol_den > rhs) return 0ULL;
  return 1ULL;
}

/* ============================================================================
 * Layer 1: Exact 5-Surface Value/Gradient & SSI Tangent/Singularity (11..12)
 * ============================================================================ */

/* 11. [EXPORT] Exact 128-bit 5-surface implicit value F_s(p) & analytical gradient grad F_s(p). */
u64 brep_vkst_eval_surf_grad_q(const BrepVkabSurf *s, const BrepVkstRatPt3 *pt,
                               BrepVkstSurfGradOut *out) {
  if ((u64)s == 0ULL || (u64)pt == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_vkst_check_surf(s) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 q = pt->q;
  if (q == 0ULL || q > BREP_VKST_MAX_Q) return BREP_ERR_DEGENERATE;
  u64 sc = s->frame_scale;
  if (q * sc > BREP_VKST_MAX_QS) return BREP_ERR_DEGENERATE;
  u64 bnd = BREP_VKST_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  i64 px = pt->x_q; i64 py = pt->y_q; i64 pz = pt->z_q;
  if (((u64)px + bnd) > spn || ((u64)py + bnd) > spn || ((u64)pz + bnd) > spn) {
    return BREP_ERR_DEGENERATE;
  }
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)sc;
  i64 uvlx = lx * s->ux + ly * s->vx;
  i64 uvly = lx * s->uy + ly * s->vy;
  i64 uvlz = lx * s->uz + ly * s->vz;
  i64 wlzx = lz * s->wx;
  i64 wlzy = lz * s->wy;
  i64 wlzz = lz * s->wz;
  u64 kind = (u64)s->kind;
  i64 va = 1LL; i64 vb = 0LL; i64 vc = 0LL; i64 vd = 0LL;
  i64 b1 = 1LL; i64 b2 = 0LL;
  i64 ax_x = 0LL; i64 ax_y = 0LL; i64 ax_z = 0LL;
  i64 bx_x = 0LL; i64 bx_y = 0LL; i64 bx_z = 0LL;
  u64 qscale = q;
  u64 gscale = 1ULL;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    va = 1LL; vb = lz; vc = 0LL; vd = 0LL;
    b1 = 1LL; b2 = 0LL;
    ax_x = s->wx; ax_y = s->wy; ax_z = s->wz;
    qscale = q; gscale = 1ULL;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 qsr1 = qsc * s->r1;
    va = 1LL; vb = lx * lx + ly * ly; vc = qsr1; vd = qsr1;
    b1 = 2LL; b2 = 0LL;
    ax_x = uvlx; ax_y = uvly; ax_z = uvlz;
    qscale = q * q; gscale = q;
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    i64 r2_2 = s->r2 * s->r2;
    i64 r1_2 = s->r1 * s->r1;
    va = r2_2; vb = lx * lx + ly * ly; vc = r1_2; vd = lz * lz;
    b1 = 2LL * r2_2; b2 = 0LL - (2LL * r1_2);
    ax_x = uvlx; ax_y = uvly; ax_z = uvlz;
    bx_x = wlzx; bx_y = wlzy; bx_z = wlzz;
    qscale = q * q; gscale = q;
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 qsr1 = qsc * s->r1;
    va = 1LL; vb = lx * lx + ly * ly + lz * lz; vc = qsr1; vd = qsr1;
    b1 = 2LL; b2 = 0LL;
    ax_x = uvlx + wlzx; ax_y = uvly + wlzy; ax_z = uvlz + wlzz;
    qscale = q * q; gscale = q;
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 qsr1 = qsc * s->r1;
    i64 qsr2 = qsc * s->r2;
    i64 qsr1_2 = qsr1 * qsr1;
    i64 qsr2_2 = qsr2 * qsr2;
    i64 d2 = rho2 + lz2;
    i64 qv = d2 + qsr1_2 - qsr2_2;
    i64 qxy = d2 - qsr1_2 - qsr2_2;
    va = qv; vb = qv; vc = 4LL * qsr1_2; vd = rho2;
    b1 = qxy; b2 = qv;
    ax_x = 4LL * uvlx; ax_y = 4LL * uvly; ax_z = 4LL * uvlz;
    bx_x = 4LL * wlzx; bx_y = 4LL * wlzy; bx_z = 4LL * wlzz;
    u64 q2 = q * q;
    qscale = q2 * q2; gscale = q2 * q;
  }
  out->val.lo = (u64)(va * vb);
  out->val.hi = brep_vkst_mul128_hi(va, vb);
  brep_vkst_sub_i128(&out->val, (u64)(vc * vd), brep_vkst_mul128_hi(vc, vd));
  out->gx.lo = (u64)(ax_x * b1);
  out->gx.hi = brep_vkst_mul128_hi(ax_x, b1);
  brep_vkst_add_i128(&out->gx, (u64)(bx_x * b2), brep_vkst_mul128_hi(bx_x, b2));
  out->gy.lo = (u64)(ax_y * b1);
  out->gy.hi = brep_vkst_mul128_hi(ax_y, b1);
  brep_vkst_add_i128(&out->gy, (u64)(bx_y * b2), brep_vkst_mul128_hi(bx_y, b2));
  out->gz.lo = (u64)(ax_z * b1);
  out->gz.hi = brep_vkst_mul128_hi(ax_z, b1);
  brep_vkst_add_i128(&out->gz, (u64)(bx_z * b2), brep_vkst_mul128_hi(bx_z, b2));
  i64 vsgn = 0LL;
  if (out->val.hi < 0LL) { vsgn = 0LL - 1LL; }
  else if (out->val.hi > 0LL || out->val.lo != 0ULL) { vsgn = 1LL; }
  out->val_sgn = vsgn;
  out->q_scale = qscale;
  out->g_scale = gscale;
  u64 nz = 0ULL;
  if (out->gx.lo != 0ULL || out->gx.hi != 0LL ||
      out->gy.lo != 0ULL || out->gy.hi != 0LL ||
      out->gz.lo != 0ULL || out->gz.hi != 0LL) {
    nz = 1ULL;
  }
  out->grad_nz = nz;
  return BREP_OK;
}

/* 12. [EXPORT] Exact SSI tangent T = grad(F_A) x grad(F_B) & transversality classifier. */
u64 brep_vkst_ssi_tangent_q(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                            const BrepVkstRatPt3 *pt, BrepVkstTangentOut *out) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)pt == 0ULL || (u64)out == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 rca = brep_vkst_eval_surf_grad_q(sa, pt, &out->ga_scr);
  if (rca != BREP_OK) return rca;
  u64 rcb = brep_vkst_eval_surf_grad_q(sb, pt, &out->gb_scr);
  if (rcb != BREP_OK) return rcb;
  i64 gax = (i64)out->ga_scr.gx.lo; i64 gay = (i64)out->ga_scr.gy.lo;
  i64 gaz = (i64)out->ga_scr.gz.lo;
  i64 gbx = (i64)out->gb_scr.gx.lo; i64 gby = (i64)out->gb_scr.gy.lo;
  i64 gbz = (i64)out->gb_scr.gz.lo;
  if (out->ga_scr.gx.hi != (gax < 0LL ? (0LL - 1LL) : 0LL) ||
      out->ga_scr.gy.hi != (gay < 0LL ? (0LL - 1LL) : 0LL) ||
      out->ga_scr.gz.hi != (gaz < 0LL ? (0LL - 1LL) : 0LL) ||
      out->gb_scr.gx.hi != (gbx < 0LL ? (0LL - 1LL) : 0LL) ||
      out->gb_scr.gy.hi != (gby < 0LL ? (0LL - 1LL) : 0LL) ||
      out->gb_scr.gz.hi != (gbz < 0LL ? (0LL - 1LL) : 0LL)) {
    return BREP_ERR_CERT_FAIL;
  }
  if (((u64)gax + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)gay + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)gaz + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)gbx + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)gby + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)gbz + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 tx = gay * gbz - gaz * gby;
  i64 ty = gaz * gbx - gax * gbz;
  i64 tz = gax * gby - gay * gbx;
  out->gax = gax; out->gay = gay; out->gaz = gaz;
  out->gbx = gbx; out->gby = gby; out->gbz = gbz;
  out->tx = tx; out->ty = ty; out->tz = tz;
  out->norm_sq.lo = (u64)(tx * tx);
  out->norm_sq.hi = brep_vkst_mul128_hi(tx, tx);
  brep_vkst_add_i128(&out->norm_sq, (u64)(ty * ty), brep_vkst_mul128_hi(ty, ty));
  brep_vkst_add_i128(&out->norm_sq, (u64)(tz * tz), brep_vkst_mul128_hi(tz, tz));
  if (out->norm_sq.hi == 0LL && out->norm_sq.lo == 0ULL) {
    out->status = BREP_VKST_TAN_SINGULAR;
  } else {
    out->status = BREP_VKST_TAN_TRANSVERSE;
  }
  out->ga_scale = out->ga_scr.g_scale;
  out->gb_scale = out->gb_scr.g_scale;
  return BREP_OK;
}

/* ============================================================================
 * Layer 2: Exact 2x2 Gram-Matrix Normal-Plane Newton Projector (13..14)
 * ============================================================================ */

/* 13. Exact 128-bit single-axis normal-plane Newton step round(q_out*(a*ga + b*gb)/(q*detG)). */
i64 brep_vkst_newton_axis_delta(BrepVkstNewtonOut *out, i64 ga_c, i64 gb_c, u64 q_out) {
  brep_vkst_mul_i128_i64(&out->alpha_num, ga_c, &out->num_scr);
  brep_vkst_mul_i128_i64(&out->beta_num, gb_c, &out->tmp_scr);
  brep_vkst_add_i128(&out->num_scr, out->tmp_scr.lo, out->tmp_scr.hi);
  brep_vkst_mul_i128_i64(&out->num_scr, (i64)q_out, &out->num_scr);
  return brep_vkst_div_round_i128(&out->num_scr, &out->den_scr);
}

/* 14. [EXPORT] Verified pure-integer normal-plane Newton projector onto F_A=0 && F_B=0. */
u64 brep_vkst_newton_project_step(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                  const BrepVkstRatPt3 *p0, const BrepVkstNewtonCfg *cfg,
                                  BrepVkstNewtonOut *out) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)p0 == 0ULL ||
      (u64)cfg == 0ULL || (u64)out == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 q_out = cfg->q_out;
  u64 max_it = cfg->max_iters;
  if (q_out == 0ULL || q_out > BREP_VKST_MAX_Q) return BREP_ERR_DEGENERATE;
  if (max_it == 0ULL || max_it > BREP_VKST_MAX_NEWTON_ITERS) return BREP_ERR_DEGENERATE;
  if (cfg->tol_a_num > BREP_VKST_MAX_TOL || cfg->tol_a_den == 0ULL ||
      cfg->tol_a_den > BREP_VKST_MAX_TOL) {
    return BREP_ERR_DEGENERATE;
  }
  if (cfg->tol_b_num > BREP_VKST_MAX_TOL || cfg->tol_b_den == 0ULL ||
      cfg->tol_b_den > BREP_VKST_MAX_TOL) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkst_check_surf(sa) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkst_check_surf(sb) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (q_out * sa->frame_scale > BREP_VKST_MAX_QS ||
      q_out * sb->frame_scale > BREP_VKST_MAX_QS) {
    return BREP_ERR_DEGENERATE;
  }
  out->cur_scr.x_q = p0->x_q;
  out->cur_scr.y_q = p0->y_q;
  out->cur_scr.z_q = p0->z_q;
  out->cur_scr.q = p0->q;
  u64 bnd_out = BREP_VKST_COORD_BOUND * q_out;
  u64 spn_out = bnd_out * 2ULL;
  u64 it = 0ULL;
  while (it < max_it) {
    u64 rca = brep_vkst_eval_surf_grad_q(sa, &out->cur_scr, &out->ga_scr);
    if (rca != BREP_OK) return rca;
    u64 rcb = brep_vkst_eval_surf_grad_q(sb, &out->cur_scr, &out->gb_scr);
    if (rcb != BREP_OK) return rcb;
    i64 fa = (i64)out->ga_scr.val.lo;
    i64 fb = (i64)out->gb_scr.val.lo;
    i64 gax = (i64)out->ga_scr.gx.lo; i64 gay = (i64)out->ga_scr.gy.lo;
    i64 gaz = (i64)out->ga_scr.gz.lo;
    i64 gbx = (i64)out->gb_scr.gx.lo; i64 gby = (i64)out->gb_scr.gy.lo;
    i64 gbz = (i64)out->gb_scr.gz.lo;
    if (out->ga_scr.val.hi != (fa < 0LL ? (0LL - 1LL) : 0LL) ||
        out->gb_scr.val.hi != (fb < 0LL ? (0LL - 1LL) : 0LL) ||
        out->ga_scr.gx.hi != (gax < 0LL ? (0LL - 1LL) : 0LL) ||
        out->ga_scr.gy.hi != (gay < 0LL ? (0LL - 1LL) : 0LL) ||
        out->ga_scr.gz.hi != (gaz < 0LL ? (0LL - 1LL) : 0LL) ||
        out->gb_scr.gx.hi != (gbx < 0LL ? (0LL - 1LL) : 0LL) ||
        out->gb_scr.gy.hi != (gby < 0LL ? (0LL - 1LL) : 0LL) ||
        out->gb_scr.gz.hi != (gbz < 0LL ? (0LL - 1LL) : 0LL)) {
      return BREP_ERR_CERT_FAIL;
    }
    if (((u64)fa + BREP_VKST_VAL_BOUND) > BREP_VKST_VAL_SPAN ||
        ((u64)fb + BREP_VKST_VAL_BOUND) > BREP_VKST_VAL_SPAN ||
        ((u64)gax + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
        ((u64)gay + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
        ((u64)gaz + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
        ((u64)gbx + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
        ((u64)gby + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
        ((u64)gbz + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN) {
      return BREP_ERR_CERT_FAIL;
    }
    i64 gaa = gax * gax + gay * gay + gaz * gaz;
    i64 gab = gax * gbx + gay * gby + gaz * gbz;
    i64 gbb = gbx * gbx + gby * gby + gbz * gbz;
    out->det_g.lo = (u64)(gaa * gbb);
    out->det_g.hi = brep_vkst_mul128_hi(gaa, gbb);
    brep_vkst_sub_i128(&out->det_g, (u64)(gab * gab), brep_vkst_mul128_hi(gab, gab));
    if (out->det_g.hi < 0LL || (out->det_g.hi == 0LL && out->det_g.lo == 0ULL)) {
      return BREP_ERR_DEGENERATE;
    }
    out->alpha_num.lo = (u64)(gbb * fa);
    out->alpha_num.hi = brep_vkst_mul128_hi(gbb, fa);
    brep_vkst_sub_i128(&out->alpha_num, (u64)(gab * fb), brep_vkst_mul128_hi(gab, fb));
    out->beta_num.lo = (u64)(gaa * fb);
    out->beta_num.hi = brep_vkst_mul128_hi(gaa, fb);
    brep_vkst_sub_i128(&out->beta_num, (u64)(gab * fa), brep_vkst_mul128_hi(gab, fa));
    u64 q_cur = out->cur_scr.q;
    brep_vkst_mul_i128_i64(&out->det_g, (i64)q_cur, &out->den_scr);
    i64 dx_q = brep_vkst_newton_axis_delta(out, gax, gbx, q_out);
    i64 dy_q = brep_vkst_newton_axis_delta(out, gay, gby, q_out);
    i64 dz_q = brep_vkst_newton_axis_delta(out, gaz, gbz, q_out);
    i64 bx = out->cur_scr.x_q;
    i64 by = out->cur_scr.y_q;
    i64 bz = out->cur_scr.z_q;
    if (q_cur != q_out) {
      i64 sx = bx * (i64)q_out;
      u64 ux = (sx < 0LL) ? (u64)(0LL - sx) : (u64)sx;
      u64 rx = (ux + (q_cur >> 1ULL)) / q_cur;
      bx = (sx < 0LL) ? (0LL - (i64)rx) : (i64)rx;
      i64 sy = by * (i64)q_out;
      u64 uy = (sy < 0LL) ? (u64)(0LL - sy) : (u64)sy;
      u64 ry = (uy + (q_cur >> 1ULL)) / q_cur;
      by = (sy < 0LL) ? (0LL - (i64)ry) : (i64)ry;
      i64 sz = bz * (i64)q_out;
      u64 uz = (sz < 0LL) ? (u64)(0LL - sz) : (u64)sz;
      u64 rz = (uz + (q_cur >> 1ULL)) / q_cur;
      bz = (sz < 0LL) ? (0LL - (i64)rz) : (i64)rz;
    }
    i64 nx = bx - dx_q;
    i64 ny = by - dy_q;
    i64 nz = bz - dz_q;
    if (((u64)nx + bnd_out) > spn_out || ((u64)ny + bnd_out) > spn_out ||
        ((u64)nz + bnd_out) > spn_out) {
      return BREP_ERR_CERT_FAIL;
    }
    out->cur_scr.x_q = nx;
    out->cur_scr.y_q = ny;
    out->cur_scr.z_q = nz;
    out->cur_scr.q = q_out;
    it = it + 1ULL;
    u64 rca2 = brep_vkst_eval_surf_grad_q(sa, &out->cur_scr, &out->ga_scr);
    if (rca2 != BREP_OK) return BREP_ERR_CERT_FAIL;
    u64 rcb2 = brep_vkst_eval_surf_grad_q(sb, &out->cur_scr, &out->gb_scr);
    if (rcb2 != BREP_OK) return BREP_ERR_CERT_FAIL;
    u64 oka = brep_vkst_i128_abs_le_tol(&out->ga_scr.val, out->ga_scr.q_scale,
                                        cfg->tol_a_num, cfg->tol_a_den);
    u64 okb = brep_vkst_i128_abs_le_tol(&out->gb_scr.val, out->gb_scr.q_scale,
                                        cfg->tol_b_num, cfg->tol_b_den);
    if (oka == 1ULL && okb == 1ULL) {
      out->p_out.x_q = nx; out->p_out.y_q = ny; out->p_out.z_q = nz; out->p_out.q = q_out;
      out->iters_used = it;
      out->certified = 1ULL;
      return BREP_OK;
    }
  }
  out->p_out.x_q = out->cur_scr.x_q;
  out->p_out.y_q = out->cur_scr.y_q;
  out->p_out.z_q = out->cur_scr.z_q;
  out->p_out.q = q_out;
  out->iters_used = it;
  out->certified = 0ULL;
  return BREP_ERR_CERT_FAIL;
}

/* ============================================================================
 * Layer 3: Bounded Certified SSI Predictor-Corrector Curve Marcher (15..17)
 * ============================================================================ */

/* 15. Exact 128-bit positive forward tangent orientation check: dir_sgn * (T . d) > 0 (1/0). */
u64 brep_vkst_dot3_pos(const BrepVkstTangentOut *tan, i64 dir_sgn, i64 dx, i64 dy, i64 dz) {
  i64 tx = tan->tx; i64 ty = tan->ty; i64 tz = tan->tz;
  if (dir_sgn < 0LL) { tx = 0LL - tx; ty = 0LL - ty; tz = 0LL - tz; }
  u64 lo = (u64)(tx * dx);
  i64 hi = brep_vkst_mul128_hi(tx, dx);
  u64 l2 = (u64)(ty * dy);
  i64 h2 = brep_vkst_mul128_hi(ty, dy);
  u64 s1 = lo + l2;
  i64 c1 = 0LL;
  if (s1 < l2) c1 = 1LL;
  lo = s1; hi = hi + h2 + c1;
  u64 l3 = (u64)(tz * dz);
  i64 h3 = brep_vkst_mul128_hi(tz, dz);
  u64 s2 = lo + l3;
  i64 c2 = 0LL;
  if (s2 < l3) c2 = 1LL;
  lo = s2; hi = hi + h3 + c2;
  if (hi > 0LL) return 1ULL;
  if (hi == 0LL && lo != 0ULL) return 1ULL;
  return 0ULL;
}

/* 16. Exact integer isqrt64-normalized tangent predictor step p_pred = cur + dir*h*T/||T||. */
u64 brep_vkst_predict_step(const BrepVkstRatPt3 *cur, const BrepVkstTangentOut *tan,
                           const BrepVkstMarchCfg *cfg, BrepVkstRatPt3 *pred) {
  i64 tx = tan->tx; i64 ty = tan->ty; i64 tz = tan->tz;
  if (cfg->dir_sgn < 0LL) { tx = 0LL - tx; ty = 0LL - ty; tz = 0LL - tz; }
  u64 ax = (tx < 0LL) ? (u64)(0LL - tx) : (u64)tx;
  u64 ay = (ty < 0LL) ? (u64)(0LL - ty) : (u64)ty;
  u64 az = (tz < 0LL) ? (u64)(0LL - tz) : (u64)tz;
  u64 mx = ax;
  if (ay > mx) mx = ay;
  if (az > mx) mx = az;
  while (mx > BREP_VKST_PRED_SHIFT_LIM) {
    ax = ax >> 1ULL;
    ay = ay >> 1ULL;
    az = az >> 1ULL;
    mx = mx >> 1ULL;
  }
  u64 nsq = ax * ax + ay * ay + az * az;
  u64 nrm = brep_vkst_isqrt64(nsq);
  if (nrm == 0ULL) return BREP_ERR_DEGENERATE;
  u64 q = cur->q;
  u64 den = cfg->h_den * nrm;
  u64 hq = cfg->h_num * q;
  u64 half = den >> 1ULL;
  u64 sx = (ax * hq + half) / den;
  u64 sy = (ay * hq + half) / den;
  u64 sz = (az * hq + half) / den;
  i64 px = (tx < 0LL) ? (cur->x_q - (i64)sx) : (cur->x_q + (i64)sx);
  i64 py = (ty < 0LL) ? (cur->y_q - (i64)sy) : (cur->y_q + (i64)sy);
  i64 pz = (tz < 0LL) ? (cur->z_q - (i64)sz) : (cur->z_q + (i64)sz);
  pred->x_q = px; pred->y_q = py; pred->z_q = pz; pred->q = q;
  return BREP_OK;
}

/* 17. [EXPORT] Verified pure-integer bounded SSI predictor-corrector curve marcher. */
u64 brep_vkst_march_ssi_segment(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                const BrepVkstMarchCfg *cfg, BrepVkstRatPt3 *out_pts,
                                BrepVkstMarchOut *out_info) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)cfg == 0ULL ||
      (u64)out_pts == 0ULL || (u64)out_info == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (cfg->out_cap == 0ULL) return BREP_ERR_CAPACITY;
  if (cfg->dir_sgn != 1LL && cfg->dir_sgn != (0LL - 1LL)) return BREP_ERR_DEGENERATE;
  if (cfg->h_num == 0ULL || cfg->h_num > BREP_VKST_MAX_H ||
      cfg->h_den == 0ULL || cfg->h_den > BREP_VKST_MAX_H) {
    return BREP_ERR_DEGENERATE;
  }
  if (((u64)cfg->xmin + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      ((u64)cfg->ymin + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      ((u64)cfg->zmin + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      ((u64)cfg->xmax + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      ((u64)cfg->ymax + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      ((u64)cfg->zmax + BREP_VKST_COORD_BOUND) > BREP_VKST_COORD_SPAN ||
      cfg->xmin > cfg->xmax || cfg->ymin > cfg->ymax || cfg->zmin > cfg->zmax) {
    return BREP_ERR_DEGENERATE;
  }
  if (cfg->max_steps == 0ULL || cfg->max_steps > BREP_VKST_MAX_STEPS ||
      cfg->step_max_sq == 0ULL || cfg->step_max_sq > BREP_VKST_MAX_STEP_SQ ||
      cfg->close_tol_sq > BREP_VKST_MAX_STEP_SQ) {
    return BREP_ERR_DEGENERATE;
  }
  if (cfg->tol_a_num > BREP_VKST_MAX_TOL || cfg->tol_a_den == 0ULL ||
      cfg->tol_a_den > BREP_VKST_MAX_TOL || cfg->tol_b_num > BREP_VKST_MAX_TOL ||
      cfg->tol_b_den == 0ULL || cfg->tol_b_den > BREP_VKST_MAX_TOL ||
      cfg->newton_iters == 0ULL || cfg->newton_iters > BREP_VKST_MAX_NEWTON_ITERS) {
    return BREP_ERR_DEGENERATE;
  }
  if (brep_vkst_check_surf(sa) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkst_check_surf(sb) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 q = cfg->p_start.q;
  if (q == 0ULL || q > BREP_VKST_MAX_Q) return BREP_ERR_DEGENERATE;
  if (q * sa->frame_scale > BREP_VKST_MAX_QS || q * sb->frame_scale > BREP_VKST_MAX_QS) {
    return BREP_ERR_DEGENERATE;
  }
  i64 qi = (i64)q;
  i64 xlo = cfg->xmin * qi; i64 xhi = cfg->xmax * qi;
  i64 ylo = cfg->ymin * qi; i64 yhi = cfg->ymax * qi;
  i64 zlo = cfg->zmin * qi; i64 zhi = cfg->zmax * qi;
  i64 sx0 = cfg->p_start.x_q; i64 sy0 = cfg->p_start.y_q; i64 sz0 = cfg->p_start.z_q;
  if (sx0 < xlo || sx0 > xhi || sy0 < ylo || sy0 > yhi || sz0 < zlo || sz0 > zhi) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_vkst_eval_surf_grad_q(sa, &cfg->p_start, &out_info->nout_scr.ga_scr) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_vkst_eval_surf_grad_q(sb, &cfg->p_start, &out_info->nout_scr.gb_scr) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_vkst_i128_abs_le_tol(&out_info->nout_scr.ga_scr.val,
                                out_info->nout_scr.ga_scr.q_scale,
                                cfg->tol_a_num, cfg->tol_a_den) == 0ULL ||
      brep_vkst_i128_abs_le_tol(&out_info->nout_scr.gb_scr.val,
                                out_info->nout_scr.gb_scr.q_scale,
                                cfg->tol_b_num, cfg->tol_b_den) == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  out_pts[0ULL].x_q = sx0; out_pts[0ULL].y_q = sy0; out_pts[0ULL].z_q = sz0; out_pts[0ULL].q = q;
  out_info->ncfg_scr.q_out = q;
  out_info->ncfg_scr.tol_a_num = cfg->tol_a_num;
  out_info->ncfg_scr.tol_a_den = cfg->tol_a_den;
  out_info->ncfg_scr.tol_b_num = cfg->tol_b_num;
  out_info->ncfg_scr.tol_b_den = cfg->tol_b_den;
  out_info->ncfg_scr.max_iters = cfg->newton_iters;
  out_info->last_tx = 0LL; out_info->last_ty = 0LL; out_info->last_tz = 0LL;
  out_info->closed_flag = 0ULL;
  out_info->pad0 = 0ULL; out_info->pad1 = 0ULL;
  u64 qq = q * q;
  u64 step_lim = cfg->step_max_sq * qq;
  u64 close_lim = cfg->close_tol_sq * qq;
  u64 step = 0ULL;
  while (step < cfg->max_steps) {
    u64 trc = brep_vkst_ssi_tangent_q(sa, sb, &out_pts[step], &out_info->tan_scr);
    if (trc != BREP_OK || out_info->tan_scr.status == BREP_VKST_TAN_SINGULAR) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_SINGULAR;
      return BREP_OK;
    }
    if (brep_vkst_predict_step(&out_pts[step], &out_info->tan_scr, cfg,
                               &out_info->pred_scr) != BREP_OK) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_SINGULAR;
      return BREP_OK;
    }
    i64 px = out_info->pred_scr.x_q;
    i64 py = out_info->pred_scr.y_q;
    i64 pz = out_info->pred_scr.z_q;
    if (px < xlo || px > xhi || py < ylo || py > yhi || pz < zlo || pz > zhi) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_BOUNDARY_BOX;
      return BREP_OK;
    }
    u64 nrc = brep_vkst_newton_project_step(sa, sb, &out_info->pred_scr,
                                            &out_info->ncfg_scr, &out_info->nout_scr);
    if (nrc == BREP_ERR_DEGENERATE) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_SINGULAR;
      return BREP_OK;
    }
    if (nrc != BREP_OK) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_CORRECTOR_FAIL;
      return BREP_OK;
    }
    i64 nx = out_info->nout_scr.p_out.x_q;
    i64 ny = out_info->nout_scr.p_out.y_q;
    i64 nz = out_info->nout_scr.p_out.z_q;
    if (nx < xlo || nx > xhi || ny < ylo || ny > yhi || nz < zlo || nz > zhi) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_BOUNDARY_BOX;
      return BREP_OK;
    }
    i64 ddx = nx - out_pts[step].x_q;
    i64 ddy = ny - out_pts[step].y_q;
    i64 ddz = nz - out_pts[step].z_q;
    u64 d2 = (u64)(ddx * ddx) + (u64)(ddy * ddy) + (u64)(ddz * ddz);
    if (d2 == 0ULL || d2 > step_lim ||
        brep_vkst_dot3_pos(&out_info->tan_scr, cfg->dir_sgn, ddx, ddy, ddz) == 0ULL) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = BREP_VKST_STOP_CORRECTOR_FAIL;
      return BREP_OK;
    }
    if (step + 1ULL >= cfg->out_cap) {
      out_info->n_pts = step + 1ULL;
      out_info->stop_reason = 0ULL;
      return BREP_ERR_CAPACITY;
    }
    out_pts[step + 1ULL].x_q = nx;
    out_pts[step + 1ULL].y_q = ny;
    out_pts[step + 1ULL].z_q = nz;
    out_pts[step + 1ULL].q = q;
    i64 ltx = out_info->tan_scr.tx;
    i64 lty = out_info->tan_scr.ty;
    i64 ltz = out_info->tan_scr.tz;
    if (cfg->dir_sgn < 0LL) { ltx = 0LL - ltx; lty = 0LL - lty; ltz = 0LL - ltz; }
    out_info->last_tx = ltx; out_info->last_ty = lty; out_info->last_tz = ltz;
    step = step + 1ULL;
    if (step >= 3ULL) {
      i64 cx = nx - sx0; i64 cy = ny - sy0; i64 cz = nz - sz0;
      u64 cd2 = (u64)(cx * cx) + (u64)(cy * cy) + (u64)(cz * cz);
      if (cd2 <= close_lim) {
        out_info->n_pts = step + 1ULL;
        out_info->stop_reason = BREP_VKST_STOP_CLOSED_LOOP;
        out_info->closed_flag = 1ULL;
        return BREP_OK;
      }
    }
  }
  out_info->n_pts = step + 1ULL;
  out_info->stop_reason = BREP_VKST_STOP_MAX_STEPS;
  return BREP_OK;
}

/* ============================================================================
 * Layer 4: Branch/Plane Splitter & Exact Hermite-to-Bezier Fitter (18..19)
 * ============================================================================ */

/* 18. [EXPORT] Exact plane-crossing & tangency splitter emitting strictly ascending indices. */
u64 brep_vkst_detect_branch_and_split(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                      const BrepVkstSplitIn *inp,
                                      BrepVkstSplitEvt *out_splits,
                                      BrepVkstSplitOut *out_info) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)inp == 0ULL ||
      (u64)out_splits == 0ULL || (u64)out_info == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)inp->pts == 0ULL) return BREP_ERR_DEGENERATE;
  u64 n_pts = inp->n_pts;
  u64 n_planes = inp->n_planes;
  if (n_pts < 2ULL || n_pts > BREP_VKST_MAX_CHAIN || n_planes > BREP_VKST_MAX_PLANES) {
    return BREP_ERR_DEGENERATE;
  }
  if (n_planes > 0ULL && (u64)inp->planes == 0ULL) return BREP_ERR_DEGENERATE;
  if (brep_vkst_check_surf(sa) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkst_check_surf(sb) != BREP_OK) return BREP_ERR_DEGENERATE;
  const BrepVkstPlane *planes = inp->planes;
  u64 j = 0ULL;
  while (j < n_planes) {
    i64 ax = planes[j].ax; i64 ay = planes[j].ay; i64 az = planes[j].az; i64 d = planes[j].d;
    if (((u64)ax + BREP_VKST_PLANE_A_BOUND) > BREP_VKST_PLANE_A_SPAN ||
        ((u64)ay + BREP_VKST_PLANE_A_BOUND) > BREP_VKST_PLANE_A_SPAN ||
        ((u64)az + BREP_VKST_PLANE_A_BOUND) > BREP_VKST_PLANE_A_SPAN ||
        ((u64)d + BREP_VKST_PLANE_D_BOUND) > BREP_VKST_PLANE_D_SPAN ||
        (ax == 0LL && ay == 0LL && az == 0LL)) {
      return BREP_ERR_DEGENERATE;
    }
    j = j + 1ULL;
  }
  const BrepVkstRatPt3 *pts = inp->pts;
  u64 k = 0ULL;
  while (k < n_pts) {
    u64 qk = pts[k].q;
    if (qk == 0ULL || qk > BREP_VKST_MAX_Q) return BREP_ERR_DEGENERATE;
    if (qk * sa->frame_scale > BREP_VKST_MAX_QS || qk * sb->frame_scale > BREP_VKST_MAX_QS) {
      return BREP_ERR_DEGENERATE;
    }
    u64 bnd = BREP_VKST_COORD_BOUND * qk;
    u64 spn = bnd * 2ULL;
    if (((u64)pts[k].x_q + bnd) > spn || ((u64)pts[k].y_q + bnd) > spn ||
        ((u64)pts[k].z_q + bnd) > spn) {
      return BREP_ERR_DEGENERATE;
    }
    k = k + 1ULL;
  }
  u64 n_splits = 0ULL;
  u64 cap = inp->out_cap;
  k = 0ULL;
  while (k < n_pts) {
    u64 trc = brep_vkst_ssi_tangent_q(sa, sb, &pts[k], &out_info->tan_scr);
    if (trc != BREP_OK) return trc;
    if (out_info->tan_scr.status == BREP_VKST_TAN_SINGULAR) {
      if (n_splits >= cap) return BREP_ERR_CAPACITY;
      out_splits[n_splits].sample_idx = k;
      out_splits[n_splits].kind = BREP_VKST_SPLIT_SINGULAR;
      out_splits[n_splits].plane_idx = 0ULL;
      out_splits[n_splits].pad = 0ULL;
      n_splits = n_splits + 1ULL;
    } else if (k + 1ULL < n_pts) {
      i64 x0 = pts[k].x_q; i64 y0 = pts[k].y_q; i64 z0 = pts[k].z_q; i64 q0 = (i64)pts[k].q;
      i64 x1 = pts[k + 1ULL].x_q; i64 y1 = pts[k + 1ULL].y_q;
      i64 z1 = pts[k + 1ULL].z_q; i64 q1 = (i64)pts[k + 1ULL].q;
      j = 0ULL;
      while (j < n_planes) {
        i64 ax = planes[j].ax; i64 ay = planes[j].ay; i64 az = planes[j].az; i64 d = planes[j].d;
        i64 f0 = ax * x0 + ay * y0 + az * z0 + d * q0;
        i64 f1 = ax * x1 + ay * y1 + az * z1 + d * q1;
        if (f0 == 0LL || f1 == 0LL || (f0 < 0LL && f1 > 0LL) || (f0 > 0LL && f1 < 0LL)) {
          if (n_splits >= cap) return BREP_ERR_CAPACITY;
          out_splits[n_splits].sample_idx = k;
          out_splits[n_splits].kind = BREP_VKST_SPLIT_PLANE_CROSS;
          out_splits[n_splits].plane_idx = j;
          out_splits[n_splits].pad = 0ULL;
          n_splits = n_splits + 1ULL;
          break;
        }
        j = j + 1ULL;
      }
    }
    k = k + 1ULL;
  }
  out_info->n_splits = n_splits;
  out_info->pad = 0ULL;
  return BREP_OK;
}

/* 19. [EXPORT] Exact rational cubic Hermite-to-Bezier fitter + tight convex-hull AABB. */
u64 brep_vkst_fit_hermite_bezier_seg(const BrepVkstHermiteIn *inp, BrepVkstBezierOut *out) {
  if ((u64)inp == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  u64 q0 = inp->p0.q; u64 q1 = inp->p1.q;
  u64 cn = inp->c_num; u64 cd = inp->c_den;
  if (q0 == 0ULL || q0 > BREP_VKST_MAX_Q || q1 == 0ULL || q1 > BREP_VKST_MAX_Q) {
    return BREP_ERR_DEGENERATE;
  }
  if (cn == 0ULL || cn > BREP_VKST_MAX_CSCALE || cd == 0ULL || cd > BREP_VKST_MAX_CSCALE) {
    return BREP_ERR_DEGENERATE;
  }
  u64 b0 = BREP_VKST_COORD_BOUND * q0; u64 s0 = b0 * 2ULL;
  u64 b1 = BREP_VKST_COORD_BOUND * q1; u64 s1 = b1 * 2ULL;
  i64 x0 = inp->p0.x_q; i64 y0 = inp->p0.y_q; i64 z0 = inp->p0.z_q;
  i64 x1 = inp->p1.x_q; i64 y1 = inp->p1.y_q; i64 z1 = inp->p1.z_q;
  if (((u64)x0 + b0) > s0 || ((u64)y0 + b0) > s0 || ((u64)z0 + b0) > s0 ||
      ((u64)x1 + b1) > s1 || ((u64)y1 + b1) > s1 || ((u64)z1 + b1) > s1) {
    return BREP_ERR_DEGENERATE;
  }
  i64 t0x = inp->t0x; i64 t0y = inp->t0y; i64 t0z = inp->t0z;
  i64 t1x = inp->t1x; i64 t1y = inp->t1y; i64 t1z = inp->t1z;
  if (((u64)t0x + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)t0y + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)t0z + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)t1x + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)t1y + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN ||
      ((u64)t1z + BREP_VKST_GRAD_BOUND) > BREP_VKST_GRAD_SPAN) {
    return BREP_ERR_DEGENERATE;
  }
  if ((t0x == 0LL && t0y == 0LL && t0z == 0LL) ||
      (t1x == 0LL && t1y == 0LL && t1z == 0LL)) {
    return BREP_ERR_DEGENERATE;
  }
  u64 w = 3ULL * q0 * q1 * cd;
  i64 k0 = (i64)(3ULL * q1 * cd);
  i64 k1 = (i64)(3ULL * q0 * cd);
  i64 kt = (i64)(q0 * q1 * cn);
  i64 b0x = k0 * x0; i64 b0y = k0 * y0; i64 b0z = k0 * z0;
  i64 b1x = b0x + kt * t0x; i64 b1y = b0y + kt * t0y; i64 b1z = b0z + kt * t0z;
  i64 b3x = k1 * x1; i64 b3y = k1 * y1; i64 b3z = k1 * z1;
  i64 b2x = b3x - kt * t1x; i64 b2y = b3y - kt * t1y; i64 b2z = b3z - kt * t1z;
  i64 mnx = b0x; i64 mxx = b0x;
  if (b1x < mnx) mnx = b1x; if (b1x > mxx) mxx = b1x;
  if (b2x < mnx) mnx = b2x; if (b2x > mxx) mxx = b2x;
  if (b3x < mnx) mnx = b3x; if (b3x > mxx) mxx = b3x;
  i64 mny = b0y; i64 mxy = b0y;
  if (b1y < mny) mny = b1y; if (b1y > mxy) mxy = b1y;
  if (b2y < mny) mny = b2y; if (b2y > mxy) mxy = b2y;
  if (b3y < mny) mny = b3y; if (b3y > mxy) mxy = b3y;
  i64 mnz = b0z; i64 mxz = b0z;
  if (b1z < mnz) mnz = b1z; if (b1z > mxz) mxz = b1z;
  if (b2z < mnz) mnz = b2z; if (b2z > mxz) mxz = b2z;
  if (b3z < mnz) mnz = b3z; if (b3z > mxz) mxz = b3z;
  out->b0x = b0x; out->b0y = b0y; out->b0z = b0z;
  out->b1x = b1x; out->b1y = b1y; out->b1z = b1z;
  out->b2x = b2x; out->b2y = b2y; out->b2z = b2z;
  out->b3x = b3x; out->b3y = b3y; out->b3z = b3z;
  out->w_den = w;
  out->min_x = brep_vkst_floor_div_u64(mnx, w);
  out->min_y = brep_vkst_floor_div_u64(mny, w);
  out->min_z = brep_vkst_floor_div_u64(mnz, w);
  out->max_x = 0LL - brep_vkst_floor_div_u64(0LL - mxx, w);
  out->max_y = 0LL - brep_vkst_floor_div_u64(0LL - mxy, w);
  out->max_z = 0LL - brep_vkst_floor_div_u64(0LL - mxz, w);
  out->pad = 0ULL;
  return BREP_OK;
}
"

def brepVKernelSsiTraceMod : Module :=
  { fns := brepVKernelSsiTrace_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
