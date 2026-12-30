/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.NurbsSsiHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.NurbsSsiHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Pure-GPR Verified B-Spline & NURBS Core + Intersection & Ray Classification Engine
  (`BRep/Src/NurbsSsi.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
`<= 5` GPR args/fn Extended C0 kernel (`7` exported public APIs + focused helpers):
1. `brep_nurbs_eval_rat_curve` — exact clamped rational B-spline evaluator + hodograph tangent.
2. `brep_nurbs_knot_insert_curve` — exact rational Böhm knot insertion / Bézier extraction.
3. `brep_nurbs_subdivide_patch_uv` — exact rational de Casteljau midpoint subdivision + AABB.
4. `brep_nurbs_revolve_curve_patch` — exact 4-quadrant `(1,1,2)` revolved NURBS patches.
5. `brep_nurbs_analytic_hull_prune` — exact Analytic ∩ NURBS sign-exclusion gate
   (`Plane`..`Sphere`).
6. `brep_nurbs_patch_pair_prune_and_cone` — exact NURBS ∩ NURBS AABB + normal-cone transversality.
7. `brep_nurbs_ray_patch_krawczyk_cert` — exact 3D Ray–NURBS AABB exclusion + Krawczyk certifier.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.NurbsSsi

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

brep_c0! brepNurbsSsi "
#include \"brep_nurbs_ssi_types.h\"

/* ============================================================================
 * Group 0: Exact Integer Division, Interval Arithmetic & Validation Helpers
 * ============================================================================ */

/* 1. Exact floor(v / d) for |v| <= 2^61 and d >= 1 (unsigned division only). */
i64 brep_nurbs_floor_div(i64 v, u64 d) {
  if (v >= 0LL) {
    u64 q = ((u64)v) / d;
    return (i64)q;
  }
  u64 av = 0ULL - (u64)v;
  u64 q = av / d;
  u64 r = av - q * d;
  if (r != 0ULL) return 0LL - (i64)(q + 1ULL);
  return 0LL - (i64)q;
}

/* 2. Exact ceil(v / d) = -floor((-v) / d) for |v| <= 2^61 and d >= 1. */
i64 brep_nurbs_ceil_div(i64 v, u64 d) {
  return 0LL - brep_nurbs_floor_div(0LL - v, d);
}

/* 3. Exact interval product endpoint (is_max=0 -> min, is_max=1 -> max). */
i64 brep_nurbs_iv_mul(i64 a_lo, i64 a_hi, i64 b_lo, i64 b_hi, u64 is_max) {
  i64 p0 = a_lo * b_lo;
  i64 p1 = a_lo * b_hi;
  i64 p2 = a_hi * b_lo;
  i64 p3 = a_hi * b_hi;
  i64 res = p0;
  if (is_max == 0ULL) {
    if (p1 < res) res = p1;
    if (p2 < res) res = p2;
    if (p3 < res) res = p3;
  } else {
    if (p1 > res) res = p1;
    if (p2 > res) res = p2;
    if (p3 > res) res = p3;
  }
  return res;
}

/* 4. Exact min of x^2 on [lo, hi] (caller ensures lo <= hi, |lo|,|hi| <= 2^30). */
i64 brep_nurbs_min_sq(i64 lo, i64 hi) {
  if (lo > 0LL) return lo * lo;
  if (hi < 0LL) return hi * hi;
  return 0LL;
}

/* 5. Exact max of x^2 on [lo, hi] (caller ensures |lo|,|hi| <= 2^30). */
i64 brep_nurbs_max_sq(i64 lo, i64 hi) {
  i64 a = lo * lo;
  i64 b = hi * hi;
  if (a >= b) return a;
  return b;
}

/* 6. Validate clamped rational B-spline curve within caller-supplied bounds. */
u64 brep_nurbs_check_curve(const BrepNurbsCurve *c, u64 max_ctrl,
                           u64 coord_bnd, u64 w_bnd) {
  if ((u64)c == 0ULL) return BREP_NURBS_FAIL;
  u64 deg = c->deg;
  u64 n = c->n_ctrl;
  i64 ks = c->knot_scale;
  if (deg < 1ULL || deg > 3ULL) return BREP_NURBS_FAIL;
  if (n < deg + 1ULL || n > max_ctrl) return BREP_NURBS_FAIL;
  if (ks < 1LL || ks > 8LL) return BREP_NURBS_FAIL;
  u64 span = coord_bnd + coord_bnd;
  u64 i = 0ULL;
  while (i < n) {
    i64 wx = c->ctrl[i].wx;
    i64 wy = c->ctrl[i].wy;
    i64 wz = c->ctrl[i].wz;
    i64 w  = c->ctrl[i].w;
    if (((u64)wx + coord_bnd) > span) return BREP_NURBS_FAIL;
    if (((u64)wy + coord_bnd) > span) return BREP_NURBS_FAIL;
    if (((u64)wz + coord_bnd) > span) return BREP_NURBS_FAIL;
    if (w < 1LL || (u64)w > w_bnd) return BREP_NURBS_FAIL;
    i = i + 1ULL;
  }
  u64 m = n + deg + 1ULL;
  u64 j = 0ULL;
  while (j < m) {
    i64 kj = c->knots[j];
    if (j <= deg && kj != 0LL) return BREP_NURBS_FAIL;
    if (j >= n && kj != ks) return BREP_NURBS_FAIL;
    if (kj < 0LL || kj > ks) return BREP_NURBS_FAIL;
    if (j > 0ULL && c->knots[j - 1ULL] > kj) return BREP_NURBS_FAIL;
    j = j + 1ULL;
  }
  if (c->knots[n - 1ULL] >= ks) return BREP_NURBS_FAIL;
  return BREP_NURBS_OK;
}

/* 7. Validate tensor-product rational Bezier patch within caller bounds. */
u64 brep_nurbs_check_patch(const BrepNurbsPatch *p, u64 coord_bnd, u64 w_bnd) {
  if ((u64)p == 0ULL) return BREP_NURBS_FAIL;
  u64 du = p->deg_u;
  u64 dv = p->deg_v;
  if (du < 1ULL || du > 3ULL) return BREP_NURBS_FAIL;
  if (dv < 1ULL || dv > 3ULL) return BREP_NURBS_FAIL;
  u64 span = coord_bnd + coord_bnd;
  u64 i = 0ULL;
  while (i <= du) {
    u64 j = 0ULL;
    while (j <= dv) {
      u64 idx = (i << 2ULL) + j;
      i64 wx = p->ctrl[idx].wx;
      i64 wy = p->ctrl[idx].wy;
      i64 wz = p->ctrl[idx].wz;
      i64 w  = p->ctrl[idx].w;
      if (((u64)wx + coord_bnd) > span) return BREP_NURBS_FAIL;
      if (((u64)wy + coord_bnd) > span) return BREP_NURBS_FAIL;
      if (((u64)wz + coord_bnd) > span) return BREP_NURBS_FAIL;
      if (w < 1LL || (u64)w > w_bnd) return BREP_NURBS_FAIL;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* 8. Validate right-handed orthonormal frame in BrepVkabSurf. */
u64 brep_nurbs_check_frame(const BrepVkabSurf *f, u64 sc_max, u64 c_bnd) {
  if ((u64)f == 0ULL) return BREP_NURBS_FAIL;
  u64 sc = f->frame_scale;
  if (sc == 0ULL || sc > sc_max) return BREP_NURBS_FAIL;
  u64 c_span = c_bnd + c_bnd;
  u64 f_span = sc_max + sc_max;
  if (((u64)f->cx + c_bnd) > c_span) return BREP_NURBS_FAIL;
  if (((u64)f->cy + c_bnd) > c_span) return BREP_NURBS_FAIL;
  if (((u64)f->cz + c_bnd) > c_span) return BREP_NURBS_FAIL;
  i64 ux = f->ux; i64 uy = f->uy; i64 uz = f->uz;
  i64 vx = f->vx; i64 vy = f->vy; i64 vz = f->vz;
  i64 wx = f->wx; i64 wy = f->wy; i64 wz = f->wz;
  if (((u64)ux + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)uy + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)uz + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)vx + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)vy + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)vz + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)wx + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)wy + sc_max) > f_span) return BREP_NURBS_FAIL;
  if (((u64)wz + sc_max) > f_span) return BREP_NURBS_FAIL;
  i64 sci = (i64)sc;
  i64 s2 = sci * sci;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_NURBS_FAIL;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_NURBS_FAIL;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_NURBS_FAIL;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_NURBS_FAIL;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_NURBS_FAIL;
  if (wx * ux + wy * uy + wz * uz != 0LL) return BREP_NURBS_FAIL;
  i64 det = (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz;
  if (det != s2 * sci) return BREP_NURBS_FAIL;
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 1: Export 1 — Exact Rational B-Spline Evaluation & Hodograph Tangent
 * ============================================================================ */

/* 9. Find active non-empty knot span k in [deg, n_ctrl - 1] for t = t_num / t_den in [0, 1]. */
u64 brep_nurbs_find_span(const BrepNurbsCurve *c, i64 t_num, i64 t_den) {
  u64 deg = c->deg;
  u64 n = c->n_ctrl;
  if (t_num == t_den) return n - 1ULL;
  i64 tau_q = c->knot_scale * t_num;
  u64 k = deg;
  while (k + 1ULL < n) {
    if (tau_q < t_den * c->knots[k + 1ULL]) return k;
    k = k + 1ULL;
  }
  return n - 1ULL;
}

/* 10. Exact degree-1 de Boor evaluation + tangent at span k. */
u64 brep_nurbs_eval_deg1(const BrepNurbsCurve *c, u64 k, i64 t_num, i64 t_den,
                         BrepNurbsEvalOut *out) {
  i64 tau_q = c->knot_scale * t_num;
  i64 a0 = t_den * c->knots[k + 1ULL] - tau_q;
  i64 a1 = tau_q - t_den * c->knots[k];
  i64 x0 = c->ctrl[k - 1ULL].wx; i64 y0 = c->ctrl[k - 1ULL].wy;
  i64 z0 = c->ctrl[k - 1ULL].wz; i64 w0 = c->ctrl[k - 1ULL].w;
  i64 x1 = c->ctrl[k].wx;        i64 y1 = c->ctrl[k].wy;
  i64 z1 = c->ctrl[k].wz;        i64 w1 = c->ctrl[k].w;
  out->x  = a0 * x0 + a1 * x1;
  out->y  = a0 * y0 + a1 * y1;
  out->z  = a0 * z0 + a1 * z1;
  out->w  = a0 * w0 + a1 * w1;
  out->dx = w0 * x1 - x0 * w1;
  out->dy = w0 * y1 - y0 * w1;
  out->dz = w0 * z1 - z0 * w1;
  out->pad = 0LL;
  return BREP_NURBS_OK;
}

/* 11. Exact degree-2 de Boor evaluation + tangent at span k. */
u64 brep_nurbs_eval_deg2(const BrepNurbsCurve *c, u64 k, i64 t_num, i64 t_den,
                         BrepNurbsEvalOut *out) {
  i64 tau_q = c->knot_scale * t_num;
  i64 uk_m1 = c->knots[k - 1ULL];
  i64 uk    = c->knots[k];
  i64 uk_p1 = c->knots[k + 1ULL];
  i64 uk_p2 = c->knots[k + 2ULL];
  i64 d0 = uk_p1 - uk_m1;
  i64 d1 = uk_p2 - uk;
  i64 r00 = t_den * uk_p1 - tau_q; i64 r01 = tau_q - t_den * uk_m1;
  i64 r10 = t_den * uk_p2 - tau_q; i64 r11 = tau_q - t_den * uk;
  i64 q0x = r00 * c->ctrl[k - 2ULL].wx + r01 * c->ctrl[k - 1ULL].wx;
  i64 q0y = r00 * c->ctrl[k - 2ULL].wy + r01 * c->ctrl[k - 1ULL].wy;
  i64 q0z = r00 * c->ctrl[k - 2ULL].wz + r01 * c->ctrl[k - 1ULL].wz;
  i64 q0w = r00 * c->ctrl[k - 2ULL].w  + r01 * c->ctrl[k - 1ULL].w;
  i64 q1x = r10 * c->ctrl[k - 1ULL].wx + r11 * c->ctrl[k].wx;
  i64 q1y = r10 * c->ctrl[k - 1ULL].wy + r11 * c->ctrl[k].wy;
  i64 q1z = r10 * c->ctrl[k - 1ULL].wz + r11 * c->ctrl[k].wz;
  i64 q1w = r10 * c->ctrl[k - 1ULL].w  + r11 * c->ctrl[k].w;
  i64 c0 = (t_den * uk_p1 - tau_q) * d1;
  i64 c1 = (tau_q - t_den * uk) * d0;
  out->x  = c0 * q0x + c1 * q1x;
  out->y  = c0 * q0y + c1 * q1y;
  out->z  = c0 * q0z + c1 * q1z;
  out->w  = c0 * q0w + c1 * q1w;
  out->dx = q0w * q1x - q0x * q1w;
  out->dy = q0w * q1y - q0y * q1w;
  out->dz = q0w * q1z - q0z * q1w;
  out->pad = 0LL;
  return BREP_NURBS_OK;
}

/* 12. Exact degree-3 de Boor level-2 point helper (is_q1=0 -> Q0, is_q1=1 -> Q1). */
i64 brep_nurbs_deg3_q_comp(const BrepNurbsCurve *c, u64 k_comp, i64 t_num, i64 t_den,
                           u64 is_q1) {
  u64 k = k_comp >> 2ULL;
  u64 comp = k_comp & 3ULL;
  i64 tau_q = c->knot_scale * t_num;
  u64 base = (is_q1 == 0ULL) ? (k - 3ULL) : (k - 2ULL);
  i64 p0 = (comp == 0ULL) ? c->ctrl[base].wx :
           (comp == 1ULL) ? c->ctrl[base].wy :
           (comp == 2ULL) ? c->ctrl[base].wz : c->ctrl[base].w;
  i64 p1 = (comp == 0ULL) ? c->ctrl[base + 1ULL].wx :
           (comp == 1ULL) ? c->ctrl[base + 1ULL].wy :
           (comp == 2ULL) ? c->ctrl[base + 1ULL].wz : c->ctrl[base + 1ULL].w;
  i64 p2 = (comp == 0ULL) ? c->ctrl[base + 2ULL].wx :
           (comp == 1ULL) ? c->ctrl[base + 2ULL].wy :
           (comp == 2ULL) ? c->ctrl[base + 2ULL].wz : c->ctrl[base + 2ULL].w;
  u64 kb = (is_q1 == 0ULL) ? (k - 2ULL) : (k - 1ULL);
  i64 u0 = c->knots[kb];
  i64 u1 = c->knots[kb + 1ULL];
  i64 u3 = c->knots[kb + 3ULL];
  i64 u4 = c->knots[kb + 4ULL];
  i64 da = u3 - u0;
  i64 db = u4 - u1;
  i64 ra = (t_den * u3 - tau_q) * p0 + (tau_q - t_den * u0) * p1;
  i64 rb = (t_den * u4 - tau_q) * p1 + (tau_q - t_den * u1) * p2;
  return (t_den * u3 - tau_q) * db * ra + (tau_q - t_den * u1) * da * rb;
}

/* 13. Exact degree-3 de Boor evaluation + tangent at span k. */
u64 brep_nurbs_eval_deg3(const BrepNurbsCurve *c, u64 k, i64 t_num, i64 t_den,
                         BrepNurbsEvalOut *out) {
  u64 kb = k << 2ULL;
  i64 q0x = brep_nurbs_deg3_q_comp(c, kb,        t_num, t_den, 0ULL);
  i64 q0y = brep_nurbs_deg3_q_comp(c, kb + 1ULL, t_num, t_den, 0ULL);
  i64 q0z = brep_nurbs_deg3_q_comp(c, kb + 2ULL, t_num, t_den, 0ULL);
  i64 q0w = brep_nurbs_deg3_q_comp(c, kb + 3ULL, t_num, t_den, 0ULL);
  i64 q1x = brep_nurbs_deg3_q_comp(c, kb,        t_num, t_den, 1ULL);
  i64 q1y = brep_nurbs_deg3_q_comp(c, kb + 1ULL, t_num, t_den, 1ULL);
  i64 q1z = brep_nurbs_deg3_q_comp(c, kb + 2ULL, t_num, t_den, 1ULL);
  i64 q1w = brep_nurbs_deg3_q_comp(c, kb + 3ULL, t_num, t_den, 1ULL);
  i64 tau_q = c->knot_scale * t_num;
  i64 d0 = c->knots[k + 1ULL] - c->knots[k - 2ULL];
  i64 d2 = c->knots[k + 3ULL] - c->knots[k];
  i64 d20 = c->knots[k + 1ULL] - c->knots[k - 1ULL];
  i64 d21 = c->knots[k + 2ULL] - c->knots[k];
  i64 c0 = (t_den * c->knots[k + 1ULL] - tau_q) * (d2 * d21);
  i64 c1 = (tau_q - t_den * c->knots[k]) * (d0 * d20);
  out->x  = c0 * q0x + c1 * q1x;
  out->y  = c0 * q0y + c1 * q1y;
  out->z  = c0 * q0z + c1 * q1z;
  out->w  = c0 * q0w + c1 * q1w;
  out->dx = q0w * q1x - q0x * q1w;
  out->dy = q0w * q1y - q0y * q1w;
  out->dz = q0w * q1z - q0z * q1w;
  out->pad = 0LL;
  return BREP_NURBS_OK;
}

/* 14. [EXPORT 1] Exact rational B-spline / Bezier curve evaluation + hodograph tangent. */
u64 brep_nurbs_eval_rat_curve(const BrepNurbsCurve *c, i64 t_num, i64 t_den,
                              BrepNurbsEvalOut *out) {
  if ((u64)out == 0ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_curve(c, 16ULL, 65536ULL, 2048ULL) != BREP_NURBS_OK) {
    return BREP_NURBS_FAIL;
  }
  if (t_den < 1LL || t_den > 10LL) return BREP_NURBS_FAIL;
  if (t_num < 0LL || t_num > t_den) return BREP_NURBS_FAIL;
  u64 k = brep_nurbs_find_span(c, t_num, t_den);
  u64 deg = c->deg;
  if (deg == 1ULL) return brep_nurbs_eval_deg1(c, k, t_num, t_den, out);
  if (deg == 2ULL) return brep_nurbs_eval_deg2(c, k, t_num, t_den, out);
  return brep_nurbs_eval_deg3(c, k, t_num, t_den, out);
}

/* ============================================================================
 * Group 2: Export 2 — Exact Rational Böhm Knot Insertion / Bézier Extraction
 * ============================================================================ */

/* 15. Write scaled inserted knot vector into out_c->knots. */
u64 brep_nurbs_insert_knots(const BrepNurbsCurve *in_c, u64 k, i64 t_num, i64 t_den,
                            BrepNurbsCurve *out_c) {
  u64 m = in_c->n_ctrl + in_c->deg + 1ULL;
  i64 tau_q = in_c->knot_scale * t_num;
  u64 i = 0ULL;
  while (i <= k) {
    out_c->knots[i] = in_c->knots[i] * t_den;
    i = i + 1ULL;
  }
  out_c->knots[k + 1ULL] = tau_q;
  i = k + 2ULL;
  while (i <= m) {
    out_c->knots[i] = in_c->knots[i - 1ULL] * t_den;
    i = i + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* 16. Write exact integer-scaled Böhm-inserted weighted control polygon into out_c->ctrl. */
u64 brep_nurbs_insert_ctrl(const BrepNurbsCurve *in_c, u64 k, i64 t_num, i64 t_den,
                           BrepNurbsCurve *out_c) {
  u64 deg = in_c->deg;
  u64 n = in_c->n_ctrl;
  i64 tau_q = in_c->knot_scale * t_num;
  i64 d0 = in_c->knots[k + 1ULL] - in_c->knots[k + 1ULL - deg];
  i64 d1 = (deg >= 2ULL) ? (in_c->knots[k + 2ULL] - in_c->knots[k + 2ULL - deg]) : 1LL;
  i64 d2 = (deg == 3ULL) ? (in_c->knots[k + 3ULL] - in_c->knots[k]) : 1LL;
  i64 d_all = t_den * d0 * d1 * d2;
  u64 first_aff = k + 1ULL - deg;
  u64 i = 0ULL;
  while (i <= n) {
    if (i < first_aff) {
      out_c->ctrl[i].wx = d_all * in_c->ctrl[i].wx;
      out_c->ctrl[i].wy = d_all * in_c->ctrl[i].wy;
      out_c->ctrl[i].wz = d_all * in_c->ctrl[i].wz;
      out_c->ctrl[i].w  = d_all * in_c->ctrl[i].w;
    } else if (i <= k) {
      u64 off = i - first_aff;
      i64 other = (off == 0ULL) ? (d1 * d2) : (off == 1ULL) ? (d0 * d2) : (d0 * d1);
      i64 rem = t_den * in_c->knots[i + deg] - tau_q;
      i64 num = tau_q - t_den * in_c->knots[i];
      out_c->ctrl[i].wx = other * (rem * in_c->ctrl[i - 1ULL].wx + num * in_c->ctrl[i].wx);
      out_c->ctrl[i].wy = other * (rem * in_c->ctrl[i - 1ULL].wy + num * in_c->ctrl[i].wy);
      out_c->ctrl[i].wz = other * (rem * in_c->ctrl[i - 1ULL].wz + num * in_c->ctrl[i].wz);
      out_c->ctrl[i].w  = other * (rem * in_c->ctrl[i - 1ULL].w  + num * in_c->ctrl[i].w);
    } else {
      out_c->ctrl[i].wx = d_all * in_c->ctrl[i - 1ULL].wx;
      out_c->ctrl[i].wy = d_all * in_c->ctrl[i - 1ULL].wy;
      out_c->ctrl[i].wz = d_all * in_c->ctrl[i - 1ULL].wz;
      out_c->ctrl[i].w  = d_all * in_c->ctrl[i - 1ULL].w;
    }
    i = i + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* 17. [EXPORT 2] Exact rational Böhm knot insertion on a clamped degree <= 3 NURBS curve. */
u64 brep_nurbs_knot_insert_curve(const BrepNurbsCurve *in_c, i64 t_num, i64 t_den,
                                 BrepNurbsCurve *out_c) {
  if ((u64)out_c == 0ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_curve(in_c, 15ULL, 4096ULL, 256ULL) != BREP_NURBS_OK) {
    return BREP_NURBS_FAIL;
  }
  if (t_den < 1LL || t_den > 8LL) return BREP_NURBS_FAIL;
  if (t_num <= 0LL || t_num >= t_den) return BREP_NURBS_FAIL;
  u64 k = brep_nurbs_find_span(in_c, t_num, t_den);
  out_c->deg = in_c->deg;
  out_c->n_ctrl = in_c->n_ctrl + 1ULL;
  out_c->knot_scale = in_c->knot_scale * t_den;
  out_c->pad = 0ULL;
  brep_nurbs_insert_knots(in_c, k, t_num, t_den, out_c);
  brep_nurbs_insert_ctrl(in_c, k, t_num, t_den, out_c);
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 3: Export 3 — Exact Rational de Casteljau Midpoint Patch Subdivision + AABB
 * ============================================================================ */

/* 18. Exact convex-hull AABB axis bound for a validated patch (scale_den = 1024). */
i64 brep_nurbs_patch_axis_bound(const BrepNurbsPatch *p, u64 axis, u64 is_max) {
  u64 du = p->deg_u;
  u64 dv = p->deg_v;
  i64 acc = 0LL;
  u64 first = 1ULL;
  u64 i = 0ULL;
  while (i <= du) {
    u64 j = 0ULL;
    while (j <= dv) {
      u64 idx = (i << 2ULL) + j;
      i64 coord = (axis == 0ULL) ? p->ctrl[idx].wx :
                  (axis == 1ULL) ? p->ctrl[idx].wy : p->ctrl[idx].wz;
      u64 w = (u64)p->ctrl[idx].w;
      i64 num = coord * BREP_NURBS_AABB_SCALE;
      i64 v = (is_max == 0ULL) ? brep_nurbs_floor_div(num, w) : brep_nurbs_ceil_div(num, w);
      if (first != 0ULL) {
        acc = v;
        first = 0ULL;
      } else if (is_max == 0ULL) {
        if (v < acc) acc = v;
      } else {
        if (v > acc) acc = v;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return acc;
}

/* 19. Populate exact tight convex-hull 3D AABB (scale_den = 1024) for patch p. */
u64 brep_nurbs_patch_write_aabb(const BrepNurbsPatch *p, BrepNurbsBox3 *box) {
  box->xmin = brep_nurbs_patch_axis_bound(p, 0ULL, 0ULL);
  box->xmax = brep_nurbs_patch_axis_bound(p, 0ULL, 1ULL);
  box->ymin = brep_nurbs_patch_axis_bound(p, 1ULL, 0ULL);
  box->ymax = brep_nurbs_patch_axis_bound(p, 1ULL, 1ULL);
  box->zmin = brep_nurbs_patch_axis_bound(p, 2ULL, 0ULL);
  box->zmax = brep_nurbs_patch_axis_bound(p, 2ULL, 1ULL);
  box->scale_den = BREP_NURBS_AABB_SCALE;
  box->pad = 0LL;
  return BREP_NURBS_OK;
}

/* 20. Exact 1D midpoint de Casteljau subdivision (scaled by 2^d) on one patch line. */
u64 brep_nurbs_subdiv_line(const BrepNurbsPatch *in_p, u64 line_info,
                           BrepNurbsPatch *out_lo, BrepNurbsPatch *out_hi) {
  u64 split_dir = line_info >> 3ULL;
  u64 fixed = line_info & 7ULL;
  u64 deg = (split_dir == 0ULL) ? in_p->deg_u : in_p->deg_v;
  u64 i0 = (split_dir == 0ULL) ? fixed : (fixed << 2ULL);
  u64 step = (split_dir == 0ULL) ? 4ULL : 1ULL;
  u64 i1 = i0 + step;
  u64 i2 = i1 + step;
  u64 i3 = i2 + step;
  if (deg == 1ULL) {
    out_lo->ctrl[i0].wx = 2LL * in_p->ctrl[i0].wx;
    out_lo->ctrl[i0].wy = 2LL * in_p->ctrl[i0].wy;
    out_lo->ctrl[i0].wz = 2LL * in_p->ctrl[i0].wz;
    out_lo->ctrl[i0].w  = 2LL * in_p->ctrl[i0].w;
    i64 mx = in_p->ctrl[i0].wx + in_p->ctrl[i1].wx;
    i64 my = in_p->ctrl[i0].wy + in_p->ctrl[i1].wy;
    i64 mz = in_p->ctrl[i0].wz + in_p->ctrl[i1].wz;
    i64 mw = in_p->ctrl[i0].w  + in_p->ctrl[i1].w;
    out_lo->ctrl[i1].wx = mx; out_lo->ctrl[i1].wy = my;
    out_lo->ctrl[i1].wz = mz; out_lo->ctrl[i1].w  = mw;
    out_hi->ctrl[i0].wx = mx; out_hi->ctrl[i0].wy = my;
    out_hi->ctrl[i0].wz = mz; out_hi->ctrl[i0].w  = mw;
    out_hi->ctrl[i1].wx = 2LL * in_p->ctrl[i1].wx;
    out_hi->ctrl[i1].wy = 2LL * in_p->ctrl[i1].wy;
    out_hi->ctrl[i1].wz = 2LL * in_p->ctrl[i1].wz;
    out_hi->ctrl[i1].w  = 2LL * in_p->ctrl[i1].w;
    return BREP_NURBS_OK;
  }
  if (deg == 2ULL) {
    out_lo->ctrl[i0].wx = 4LL * in_p->ctrl[i0].wx;
    out_lo->ctrl[i0].wy = 4LL * in_p->ctrl[i0].wy;
    out_lo->ctrl[i0].wz = 4LL * in_p->ctrl[i0].wz;
    out_lo->ctrl[i0].w  = 4LL * in_p->ctrl[i0].w;
    out_lo->ctrl[i1].wx = 2LL * (in_p->ctrl[i0].wx + in_p->ctrl[i1].wx);
    out_lo->ctrl[i1].wy = 2LL * (in_p->ctrl[i0].wy + in_p->ctrl[i1].wy);
    out_lo->ctrl[i1].wz = 2LL * (in_p->ctrl[i0].wz + in_p->ctrl[i1].wz);
    out_lo->ctrl[i1].w  = 2LL * (in_p->ctrl[i0].w  + in_p->ctrl[i1].w);
    i64 mx = in_p->ctrl[i0].wx + 2LL * in_p->ctrl[i1].wx + in_p->ctrl[i2].wx;
    i64 my = in_p->ctrl[i0].wy + 2LL * in_p->ctrl[i1].wy + in_p->ctrl[i2].wy;
    i64 mz = in_p->ctrl[i0].wz + 2LL * in_p->ctrl[i1].wz + in_p->ctrl[i2].wz;
    i64 mw = in_p->ctrl[i0].w  + 2LL * in_p->ctrl[i1].w  + in_p->ctrl[i2].w;
    out_lo->ctrl[i2].wx = mx; out_lo->ctrl[i2].wy = my;
    out_lo->ctrl[i2].wz = mz; out_lo->ctrl[i2].w  = mw;
    out_hi->ctrl[i0].wx = mx; out_hi->ctrl[i0].wy = my;
    out_hi->ctrl[i0].wz = mz; out_hi->ctrl[i0].w  = mw;
    out_hi->ctrl[i1].wx = 2LL * (in_p->ctrl[i1].wx + in_p->ctrl[i2].wx);
    out_hi->ctrl[i1].wy = 2LL * (in_p->ctrl[i1].wy + in_p->ctrl[i2].wy);
    out_hi->ctrl[i1].wz = 2LL * (in_p->ctrl[i1].wz + in_p->ctrl[i2].wz);
    out_hi->ctrl[i1].w  = 2LL * (in_p->ctrl[i1].w  + in_p->ctrl[i2].w);
    out_hi->ctrl[i2].wx = 4LL * in_p->ctrl[i2].wx;
    out_hi->ctrl[i2].wy = 4LL * in_p->ctrl[i2].wy;
    out_hi->ctrl[i2].wz = 4LL * in_p->ctrl[i2].wz;
    out_hi->ctrl[i2].w  = 4LL * in_p->ctrl[i2].w;
    return BREP_NURBS_OK;
  }
  out_lo->ctrl[i0].wx = 8LL * in_p->ctrl[i0].wx;
  out_lo->ctrl[i0].wy = 8LL * in_p->ctrl[i0].wy;
  out_lo->ctrl[i0].wz = 8LL * in_p->ctrl[i0].wz;
  out_lo->ctrl[i0].w  = 8LL * in_p->ctrl[i0].w;
  out_lo->ctrl[i1].wx = 4LL * (in_p->ctrl[i0].wx + in_p->ctrl[i1].wx);
  out_lo->ctrl[i1].wy = 4LL * (in_p->ctrl[i0].wy + in_p->ctrl[i1].wy);
  out_lo->ctrl[i1].wz = 4LL * (in_p->ctrl[i0].wz + in_p->ctrl[i1].wz);
  out_lo->ctrl[i1].w  = 4LL * (in_p->ctrl[i0].w  + in_p->ctrl[i1].w);
  out_lo->ctrl[i2].wx = 2LL * (in_p->ctrl[i0].wx + 2LL * in_p->ctrl[i1].wx + in_p->ctrl[i2].wx);
  out_lo->ctrl[i2].wy = 2LL * (in_p->ctrl[i0].wy + 2LL * in_p->ctrl[i1].wy + in_p->ctrl[i2].wy);
  out_lo->ctrl[i2].wz = 2LL * (in_p->ctrl[i0].wz + 2LL * in_p->ctrl[i1].wz + in_p->ctrl[i2].wz);
  out_lo->ctrl[i2].w  = 2LL * (in_p->ctrl[i0].w  + 2LL * in_p->ctrl[i1].w  + in_p->ctrl[i2].w);
  i64 mx = in_p->ctrl[i0].wx + 3LL * in_p->ctrl[i1].wx +
           3LL * in_p->ctrl[i2].wx + in_p->ctrl[i3].wx;
  i64 my = in_p->ctrl[i0].wy + 3LL * in_p->ctrl[i1].wy +
           3LL * in_p->ctrl[i2].wy + in_p->ctrl[i3].wy;
  i64 mz = in_p->ctrl[i0].wz + 3LL * in_p->ctrl[i1].wz +
           3LL * in_p->ctrl[i2].wz + in_p->ctrl[i3].wz;
  i64 mw = in_p->ctrl[i0].w  + 3LL * in_p->ctrl[i1].w  + 3LL * in_p->ctrl[i2].w  + in_p->ctrl[i3].w;
  out_lo->ctrl[i3].wx = mx; out_lo->ctrl[i3].wy = my;
  out_lo->ctrl[i3].wz = mz; out_lo->ctrl[i3].w  = mw;
  out_hi->ctrl[i0].wx = mx; out_hi->ctrl[i0].wy = my;
  out_hi->ctrl[i0].wz = mz; out_hi->ctrl[i0].w  = mw;
  out_hi->ctrl[i1].wx = 2LL * (in_p->ctrl[i1].wx + 2LL * in_p->ctrl[i2].wx + in_p->ctrl[i3].wx);
  out_hi->ctrl[i1].wy = 2LL * (in_p->ctrl[i1].wy + 2LL * in_p->ctrl[i2].wy + in_p->ctrl[i3].wy);
  out_hi->ctrl[i1].wz = 2LL * (in_p->ctrl[i1].wz + 2LL * in_p->ctrl[i2].wz + in_p->ctrl[i3].wz);
  out_hi->ctrl[i1].w  = 2LL * (in_p->ctrl[i1].w  + 2LL * in_p->ctrl[i2].w  + in_p->ctrl[i3].w);
  out_hi->ctrl[i2].wx = 4LL * (in_p->ctrl[i2].wx + in_p->ctrl[i3].wx);
  out_hi->ctrl[i2].wy = 4LL * (in_p->ctrl[i2].wy + in_p->ctrl[i3].wy);
  out_hi->ctrl[i2].wz = 4LL * (in_p->ctrl[i2].wz + in_p->ctrl[i3].wz);
  out_hi->ctrl[i2].w  = 4LL * (in_p->ctrl[i2].w  + in_p->ctrl[i3].w);
  out_hi->ctrl[i3].wx = 8LL * in_p->ctrl[i3].wx;
  out_hi->ctrl[i3].wy = 8LL * in_p->ctrl[i3].wy;
  out_hi->ctrl[i3].wz = 8LL * in_p->ctrl[i3].wz;
  out_hi->ctrl[i3].w  = 8LL * in_p->ctrl[i3].w;
  return BREP_NURBS_OK;
}

/* 21. [EXPORT 3] Exact rational de Casteljau midpoint patch subdivision + convex-hull AABBs. */
u64 brep_nurbs_subdivide_patch_uv(const BrepNurbsPatch *in_p, u64 split_dir,
                                  BrepNurbsPatch *out_lo, BrepNurbsPatch *out_hi,
                                  BrepNurbsBox3 *out_boxes) {
  if ((u64)out_lo == 0ULL || (u64)out_hi == 0ULL || (u64)out_boxes == 0ULL) {
    return BREP_NURBS_FAIL;
  }
  if (split_dir > 1ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_patch(in_p, 1048576ULL, 65536ULL) != BREP_NURBS_OK) {
    return BREP_NURBS_FAIL;
  }
  u64 du = in_p->deg_u;
  u64 dv = in_p->deg_v;
  out_lo->deg_u = du; out_lo->deg_v = dv;
  out_hi->deg_u = du; out_hi->deg_v = dv;
  u64 n_lines = (split_dir == 0ULL) ? (dv + 1ULL) : (du + 1ULL);
  u64 line = 0ULL;
  while (line < n_lines) {
    brep_nurbs_subdiv_line(in_p, (split_dir << 3ULL) + line, out_lo, out_hi);
    line = line + 1ULL;
  }
  brep_nurbs_patch_write_aabb(out_lo, out_boxes);
  brep_nurbs_patch_write_aabb(out_hi, out_boxes + 1ULL);
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 4: Export 4 — Verified Rational B-Spline Surface of Revolution
 * ============================================================================ */

/* 22. Emit one exact (1,1,2) stereographic quarter-circle revolved NURBS quadrant q in 0..3. */
u64 brep_nurbs_revolve_quad(const BrepVkabSurf *frame, const BrepNurbsCtrlPt *prof,
                            u64 deg_v, u64 q_idx, BrepNurbsPatch *out_p) {
  i64 e0x = (q_idx == 0ULL) ? frame->ux : (q_idx == 1ULL) ? frame->vx :
            (q_idx == 2ULL) ? (0LL - frame->ux) : (0LL - frame->vx);
  i64 e0y = (q_idx == 0ULL) ? frame->uy : (q_idx == 1ULL) ? frame->vy :
            (q_idx == 2ULL) ? (0LL - frame->uy) : (0LL - frame->vy);
  i64 e0z = (q_idx == 0ULL) ? frame->uz : (q_idx == 1ULL) ? frame->vz :
            (q_idx == 2ULL) ? (0LL - frame->uz) : (0LL - frame->vz);
  i64 e1x = (q_idx == 0ULL) ? frame->vx : (q_idx == 1ULL) ? (0LL - frame->ux) :
            (q_idx == 2ULL) ? (0LL - frame->vx) : frame->ux;
  i64 e1y = (q_idx == 0ULL) ? frame->vy : (q_idx == 1ULL) ? (0LL - frame->uy) :
            (q_idx == 2ULL) ? (0LL - frame->vy) : frame->uy;
  i64 e1z = (q_idx == 0ULL) ? frame->vz : (q_idx == 1ULL) ? (0LL - frame->uz) :
            (q_idx == 2ULL) ? (0LL - frame->vz) : frame->uz;
  i64 sc = (i64)frame->frame_scale;
  out_p->deg_u = 2ULL;
  out_p->deg_v = deg_v;
  u64 j = 0ULL;
  while (j <= deg_v) {
    i64 rj = prof[j].wx;
    i64 zj = prof[j].wy;
    i64 wj = prof[j].w;
    i64 sw = sc * wj;
    i64 ox = sw * frame->cx + zj * frame->wx;
    i64 oy = sw * frame->cy + zj * frame->wy;
    i64 oz = sw * frame->cz + zj * frame->wz;
    out_p->ctrl[j].wx        = ox + rj * e0x;
    out_p->ctrl[j].wy        = oy + rj * e0y;
    out_p->ctrl[j].wz        = oz + rj * e0z;
    out_p->ctrl[j].w         = sw;
    out_p->ctrl[4ULL + j].wx = ox + rj * (e0x + e1x);
    out_p->ctrl[4ULL + j].wy = oy + rj * (e0y + e1y);
    out_p->ctrl[4ULL + j].wz = oz + rj * (e0z + e1z);
    out_p->ctrl[4ULL + j].w  = sw;
    out_p->ctrl[8ULL + j].wx = 2LL * (ox + rj * e1x);
    out_p->ctrl[8ULL + j].wy = 2LL * (oy + rj * e1y);
    out_p->ctrl[8ULL + j].wz = 2LL * (oz + rj * e1z);
    out_p->ctrl[8ULL + j].w  = 2LL * sw;
    j = j + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* 23. [EXPORT 4] Revolve 2D rational profile (r=wx>=0, z=wy, w>0) into 4 exact NURBS quadrants. */
u64 brep_nurbs_revolve_curve_patch(const BrepVkabSurf *frame, const BrepNurbsCtrlPt *prof,
                                   u64 deg_v, BrepNurbsPatch *out_quads) {
  if ((u64)prof == 0ULL || (u64)out_quads == 0ULL) return BREP_NURBS_FAIL;
  if (deg_v < 1ULL || deg_v > 3ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_frame(frame, 1024ULL, 16384ULL) != BREP_NURBS_OK) {
    return BREP_NURBS_FAIL;
  }
  u64 j = 0ULL;
  while (j <= deg_v) {
    i64 rj = prof[j].wx;
    i64 zj = prof[j].wy;
    i64 wj = prof[j].w;
    if (rj < 0LL || rj > 16384LL) return BREP_NURBS_FAIL;
    if (((u64)zj + 16384ULL) > 32768ULL) return BREP_NURBS_FAIL;
    if (wj < 1LL || wj > 1024LL) return BREP_NURBS_FAIL;
    j = j + 1ULL;
  }
  u64 q = 0ULL;
  while (q < 4ULL) {
    brep_nurbs_revolve_quad(frame, prof, deg_v, q, out_quads + q);
    q = q + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 5: Export 5 — Verified Analytic ∩ NURBS Sign-Exclusion & Incidence Gate
 * ============================================================================ */

/* 24. Exact homogeneous local coordinate w * l_axis(P) on orthonormal surface frame. */
i64 brep_nurbs_local_hl(const BrepVkabSurf *surf, const BrepNurbsCtrlPt *pt, u64 axis) {
  i64 w = pt->w;
  i64 dx = pt->wx - w * surf->cx;
  i64 dy = pt->wy - w * surf->cy;
  i64 dz = pt->wz - w * surf->cz;
  if (axis == 0ULL) return dx * surf->ux + dy * surf->uy + dz * surf->uz;
  if (axis == 1ULL) return dx * surf->vx + dy * surf->vy + dz * surf->vz;
  return dx * surf->wx + dy * surf->wy + dz * surf->wz;
}

/* 25. [EXPORT 5] Verified Analytic (Plane/Cyl/Cone/Sphere) ∩ NURBS sign-exclusion gate. */
u64 brep_nurbs_analytic_hull_prune(const BrepVkabSurf *surf, const BrepNurbsPatch *patch,
                                   i64 *out_class) {
  if ((u64)surf == 0ULL || (u64)patch == 0ULL || (u64)out_class == 0ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_frame(surf, 64ULL, 1024ULL) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  u64 kind = (u64)surf->kind;
  if (kind > (u64)BREP_VKAB_SURF_SPHERE) return BREP_NURBS_FAIL;
  i64 r1 = surf->r1;
  i64 r2 = surf->r2;
  if (((u64)r1 + 256ULL) > 512ULL || ((u64)r2 + 256ULL) > 512ULL) return BREP_NURBS_FAIL;
  if ((kind == (u64)BREP_VKAB_SURF_CYLINDER || kind == (u64)BREP_VKAB_SURF_SPHERE) &&
      r1 <= 0LL) {
    return BREP_NURBS_FAIL;
  }
  if (kind == (u64)BREP_VKAB_SURF_CONE && (r1 <= 0LL || r2 <= 0LL)) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_patch(patch, 4096ULL, 64ULL) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  u64 du = patch->deg_u;
  u64 dv = patch->deg_v;
  i64 sc = (i64)surf->frame_scale;
  i64 sr1 = sc * r1;
  i64 sr1_2 = sr1 * sr1;
  u64 all_pos = 1ULL;
  u64 all_neg = 1ULL;
  u64 first = 1ULL;
  i64 lx_lo = 0LL; i64 lx_hi = 0LL;
  i64 ly_lo = 0LL; i64 ly_hi = 0LL;
  i64 lz_lo = 0LL; i64 lz_hi = 0LL;
  u64 i = 0ULL;
  while (i <= du) {
    u64 j = 0ULL;
    while (j <= dv) {
      const BrepNurbsCtrlPt *pt = patch->ctrl + ((i << 2ULL) + j);
      i64 hlx = brep_nurbs_local_hl(surf, pt, 0ULL);
      i64 hly = brep_nurbs_local_hl(surf, pt, 1ULL);
      i64 hlz = brep_nurbs_local_hl(surf, pt, 2ULL);
      i64 w = pt->w;
      u64 uw = (u64)w;
      if (kind == (u64)BREP_VKAB_SURF_PLANE) {
        if (hlz <= 0LL) all_pos = 0ULL;
        if (hlz >= 0LL) all_neg = 0ULL;
      } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
        i64 rhs = (w * sr1) * (w * sr1);
        if (hlx * hlx + hly * hly >= rhs) all_neg = 0ULL;
      } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
        i64 rhs = (w * sr1) * (w * sr1);
        if (hlx * hlx + hly * hly + hlz * hlz >= rhs) all_neg = 0ULL;
      }
      i64 x0 = brep_nurbs_floor_div(hlx, uw); i64 x1 = brep_nurbs_ceil_div(hlx, uw);
      i64 y0 = brep_nurbs_floor_div(hly, uw); i64 y1 = brep_nurbs_ceil_div(hly, uw);
      i64 z0 = brep_nurbs_floor_div(hlz, uw); i64 z1 = brep_nurbs_ceil_div(hlz, uw);
      if (first != 0ULL) {
        lx_lo = x0; lx_hi = x1; ly_lo = y0; ly_hi = y1; lz_lo = z0; lz_hi = z1;
        first = 0ULL;
      } else {
        if (x0 < lx_lo) lx_lo = x0;
        if (x1 > lx_hi) lx_hi = x1;
        if (y0 < ly_lo) ly_lo = y0;
        if (y1 > ly_hi) ly_hi = y1;
        if (z0 < lz_lo) lz_lo = z0;
        if (z1 > lz_hi) lz_hi = z1;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    if (all_pos != 0ULL) { *out_class = BREP_NURBS_PRUNE_POS; return BREP_NURBS_OK; }
    if (all_neg != 0ULL) { *out_class = BREP_NURBS_PRUNE_NEG; return BREP_NURBS_OK; }
    *out_class = BREP_NURBS_MAY_INTERSECT;
    return BREP_NURBS_OK;
  }
  i64 rho2_min = brep_nurbs_min_sq(lx_lo, lx_hi) + brep_nurbs_min_sq(ly_lo, ly_hi);
  i64 rho2_max = brep_nurbs_max_sq(lx_lo, lx_hi) + brep_nurbs_max_sq(ly_lo, ly_hi);
  i64 lz2_min  = brep_nurbs_min_sq(lz_lo, lz_hi);
  i64 lz2_max  = brep_nurbs_max_sq(lz_lo, lz_hi);
  if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    if (all_neg != 0ULL) { *out_class = BREP_NURBS_PRUNE_NEG; return BREP_NURBS_OK; }
    if (rho2_min > sr1_2) { *out_class = BREP_NURBS_PRUNE_POS; return BREP_NURBS_OK; }
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    if (all_neg != 0ULL) { *out_class = BREP_NURBS_PRUNE_NEG; return BREP_NURBS_OK; }
    if (rho2_min + lz2_min > sr1_2) { *out_class = BREP_NURBS_PRUNE_POS; return BREP_NURBS_OK; }
  } else {
    i64 r1_2 = r1 * r1;
    i64 r2_2 = r2 * r2;
    if (r2_2 * rho2_min > r1_2 * lz2_max) {
      *out_class = BREP_NURBS_PRUNE_POS; return BREP_NURBS_OK;
    }
    if (r2_2 * rho2_max < r1_2 * lz2_min) {
      *out_class = BREP_NURBS_PRUNE_NEG; return BREP_NURBS_OK;
    }
  }
  *out_class = BREP_NURBS_MAY_INTERSECT;
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 6: Export 6 — Verified NURBS ∩ NURBS AABB & Normal-Cone Separation Gate
 * ============================================================================ */

/* 26. Exact control-net tangent interval endpoint for Tu (dir=0) or Tv (dir=1). */
i64 brep_nurbs_patch_tan_bound(const BrepNurbsPatch *p, u64 dir_axis, u64 is_max) {
  u64 dir = dir_axis >> 2ULL;
  u64 axis = dir_axis & 3ULL;
  u64 du = p->deg_u;
  u64 dv = p->deg_v;
  i64 w_lo = p->ctrl[0ULL].w; i64 w_hi = w_lo;
  i64 h_lo = (axis == 0ULL) ? p->ctrl[0ULL].wx :
             (axis == 1ULL) ? p->ctrl[0ULL].wy : p->ctrl[0ULL].wz;
  i64 h_hi = h_lo;
  u64 i = 0ULL;
  while (i <= du) {
    u64 j = 0ULL;
    while (j <= dv) {
      u64 idx = (i << 2ULL) + j;
      i64 wv = p->ctrl[idx].w;
      i64 hv = (axis == 0ULL) ? p->ctrl[idx].wx :
               (axis == 1ULL) ? p->ctrl[idx].wy : p->ctrl[idx].wz;
      if (wv < w_lo) w_lo = wv;
      if (wv > w_hi) w_hi = wv;
      if (hv < h_lo) h_lo = hv;
      if (hv > h_hi) h_hi = hv;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 u_lim = (dir == 0ULL) ? (du - 1ULL) : du;
  u64 v_lim = (dir == 0ULL) ? dv : (dv - 1ULL);
  u64 step = (dir == 0ULL) ? 4ULL : 1ULL;
  i64 dw_lo = 0LL; i64 dw_hi = 0LL;
  i64 dh_lo = 0LL; i64 dh_hi = 0LL;
  u64 first = 1ULL;
  i = 0ULL;
  while (i <= u_lim) {
    u64 j = 0ULL;
    while (j <= v_lim) {
      u64 idx0 = (i << 2ULL) + j;
      u64 idx1 = idx0 + step;
      i64 dw = p->ctrl[idx1].w - p->ctrl[idx0].w;
      i64 c0 = (axis == 0ULL) ? p->ctrl[idx0].wx :
               (axis == 1ULL) ? p->ctrl[idx0].wy : p->ctrl[idx0].wz;
      i64 c1 = (axis == 0ULL) ? p->ctrl[idx1].wx :
               (axis == 1ULL) ? p->ctrl[idx1].wy : p->ctrl[idx1].wz;
      i64 dh = c1 - c0;
      if (first != 0ULL) {
        dw_lo = dw; dw_hi = dw; dh_lo = dh; dh_hi = dh;
        first = 0ULL;
      } else {
        if (dw < dw_lo) dw_lo = dw;
        if (dw > dw_hi) dw_hi = dw;
        if (dh < dh_lo) dh_lo = dh;
        if (dh > dh_hi) dh_hi = dh;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  if (is_max == 0ULL) {
    return brep_nurbs_iv_mul(w_lo, w_hi, dh_lo, dh_hi, 0ULL) -
           brep_nurbs_iv_mul(h_lo, h_hi, dw_lo, dw_hi, 1ULL);
  }
  return brep_nurbs_iv_mul(w_lo, w_hi, dh_lo, dh_hi, 1ULL) -
         brep_nurbs_iv_mul(h_lo, h_hi, dw_lo, dw_hi, 0ULL);
}

/* 27. Exact control-net normal-cone interval endpoint N = Tu x Tv for axis 0/1/2. */
i64 brep_nurbs_patch_norm_bound(const BrepNurbsPatch *p, u64 axis, u64 is_max) {
  u64 a = (axis == 0ULL) ? 1ULL : (axis == 1ULL) ? 2ULL : 0ULL;
  u64 b = (axis == 0ULL) ? 2ULL : (axis == 1ULL) ? 0ULL : 1ULL;
  i64 tua_lo = brep_nurbs_patch_tan_bound(p, a, 0ULL);
  i64 tua_hi = brep_nurbs_patch_tan_bound(p, a, 1ULL);
  i64 tub_lo = brep_nurbs_patch_tan_bound(p, b, 0ULL);
  i64 tub_hi = brep_nurbs_patch_tan_bound(p, b, 1ULL);
  i64 tva_lo = brep_nurbs_patch_tan_bound(p, 4ULL + a, 0ULL);
  i64 tva_hi = brep_nurbs_patch_tan_bound(p, 4ULL + a, 1ULL);
  i64 tvb_lo = brep_nurbs_patch_tan_bound(p, 4ULL + b, 0ULL);
  i64 tvb_hi = brep_nurbs_patch_tan_bound(p, 4ULL + b, 1ULL);
  if (is_max == 0ULL) {
    return brep_nurbs_iv_mul(tua_lo, tua_hi, tvb_lo, tvb_hi, 0ULL) -
           brep_nurbs_iv_mul(tub_lo, tub_hi, tva_lo, tva_hi, 1ULL);
  }
  return brep_nurbs_iv_mul(tua_lo, tua_hi, tvb_lo, tvb_hi, 1ULL) -
         brep_nurbs_iv_mul(tub_lo, tub_hi, tva_lo, tva_hi, 0ULL);
}

/* 28. Check whether conservative normal cone N1 x N2 strictly excludes 0 on axis. */
u64 brep_nurbs_cones_transverse_axis(const BrepNurbsPatch *p1, const BrepNurbsPatch *p2,
                                     u64 axis) {
  u64 a = (axis == 0ULL) ? 1ULL : (axis == 1ULL) ? 2ULL : 0ULL;
  u64 b = (axis == 0ULL) ? 2ULL : (axis == 1ULL) ? 0ULL : 1ULL;
  i64 n1a_lo = brep_nurbs_patch_norm_bound(p1, a, 0ULL);
  i64 n1a_hi = brep_nurbs_patch_norm_bound(p1, a, 1ULL);
  i64 n1b_lo = brep_nurbs_patch_norm_bound(p1, b, 0ULL);
  i64 n1b_hi = brep_nurbs_patch_norm_bound(p1, b, 1ULL);
  i64 n2a_lo = brep_nurbs_patch_norm_bound(p2, a, 0ULL);
  i64 n2a_hi = brep_nurbs_patch_norm_bound(p2, a, 1ULL);
  i64 n2b_lo = brep_nurbs_patch_norm_bound(p2, b, 0ULL);
  i64 n2b_hi = brep_nurbs_patch_norm_bound(p2, b, 1ULL);
  if (n1a_lo < 0LL - BREP_NURBS_NORM_SHIFT_LIM || n1a_hi > BREP_NURBS_NORM_SHIFT_LIM ||
      n1b_lo < 0LL - BREP_NURBS_NORM_SHIFT_LIM || n1b_hi > BREP_NURBS_NORM_SHIFT_LIM) {
    n1a_lo = brep_nurbs_floor_div(n1a_lo, BREP_NURBS_NORM_SHIFT_DEN);
    n1a_hi = brep_nurbs_ceil_div(n1a_hi, BREP_NURBS_NORM_SHIFT_DEN);
    n1b_lo = brep_nurbs_floor_div(n1b_lo, BREP_NURBS_NORM_SHIFT_DEN);
    n1b_hi = brep_nurbs_ceil_div(n1b_hi, BREP_NURBS_NORM_SHIFT_DEN);
  }
  if (n2a_lo < 0LL - BREP_NURBS_NORM_SHIFT_LIM || n2a_hi > BREP_NURBS_NORM_SHIFT_LIM ||
      n2b_lo < 0LL - BREP_NURBS_NORM_SHIFT_LIM || n2b_hi > BREP_NURBS_NORM_SHIFT_LIM) {
    n2a_lo = brep_nurbs_floor_div(n2a_lo, BREP_NURBS_NORM_SHIFT_DEN);
    n2a_hi = brep_nurbs_ceil_div(n2a_hi, BREP_NURBS_NORM_SHIFT_DEN);
    n2b_lo = brep_nurbs_floor_div(n2b_lo, BREP_NURBS_NORM_SHIFT_DEN);
    n2b_hi = brep_nurbs_ceil_div(n2b_hi, BREP_NURBS_NORM_SHIFT_DEN);
  }
  i64 c_lo = brep_nurbs_iv_mul(n1a_lo, n1a_hi, n2b_lo, n2b_hi, 0ULL) -
             brep_nurbs_iv_mul(n1b_lo, n1b_hi, n2a_lo, n2a_hi, 1ULL);
  i64 c_hi = brep_nurbs_iv_mul(n1a_lo, n1a_hi, n2b_lo, n2b_hi, 1ULL) -
             brep_nurbs_iv_mul(n1b_lo, n1b_hi, n2a_lo, n2a_hi, 0ULL);
  if (c_lo > 0LL || c_hi < 0LL) return 1ULL;
  return 0ULL;
}

/* 29. [EXPORT 6] Verified NURBS ∩ NURBS AABB disjointness & normal-cone transversality gate. */
u64 brep_nurbs_patch_pair_prune_and_cone(const BrepNurbsPatch *p1, const BrepNurbsPatch *p2,
                                         BrepNurbsPairOut *out) {
  if ((u64)p1 == 0ULL || (u64)p2 == 0ULL || (u64)out == 0ULL) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_patch(p1, 4096ULL, 64ULL) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_patch(p2, 4096ULL, 64ULL) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  u64 axis = 0ULL;
  while (axis < 3ULL) {
    i64 lo1 = brep_nurbs_patch_axis_bound(p1, axis, 0ULL);
    i64 hi1 = brep_nurbs_patch_axis_bound(p1, axis, 1ULL);
    i64 lo2 = brep_nurbs_patch_axis_bound(p2, axis, 0ULL);
    i64 hi2 = brep_nurbs_patch_axis_bound(p2, axis, 1ULL);
    if (hi1 < lo2 || hi2 < lo1) {
      out->status = BREP_NURBS_PAIR_DISJOINT;
      out->axis = axis;
      return BREP_NURBS_OK;
    }
    axis = axis + 1ULL;
  }
  axis = 0ULL;
  while (axis < 3ULL) {
    if (brep_nurbs_cones_transverse_axis(p1, p2, axis) != 0ULL) {
      out->status = BREP_NURBS_PAIR_TRANSVERSE;
      out->axis = axis;
      return BREP_NURBS_OK;
    }
    axis = axis + 1ULL;
  }
  out->status = BREP_NURBS_PAIR_INDET;
  out->axis = 0ULL;
  return BREP_NURBS_OK;
}

/* ============================================================================
 * Group 7: Export 7 — Verified 3D Ray–NURBS AABB Exclusion & Krawczyk Certifier
 * ============================================================================ */

/* 30. Exact Bernstein basis interval endpoint B_{idx,d}([lo_s/16384, hi_s/16384]) * 16384. */
i64 brep_nurbs_bern_bound(u64 d, u64 idx, i64 lo_s, i64 hi_s, u64 is_max) {
  if (d == 0ULL) return BREP_NURBS_BERN_SCALE;
  u64 u = (is_max == 0ULL) ? (u64)lo_s : (u64)hi_s;
  u64 s = (is_max == 0ULL) ? (u64)(BREP_NURBS_BERN_SCALE - hi_s) :
                             (u64)(BREP_NURBS_BERN_SCALE - lo_s);
  u64 rnd = (is_max == 0ULL) ? 0ULL : 16383ULL;
  if (d == 1ULL) {
    return (idx == 0ULL) ? (i64)s : (i64)u;
  }
  if (d == 2ULL) {
    if (idx == 0ULL) return (i64)((s * s + rnd) >> 14ULL);
    if (idx == 1ULL) return (i64)(2ULL * ((u * s + rnd) >> 14ULL));
    return (i64)((u * u + rnd) >> 14ULL);
  }
  if (idx == 0ULL) {
    u64 s2 = (s * s + rnd) >> 14ULL;
    return (i64)((s2 * s + rnd) >> 14ULL);
  }
  if (idx == 1ULL) {
    u64 s2 = (s * s + rnd) >> 14ULL;
    return (i64)(3ULL * ((u * s2 + rnd) >> 14ULL));
  }
  if (idx == 2ULL) {
    u64 u2 = (u * u + rnd) >> 14ULL;
    return (i64)(3ULL * ((u2 * s + rnd) >> 14ULL));
  }
  u64 u2 = (u * u + rnd) >> 14ULL;
  return (i64)((u2 * u + rnd) >> 14ULL);
}

/* 31. Exact patch H/W/dH_u/dW_u/dH_v/dW_v interval endpoint scaled by 16384.
 *     comp_kind: 0..3 = Hx..W, 4..7 = d_u(Hx..W), 8..11 = d_v(Hx..W). */
i64 brep_nurbs_patch_val_iv(const BrepNurbsPatch *p, u64 iv_u, u64 iv_v,
                            u64 comp_kind, u64 is_max) {
  i64 u_lo = (i64)(iv_u >> 16ULL);
  i64 u_hi = (i64)(iv_u & 65535ULL);
  i64 v_lo = (i64)(iv_v >> 16ULL);
  i64 v_hi = (i64)(iv_v & 65535ULL);
  u64 mode = comp_kind >> 2ULL;
  u64 comp = comp_kind & 3ULL;
  u64 du = p->deg_u;
  u64 dv = p->deg_v;
  u64 bu_deg = (mode == 1ULL) ? (du - 1ULL) : du;
  u64 bv_deg = (mode == 2ULL) ? (dv - 1ULL) : dv;
  i64 mult = (mode == 1ULL) ? (i64)du : (mode == 2ULL) ? (i64)dv : 1LL;
  i64 acc = 0LL;
  u64 i = 0ULL;
  while (i <= bu_deg) {
    u64 bu_lo = (u64)brep_nurbs_bern_bound(bu_deg, i, u_lo, u_hi, 0ULL);
    u64 bu_hi = (u64)brep_nurbs_bern_bound(bu_deg, i, u_lo, u_hi, 1ULL);
    u64 j = 0ULL;
    while (j <= bv_deg) {
      u64 bv_lo = (u64)brep_nurbs_bern_bound(bv_deg, j, v_lo, v_hi, 0ULL);
      u64 bv_hi = (u64)brep_nurbs_bern_bound(bv_deg, j, v_lo, v_hi, 1ULL);
      i64 b_lo = (i64)((bu_lo * bv_lo) >> 14ULL);
      i64 b_hi = (i64)((bu_hi * bv_hi + 16383ULL) >> 14ULL);
      u64 idx0 = (i << 2ULL) + j;
      i64 v0 = (comp == 0ULL) ? p->ctrl[idx0].wx : (comp == 1ULL) ? p->ctrl[idx0].wy :
               (comp == 2ULL) ? p->ctrl[idx0].wz : p->ctrl[idx0].w;
      i64 coeff = v0;
      if (mode != 0ULL) {
        u64 idx1 = (mode == 1ULL) ? (idx0 + 4ULL) : (idx0 + 1ULL);
        i64 v1 = (comp == 0ULL) ? p->ctrl[idx1].wx : (comp == 1ULL) ? p->ctrl[idx1].wy :
                 (comp == 2ULL) ? p->ctrl[idx1].wz : p->ctrl[idx1].w;
        coeff = mult * (v1 - v0);
      }
      if (is_max == 0ULL) {
        acc = acc + ((coeff >= 0LL) ? (coeff * b_lo) : (coeff * b_hi));
      } else {
        acc = acc + ((coeff >= 0LL) ? (coeff * b_hi) : (coeff * b_lo));
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return acc;
}

/* 32. Exact residual F(m) or Jacobian J(B) interval endpoint scaled by 16384.
 *     kind_axis: mode*4 + axis where mode=0 -> F(m), 1 -> d_u F(B),
 *     2 -> d_v F(B), 3 -> d_t F(B). */
i64 brep_nurbs_ray_f_iv(const BrepNurbsRay *ray, const BrepNurbsPatch *p,
                        const BrepNurbsRayBox *box, u64 kind_axis, u64 is_max) {
  u64 mode = kind_axis >> 2ULL;
  u64 axis = kind_axis & 3ULL;
  u64 bden = (u64)box->box_den;
  i64 u0 = (mode == 0ULL) ? brep_nurbs_floor_div(box->u_lo + box->u_hi, 2ULL) : box->u_lo;
  i64 u1 = (mode == 0ULL) ? u0 : box->u_hi;
  i64 v0 = (mode == 0ULL) ? brep_nurbs_floor_div(box->v_lo + box->v_hi, 2ULL) : box->v_lo;
  i64 v1 = (mode == 0ULL) ? v0 : box->v_hi;
  i64 t0 = (mode == 0ULL) ? brep_nurbs_floor_div(box->t_lo + box->t_hi, 2ULL) : box->t_lo;
  i64 t1 = (mode == 0ULL) ? t0 : box->t_hi;
  u64 iv_u = (((u64)brep_nurbs_floor_div(u0 * BREP_NURBS_BERN_SCALE, bden)) << 16ULL) |
             ((u64)brep_nurbs_ceil_div(u1 * BREP_NURBS_BERN_SCALE, bden));
  u64 iv_v = (((u64)brep_nurbs_floor_div(v0 * BREP_NURBS_BERN_SCALE, bden)) << 16ULL) |
             ((u64)brep_nurbs_ceil_div(v1 * BREP_NURBS_BERN_SCALE, bden));
  i64 da = (axis == 0ULL) ? ray->dx : (axis == 1ULL) ? ray->dy : ray->dz;
  if (mode == 3ULL) {
    i64 w_lo = brep_nurbs_patch_val_iv(p, iv_u, iv_v, 3ULL, 0ULL);
    i64 w_hi = brep_nurbs_patch_val_iv(p, iv_u, iv_v, 3ULL, 1ULL);
    return brep_nurbs_iv_mul(w_lo, w_hi, 0LL - da, 0LL - da, is_max);
  }
  i64 oa = (axis == 0ULL) ? ray->ox : (axis == 1ULL) ? ray->oy : ray->oz;
  i64 ts_lo = brep_nurbs_floor_div(t0 * BREP_NURBS_BERN_SCALE, bden);
  i64 ts_hi = brep_nurbs_ceil_div(t1 * BREP_NURBS_BERN_SCALE, bden);
  i64 r_lo = oa * BREP_NURBS_BERN_SCALE + brep_nurbs_iv_mul(ts_lo, ts_hi, da, da, 0ULL);
  i64 r_hi = oa * BREP_NURBS_BERN_SCALE + brep_nurbs_iv_mul(ts_lo, ts_hi, da, da, 1ULL);
  u64 h_ck = (mode << 2ULL) + axis;
  u64 w_ck = (mode << 2ULL) + 3ULL;
  i64 h_val = ray->scale_den * brep_nurbs_patch_val_iv(p, iv_u, iv_v, h_ck, is_max);
  i64 w_lo  = brep_nurbs_patch_val_iv(p, iv_u, iv_v, w_ck, 0ULL);
  i64 w_hi  = brep_nurbs_patch_val_iv(p, iv_u, iv_v, w_ck, 1ULL);
  if (is_max == 0ULL) {
    i64 p_hi = brep_nurbs_iv_mul(w_lo, w_hi, r_lo, r_hi, 1ULL);
    return h_val - brep_nurbs_ceil_div(p_hi, 16384ULL);
  }
  i64 p_lo = brep_nurbs_iv_mul(w_lo, w_hi, r_lo, r_hi, 0ULL);
  return h_val - brep_nurbs_floor_div(p_lo, 16384ULL);
}

/* 33. Exact (I - Y * J(B))_{row,col} interval endpoint scaled by S_M = 16384 * y_den. */
i64 brep_nurbs_krawczyk_m_entry(const BrepNurbsRay *ray, const BrepNurbsPatch *p,
                                const BrepNurbsRayBox *box, const BrepNurbsKrawczykHint *hint,
                                u64 rc_flag) {
  u64 row = rc_flag >> 3ULL;
  u64 col = (rc_flag >> 1ULL) & 3ULL;
  u64 is_max = rc_flag & 1ULL;
  u64 j_mode = col + 1ULL;
  i64 sum = 0LL;
  u64 k = 0ULL;
  while (k < 3ULL) {
    i64 yik = hint->y[row * 3ULL + k];
    i64 j_lo = brep_nurbs_ray_f_iv(ray, p, box, (j_mode << 2ULL) + k, 0ULL);
    i64 j_hi = brep_nurbs_ray_f_iv(ray, p, box, (j_mode << 2ULL) + k, 1ULL);
    /* We want (I - Y*J): min of -Y*J uses max of Y*J; max of -Y*J uses min of Y*J. */
    i64 term = brep_nurbs_iv_mul(yik, yik, j_lo, j_hi, (is_max == 0ULL) ? 1ULL : 0ULL);
    sum = sum + term;
    k = k + 1ULL;
  }
  i64 diag = (row == col) ? (BREP_NURBS_BERN_SCALE * hint->y_den) : 0LL;
  return diag - sum;
}

/* 34. Exact (Y * F(m))_{row} interval endpoint scaled by S_M = 16384 * y_den. */
i64 brep_nurbs_krawczyk_yf_entry(const BrepNurbsRay *ray, const BrepNurbsPatch *p,
                                 const BrepNurbsRayBox *box, const BrepNurbsKrawczykHint *hint,
                                 u64 row_flag) {
  u64 row = row_flag >> 1ULL;
  u64 is_max = row_flag & 1ULL;
  i64 sum = 0LL;
  u64 k = 0ULL;
  while (k < 3ULL) {
    i64 yik = hint->y[row * 3ULL + k];
    i64 f_lo = brep_nurbs_ray_f_iv(ray, p, box, k, 0ULL);
    i64 f_hi = brep_nurbs_ray_f_iv(ray, p, box, k, 1ULL);
    sum = sum + brep_nurbs_iv_mul(yik, yik, f_lo, f_hi, is_max);
    k = k + 1ULL;
  }
  return sum;
}

/* 35. Exact AABB ray-exclusion slab test for all t > 0 (1 = provably misses, 0 = may hit). */
u64 brep_nurbs_ray_misses_aabb(const BrepNurbsRay *ray, const BrepNurbsPatch *p) {
  i64 min_n = 0LL; i64 min_d = 1LL;
  i64 max_n = 0LL; i64 max_d = 1LL;
  u64 has_max = 0ULL;
  u64 axis = 0ULL;
  while (axis < 3ULL) {
    i64 lo = brep_nurbs_patch_axis_bound(p, axis, 0ULL);
    i64 hi = brep_nurbs_patch_axis_bound(p, axis, 1ULL);
    i64 oa = (axis == 0ULL) ? ray->ox : (axis == 1ULL) ? ray->oy : ray->oz;
    i64 da = (axis == 0ULL) ? ray->dx : (axis == 1ULL) ? ray->dy : ray->dz;
    i64 a_lo = lo * ray->scale_den - BREP_NURBS_AABB_SCALE * oa;
    i64 a_hi = hi * ray->scale_den - BREP_NURBS_AABB_SCALE * oa;
    if (da == 0LL) {
      if (a_lo > 0LL || a_hi < 0LL) return 1ULL;
    } else {
      i64 c_lo = (da > 0LL) ? a_lo : (0LL - a_hi);
      i64 c_hi = (da > 0LL) ? a_hi : (0LL - a_lo);
      i64 c_d  = (da > 0LL) ? (BREP_NURBS_AABB_SCALE * da) : (0LL - BREP_NURBS_AABB_SCALE * da);
      if (c_hi <= 0LL) return 1ULL;
      if (c_lo * min_d > min_n * c_d) { min_n = c_lo; min_d = c_d; }
      if (has_max == 0ULL || c_hi * max_d < max_n * c_d) {
        max_n = c_hi; max_d = c_d; has_max = 1ULL;
      }
    }
    axis = axis + 1ULL;
  }
  if (has_max != 0ULL && min_n * max_d > max_n * min_d) return 1ULL;
  return 0ULL;
}

/* 36. Validate ray, candidate box, and Krawczyk hint inputs. */
u64 brep_nurbs_check_ray_inputs(const BrepNurbsRay *ray, const BrepNurbsRayBox *box,
                                const BrepNurbsKrawczykHint *hint) {
  if ((u64)ray == 0ULL || (u64)box == 0ULL || (u64)hint == 0ULL) return BREP_NURBS_FAIL;
  if (ray->scale_den < 1LL || ray->scale_den > 16LL) return BREP_NURBS_FAIL;
  if (((u64)ray->ox + 256ULL) > 512ULL || ((u64)ray->oy + 256ULL) > 512ULL ||
      ((u64)ray->oz + 256ULL) > 512ULL) {
    return BREP_NURBS_FAIL;
  }
  if (((u64)ray->dx + 256ULL) > 512ULL || ((u64)ray->dy + 256ULL) > 512ULL ||
      ((u64)ray->dz + 256ULL) > 512ULL) {
    return BREP_NURBS_FAIL;
  }
  if (ray->dx == 0LL && ray->dy == 0LL && ray->dz == 0LL) return BREP_NURBS_FAIL;
  i64 bd = box->box_den;
  if (bd < 1LL || bd > 1024LL) return BREP_NURBS_FAIL;
  if (box->u_lo < 0LL || box->u_lo >= box->u_hi || box->u_hi > bd) return BREP_NURBS_FAIL;
  if (box->v_lo < 0LL || box->v_lo >= box->v_hi || box->v_hi > bd) return BREP_NURBS_FAIL;
  if (box->t_lo <= 0LL || box->t_lo >= box->t_hi || box->t_hi > 16LL * bd) {
    return BREP_NURBS_FAIL;
  }
  if (hint->y_den < 1LL || hint->y_den > 1024LL) return BREP_NURBS_FAIL;
  u64 k = 0ULL;
  while (k < 9ULL) {
    if (((u64)hint->y[k] + 4096ULL) > 8192ULL) return BREP_NURBS_FAIL;
    k = k + 1ULL;
  }
  return BREP_NURBS_OK;
}

/* 37. [EXPORT 7] Verified 3D Ray–NURBS AABB exclusion & Krawczyk uniqueness certifier. */
u64 brep_nurbs_ray_patch_krawczyk_cert(const BrepNurbsRay *ray, const BrepNurbsPatch *patch,
                                       const BrepNurbsRayBox *box,
                                       const BrepNurbsKrawczykHint *hint,
                                       BrepNurbsRayOut *out) {
  if ((u64)ray == 0ULL || (u64)patch == 0ULL || (u64)box == 0ULL ||
      (u64)hint == 0ULL || (u64)out == 0ULL) {
    return BREP_NURBS_FAIL;
  }
  if (brep_nurbs_check_patch(patch, 256ULL, 16ULL) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  if (brep_nurbs_check_ray_inputs(ray, box, hint) != BREP_NURBS_OK) return BREP_NURBS_FAIL;
  if (brep_nurbs_ray_misses_aabb(ray, patch) != 0ULL) {
    out->status = BREP_NURBS_RAY_NO_HIT;
    out->norm_num = 0LL; out->norm_den = 1LL; out->det_y = 0LL;
    return BREP_NURBS_OK;
  }
  i64 sm = BREP_NURBS_BERN_SCALE * hint->y_den;
  i64 c0 = hint->y[4ULL] * hint->y[8ULL] - hint->y[5ULL] * hint->y[7ULL];
  i64 c1 = hint->y[3ULL] * hint->y[8ULL] - hint->y[5ULL] * hint->y[6ULL];
  i64 c2 = hint->y[3ULL] * hint->y[7ULL] - hint->y[4ULL] * hint->y[6ULL];
  i64 det_y = hint->y[0ULL] * c0 - hint->y[1ULL] * c1 + hint->y[2ULL] * c2;
  if (det_y == 0LL) {
    out->status = BREP_NURBS_RAY_INDET;
    out->norm_num = 0LL; out->norm_den = sm; out->det_y = 0LL;
    return BREP_NURBS_OK;
  }
  i64 um = brep_nurbs_floor_div(box->u_lo + box->u_hi, 2ULL);
  i64 vm = brep_nurbs_floor_div(box->v_lo + box->v_hi, 2ULL);
  i64 tm = brep_nurbs_floor_div(box->t_lo + box->t_hi, 2ULL);
  i64 ru = box->u_hi - um;
  i64 rv = box->v_hi - vm;
  i64 rt = box->t_hi - tm;
  i64 norm_inf = 0LL;
  u64 all_inside = 1ULL;
  u64 row = 0ULL;
  while (row < 3ULL) {
    i64 row_sum = 0LL;
    i64 m_rad = 0LL;
    u64 col = 0ULL;
    while (col < 3ULL) {
      i64 m_lo = brep_nurbs_krawczyk_m_entry(ray, patch, box, hint, (row << 3ULL) + (col << 1ULL));
      i64 m_hi = brep_nurbs_krawczyk_m_entry(ray, patch, box, hint,
                                             (row << 3ULL) + (col << 1ULL) + 1ULL);
      i64 a0 = (m_lo < 0LL) ? (0LL - m_lo) : m_lo;
      i64 a1 = (m_hi < 0LL) ? (0LL - m_hi) : m_hi;
      i64 ma = (a0 >= a1) ? a0 : a1;
      row_sum = row_sum + ma;
      i64 rc = (col == 0ULL) ? ru : (col == 1ULL) ? rv : rt;
      if (ma >= sm) {
        all_inside = 0ULL;
      } else {
        m_rad = m_rad + ma * rc;
      }
      col = col + 1ULL;
    }
    if (row_sum > norm_inf) norm_inf = row_sum;
    if (row_sum >= sm) all_inside = 0ULL;
    if (all_inside != 0ULL) {
      i64 yf_lo = brep_nurbs_krawczyk_yf_entry(ray, patch, box, hint, row << 1ULL);
      i64 yf_hi = brep_nurbs_krawczyk_yf_entry(ray, patch, box, hint, (row << 1ULL) + 1ULL);
      i64 lim = 16LL * sm;
      i64 lo_i = (row == 0ULL) ? box->u_lo : (row == 1ULL) ? box->v_lo : box->t_lo;
      i64 hi_i = (row == 0ULL) ? box->u_hi : (row == 1ULL) ? box->v_hi : box->t_hi;
      i64 m_i  = (row == 0ULL) ? um : (row == 1ULL) ? vm : tm;
      if (yf_lo < 0LL - lim || yf_lo > lim || yf_hi < 0LL - lim || yf_hi > lim) {
        all_inside = 0ULL;
      } else {
        i64 lhs_lo = (m_i - lo_i) * sm;
        i64 rhs_lo = yf_hi * box->box_den + m_rad;
        i64 lhs_hi = (hi_i - m_i) * sm;
        i64 rhs_hi = (0LL - yf_lo) * box->box_den + m_rad;
        if (lhs_lo <= rhs_lo || lhs_hi <= rhs_hi) all_inside = 0ULL;
      }
    }
    row = row + 1ULL;
  }
  if (all_inside != 0ULL && norm_inf < sm) {
    out->status = BREP_NURBS_RAY_UNIQUE_HIT;
    out->norm_num = norm_inf;
    out->norm_den = sm;
    out->det_y = det_y;
    return BREP_NURBS_OK;
  }
  out->status = BREP_NURBS_RAY_INDET;
  out->norm_num = norm_inf;
  out->norm_den = sm;
  out->det_y = det_y;
  return BREP_NURBS_OK;
}
"

def brepNurbsSsiMod : Module :=
  { fns := brepNurbsSsi_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.NurbsSsi
