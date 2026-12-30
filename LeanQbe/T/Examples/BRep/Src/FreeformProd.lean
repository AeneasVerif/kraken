/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.FreeformProdHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.FreeformProdHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Track D Pure-GPR Verified Freeform NURBS Producer (`BRep/Src/FreeformProd.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero stack allocas, `<= 5` GPR args/fn, AST depth
`< 400`, `14` Extended C0 functions (`10` helpers + `4` public exports):
1. `brep_ffp_cmp_mul_u64`: exact 128-bit unsigned product comparison `a*b` vs `c*d`.
2. `brep_ffp_le_mul_iu`: exact 128-bit signed-by-unsigned inequality `a*b <= c*d`.
3. `brep_ffp_floor_div`: exact integer `floor(v / d)` for positive `d`.
4. `brep_ffp_ceil_div`: exact integer `ceil(v / d)` for positive `d`.
5. `brep_ffp_bernstein_scaled`: exact scaled Bernstein basis `C(deg,i) p^i (q-p)^(deg-i)`.
6. `brep_ffp_check_frame`: exact right-handed scaled orthonormal 3D frame validator.
7. `brep_ffp_init_patch_meta`: clamped uniform knot-vector & control-net zero initializer.
8. `brep_ffp_compute_patch_aabb`: exact positive-weight & tight convex-hull AABB certifier.
9. `brep_ffp_write_loft_col`: ruled `(p,1)` or Catmull-Rom `C^1` cubic `(p,3)` loft column.
10. `brep_ffp_write_pipe_col`: ruled `(p,1)` or cubic `(p,3)` swept frame column.
11. **[EXPORT]** `brep_ffp_extrude_bezier2d`: closed 2D cubic/line Bézier profile extrusion.
12. **[EXPORT]** `brep_ffp_loft_ruled_and_cubic`: compatible multi-station ruled & cubic loft.
13. **[EXPORT]** `brep_ffp_pipe_sweep_frames`: orthonormal Bishop-frame pipe sweep + elbow guard.
14. **[EXPORT]** `brep_ffp_eval_bezier_surf_box`: exact rational Bernstein eval & AABB certifier.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.FreeformProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepFreeformProd "
#include \"brep_freeform_prod_types.h\"

/* 1. Exact 128-bit unsigned product comparison a*b vs c*d: 1 (<), 2 (>), 0 (==). */
u64 brep_ffp_cmp_mul_u64(u64 a, u64 b, u64 c, u64 d) {
  u64 a0 = a & 0xFFFFFFFFULL;
  u64 a1 = a >> 32ULL;
  u64 b0 = b & 0xFFFFFFFFULL;
  u64 b1 = b >> 32ULL;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid1 = (p00 >> 32ULL) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  u64 alo = (p00 & 0xFFFFFFFFULL) | (mid1 << 32ULL);
  u64 ahi = p11 + (p01 >> 32ULL) + (p10 >> 32ULL) + (mid1 >> 32ULL);

  u64 c0 = c & 0xFFFFFFFFULL;
  u64 c1 = c >> 32ULL;
  u64 d0 = d & 0xFFFFFFFFULL;
  u64 d1 = d >> 32ULL;
  u64 q00 = c0 * d0;
  u64 q01 = c0 * d1;
  u64 q10 = c1 * d0;
  u64 q11 = c1 * d1;
  u64 mid2 = (q00 >> 32ULL) + (q01 & 0xFFFFFFFFULL) + (q10 & 0xFFFFFFFFULL);
  u64 clo = (q00 & 0xFFFFFFFFULL) | (mid2 << 32ULL);
  u64 chi = q11 + (q01 >> 32ULL) + (q10 >> 32ULL) + (mid2 >> 32ULL);

  if (ahi < chi) return 1ULL;
  if (ahi > chi) return 2ULL;
  if (alo < clo) return 1ULL;
  if (alo > clo) return 2ULL;
  return 0ULL;
}

/* 2. Exact 128-bit signed-by-unsigned inequality a*b <= c*d (a, c > INT64_MIN): 1 iff <=. */
u64 brep_ffp_le_mul_iu(i64 a, u64 b, i64 c, u64 d) {
  if (a < 0LL && c >= 0LL) return 1ULL;
  if (a >= 0LL && c < 0LL) return 0ULL;
  if (a >= 0LL) {
    if (brep_ffp_cmp_mul_u64((u64)a, b, (u64)c, d) != 2ULL) return 1ULL;
    return 0ULL;
  }
  u64 na = (u64)(0LL - a);
  u64 nc = (u64)(0LL - c);
  if (brep_ffp_cmp_mul_u64(nc, d, na, b) != 2ULL) return 1ULL;
  return 0ULL;
}

/* 3. Exact integer floor(v / d) for |v| <= 2^60, 1 <= d <= 2^30. */
i64 brep_ffp_floor_div(i64 v, u64 d) {
  if (v >= 0LL) return (i64)((u64)v / d);
  u64 av = 0ULL - (u64)v;
  u64 q = (av + d - 1ULL) / d;
  return 0LL - (i64)q;
}

/* 4. Exact integer ceil(v / d) for |v| <= 2^60, 1 <= d <= 2^30. */
i64 brep_ffp_ceil_div(i64 v, u64 d) {
  if (v >= 0LL) return (i64)(((u64)v + d - 1ULL) / d);
  u64 av = 0ULL - (u64)v;
  u64 q = av / d;
  return 0LL - (i64)q;
}

/* 5. Exact scaled Bernstein basis C(deg, idx) * p^idx * (q - p)^(deg - idx), 1 <= deg <= 3. */
u64 brep_ffp_bernstein_scaled(u64 deg, u64 idx, u64 p, u64 q) {
  u64 r = q - p;
  if (deg == 1ULL) {
    if (idx == 0ULL) return r;
    return p;
  }
  if (deg == 2ULL) {
    if (idx == 0ULL) return r * r;
    if (idx == 1ULL) return 2ULL * p * r;
    return p * p;
  }
  if (idx == 0ULL) return r * r * r;
  if (idx == 1ULL) return 3ULL * p * r * r;
  if (idx == 2ULL) return 3ULL * p * p * r;
  return p * p * p;
}

/* 6. Validate right-handed scaled orthonormal 3D frame (O, U, V, W, s). */
u64 brep_ffp_check_frame(const BrepFfpFrame *f) {
  i64 s = f->s;
  if (s < 1LL || s > 256LL) return BREP_FFP_ERR_CERT_FAIL;
  i64 ox = f->ox; i64 oy = f->oy; i64 oz = f->oz;
  i64 ux = f->ux; i64 uy = f->uy; i64 uz = f->uz;
  i64 vx = f->vx; i64 vy = f->vy; i64 vz = f->vz;
  i64 wx = f->wx; i64 wy = f->wy; i64 wz = f->wz;
  if (((u64)ox + BREP_FFP_ORIGIN_BOUND) > BREP_FFP_ORIGIN_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)oy + BREP_FFP_ORIGIN_BOUND) > BREP_FFP_ORIGIN_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)oz + BREP_FFP_ORIGIN_BOUND) > BREP_FFP_ORIGIN_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)ux + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)uy + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)uz + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)vx + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)vy + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)vz + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)wx + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)wy + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)wz + BREP_FFP_AXIS_BOUND) > BREP_FFP_AXIS_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  i64 s2 = s * s;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_FFP_ERR_CERT_FAIL;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_FFP_ERR_CERT_FAIL;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_FFP_ERR_CERT_FAIL;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_FFP_ERR_CERT_FAIL;
  if (ux * wx + uy * wy + uz * wz != 0LL) return BREP_FFP_ERR_CERT_FAIL;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_FFP_ERR_CERT_FAIL;
  i64 c0 = vy * wz - vz * wy;
  i64 c1 = vx * wz - vz * wx;
  i64 c2 = vx * wy - vy * wx;
  i64 det = ux * c0 - uy * c1 + uz * c2;
  if (det != s2 * s) return BREP_FFP_ERR_CERT_FAIL;
  return BREP_FFP_OK;
}

/* 7. Initialize patch metadata, clamped uniform knot vectors, and zeroed 4x4 control net. */
u64 brep_ffp_init_patch_meta(BrepFfpPatch *patch, u64 du, u64 dv, u64 pid, u64 sflags) {
  u64 nu = du + 1ULL;
  u64 nv = dv + 1ULL;
  patch->deg_u = du;
  patch->deg_v = dv;
  patch->patch_id = pid;
  patch->n_knots_u = 2ULL * nu;
  patch->n_knots_v = 2ULL * nv;
  patch->seam_flags = sflags;
  patch->pad0 = 0ULL;
  patch->pad1 = 0ULL;
  patch->aabb.xmin = 0LL; patch->aabb.xmax = 0LL;
  patch->aabb.ymin = 0LL; patch->aabb.ymax = 0LL;
  patch->aabb.zmin = 0LL; patch->aabb.zmax = 0LL;
  patch->aabb.scale_den = 1LL; patch->aabb.pad = 0LL;
  u64 k = 0ULL;
  while (k < 8ULL) {
    u64 ku = 0ULL;
    if (k >= nu && k < 2ULL * nu) ku = 1ULL;
    patch->knots_u[k] = ku;
    u64 kv = 0ULL;
    if (k >= nv && k < 2ULL * nv) kv = 1ULL;
    patch->knots_v[k] = kv;
    k = k + 1ULL;
  }
  u64 c = 0ULL;
  while (c < 16ULL) {
    patch->ctrl[c].wx = 0LL;
    patch->ctrl[c].wy = 0LL;
    patch->ctrl[c].wz = 0LL;
    patch->ctrl[c].w = 0LL;
    c = c + 1ULL;
  }
  return BREP_FFP_OK;
}

/* 8. Validate active control points & write exact tight integer convex-hull AABB (scale=1). */
u64 brep_ffp_compute_patch_aabb(BrepFfpPatch *patch) {
  u64 du = patch->deg_u;
  u64 dv = patch->deg_v;
  if (du < 1ULL || du > 3ULL || dv < 1ULL || dv > 3ULL) return BREP_FFP_ERR_CERT_FAIL;
  i64 xmin = 0LL; i64 xmax = 0LL;
  i64 ymin = 0LL; i64 ymax = 0LL;
  i64 zmin = 0LL; i64 zmax = 0LL;
  u64 first = 1ULL;
  u64 i = 0ULL;
  while (i <= du) {
    u64 j = 0ULL;
    while (j <= dv) {
      u64 idx = i * 4ULL + j;
      i64 wx = patch->ctrl[idx].wx;
      i64 wy = patch->ctrl[idx].wy;
      i64 wz = patch->ctrl[idx].wz;
      i64 w = patch->ctrl[idx].w;
      if (((u64)w - 1ULL) >= BREP_FFP_PATCH_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
      if (((u64)wx + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      if (((u64)wy + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      if (((u64)wz + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      u64 uw = (u64)w;
      i64 xlo = brep_ffp_floor_div(wx, uw);
      i64 xhi = brep_ffp_ceil_div(wx, uw);
      i64 ylo = brep_ffp_floor_div(wy, uw);
      i64 yhi = brep_ffp_ceil_div(wy, uw);
      i64 zlo = brep_ffp_floor_div(wz, uw);
      i64 zhi = brep_ffp_ceil_div(wz, uw);
      if (first != 0ULL) {
        xmin = xlo; xmax = xhi;
        ymin = ylo; ymax = yhi;
        zmin = zlo; zmax = zhi;
        first = 0ULL;
      } else {
        if (xlo < xmin) xmin = xlo;
        if (xhi > xmax) xmax = xhi;
        if (ylo < ymin) ymin = ylo;
        if (yhi > ymax) ymax = yhi;
        if (zlo < zmin) zmin = zlo;
        if (zhi > zmax) zmax = zhi;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  patch->aabb.xmin = xmin; patch->aabb.xmax = xmax;
  patch->aabb.ymin = ymin; patch->aabb.ymax = ymax;
  patch->aabb.zmin = zmin; patch->aabb.zmax = zmax;
  patch->aabb.scale_den = 1LL;
  patch->aabb.pad = 0LL;
  return BREP_FFP_OK;
}

/* 9. Write one u-column of a loft patch (mode=0 ruled dv=1, mode=1 Catmull-Rom C1 dv=3). */
u64 brep_ffp_write_loft_col(BrepFfpPatch *patch, u64 col_u, const BrepFfpLoftIn *inp,
                            u64 k, u64 pt_idx) {
  const BrepFfpRatPt3 *st = inp->stations;
  u64 m = inp->n_stations;
  u64 n_pts = inp->n_pts;
  u64 mode = inp->mode;
  u64 i0 = k * n_pts + pt_idx;
  u64 i1 = (k + 1ULL) * n_pts + pt_idx;
  i64 x0 = st[i0].wx; i64 y0 = st[i0].wy; i64 z0 = st[i0].wz; i64 w0 = st[i0].w;
  i64 x1 = st[i1].wx; i64 y1 = st[i1].wy; i64 z1 = st[i1].wz; i64 w1 = st[i1].w;
  u64 base = col_u * 4ULL;
  if (mode == BREP_FFP_MODE_RULED) {
    patch->ctrl[base].wx = x0; patch->ctrl[base].wy = y0;
    patch->ctrl[base].wz = z0; patch->ctrl[base].w = w0;
    patch->ctrl[base + 1ULL].wx = x1; patch->ctrl[base + 1ULL].wy = y1;
    patch->ctrl[base + 1ULL].wz = z1; patch->ctrl[base + 1ULL].w = w1;
    return BREP_FFP_OK;
  }
  u64 km = 0ULL;
  if (k > 0ULL) km = k - 1ULL;
  u64 kp2 = m - 1ULL;
  if (k + 2ULL < m) kp2 = k + 2ULL;
  u64 im = km * n_pts + pt_idx;
  u64 i2 = kp2 * n_pts + pt_idx;
  i64 xm = st[im].wx; i64 ym = st[im].wy; i64 zm = st[im].wz; i64 wm = st[im].w;
  i64 x2 = st[i2].wx; i64 y2 = st[i2].wy; i64 z2 = st[i2].wz; i64 w2 = st[i2].w;
  i64 c1w = 6LL * w0 + w1 - wm;
  i64 c2w = 6LL * w1 + w0 - w2;
  if (c1w < 1LL || c2w < 1LL) return BREP_FFP_ERR_CERT_FAIL;
  patch->ctrl[base].wx = 6LL * x0;
  patch->ctrl[base].wy = 6LL * y0;
  patch->ctrl[base].wz = 6LL * z0;
  patch->ctrl[base].w = 6LL * w0;
  patch->ctrl[base + 1ULL].wx = 6LL * x0 + x1 - xm;
  patch->ctrl[base + 1ULL].wy = 6LL * y0 + y1 - ym;
  patch->ctrl[base + 1ULL].wz = 6LL * z0 + z1 - zm;
  patch->ctrl[base + 1ULL].w = c1w;
  patch->ctrl[base + 2ULL].wx = 6LL * x1 + x0 - x2;
  patch->ctrl[base + 2ULL].wy = 6LL * y1 + y0 - y2;
  patch->ctrl[base + 2ULL].wz = 6LL * z1 + z0 - z2;
  patch->ctrl[base + 2ULL].w = c2w;
  patch->ctrl[base + 3ULL].wx = 6LL * x1;
  patch->ctrl[base + 3ULL].wy = 6LL * y1;
  patch->ctrl[base + 3ULL].wz = 6LL * z1;
  patch->ctrl[base + 3ULL].w = 6LL * w1;
  return BREP_FFP_OK;
}

/* 10. Write one u-column of a pipe-sweep patch from Bishop frames + 2D profile point. */
u64 brep_ffp_write_pipe_col(BrepFfpPatch *patch, u64 col_u, const BrepFfpPipeIn *inp,
                            u64 k, u64 pt_idx) {
  const BrepFfpFrame *fr = inp->frames;
  const BrepFfpRatPt2 *pr = inp->profile;
  u64 m = inp->n_frames;
  u64 mode = inp->mode;
  i64 pu = pr[pt_idx].wu;
  i64 pv = pr[pt_idx].wv;
  i64 pw = pr[pt_idx].w;
  i64 w0 = fr[k].s * pw;
  i64 x0 = w0 * fr[k].ox + pu * fr[k].ux + pv * fr[k].vx;
  i64 y0 = w0 * fr[k].oy + pu * fr[k].uy + pv * fr[k].vy;
  i64 z0 = w0 * fr[k].oz + pu * fr[k].uz + pv * fr[k].vz;
  i64 w1 = fr[k + 1ULL].s * pw;
  i64 x1 = w1 * fr[k + 1ULL].ox + pu * fr[k + 1ULL].ux + pv * fr[k + 1ULL].vx;
  i64 y1 = w1 * fr[k + 1ULL].oy + pu * fr[k + 1ULL].uy + pv * fr[k + 1ULL].vy;
  i64 z1 = w1 * fr[k + 1ULL].oz + pu * fr[k + 1ULL].uz + pv * fr[k + 1ULL].vz;
  u64 base = col_u * 4ULL;
  if (mode == BREP_FFP_MODE_RULED) {
    patch->ctrl[base].wx = x0; patch->ctrl[base].wy = y0;
    patch->ctrl[base].wz = z0; patch->ctrl[base].w = w0;
    patch->ctrl[base + 1ULL].wx = x1; patch->ctrl[base + 1ULL].wy = y1;
    patch->ctrl[base + 1ULL].wz = z1; patch->ctrl[base + 1ULL].w = w1;
    return BREP_FFP_OK;
  }
  u64 km = 0ULL;
  if (k > 0ULL) km = k - 1ULL;
  u64 kp2 = m - 1ULL;
  if (k + 2ULL < m) kp2 = k + 2ULL;
  i64 wm = fr[km].s * pw;
  i64 xm = wm * fr[km].ox + pu * fr[km].ux + pv * fr[km].vx;
  i64 ym = wm * fr[km].oy + pu * fr[km].uy + pv * fr[km].vy;
  i64 zm = wm * fr[km].oz + pu * fr[km].uz + pv * fr[km].vz;
  i64 w2 = fr[kp2].s * pw;
  i64 x2 = w2 * fr[kp2].ox + pu * fr[kp2].ux + pv * fr[kp2].vx;
  i64 y2 = w2 * fr[kp2].oy + pu * fr[kp2].uy + pv * fr[kp2].vy;
  i64 z2 = w2 * fr[kp2].oz + pu * fr[kp2].uz + pv * fr[kp2].vz;
  i64 c1w = 6LL * w0 + w1 - wm;
  i64 c2w = 6LL * w1 + w0 - w2;
  if (c1w < 1LL || c2w < 1LL) return BREP_FFP_ERR_CERT_FAIL;
  patch->ctrl[base].wx = 6LL * x0;
  patch->ctrl[base].wy = 6LL * y0;
  patch->ctrl[base].wz = 6LL * z0;
  patch->ctrl[base].w = 6LL * w0;
  patch->ctrl[base + 1ULL].wx = 6LL * x0 + x1 - xm;
  patch->ctrl[base + 1ULL].wy = 6LL * y0 + y1 - ym;
  patch->ctrl[base + 1ULL].wz = 6LL * z0 + z1 - zm;
  patch->ctrl[base + 1ULL].w = c1w;
  patch->ctrl[base + 2ULL].wx = 6LL * x1 + x0 - x2;
  patch->ctrl[base + 2ULL].wy = 6LL * y1 + y0 - y2;
  patch->ctrl[base + 2ULL].wz = 6LL * z1 + z0 - z2;
  patch->ctrl[base + 2ULL].w = c2w;
  patch->ctrl[base + 3ULL].wx = 6LL * x1;
  patch->ctrl[base + 3ULL].wy = 6LL * y1;
  patch->ctrl[base + 3ULL].wz = 6LL * z1;
  patch->ctrl[base + 3ULL].w = 6LL * w1;
  return BREP_FFP_OK;
}

/* 11. [EXPORT] Extrude closed 2D rational cubic/line Bezier profile into degree-(3,1) patches. */
u64 brep_ffp_extrude_bezier2d(const BrepFfpExtrudeIn *inp, BrepFfpPatchBuf *out_buf) {
  const BrepFfpFrame *wp = inp->wp;
  if (brep_ffp_check_frame(wp) != BREP_FFP_OK) return BREP_FFP_ERR_CERT_FAIL;
  u64 n = inp->n_segs;
  if (n < 1ULL || n > BREP_FFP_MAX_SEGS) return BREP_FFP_ERR_CERT_FAIL;
  i64 h = inp->height;
  if (h == 0LL) return BREP_FFP_ERR_CERT_FAIL;
  if (((u64)h + BREP_FFP_HEIGHT_BOUND) > BREP_FFP_HEIGHT_SPAN) return BREP_FFP_ERR_CERT_FAIL;
  if (out_buf->cap < n) return BREP_FFP_ERR_CAPACITY;
  const BrepFfpBezier2DSeg *segs = inp->segs;
  u64 v = 0ULL;
  while (v < n) {
    if (segs[v].seg_kind > BREP_FFP_SEG_LINE) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)segs[v].w0 - 1ULL) >= BREP_FFP_PROF_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)segs[v].w1 - 1ULL) >= BREP_FFP_PROF_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)segs[v].w2 - 1ULL) >= BREP_FFP_PROF_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)segs[v].w3 - 1ULL) >= BREP_FFP_PROF_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)segs[v].wu0 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wv0 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wu1 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wv1 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wu2 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wv2 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wu3 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)segs[v].wv3 + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    u64 nxt = v + 1ULL;
    if (nxt == n) nxt = 0ULL;
    if (segs[v].wu3 != segs[nxt].wu0 || segs[v].wv3 != segs[nxt].wv0 ||
        segs[v].w3 != segs[nxt].w0) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    v = v + 1ULL;
  }
  i64 ox = wp->ox; i64 oy = wp->oy; i64 oz = wp->oz;
  i64 ux = wp->ux; i64 uy = wp->uy; i64 uz = wp->uz;
  i64 vx = wp->vx; i64 vy = wp->vy; i64 vz = wp->vz;
  i64 wx = wp->wx; i64 wy = wp->wy; i64 wz = wp->wz;
  i64 s = wp->s;
  BrepFfpPatch *dst = out_buf->patches;
  u64 i = 0ULL;
  while (i < n) {
    brep_ffp_init_patch_meta(&dst[i], 3ULL, 1ULL, i, BREP_FFP_SEAM_CLOSED_U);
    i64 bu0 = 3LL * segs[i].wu0; i64 bv0 = 3LL * segs[i].wv0; i64 bw0 = 3LL * segs[i].w0;
    i64 bu3 = 3LL * segs[i].wu3; i64 bv3 = 3LL * segs[i].wv3; i64 bw3 = 3LL * segs[i].w3;
    i64 bu1 = 3LL * segs[i].wu1; i64 bv1 = 3LL * segs[i].wv1; i64 bw1 = 3LL * segs[i].w1;
    i64 bu2 = 3LL * segs[i].wu2; i64 bv2 = 3LL * segs[i].wv2; i64 bw2 = 3LL * segs[i].w2;
    if (segs[i].seg_kind == BREP_FFP_SEG_LINE) {
      bu1 = 2LL * segs[i].wu0 + segs[i].wu3;
      bv1 = 2LL * segs[i].wv0 + segs[i].wv3;
      bw1 = 2LL * segs[i].w0 + segs[i].w3;
      bu2 = segs[i].wu0 + 2LL * segs[i].wu3;
      bv2 = segs[i].wv0 + 2LL * segs[i].wv3;
      bw2 = segs[i].w0 + 2LL * segs[i].w3;
    }
    i64 q0w = s * bw0;
    i64 q0x = q0w * ox + bu0 * ux + bv0 * vx;
    i64 q0y = q0w * oy + bu0 * uy + bv0 * vy;
    i64 q0z = q0w * oz + bu0 * uz + bv0 * vz;
    dst[i].ctrl[0].wx = q0x; dst[i].ctrl[0].wy = q0y;
    dst[i].ctrl[0].wz = q0z; dst[i].ctrl[0].w = q0w;
    dst[i].ctrl[1].wx = q0x + bw0 * h * wx; dst[i].ctrl[1].wy = q0y + bw0 * h * wy;
    dst[i].ctrl[1].wz = q0z + bw0 * h * wz; dst[i].ctrl[1].w = q0w;

    i64 q1w = s * bw1;
    i64 q1x = q1w * ox + bu1 * ux + bv1 * vx;
    i64 q1y = q1w * oy + bu1 * uy + bv1 * vy;
    i64 q1z = q1w * oz + bu1 * uz + bv1 * vz;
    dst[i].ctrl[4].wx = q1x; dst[i].ctrl[4].wy = q1y;
    dst[i].ctrl[4].wz = q1z; dst[i].ctrl[4].w = q1w;
    dst[i].ctrl[5].wx = q1x + bw1 * h * wx; dst[i].ctrl[5].wy = q1y + bw1 * h * wy;
    dst[i].ctrl[5].wz = q1z + bw1 * h * wz; dst[i].ctrl[5].w = q1w;

    i64 q2w = s * bw2;
    i64 q2x = q2w * ox + bu2 * ux + bv2 * vx;
    i64 q2y = q2w * oy + bu2 * uy + bv2 * vy;
    i64 q2z = q2w * oz + bu2 * uz + bv2 * vz;
    dst[i].ctrl[8].wx = q2x; dst[i].ctrl[8].wy = q2y;
    dst[i].ctrl[8].wz = q2z; dst[i].ctrl[8].w = q2w;
    dst[i].ctrl[9].wx = q2x + bw2 * h * wx; dst[i].ctrl[9].wy = q2y + bw2 * h * wy;
    dst[i].ctrl[9].wz = q2z + bw2 * h * wz; dst[i].ctrl[9].w = q2w;

    i64 q3w = s * bw3;
    i64 q3x = q3w * ox + bu3 * ux + bv3 * vx;
    i64 q3y = q3w * oy + bu3 * uy + bv3 * vy;
    i64 q3z = q3w * oz + bu3 * uz + bv3 * vz;
    dst[i].ctrl[12].wx = q3x; dst[i].ctrl[12].wy = q3y;
    dst[i].ctrl[12].wz = q3z; dst[i].ctrl[12].w = q3w;
    dst[i].ctrl[13].wx = q3x + bw3 * h * wx; dst[i].ctrl[13].wy = q3y + bw3 * h * wy;
    dst[i].ctrl[13].wz = q3z + bw3 * h * wz; dst[i].ctrl[13].w = q3w;

    if (brep_ffp_compute_patch_aabb(&dst[i]) != BREP_FFP_OK) return BREP_FFP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  out_buf->count = n;
  return BREP_FFP_OK;
}

/* 12. [EXPORT] Multi-station ruled (p,1) or smooth Catmull-Rom C1 cubic (p,3) loft. */
u64 brep_ffp_loft_ruled_and_cubic(const BrepFfpLoftIn *inp, BrepFfpPatchBuf *out_buf) {
  u64 m = inp->n_stations;
  u64 n_pts = inp->n_pts;
  u64 du = inp->deg_u;
  u64 mode = inp->mode;
  if (m < 2ULL || m > BREP_FFP_MAX_STATIONS) return BREP_FFP_ERR_CERT_FAIL;
  if (du != 1ULL && du != 3ULL) return BREP_FFP_ERR_CERT_FAIL;
  if (mode > BREP_FFP_MODE_CUBIC) return BREP_FFP_ERR_CERT_FAIL;
  if (n_pts < 3ULL || n_pts > BREP_FFP_MAX_LOOP_PTS) return BREP_FFP_ERR_CERT_FAIL;
  u64 n_segs = n_pts;
  if (du == 3ULL) {
    if ((n_pts % 3ULL) != 0ULL) return BREP_FFP_ERR_CERT_FAIL;
    n_segs = n_pts / 3ULL;
  }
  u64 total_patches = (m - 1ULL) * n_segs;
  if (out_buf->cap < total_patches) return BREP_FFP_ERR_CAPACITY;
  const BrepFfpRatPt3 *st = inp->stations;
  u64 total_in = m * n_pts;
  u64 v = 0ULL;
  while (v < total_in) {
    if (((u64)st[v].w - 1ULL) >= BREP_FFP_LOFT_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)st[v].wx + BREP_FFP_LOFT_COORD_BOUND) > BREP_FFP_LOFT_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)st[v].wy + BREP_FFP_LOFT_COORD_BOUND) > BREP_FFP_LOFT_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)st[v].wz + BREP_FFP_LOFT_COORD_BOUND) > BREP_FFP_LOFT_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    v = v + 1ULL;
  }
  u64 dv = 1ULL;
  if (mode == BREP_FFP_MODE_CUBIC) dv = 3ULL;
  BrepFfpPatch *dst = out_buf->patches;
  u64 pid = 0ULL;
  u64 k = 0ULL;
  while (k + 1ULL < m) {
    u64 sflags = BREP_FFP_SEAM_CLOSED_U;
    if (mode == BREP_FFP_MODE_CUBIC) {
      if (k > 0ULL) sflags = sflags | BREP_FFP_SEAM_C1_V_PREV;
      if (k + 2ULL < m) sflags = sflags | BREP_FFP_SEAM_C1_V_NEXT;
    }
    u64 s_idx = 0ULL;
    while (s_idx < n_segs) {
      brep_ffp_init_patch_meta(&dst[pid], du, dv, pid, sflags);
      u64 a = 0ULL;
      while (a <= du) {
        u64 pt_idx = s_idx * du + a;
        if (pt_idx >= n_pts) pt_idx = pt_idx - n_pts;
        if (brep_ffp_write_loft_col(&dst[pid], a, inp, k, pt_idx) != BREP_FFP_OK) {
          return BREP_FFP_ERR_CERT_FAIL;
        }
        a = a + 1ULL;
      }
      if (brep_ffp_compute_patch_aabb(&dst[pid]) != BREP_FFP_OK) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      pid = pid + 1ULL;
      s_idx = s_idx + 1ULL;
    }
    k = k + 1ULL;
  }
  out_buf->count = pid;
  return BREP_FFP_OK;
}

/* 13. [EXPORT] Swept orthonormal Bishop-frame pipe with exact non-foldback elbow guard. */
u64 brep_ffp_pipe_sweep_frames(const BrepFfpPipeIn *inp, BrepFfpPatchBuf *out_buf) {
  u64 m = inp->n_frames;
  u64 n_pts = inp->n_prof_pts;
  u64 du = inp->deg_u;
  u64 cden = inp->curv_den;
  u64 mode = inp->mode;
  if (m < 2ULL || m > BREP_FFP_MAX_STATIONS) return BREP_FFP_ERR_CERT_FAIL;
  if (du != 1ULL && du != 3ULL) return BREP_FFP_ERR_CERT_FAIL;
  if (mode > BREP_FFP_MODE_CUBIC) return BREP_FFP_ERR_CERT_FAIL;
  if (cden < 1ULL || cden > BREP_FFP_CURV_MAX) return BREP_FFP_ERR_CERT_FAIL;
  if (n_pts < 3ULL || n_pts > BREP_FFP_MAX_LOOP_PTS) return BREP_FFP_ERR_CERT_FAIL;
  u64 n_segs = n_pts;
  if (du == 3ULL) {
    if ((n_pts % 3ULL) != 0ULL) return BREP_FFP_ERR_CERT_FAIL;
    n_segs = n_pts / 3ULL;
  }
  u64 total_patches = (m - 1ULL) * n_segs;
  if (out_buf->cap < total_patches) return BREP_FFP_ERR_CAPACITY;
  const BrepFfpFrame *fr = inp->frames;
  u64 fk = 0ULL;
  while (fk < m) {
    if (brep_ffp_check_frame(&fr[fk]) != BREP_FFP_OK) return BREP_FFP_ERR_CERT_FAIL;
    if (fr[fk].curv_num < 0LL || (u64)fr[fk].curv_num > BREP_FFP_CURV_MAX) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    fk = fk + 1ULL;
  }
  const BrepFfpRatPt2 *pr = inp->profile;
  u64 pi = 0ULL;
  while (pi < n_pts) {
    if (((u64)pr[pi].w - 1ULL) >= BREP_FFP_PROF_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)pr[pi].wu + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)pr[pi].wv + BREP_FFP_PROF_COORD_BOUND) > BREP_FFP_PROF_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    pi = pi + 1ULL;
  }
  u64 cd2 = cden * cden;
  fk = 0ULL;
  while (fk < m) {
    u64 cn = (u64)fr[fk].curv_num;
    u64 cn2 = cn * cn;
    pi = 0ULL;
    while (pi < n_pts) {
      i64 pu = pr[pi].wu;
      i64 pv = pr[pi].wv;
      u64 pw = (u64)pr[pi].w;
      u64 r2 = (u64)(pu * pu + pv * pv);
      if (brep_ffp_cmp_mul_u64(r2, cn2, pw * pw, cd2) != 1ULL) {
        return BREP_FFP_ERR_FOLDBACK;
      }
      pi = pi + 1ULL;
    }
    fk = fk + 1ULL;
  }
  u64 dv = 1ULL;
  if (mode == BREP_FFP_MODE_CUBIC) dv = 3ULL;
  BrepFfpPatch *dst = out_buf->patches;
  u64 pid = 0ULL;
  u64 k = 0ULL;
  while (k + 1ULL < m) {
    u64 sflags = BREP_FFP_SEAM_CLOSED_U;
    if (mode == BREP_FFP_MODE_CUBIC) {
      if (k > 0ULL) sflags = sflags | BREP_FFP_SEAM_C1_V_PREV;
      if (k + 2ULL < m) sflags = sflags | BREP_FFP_SEAM_C1_V_NEXT;
    }
    u64 s_idx = 0ULL;
    while (s_idx < n_segs) {
      brep_ffp_init_patch_meta(&dst[pid], du, dv, pid, sflags);
      u64 a = 0ULL;
      while (a <= du) {
        u64 pt_idx = s_idx * du + a;
        if (pt_idx >= n_pts) pt_idx = pt_idx - n_pts;
        if (brep_ffp_write_pipe_col(&dst[pid], a, inp, k, pt_idx) != BREP_FFP_OK) {
          return BREP_FFP_ERR_CERT_FAIL;
        }
        a = a + 1ULL;
      }
      if (brep_ffp_compute_patch_aabb(&dst[pid]) != BREP_FFP_OK) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      pid = pid + 1ULL;
      s_idx = s_idx + 1ULL;
    }
    k = k + 1ULL;
  }
  out_buf->count = pid;
  return BREP_FFP_OK;
}

/* 14. [EXPORT] Exact rational Bernstein surface evaluator & convex-hull AABB certifier. */
u64 brep_ffp_eval_bezier_surf_box(const BrepFfpPatch *patch, const BrepFfpEvalIn *inp,
                                  BrepFfpEvalOut *out) {
  u64 du = patch->deg_u;
  u64 dv = patch->deg_v;
  if (du < 1ULL || du > 3ULL || dv < 1ULL || dv > 3ULL) return BREP_FFP_ERR_CERT_FAIL;
  u64 pu = inp->pu; u64 qu = inp->qu;
  u64 pv = inp->pv; u64 qv = inp->qv;
  u64 chk = inp->check_aabb;
  if (qu < 1ULL || qu > BREP_FFP_EVAL_DEN_MAX || pu > qu) return BREP_FFP_ERR_CERT_FAIL;
  if (qv < 1ULL || qv > BREP_FFP_EVAL_DEN_MAX || pv > qv) return BREP_FFP_ERR_CERT_FAIL;
  if (chk > 1ULL) return BREP_FFP_ERR_CERT_FAIL;
  i64 bxmin = patch->aabb.xmin; i64 bxmax = patch->aabb.xmax;
  i64 bymin = patch->aabb.ymin; i64 bymax = patch->aabb.ymax;
  i64 bzmin = patch->aabb.zmin; i64 bzmax = patch->aabb.zmax;
  i64 bs = patch->aabb.scale_den;
  if (chk != 0ULL) {
    if (((u64)bs - 1ULL) >= BREP_FFP_PATCH_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
    if (((u64)bxmin + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)bxmax + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)bymin + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)bymax + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)bzmin + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (((u64)bzmax + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
      return BREP_FFP_ERR_CERT_FAIL;
    }
    if (bxmin > bxmax || bymin > bymax || bzmin > bzmax) return BREP_FFP_ERR_CERT_FAIL;
  }
  i64 hx = 0LL; i64 hy = 0LL; i64 hz = 0LL; i64 hw = 0LL;
  i64 xmin = 0LL; i64 xmax = 0LL;
  i64 ymin = 0LL; i64 ymax = 0LL;
  i64 zmin = 0LL; i64 zmax = 0LL;
  u64 first = 1ULL;
  u64 i = 0ULL;
  while (i <= du) {
    u64 bu = brep_ffp_bernstein_scaled(du, i, pu, qu);
    u64 j = 0ULL;
    while (j <= dv) {
      u64 idx = i * 4ULL + j;
      i64 wx = patch->ctrl[idx].wx;
      i64 wy = patch->ctrl[idx].wy;
      i64 wz = patch->ctrl[idx].wz;
      i64 w = patch->ctrl[idx].w;
      if (((u64)w - 1ULL) >= BREP_FFP_PATCH_WEIGHT_MAX) return BREP_FFP_ERR_CERT_FAIL;
      if (((u64)wx + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      if (((u64)wy + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      if (((u64)wz + BREP_FFP_PATCH_COORD_BOUND) > BREP_FFP_PATCH_COORD_SPAN) {
        return BREP_FFP_ERR_CERT_FAIL;
      }
      u64 uw = (u64)w;
      if (chk != 0ULL) {
        u64 ubs = (u64)bs;
        if (brep_ffp_le_mul_iu(bxmin, uw, wx, ubs) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
        if (brep_ffp_le_mul_iu(wx, ubs, bxmax, uw) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
        if (brep_ffp_le_mul_iu(bymin, uw, wy, ubs) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
        if (brep_ffp_le_mul_iu(wy, ubs, bymax, uw) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
        if (brep_ffp_le_mul_iu(bzmin, uw, wz, ubs) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
        if (brep_ffp_le_mul_iu(wz, ubs, bzmax, uw) == 0ULL) return BREP_FFP_ERR_CERT_FAIL;
      }
      i64 xlo = brep_ffp_floor_div(wx, uw);
      i64 xhi = brep_ffp_ceil_div(wx, uw);
      i64 ylo = brep_ffp_floor_div(wy, uw);
      i64 yhi = brep_ffp_ceil_div(wy, uw);
      i64 zlo = brep_ffp_floor_div(wz, uw);
      i64 zhi = brep_ffp_ceil_div(wz, uw);
      if (first != 0ULL) {
        xmin = xlo; xmax = xhi; ymin = ylo; ymax = yhi; zmin = zlo; zmax = zhi;
        first = 0ULL;
      } else {
        if (xlo < xmin) xmin = xlo;
        if (xhi > xmax) xmax = xhi;
        if (ylo < ymin) ymin = ylo;
        if (yhi > ymax) ymax = yhi;
        if (zlo < zmin) zmin = zlo;
        if (zhi > zmax) zmax = zhi;
      }
      u64 bv = brep_ffp_bernstein_scaled(dv, j, pv, qv);
      i64 bb = (i64)(bu * bv);
      hx = hx + bb * wx;
      hy = hy + bb * wy;
      hz = hz + bb * wz;
      hw = hw + bb * w;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  out->pt.wx = hx; out->pt.wy = hy; out->pt.wz = hz; out->pt.w = hw;
  out->computed_aabb.xmin = xmin; out->computed_aabb.xmax = xmax;
  out->computed_aabb.ymin = ymin; out->computed_aabb.ymax = ymax;
  out->computed_aabb.zmin = zmin; out->computed_aabb.zmax = zmax;
  out->computed_aabb.scale_den = 1LL; out->computed_aabb.pad = 0LL;
  return BREP_FFP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Track D Freeform NURBS Producer (`14` fns). -/
def brepFreeformProdMod : Module :=
  { fns := brepFreeformProd_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.FreeformProd
