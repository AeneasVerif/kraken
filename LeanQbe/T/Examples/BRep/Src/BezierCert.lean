/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Phase-2 Pure-GPR Rational Bézier, Pinch & Helix-Guard Certificate Checker
  (`BRep/Src/BezierCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero floats, zero recursion, `<= 4` GPR args/fn Extended C0 kernel:
* `brep_bezier_check_ctrl_net_box`: certifies rational cubic Bézier curves (`n = 4`) and
  degree-`(3,3)` tensor-product rational Bézier patches (`n = 16`, or any `n > 0`) have positive
  bounded weights `1 <= w <= 2^20`, bounded weighted coords `|wx|, |wy|, |wz| <= 2^30`, valid
  box `scale_den` in `[1, 2^20]`, and every homogeneous control point inside the rational AABB.
* `brep_bezier_check_de_casteljau_mid`: verifies exact homogeneous midpoint evaluation at `t = 1/2`
  against `[1, 3, 3, 1] / 8` under overflow-free bounds `|c| <= 2^20`.
* `brep_bezier_check_c1_join`: verifies exact rational `C^0` closure (`a3 == b0`) and `G^1`
  positively collinear endpoint tangents (`cross == 0`, `dot > 0`) for arbitrary positive weights
  `1 <= w <= 2^14`.
* `brep_lathe_check_pinch_guard`: `R08` hourglass lathe `r = 0` classifier distinguishing
  regular profiles (`1`), interior pinch singularities (`2`), and invalid/negative profiles (`0`).
* `brep_helix_check_rational_guard`: `R03` (`helix.zip`) fail-closed transcendental constant-pitch
  helix gate (`0` = `FAIL_CLOSED_TRANSCENDENTAL_HELIX`, `1` = `ALGEBRAIC_ADMISSIBLE`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.BezierCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_bezier_cert_types.h" "
#ifndef LEANQBE_BREP_BEZIER_CERT_TYPES_H
#define LEANQBE_BREP_BEZIER_CERT_TYPES_H

#include \"brep_types.h\"

#define BREP_BEZIER_FAIL                      0ULL
#define BREP_BEZIER_OK                        1ULL

#define BREP_LATHE_INVALID                    0ULL
#define BREP_LATHE_REGULAR                    1ULL
#define BREP_LATHE_PINCH_DETECTED             2ULL

#define BREP_HELIX_FAIL_CLOSED_TRANSCENDENTAL 0ULL
#define BREP_HELIX_ALGEBRAIC_ADMISSIBLE       1ULL

/* 32-byte LP64 ABI-locked homogeneous weighted integer control point (stride 32 = 1 << 5). */
typedef struct {
  i64 wx; /* offset 0  */
  i64 wy; /* offset 8  */
  i64 wz; /* offset 16 */
  i64 w;  /* offset 24: strictly positive homogeneous weight */
} BrepRatCtrlPt;

_Static_assert(sizeof(BrepRatCtrlPt) == 32, \"BrepRatCtrlPt must be 32 bytes\");
_Static_assert(offsetof(BrepRatCtrlPt, wx) == 0, \"BrepRatCtrlPt.wx\");
_Static_assert(offsetof(BrepRatCtrlPt, wy) == 8, \"BrepRatCtrlPt.wy\");
_Static_assert(offsetof(BrepRatCtrlPt, wz) == 16, \"BrepRatCtrlPt.wz\");
_Static_assert(offsetof(BrepRatCtrlPt, w) == 24, \"BrepRatCtrlPt.w\");

/* 64-byte LP64 ABI-locked rational 3D AABB `[xmin/scale_den, xmax/scale_den] x ...`. */
typedef struct {
  i64 xmin;      /* offset 0  */
  i64 xmax;      /* offset 8  */
  i64 ymin;      /* offset 16 */
  i64 ymax;      /* offset 24 */
  i64 zmin;      /* offset 32 */
  i64 zmax;      /* offset 40 */
  i64 scale_den; /* offset 48: strictly positive box denominator */
  i64 pad;       /* offset 56 */
} BrepBezierBox3;

_Static_assert(sizeof(BrepBezierBox3) == 64, \"BrepBezierBox3 must be 64 bytes\");
_Static_assert(offsetof(BrepBezierBox3, xmin) == 0, \"BrepBezierBox3.xmin\");
_Static_assert(offsetof(BrepBezierBox3, xmax) == 8, \"BrepBezierBox3.xmax\");
_Static_assert(offsetof(BrepBezierBox3, ymin) == 16, \"BrepBezierBox3.ymin\");
_Static_assert(offsetof(BrepBezierBox3, ymax) == 24, \"BrepBezierBox3.ymax\");
_Static_assert(offsetof(BrepBezierBox3, zmin) == 32, \"BrepBezierBox3.zmin\");
_Static_assert(offsetof(BrepBezierBox3, zmax) == 40, \"BrepBezierBox3.zmax\");
_Static_assert(offsetof(BrepBezierBox3, scale_den) == 48, \"BrepBezierBox3.scale_den\");
_Static_assert(offsetof(BrepBezierBox3, pad) == 56, \"BrepBezierBox3.pad\");

/* 32-byte LP64 ABI-locked fail-closed R03 transcendental helix descriptor. */
typedef struct {
  i64 sweep_nz;    /* offset 0  */
  i64 pitch_nz;    /* offset 8  */
  i64 radius_pos;  /* offset 16 */
  i64 const_pitch; /* offset 24 */
} BrepHelixGuardView;

_Static_assert(sizeof(BrepHelixGuardView) == 32, \"BrepHelixGuardView must be 32 bytes\");
_Static_assert(offsetof(BrepHelixGuardView, sweep_nz) == 0, \"BrepHelixGuardView.sweep_nz\");
_Static_assert(offsetof(BrepHelixGuardView, pitch_nz) == 8, \"BrepHelixGuardView.pitch_nz\");
_Static_assert(offsetof(BrepHelixGuardView, radius_pos) == 16, \"BrepHelixGuardView.radius_pos\");
_Static_assert(offsetof(BrepHelixGuardView, const_pitch) == 24,
               \"BrepHelixGuardView.const_pitch\");

#endif
"

brep_c0! brepBezierCert "
#include \"brep_bezier_cert_types.h\"

/* 1. Certify rational Bezier control net (curve n=4, bicubic patch n=16, or any n>0) lies inside
 *    rational AABB [xmin/scale_den, xmax/scale_den] x ... with positive bounded weights. */
u64 brep_bezier_check_ctrl_net_box(const BrepRatCtrlPt *pts, u64 n_pts,
                                   const BrepBezierBox3 *box) {
  if (n_pts == 0ULL) return 0ULL;
  i64 s = box->scale_den;
  if (((u64)s - 1ULL) >= 1048576ULL) return 0ULL;
  i64 xmin = box->xmin;
  i64 xmax = box->xmax;
  i64 ymin = box->ymin;
  i64 ymax = box->ymax;
  i64 zmin = box->zmin;
  i64 zmax = box->zmax;
  if (((u64)xmin + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (((u64)xmax + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (((u64)ymin + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (((u64)ymax + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (((u64)zmin + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (((u64)zmax + 1073741824ULL) > 2147483648ULL) return 0ULL;
  if (xmin > xmax) return 0ULL;
  if (ymin > ymax) return 0ULL;
  if (zmin > zmax) return 0ULL;
  u64 i = 0ULL;
  while (i < n_pts) {
    i64 wx = pts[i].wx;
    i64 wy = pts[i].wy;
    i64 wz = pts[i].wz;
    i64 w = pts[i].w;
    if (((u64)w - 1ULL) >= 1048576ULL) return 0ULL;
    if (((u64)wx + 1073741824ULL) > 2147483648ULL) return 0ULL;
    if (((u64)wy + 1073741824ULL) > 2147483648ULL) return 0ULL;
    if (((u64)wz + 1073741824ULL) > 2147483648ULL) return 0ULL;
    i64 xs = wx * s;
    if (xmin * w > xs) return 0ULL;
    if (xs > xmax * w) return 0ULL;
    i64 ys = wy * s;
    if (ymin * w > ys) return 0ULL;
    if (ys > ymax * w) return 0ULL;
    i64 zs = wz * s;
    if (zmin * w > zs) return 0ULL;
    if (zs > zmax * w) return 0ULL;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* 2. Certify exact rational cubic Bezier midpoint C(1/2) via de Casteljau / [1,3,3,1]/8. */
u64 brep_bezier_check_de_casteljau_mid(const BrepRatCtrlPt *c4, const BrepRatCtrlPt *mid_pt) {
  i64 wx0 = c4[0].wx; i64 wy0 = c4[0].wy; i64 wz0 = c4[0].wz; i64 w0 = c4[0].w;
  if (((u64)w0 - 1ULL) >= 1048576ULL) return 0ULL;
  if (((u64)wx0 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wy0 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wz0 + 1048576ULL) > 2097152ULL) return 0ULL;
  i64 wx1 = c4[1].wx; i64 wy1 = c4[1].wy; i64 wz1 = c4[1].wz; i64 w1 = c4[1].w;
  if (((u64)w1 - 1ULL) >= 1048576ULL) return 0ULL;
  if (((u64)wx1 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wy1 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wz1 + 1048576ULL) > 2097152ULL) return 0ULL;
  i64 wx2 = c4[2].wx; i64 wy2 = c4[2].wy; i64 wz2 = c4[2].wz; i64 w2 = c4[2].w;
  if (((u64)w2 - 1ULL) >= 1048576ULL) return 0ULL;
  if (((u64)wx2 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wy2 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wz2 + 1048576ULL) > 2097152ULL) return 0ULL;
  i64 wx3 = c4[3].wx; i64 wy3 = c4[3].wy; i64 wz3 = c4[3].wz; i64 w3 = c4[3].w;
  if (((u64)w3 - 1ULL) >= 1048576ULL) return 0ULL;
  if (((u64)wx3 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wy3 + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)wz3 + 1048576ULL) > 2097152ULL) return 0ULL;
  i64 mx = mid_pt->wx; i64 my = mid_pt->wy; i64 mz = mid_pt->wz; i64 mw = mid_pt->w;
  if (((u64)mw - 1ULL) >= 1048576ULL) return 0ULL;
  if (((u64)mx + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)my + 1048576ULL) > 2097152ULL) return 0ULL;
  if (((u64)mz + 1048576ULL) > 2097152ULL) return 0ULL;
  i64 w_sum = w0 + 3 * w1 + 3 * w2 + w3;
  i64 sx = wx0 + 3 * wx1 + 3 * wx2 + wx3;
  i64 sy = wy0 + 3 * wy1 + 3 * wy2 + wy3;
  i64 sz = wz0 + 3 * wz1 + 3 * wz2 + wz3;
  if (mx * w_sum != sx * mw) return 0ULL;
  if (my * w_sum != sy * mw) return 0ULL;
  if (mz * w_sum != sz * mw) return 0ULL;
  return 1ULL;
}

/* 3. Certify exact rational C^0 closure & G^1 positively collinear tangents at cubic join. */
u64 brep_bezier_check_c1_join(const BrepRatCtrlPt *seg_a, const BrepRatCtrlPt *seg_b) {
  i64 a2x = seg_a[2].wx; i64 a2y = seg_a[2].wy; i64 a2z = seg_a[2].wz; i64 a2w = seg_a[2].w;
  if (((u64)a2w - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)a2x + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)a2y + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)a2z + 16384ULL) > 32768ULL) return 0ULL;
  i64 a3x = seg_a[3].wx; i64 a3y = seg_a[3].wy; i64 a3z = seg_a[3].wz; i64 a3w = seg_a[3].w;
  if (((u64)a3w - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)a3x + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)a3y + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)a3z + 16384ULL) > 32768ULL) return 0ULL;
  i64 b0x = seg_b[0].wx; i64 b0y = seg_b[0].wy; i64 b0z = seg_b[0].wz; i64 b0w = seg_b[0].w;
  if (((u64)b0w - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)b0x + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)b0y + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)b0z + 16384ULL) > 32768ULL) return 0ULL;
  i64 b1x = seg_b[1].wx; i64 b1y = seg_b[1].wy; i64 b1z = seg_b[1].wz; i64 b1w = seg_b[1].w;
  if (((u64)b1w - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)b1x + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)b1y + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)b1z + 16384ULL) > 32768ULL) return 0ULL;
  if (a3x * b0w != b0x * a3w) return 0ULL;
  if (a3y * b0w != b0y * a3w) return 0ULL;
  if (a3z * b0w != b0z * a3w) return 0ULL;
  i64 tax = a2w * a3x - a3w * a2x;
  i64 tay = a2w * a3y - a3w * a2y;
  i64 taz = a2w * a3z - a3w * a2z;
  i64 tbx = b0w * b1x - b1w * b0x;
  i64 tby = b0w * b1y - b1w * b0y;
  i64 tbz = b0w * b1z - b1w * b0z;
  if (tay * tbz - taz * tby != 0) return 0ULL;
  if (taz * tbx - tax * tbz != 0) return 0ULL;
  if (tax * tby - tay * tbx != 0) return 0ULL;
  i64 dot = tax * tbx + tay * tby + taz * tbz;
  if (dot <= 0) return 0ULL;
  return 1ULL;
}

/* 4. R08 hourglass lathe r = 0 pinch classifier (0=invalid, 1=regular, 2=interior pinch). */
u64 brep_lathe_check_pinch_guard(const BrepRatCtrlPt *profile, u64 n_pts) {
  if (n_pts < 2ULL) return 0ULL;
  i64 r0 = profile[0].wx;
  i64 w0 = profile[0].w;
  if (((u64)w0 - 1ULL) >= 1048576ULL) return 0ULL;
  if ((u64)r0 > 1073741824ULL) return 0ULL;
  u64 last = n_pts - 1ULL;
  i64 rl = profile[last].wx;
  i64 wl = profile[last].w;
  if (((u64)wl - 1ULL) >= 1048576ULL) return 0ULL;
  if ((u64)rl > 1073741824ULL) return 0ULL;
  u64 has_pinch = 0ULL;
  u64 i = 1ULL;
  while (i < last) {
    i64 wx = profile[i].wx;
    i64 w = profile[i].w;
    if (((u64)w - 1ULL) >= 1048576ULL) return 0ULL;
    if ((u64)wx > 1073741824ULL) return 0ULL;
    if (wx == 0) {
      has_pinch = 1ULL;
    }
    i = i + 1ULL;
  }
  if (has_pinch != 0ULL) return 2ULL;
  return 1ULL;
}

/* 5. R03 fail-closed transcendental constant-pitch circular helix gate (0=reject, 1=algebraic). */
u64 brep_helix_check_rational_guard(i64 sweep_nz, i64 pitch_nz,
                                    i64 radius_pos, i64 const_pitch) {
  if (sweep_nz == 0) return 1ULL;
  if (pitch_nz == 0) return 1ULL;
  if (radius_pos == 0) return 1ULL;
  if (const_pitch == 0) return 1ULL;
  return 0ULL;
}
"

def brepBezierCertMod : Module :=
  { fns := brepBezierCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.BezierCert
