/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 C11/C++20 ABI Header for NativeBRepNurbsSsi (Verified B-Spline & NURBS Core +
 * Intersection & Ray Classification Engine, 7 pure-GPR dual-arch exports).
 *
 * Byte-for-byte ABI-locked against LeanQbe/T/Examples/BRep/Src/NurbsSsiHeader.lean
 * and LeanQbe/T/Examples/BRep/Src/VKernelAnalyticBoolHeader.lean.
 */
#ifndef LEANQBE_BREP_NURBS_SSI_PROTO_H
#define LEANQBE_BREP_NURBS_SSI_PROTO_H

#include <stddef.h>
#include <stdint.h>

#if defined(__cplusplus)
#define BREP_NURBS_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_NURBS_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes (standard fail-closed 1 = ok, 0 = invalid input). */
#define BREP_NURBS_FAIL              0ULL
#define BREP_NURBS_OK                1ULL

/* Export 5 (brep_nurbs_analytic_hull_prune) classification codes. */
#define BREP_NURBS_MAY_INTERSECT     0LL
#define BREP_NURBS_PRUNE_POS         1LL
#define BREP_NURBS_PRUNE_NEG        (-1LL)

/* Export 6 (brep_nurbs_patch_pair_prune_and_cone) status codes. */
#define BREP_NURBS_PAIR_INDET        0ULL
#define BREP_NURBS_PAIR_DISJOINT     1ULL
#define BREP_NURBS_PAIR_TRANSVERSE   2ULL

/* Export 7 (brep_nurbs_ray_patch_krawczyk_cert) status codes. */
#define BREP_NURBS_RAY_INDET         0ULL
#define BREP_NURBS_RAY_UNIQUE_HIT    1ULL
#define BREP_NURBS_RAY_NO_HIT        2ULL

/* Surface kind tags matching BrepVkabSurf. */
#ifndef BREP_VKAB_SURF_PLANE
#define BREP_VKAB_SURF_PLANE         0U
#define BREP_VKAB_SURF_CYLINDER      1U
#define BREP_VKAB_SURF_CONE          2U
#define BREP_VKAB_SURF_SPHERE        3U
#endif

/* Capacity & overflow-safe integer bounds. */
#define BREP_NURBS_MAX_CTRL          16ULL
#define BREP_NURBS_MAX_KNOTS         20ULL
#define BREP_NURBS_AABB_SCALE        1024LL
#define BREP_NURBS_BERN_SCALE        16384LL

/* 128-byte orthonormal analytic surface frame (exact ABI match with BrepVkabSurf). */
#ifndef LEANQBE_BREP_VKAB_SURF_DEFINED
#define LEANQBE_BREP_VKAB_SURF_DEFINED
typedef struct {
  uint32_t surf_id;     /* offset 0   */
  uint32_t kind;        /* offset 4:  0=Plane, 1=Cylinder, 2=Cone, 3=Sphere */
  uint64_t frame_scale; /* offset 8:  positive integer frame scale s */
  int64_t  cx, cy, cz;  /* offset 16..39:  frame origin O */
  int64_t  ux, uy, uz;  /* offset 40..63:  scaled unit axis U (||U|| = s) */
  int64_t  vx, vy, vz;  /* offset 64..87:  scaled unit axis V (||V|| = s) */
  int64_t  wx, wy, wz;  /* offset 88..111: scaled unit axis W (||W|| = s) */
  int64_t  r1, r2;      /* offset 112..127: radius / cone slope parameters */
} BrepVkabSurf;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepVkabSurf) == 128, "BrepVkabSurf 128B");
#endif

/* 32-byte homogeneous weighted integer control point (wx, wy, wz, w > 0). */
typedef struct {
  int64_t wx; /* offset 0  */
  int64_t wy; /* offset 8  */
  int64_t wz; /* offset 16 */
  int64_t w;  /* offset 24: strictly positive homogeneous weight w > 0 */
} BrepNurbsCtrlPt;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsCtrlPt) == 32, "BrepNurbsCtrlPt 32B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsCtrlPt, w) == 24, "BrepNurbsCtrlPt.w");

/* 64-byte rational 3D AABB [xmin/scale_den, xmax/scale_den] x ... */
typedef struct {
  int64_t xmin;      /* offset 0  */
  int64_t xmax;      /* offset 8  */
  int64_t ymin;      /* offset 16 */
  int64_t ymax;      /* offset 24 */
  int64_t zmin;      /* offset 32 */
  int64_t zmax;      /* offset 40 */
  int64_t scale_den; /* offset 48: 1024 */
  int64_t pad;       /* offset 56 */
} BrepNurbsBox3;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsBox3) == 64, "BrepNurbsBox3 64B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsBox3, scale_den) == 48, "BrepNurbsBox3.scale_den");

/* 704-byte clamped rational B-spline curve (1 <= deg <= 3, deg+1 <= n_ctrl <= 16). */
typedef struct {
  uint64_t        deg;        /* offset 0:   1..3 */
  uint64_t        n_ctrl;     /* offset 8:   deg+1 .. 16 */
  int64_t         knot_scale; /* offset 16:  positive integer knot upper bound K in 1..8 */
  uint64_t        pad;        /* offset 24 */
  BrepNurbsCtrlPt ctrl[16];   /* offset 32..543  (512B) */
  int64_t         knots[20];  /* offset 544..703 (160B) */
} BrepNurbsCurve;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsCurve) == 704, "BrepNurbsCurve 704B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsCurve, ctrl) == 32, "BrepNurbsCurve.ctrl");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsCurve, knots) == 544, "BrepNurbsCurve.knots");

/* 64-byte exact rational curve evaluation + hodograph tangent output. */
typedef struct {
  int64_t x;   /* offset 0:  exact homogeneous X */
  int64_t y;   /* offset 8:  exact homogeneous Y */
  int64_t z;   /* offset 16: exact homogeneous Z */
  int64_t w;   /* offset 24: exact positive homogeneous W > 0 */
  int64_t dx;  /* offset 32: positive-scaled exact affine tangent X */
  int64_t dy;  /* offset 40: positive-scaled exact affine tangent Y */
  int64_t dz;  /* offset 48: positive-scaled exact affine tangent Z */
  int64_t pad; /* offset 56 */
} BrepNurbsEvalOut;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsEvalOut) == 64, "BrepNurbsEvalOut 64B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsEvalOut, dx) == 32, "BrepNurbsEvalOut.dx");

/* 528-byte tensor-product rational Bezier patch (1 <= deg_u, deg_v <= 3, stride-4 grid). */
typedef struct {
  uint64_t        deg_u;    /* offset 0:  1..3 */
  uint64_t        deg_v;    /* offset 8:  1..3 */
  BrepNurbsCtrlPt ctrl[16]; /* offset 16..527: ctrl[i * 4 + j] */
} BrepNurbsPatch;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsPatch) == 528, "BrepNurbsPatch 528B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsPatch, ctrl) == 16, "BrepNurbsPatch.ctrl");

/* 16-byte NURBS-NURBS separation / normal-cone transversality output. */
typedef struct {
  uint64_t status; /* offset 0: 0=INDET, 1=DISJOINT, 2=TRANSVERSE */
  uint64_t axis;   /* offset 8: separating axis or monotone cross-product axis (0/1/2) */
} BrepNurbsPairOut;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsPairOut) == 16, "BrepNurbsPairOut 16B");

/* 64-byte exact rational 3D ray R(t) = (O + t * D) / scale_den (t > 0). */
typedef struct {
  int64_t ox, oy, oz; /* offset 0..23  */
  int64_t dx, dy, dz; /* offset 24..47 */
  int64_t scale_den;  /* offset 48: 1..16 */
  int64_t pad;        /* offset 56 */
} BrepNurbsRay;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsRay) == 64, "BrepNurbsRay 64B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsRay, scale_den) == 48, "BrepNurbsRay.scale_den");

/* 64-byte candidate rational box [u_lo, u_hi] x [v_lo, v_hi] x [t_lo, t_hi] / box_den. */
typedef struct {
  int64_t u_lo, u_hi; /* offset 0..15  */
  int64_t v_lo, v_hi; /* offset 16..31 */
  int64_t t_lo, t_hi; /* offset 32..47 */
  int64_t box_den;    /* offset 48: 1..1024 */
  int64_t pad;        /* offset 56 */
} BrepNurbsRayBox;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsRayBox) == 64, "BrepNurbsRayBox 64B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsRayBox, box_den) == 48, "BrepNurbsRayBox.box_den");

/* 80-byte untrusted approximate inverse Jacobian hint Y = Y_int / y_den (checked soundly). */
typedef struct {
  int64_t y[9];  /* offset 0..71: row-major 3x3 integer matrix */
  int64_t y_den; /* offset 72:    1..1024 */
} BrepNurbsKrawczykHint;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsKrawczykHint) == 80, "BrepNurbsKrawczykHint 80B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsKrawczykHint, y_den) == 72, "BrepNurbsKrawczykHint.y_den");

/* 32-byte ray-patch Krawczyk certification output. */
typedef struct {
  uint64_t status;   /* offset 0:  0=INDET, 1=UNIQUE_HIT, 2=NO_HIT */
  int64_t  norm_num; /* offset 8:  ||I - Y*J(B)||_inf scaled by norm_den */
  int64_t  norm_den; /* offset 16: positive scale S_M = 16384 * y_den */
  int64_t  det_y;    /* offset 24: det(Y_int) */
} BrepNurbsRayOut;
BREP_NURBS_STATIC_ASSERT(sizeof(BrepNurbsRayOut) == 32, "BrepNurbsRayOut 32B");
BREP_NURBS_STATIC_ASSERT(offsetof(BrepNurbsRayOut, det_y) == 24, "BrepNurbsRayOut.det_y");

/* ============================================================================
 * 7 Verified Pure-GPR Exported Symbols (LP64 SysV x86-64 & AAPCS64 Arm64)
 *
 * Common ABI & Separation-Logic Caller Contract (matches Spec/NurbsSsi.lean):
 *  - Return value: BREP_NURBS_OK (1) iff all pointer & numeric preconditions
 *    hold; BREP_NURBS_FAIL (0) otherwise.
 *  - Fail-closed guarantee: on BREP_NURBS_FAIL (0), every caller output buffer
 *    remains untouched (no partial writes); NULL on any pointer argument
 *    returns BREP_NURBS_FAIL (0) immediately without dereferencing any pointer.
 *  - Strict non-aliasing: every writable output buffer must be strictly
 *    disjoint in memory from all read-only input buffers and from all other
 *    writable output buffers.
 * ============================================================================ */

/*
 * Export 1: Exact clamped rational B-spline evaluation + hodograph tangent.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - c != NULL, out != NULL; *c (704B) and *out (64B) strictly disjoint.
 *  - Curve c: 1 <= deg <= 3, deg + 1 <= n_ctrl <= 16, 1 <= knot_scale <= 8,
 *    clamped non-decreasing knots[0..n_ctrl+deg] with knots[0..deg] == 0 and
 *    knots[n_ctrl..n_ctrl+deg] == knot_scale, max internal multiplicity <= deg;
 *    for 0 <= i < n_ctrl: |wx|,|wy|,|wz| <= 65536 and 1 <= w <= 2048.
 *  - Parameter t = t_num / t_den: 1 <= t_den <= 10 and 0 <= t_num <= t_den.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes exact homogeneous point (x, y, z, w > 0) and exact positively-
 *    scaled affine tangent (dx, dy, dz) to *out, with (x/w, y/w, z/w) equal
 *    to the exact Cox-de Boor evaluation at t = t_num / t_den in CReal^3.
 */
extern uint64_t leanqbe_brep_nurbs_eval_rat_curve(
    const BrepNurbsCurve *c, int64_t t_num, int64_t t_den, BrepNurbsEvalOut *out);

/*
 * Export 2: Exact integer-scaled rational Bohm knot insertion / Bezier extraction.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - in_c != NULL, out_c != NULL; *in_c (704B) and *out_c (704B) strictly disjoint.
 *  - Curve in_c: 1 <= deg <= 3, deg + 1 <= n_ctrl <= 15, 1 <= knot_scale <= 8,
 *    clamped valid knot vector; for 0 <= i < n_ctrl: |wx|,|wy|,|wz| <= 4096
 *    and 1 <= w <= 256.
 *  - Interior knot t* = t_num / t_den: 1 <= t_den <= 8 and 0 < t_num < t_den.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes active fields of *out_c (deg, n_ctrl + 1, knot_scale * t_den,
 *    ctrl[0..n_ctrl], knots[0..n_ctrl+deg+1]; inactive trailing slots untouched)
 *    with all positive weights and exact CReal^3 geometric invariance for all
 *    t in [0, 1].
 */
extern uint64_t leanqbe_brep_nurbs_knot_insert_curve(
    const BrepNurbsCurve *in_c, int64_t t_num, int64_t t_den, BrepNurbsCurve *out_c);

/*
 * Export 3: Exact rational de Casteljau midpoint patch subdivision + tight AABBs.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - in_p, out_lo, out_hi, out_boxes all non-NULL and mutually disjoint.
 *  - Caller buffer capacities: *out_lo (528B), *out_hi (528B),
 *    out_boxes[0..1] (>= 2 BrepNurbsBox3 = 128B).
 *  - split_dir in {0 (u-split), 1 (v-split)}.
 *  - Patch in_p: 1 <= deg_u, deg_v <= 3; for 0 <= i <= deg_u, 0 <= j <= deg_v:
 *    |wx|,|wy|,|wz| <= 1048576 and 1 <= w <= 65536.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes active control points of *out_lo (first half [0, 1/2]) and *out_hi
 *    (second half [1/2, 1]) scaled by 2^d (inactive slots untouched) AND writes
 *    exact convex-hull 3D AABBs (scale_den = 1024) to out_boxes[0] (lo) and
 *    out_boxes[1] (hi).
 */
extern uint64_t leanqbe_brep_nurbs_subdivide_patch_uv(
    const BrepNurbsPatch *in_p, uint64_t split_dir,
    BrepNurbsPatch *out_lo, BrepNurbsPatch *out_hi, BrepNurbsBox3 *out_boxes);

/*
 * Export 4: Exact 4-quadrant (1, 1, 2) stereographic rational NURBS revolution.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - frame, prof, out_quads all non-NULL; out_quads[0..3] strictly disjoint
 *    from *frame and prof[0..deg_v].
 *  - Caller buffer capacities: prof has >= deg_v + 1 BrepNurbsCtrlPt entries;
 *    out_quads has >= 4 BrepNurbsPatch entries (2112B).
 *  - 1 <= deg_v <= 3.
 *  - Frame: 1 <= frame_scale <= 1024, |cx|,|cy|,|cz| <= 16384, |ux..wz| <= 1024,
 *    exact right-handed orthonormal frame U.U = V.V = W.W = s^2, U.V = V.W = W.U = 0,
 *    det(U, V, W) = +s^3.
 *  - Profile prof[0..deg_v]: 0 <= r=wx <= 16384, |z=wy| <= 16384, 1 <= w <= 1024.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes 4 degree-(2, deg_v) rational NURBS quadrant patches to out_quads[0..3]
 *    (inactive slots untouched), with exact radial distance r(v)^2 from the axis
 *    and identical watertight seam sharing across all 4 quadrants in CReal^3.
 */
extern uint64_t leanqbe_brep_nurbs_revolve_curve_patch(
    const BrepVkabSurf *frame, const BrepNurbsCtrlPt *prof,
    uint64_t deg_v, BrepNurbsPatch *out_quads);

/*
 * Export 5: Verified Analytic (Plane/Cylinder/Cone/Sphere) cap NURBS hull prune.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - surf, patch, out_class all non-NULL; *out_class (8B) strictly disjoint
 *    from *surf (128B) and *patch (528B).
 *  - Surface surf: valid right-handed orthonormal frame with 1 <= frame_scale <= 64,
 *    |cx|,|cy|,|cz| <= 1024, |ux..wz| <= 64; kind in 0..3 (Plane/Cyl/Cone/Sphere);
 *    |r1|,|r2| <= 256; r1 > 0 for Cylinder/Sphere; r1 > 0 and r2 > 0 for Cone.
 *  - Patch: 1 <= deg_u, deg_v <= 3; active ctrl points satisfy |wx|,|wy|,|wz| <= 4096
 *    and 1 <= w <= 64.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes BREP_NURBS_PRUNE_POS (+1), BREP_NURBS_PRUNE_NEG (-1), or
 *    BREP_NURBS_MAY_INTERSECT (0) to *out_class. PRUNE_POS certifies F_surf > 0
 *    and PRUNE_NEG certifies F_surf < 0 on all (u, v) in [0, 1]^2 in CReal^3.
 */
extern uint64_t leanqbe_brep_nurbs_analytic_hull_prune(
    const BrepVkabSurf *surf, const BrepNurbsPatch *patch, int64_t *out_class);

/*
 * Export 6: Verified NURBS cap NURBS AABB disjointness & normal-cone gate.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - p1, p2, out all non-NULL; *out (16B) strictly disjoint from *p1 and *p2.
 *  - Both patches p1, p2: 1 <= deg_u, deg_v <= 3; active ctrl points satisfy
 *    |wx|,|wy|,|wz| <= 4096 and 1 <= w <= 64.
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes status and axis (0/1/2) to *out:
 *    * BREP_NURBS_PAIR_DISJOINT (1): patches are strictly disjoint in CReal^3;
 *    * BREP_NURBS_PAIR_TRANSVERSE (2): N1(u1,v1) x N2(u2,v2) != 0 everywhere;
 *    * BREP_NURBS_PAIR_INDET (0): inconclusive (caller should subdivide).
 */
extern uint64_t leanqbe_brep_nurbs_patch_pair_prune_and_cone(
    const BrepNurbsPatch *p1, const BrepNurbsPatch *p2, BrepNurbsPairOut *out);

/*
 * Export 7: Verified 3D Ray-NURBS AABB exclusion & Krawczyk uniqueness certifier.
 *
 * Preconditions for BREP_NURBS_OK (1):
 *  - ray, patch, box, hint, out all non-NULL; *out (32B) strictly disjoint
 *    from *ray, *patch, *box, and *hint.
 *  - Patch: 1 <= deg_u, deg_v <= 3; active ctrl points satisfy |wx|,|wy|,|wz| <= 256
 *    and 1 <= w <= 16.
 *  - Ray: 1 <= scale_den <= 16, |ox..oz| <= 256, |dx..dz| <= 256, (dx,dy,dz) != 0.
 *  - Box: 1 <= box_den <= 1024, 0 <= u_lo < u_hi <= box_den,
 *    0 <= v_lo < v_hi <= box_den, 0 < t_lo < t_hi <= 16 * box_den.
 *  - Hint: 1 <= y_den <= 1024, |y[0..8]| <= 4096 (untrusted; checked soundly).
 *
 * Postcondition on BREP_NURBS_OK (1):
 *  - Writes status, norm_num, norm_den, det_y to *out:
 *    * BREP_NURBS_RAY_NO_HIT (2): ray misses patch for all t > 0 in CReal^3;
 *    * BREP_NURBS_RAY_UNIQUE_HIT (1): unique transverse hit (u*, v*, t*) in box
 *      with t* > 0, S(u*, v*) = R(t*), and det(J) != 0 in CReal^3;
 *    * BREP_NURBS_RAY_INDET (0): inconclusive.
 */
extern uint64_t leanqbe_brep_nurbs_ray_patch_krawczyk_cert(
    const BrepNurbsRay *ray, const BrepNurbsPatch *patch,
    const BrepNurbsRayBox *box, const BrepNurbsKrawczykHint *hint,
    BrepNurbsRayOut *out);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_NURBS_SSI_PROTO_H */
