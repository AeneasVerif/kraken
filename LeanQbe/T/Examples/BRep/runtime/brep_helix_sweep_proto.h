/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 C11/C++20 ABI Header for NativeBRepHelixSweep
 * (5 exported pure-GPR dual-arch verified helical rail, ISO thread / coil-spring
 *  sweep, rational SO(2) helical gear twist-extrusion, & multi-turn assembly
 *  seam/AABB certifier functions, 0 externs, 0 floats, 0 relocations).
 *
 * Caller contract:
 *   - All structs are exact LP64 little-endian ABI matches for
 *     LeanQbe/T/Examples/BRep/Src/HelixSweepHeader.lean.
 *   - Output buffers MUST NOT alias any input buffers.
 *   - Return status codes:
 *       BREP_HXS_OK (1)             : inputs certified & output written cleanly
 *       BREP_HXS_ERR_DEGENERATE (3) : null pointer, out-of-range parameter,
 *                                     non-orthonormal frame, radial collapse,
 *                                     or self-intersecting pitch (zh >= pitch)
 *       BREP_HXS_ERR_TOPO (6)       : multi-turn seam mismatch, axial order
 *                                     violation, turn-to-turn overlap, or
 *                                     convex-hull AABB violation.
 *   - On non-OK return, output buffers are NOT guaranteed to contain valid geometry
 *     (and in fact fail-closed before mutating output on validation errors).
 */
#ifndef LEANQBE_BREP_HELIX_SWEEP_PROTO_H
#define LEANQBE_BREP_HELIX_SWEEP_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_HXS_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_HXS_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

#define BREP_HXS_OK               1ULL
#define BREP_HXS_ERR_DEGENERATE   3ULL
#define BREP_HXS_ERR_TOPO         6ULL

#define BREP_HXS_COORD_BOUND      16384ULL
#define BREP_HXS_COORD_SPAN       32768ULL
#define BREP_HXS_FRAME_SCALE_MAX  1024ULL
#define BREP_HXS_FRAME_AXIS_SPAN  2048ULL
#define BREP_HXS_MAX_QUARTERS     128ULL
#define BREP_HXS_TWIST_DEN_MAX    16ULL
#define BREP_HXS_PROF_LINEAR      0ULL
#define BREP_HXS_PROF_QUAD_ARC    1ULL
#define BREP_HXS_PATCH_W_MAX      147456ULL
#define BREP_HXS_PATCH_SCALE_MAX  589824ULL
#define BREP_HXS_PT_COORD_BOUND   137438953472ULL
#define BREP_HXS_PT_COORD_SPAN    274877906944ULL
#define BREP_HXS_AABB_COORD_BOUND 17592186044416ULL
#define BREP_HXS_AABB_COORD_SPAN  35184372088832ULL

/* 104-byte right-handed scaled orthonormal frame (O, U, V, W, s). */
typedef struct {
  int64_t ox;          /* offset 0  */
  int64_t oy;          /* offset 8  */
  int64_t oz;          /* offset 16 */
  int64_t ux;          /* offset 24 */
  int64_t uy;          /* offset 32 */
  int64_t uz;          /* offset 40 */
  int64_t vx;          /* offset 48 */
  int64_t vy;          /* offset 56 */
  int64_t vz;          /* offset 64 */
  int64_t wx;          /* offset 72 */
  int64_t wy;          /* offset 80 */
  int64_t wz;          /* offset 88 */
  int64_t frame_scale; /* offset 96: 1..1024, ||U||^2 = ||V||^2 = ||W||^2 = s^2, det = s^3 */
} BrepHxsFrame;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsFrame) == 104, "BrepHxsFrame 104B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsFrame, frame_scale) == 96, "BrepHxsFrame.frame_scale");

/* 160-byte helical sweep specification. */
typedef struct {
  BrepHxsFrame frame;            /* offset 0..103 */
  int64_t      radius;           /* offset 104: 1..16384 */
  int64_t      pitch;            /* offset 112: 1..16384 */
  int64_t      n_quarters;       /* offset 120: 1..128 */
  int64_t      handedness;       /* offset 128: +1 (right-hand) or -1 (left-hand) */
  int64_t      profile_r_min;    /* offset 136: 0..radius-1 (inward overhang, r_inner > 0) */
  int64_t      profile_r_max;    /* offset 144: 0..16384 (outward overhang) */
  int64_t      profile_z_height; /* offset 152: 0..pitch-1 (strict pitch clearance) */
} BrepHxsSpec;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsSpec) == 160, "BrepHxsSpec 160B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsSpec, radius) == 104, "BrepHxsSpec.radius");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsSpec, profile_z_height) == 152, "BrepHxsSpec.zh");

/* 32-byte validated helix geometry & clearance certificate. */
typedef struct {
  int64_t r_inner;         /* offset 0:  radius - profile_r_min > 0 */
  int64_t r_outer;         /* offset 8:  radius + profile_r_max */
  int64_t pitch_clearance; /* offset 16: pitch - profile_z_height > 0 */
  int64_t total_axial_4;   /* offset 24: n_quarters * pitch (= 4 * total axial advance) */
} BrepHxsCert;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsCert) == 32, "BrepHxsCert 32B");

/* 32-byte homogeneous rational 3D control point (wx/w, wy/w, wz/w), w > 0. */
typedef struct {
  int64_t wx; /* offset 0  */
  int64_t wy; /* offset 8  */
  int64_t wz; /* offset 16 */
  int64_t w;  /* offset 24 */
} BrepHxsCtrlPt;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsCtrlPt) == 32, "BrepHxsCtrlPt 32B");

/* 56-byte exact scaled integer 3D AABB [xmin/scale_den, xmax/scale_den] x ... */
typedef struct {
  int64_t xmin;      /* offset 0  */
  int64_t xmax;      /* offset 8  */
  int64_t ymin;      /* offset 16 */
  int64_t ymax;      /* offset 24 */
  int64_t zmin;      /* offset 32 */
  int64_t zmax;      /* offset 40 */
  int64_t scale_den; /* offset 48 */
} BrepHxsBox3;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsBox3) == 56, "BrepHxsBox3 56B");

/* 208-byte exact degree-3 rational Bezier helical quarter-arc. */
typedef struct {
  BrepHxsCtrlPt pts[4];      /* offset 0..127 */
  BrepHxsBox3   aabb;        /* offset 128..183 */
  int64_t       quarter_idx; /* offset 184 */
  int64_t       z_start_4;   /* offset 192: quarter_idx * pitch */
  int64_t       z_end_4;     /* offset 200: (quarter_idx + 1) * pitch */
} BrepHxsQuarterArc;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsQuarterArc) == 208, "BrepHxsQuarterArc 208B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsQuarterArc, aabb) == 128, "BrepHxsQuarterArc.aabb");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsQuarterArc, quarter_idx) == 184, "BrepHxsQuarterArc.q");

/* 80-byte 2D axial-radial profile segment (linear V/Acme flank or rational quad arc). */
typedef struct {
  uint64_t profile_kind; /* offset 0:  0 = linear (wr0,wz0)->(wr2,wz2), 1 = quad arc */
  int64_t  wr0;          /* offset 8  */
  int64_t  wz0;          /* offset 16 */
  int64_t  wp0;          /* offset 24: in {1,2,3,4,6} (1 for linear) */
  int64_t  wr1;          /* offset 32 */
  int64_t  wz1;          /* offset 40 */
  int64_t  wp1;          /* offset 48: in {1,2,3,4,6} (unused for linear) */
  int64_t  wr2;          /* offset 56 */
  int64_t  wz2;          /* offset 64 */
  int64_t  wp2;          /* offset 72: in {1,2,3,4,6} (1 for linear) */
} BrepHxsProfile;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsProfile) == 80, "BrepHxsProfile 80B");

/* 480-byte exact degree-(3,2) rational helical thread / coil-spring surface patch. */
typedef struct {
  BrepHxsCtrlPt pts[12];            /* offset 0..383: 4x3 net pts[i*3 + j] */
  BrepHxsBox3   aabb;               /* offset 384..439 */
  int64_t       quarter_idx;        /* offset 440 */
  int64_t       z_start_48;         /* offset 448: 48 * z_min_at_u0 */
  int64_t       z_min_48;           /* offset 456: 48 * z_min_on_patch */
  int64_t       z_max_48;           /* offset 464: 48 * z_max_on_patch */
  int64_t       pitch_clearance_48; /* offset 472: 48 * (P - profile_z_span) > 0 */
} BrepHxsThreadPatch;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsThreadPatch) == 480, "BrepHxsThreadPatch 480B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsThreadPatch, aabb) == 384, "BrepHxsThreadPatch.aabb");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsThreadPatch, quarter_idx) == 440, "BrepHxsThreadPatch.q");

/* 144-byte rational SO(2) twist-extrusion specification. */
typedef struct {
  BrepHxsFrame frame;     /* offset 0..103 */
  int64_t      z_base;    /* offset 104: |z_base| <= 16384 */
  int64_t      height;    /* offset 112: 1..16384 */
  int64_t      twist_num; /* offset 120: -twist_den..twist_den */
  int64_t      twist_den; /* offset 128: 1..16 */
  int64_t      pad;       /* offset 136 */
} BrepHxsTwistSpec;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsTwistSpec) == 144, "BrepHxsTwistSpec 144B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsTwistSpec, z_base) == 104, "BrepHxsTwistSpec.z_base");

/* 32-byte 2D profile segment (x0,y0) -> (x1,y1) in the (U,V) workplane. */
typedef struct {
  int64_t x0; /* offset 0  */
  int64_t y0; /* offset 8  */
  int64_t x1; /* offset 16 */
  int64_t y1; /* offset 24 */
} BrepHxsSeg2;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsSeg2) == 32, "BrepHxsSeg2 32B");

/* 272-byte exact degree-(2,1) rational twist-extruded helical gear flank patch. */
typedef struct {
  BrepHxsCtrlPt pts[6]; /* offset 0..191: 3x2 net pts[k*2 + j] */
  BrepHxsBox3   aabb;   /* offset 192..247 */
  int64_t       r0_sq;  /* offset 248: x0^2 + y0^2 */
  int64_t       r1_sq;  /* offset 256: x1^2 + y1^2 */
  int64_t       z_top;  /* offset 264: z_base + height */
} BrepHxsTwistPatch;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsTwistPatch) == 272, "BrepHxsTwistPatch 272B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsTwistPatch, aabb) == 192, "BrepHxsTwistPatch.aabb");

/* 80-byte whole-helix multi-turn assembly seam & global AABB certificate. */
typedef struct {
  BrepHxsBox3 global_aabb;    /* offset 0..55 */
  uint64_t    n_patches;      /* offset 56 */
  uint64_t    n_seams_ok;     /* offset 64: n_patches - 1 */
  uint64_t    n_turn_gaps_ok; /* offset 72: n_patches > 4 ? n_patches - 4 : 0 */
} BrepHxsAssemblyCert;
BREP_HXS_STATIC_ASSERT(sizeof(BrepHxsAssemblyCert) == 80, "BrepHxsAssemblyCert 80B");
BREP_HXS_STATIC_ASSERT(offsetof(BrepHxsAssemblyCert, n_patches) == 56,
                       "BrepHxsAssemblyCert.n_patches");

/* ============================================================================
 * 5 Kernel-Verified Pure-GPR Exports (SysV x86-64 / AAPCS64, 0 relocations)
 * ============================================================================ */

/* Export 1: Validate helical sweep specification & emit clearance certificate.
 * Preconditions:
 *   - `spec` points to a readable 160-byte `BrepHxsSpec` (or NULL -> error).
 *   - `out_cert` points to a writable 32-byte `BrepHxsCert` (or NULL -> error).
 *   - Buffer non-aliasing: `spec` and `out_cert` MUST NOT overlap.
 * Returns:
 *   - `BREP_HXS_OK` (1): right-handed orthonormal frame (`||U||^2=||V||^2=||W||^2=s^2`,
 *     `det=+s^3`), `R > 0`, `P > 0`, `1 <= n_quarters <= 128`, `handedness in {-1,+1}`,
 *     `profile_z_height < P`, `0 < R - profile_r_min`, and all overflow bounds hold;
 *     `out_cert` populated with exact `r_inner`, `r_outer`, `pitch_clearance`, and
 *     `total_axial_4`.
 *   - `BREP_HXS_ERR_DEGENERATE` (3): NULL pointer or any validation check failed;
 *     `out_cert` is not modified.
 */
extern uint64_t leanqbe_brep_hxs_check_helix_params(const BrepHxsSpec *spec,
                                                    BrepHxsCert *out_cert);

/* Export 2: Generate exact degree-3 rational Bezier helical quarter-arc.
 * Preconditions:
 *   - `spec` points to a readable 160-byte `BrepHxsSpec` (or NULL -> error).
 *   - `quarter_idx` is the 0-based quarter-turn index (`0 <= quarter_idx < n_quarters`).
 *   - `out_arc` points to a writable 208-byte `BrepHxsQuarterArc` (or NULL -> error).
 *   - Buffer non-aliasing: `spec` and `out_arc` MUST NOT overlap.
 * Returns:
 *   - `BREP_HXS_OK` (1): `out_arc` populated with 4 homogeneous control points lying
 *     identically on the cylinder of radius `R` with strictly monotonic axial advance,
 *     exact `C0`/`C1` quarter-turn continuity, and tight convex-hull 3D AABB.
 *   - `BREP_HXS_ERR_DEGENERATE` (3): NULL pointer, invalid `spec`, or
 *     `quarter_idx >= n_quarters`; `out_arc` is not modified.
 */
extern uint64_t leanqbe_brep_hxs_gen_helix_quarter_arc(
    const BrepHxsSpec *spec,
    uint64_t quarter_idx,
    BrepHxsQuarterArc *out_arc);

/* Export 3: Sweep axial-radial thread / coil-spring profile into degree-(3,2) patch.
 * Preconditions:
 *   - `spec` points to a readable 160-byte `BrepHxsSpec` (or NULL -> error).
 *   - `quarter_idx` is the 0-based quarter-turn index (`0 <= quarter_idx < n_quarters`).
 *   - `prof` points to a readable 80-byte `BrepHxsProfile` (`profile_kind` in
 *     {`BREP_HXS_PROF_LINEAR` (0), `BREP_HXS_PROF_QUAD_ARC` (1)}, positive weights in
 *     {1,2,3,4,6}, radial/axial bounds within `spec`).
 *   - `out_patch` points to a writable 480-byte `BrepHxsThreadPatch` (or NULL -> error).
 *   - Buffer non-aliasing: `out_patch` MUST NOT overlap `spec` or `prof`.
 * Returns:
 *   - `BREP_HXS_OK` (1): `out_patch` populated with 12 homogeneous control points
 *     (4x3 net), convex-hull 3D AABB, exact `C0` seam boundaries, and axial pitch-clearance
 *     certificate (`z_max(turn k) < z_min(turn k+1)`).
 *   - `BREP_HXS_ERR_DEGENERATE` (3): NULL pointer, invalid `spec`/`prof`, or
 *     `quarter_idx >= n_quarters`; `out_patch` is not modified.
 */
extern uint64_t leanqbe_brep_hxs_sweep_thread_patch(
    const BrepHxsSpec *spec,
    uint64_t quarter_idx,
    const BrepHxsProfile *prof,
    BrepHxsThreadPatch *out_patch);

/* Export 4: Twist-extrude 2D workplane segment into exact degree-(2,1) flank patch.
 * Preconditions:
 *   - `spec` points to a readable 144-byte `BrepHxsTwistSpec` (or NULL -> error).
 *   - `seg` points to a readable 32-byte `BrepHxsSeg2` (or NULL -> error).
 *   - `out_patch` points to a writable 272-byte `BrepHxsTwistPatch` (or NULL -> error).
 *   - Buffer non-aliasing: `out_patch` MUST NOT overlap `spec` or `seg`.
 * Returns:
 *   - `BREP_HXS_OK` (1): `out_patch` populated with 6 homogeneous control points
 *     (3x2 net) preserving exact radial distance `r(u,v)^2 = r_seg(v)^2`, exact
 *     bottom/top profile caps, convex-hull 3D AABB, and `r0_sq`/`r1_sq`/`z_top`.
 *   - `BREP_HXS_ERR_DEGENERATE` (3): NULL pointer, invalid frame/height/twist
 *     (`!(1 <= twist_den <= BREP_HXS_TWIST_DEN_MAX (16))` or `|twist_num| > twist_den`),
 *     or out-of-range `seg`; `out_patch` is not modified.
 */
extern uint64_t leanqbe_brep_hxs_twist_extrude_patch(
    const BrepHxsTwistSpec *spec,
    const BrepHxsSeg2 *seg,
    BrepHxsTwistPatch *out_patch);

/* Export 5: Certify multi-turn seams, axial order, turn gaps, & global 3D AABB.
 * Preconditions:
 *   - `patches` points to a readable array of `n_patches` contiguous 480-byte
 *     `BrepHxsThreadPatch` structs (`1 <= n_patches <= 128`, or NULL -> error).
 *   - `out_cert` points to a writable 80-byte `BrepHxsAssemblyCert` (or NULL -> error).
 *   - Buffer non-aliasing: `patches[0..n_patches-1]` and `out_cert` MUST NOT overlap.
 * Returns:
 *   - `BREP_HXS_OK` (1): every patch has a valid convex-hull AABB matching `scale_den`,
 *     every adjacent pair has exact `C0` seam equality (`patch[q].u1 == patch[q+1].u0`)
 *     and strict axial advance (`z_start_48[q] < z_start_48[q+1]`), every turn pair has
 *     strict turn-to-turn separation (`z_max_48[q-4] < z_min_48[q]`), and `out_cert`
 *     holds the exact global 3D AABB and verified seam/turn-gap counts.
 *   - `BREP_HXS_ERR_DEGENERATE` (3): NULL pointer or `n_patches < 1 || n_patches > 128`;
 *     `out_cert` is not modified.
 *   - `BREP_HXS_ERR_TOPO` (6): `scale_den` out of `[1, 589824]`, any patch AABB or
 *     coordinate-range check failure (`brep_hxs_check_patch_aabb`), seam mismatch,
 *     non-monotonic axial advance, or turn-to-turn axial overlap
 *     (`z_max_48[q-4] >= z_min_48[q]`); `out_cert` is not modified.
 */
extern uint64_t leanqbe_brep_hxs_eval_helix_aabb_and_seams(
    const BrepHxsThreadPatch *patches,
    uint64_t n_patches,
    BrepHxsAssemblyCert *out_cert);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_HELIX_SWEEP_PROTO_H */
