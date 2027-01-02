/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header

/-!
# `NativeBRepHelixSweep` LP64 ABI-Locked Header (`BRep/Src/HelixSweepHeader.lean`)

Data-pure C0 header (`brep_hxs_types.h`) defining all LP64 `_Static_assert`-locked structs
and overflow-safe bounds for the Verified Helical & Twist Sweeps Engine:
* `BrepHxsFrame` (`104 B`): exact right-handed scaled orthonormal frame `(O, U, V, W, s)`
* `BrepHxsSpec` (`160 B`): helical sweep specification (frame, radius, pitch, quarters,
  handedness `±1`, radial/axial profile clearances)
* `BrepHxsCert` (`32 B`): certified inner/outer radii, pitch clearance, total axial advance
* `BrepHxsCtrlPt` (`32 B`): exact homogeneous rational control point `(wx, wy, wz, w)`
* `BrepHxsBox3` (`56 B`): exact scaled integer 3D AABB `[xmin..zmax] / scale_den`
* `BrepHxsQuarterArc` (`208 B`): exact degree-3 rational helical quarter-arc + convex-hull AABB
* `BrepHxsProfile` (`80 B`): 2D axial-radial profile segment (linear V/Acme or rational quad arc)
* `BrepHxsThreadPatch` (`480 B`): exact degree-`(3, 2)` rational helical thread/coil-spring patch
* `BrepHxsTwistSpec` (`144 B`), `BrepHxsSeg2` (`32 B`), `BrepHxsTwistPatch` (`272 B`):
  exact degree-`(2, 1)` rational `SO(2)` twist-extruded helical gear flank patch
* `BrepHxsAssemblyCert` (`80 B`): multi-turn seam, monotonicity, turn-gap, & global AABB cert.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.HelixSweep

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_hxs_types.h" "
#ifndef LEANQBE_BREP_HXS_TYPES_H
#define LEANQBE_BREP_HXS_TYPES_H

#include \"brep_types.h\"

/* Exact overflow-safe bounds matching Ref/HelixSweep.lean. */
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
  i64 ox;          /* offset 0  */
  i64 oy;          /* offset 8  */
  i64 oz;          /* offset 16 */
  i64 ux;          /* offset 24 */
  i64 uy;          /* offset 32 */
  i64 uz;          /* offset 40 */
  i64 vx;          /* offset 48 */
  i64 vy;          /* offset 56 */
  i64 vz;          /* offset 64 */
  i64 wx;          /* offset 72 */
  i64 wy;          /* offset 80 */
  i64 wz;          /* offset 88 */
  i64 frame_scale; /* offset 96 */
} BrepHxsFrame;
_Static_assert(sizeof(BrepHxsFrame) == 104, \"BrepHxsFrame 104B\");
_Static_assert(offsetof(BrepHxsFrame, frame_scale) == 96, \"BrepHxsFrame.frame_scale\");

/* 160-byte helical sweep specification. */
typedef struct {
  BrepHxsFrame frame;            /* offset 0..103 */
  i64          radius;           /* offset 104: 1..16384 */
  i64          pitch;            /* offset 112: 1..16384 */
  i64          n_quarters;       /* offset 120: 1..128 */
  i64          handedness;       /* offset 128: +1 or -1 */
  i64          profile_r_min;    /* offset 136: 0..radius-1 (inward radial overhang) */
  i64          profile_r_max;    /* offset 144: 0..16384 (outward radial overhang) */
  i64          profile_z_height; /* offset 152: 0..pitch-1 (axial profile height) */
} BrepHxsSpec;
_Static_assert(sizeof(BrepHxsSpec) == 160, \"BrepHxsSpec 160B\");
_Static_assert(offsetof(BrepHxsSpec, radius) == 104, \"BrepHxsSpec.radius\");
_Static_assert(offsetof(BrepHxsSpec, profile_z_height) == 152, \"BrepHxsSpec.profile_z_height\");

/* 32-byte validated helix geometry & clearance certificate. */
typedef struct {
  i64 r_inner;         /* offset 0:  radius - profile_r_min > 0 */
  i64 r_outer;         /* offset 8:  radius + profile_r_max */
  i64 pitch_clearance; /* offset 16: pitch - profile_z_height > 0 */
  i64 total_axial_4;   /* offset 24: n_quarters * pitch (= 4 * total axial advance) */
} BrepHxsCert;
_Static_assert(sizeof(BrepHxsCert) == 32, \"BrepHxsCert 32B\");

/* 32-byte homogeneous rational 3D control point (wx/w, wy/w, wz/w), w > 0. */
typedef struct {
  i64 wx; /* offset 0  */
  i64 wy; /* offset 8  */
  i64 wz; /* offset 16 */
  i64 w;  /* offset 24 */
} BrepHxsCtrlPt;
_Static_assert(sizeof(BrepHxsCtrlPt) == 32, \"BrepHxsCtrlPt 32B\");

/* 56-byte exact scaled integer 3D AABB [xmin/scale_den, xmax/scale_den] x ... */
typedef struct {
  i64 xmin;      /* offset 0  */
  i64 xmax;      /* offset 8  */
  i64 ymin;      /* offset 16 */
  i64 ymax;      /* offset 24 */
  i64 zmin;      /* offset 32 */
  i64 zmax;      /* offset 40 */
  i64 scale_den; /* offset 48 */
} BrepHxsBox3;
_Static_assert(sizeof(BrepHxsBox3) == 56, \"BrepHxsBox3 56B\");

/* 208-byte exact rational cubic Bezier helical quarter-arc. */
typedef struct {
  BrepHxsCtrlPt pts[4];      /* offset 0..127 */
  BrepHxsBox3   aabb;        /* offset 128..183 */
  i64           quarter_idx; /* offset 184 */
  i64           z_start_4;   /* offset 192: quarter_idx * pitch */
  i64           z_end_4;     /* offset 200: (quarter_idx + 1) * pitch */
} BrepHxsQuarterArc;
_Static_assert(sizeof(BrepHxsQuarterArc) == 208, \"BrepHxsQuarterArc 208B\");
_Static_assert(offsetof(BrepHxsQuarterArc, aabb) == 128, \"BrepHxsQuarterArc.aabb\");
_Static_assert(offsetof(BrepHxsQuarterArc, quarter_idx) == 184, \"BrepHxsQuarterArc.q\");

/* 80-byte 2D axial-radial profile segment (linear flank or rational quad arc). */
typedef struct {
  u64 profile_kind; /* offset 0:  0 = linear (wr0,wz0)->(wr2,wz2), 1 = quad arc */
  i64 wr0;          /* offset 8  */
  i64 wz0;          /* offset 16 */
  i64 wp0;          /* offset 24 */
  i64 wr1;          /* offset 32 */
  i64 wz1;          /* offset 40 */
  i64 wp1;          /* offset 48 */
  i64 wr2;          /* offset 56 */
  i64 wz2;          /* offset 64 */
  i64 wp2;          /* offset 72 */
} BrepHxsProfile;
_Static_assert(sizeof(BrepHxsProfile) == 80, \"BrepHxsProfile 80B\");

/* 480-byte exact degree-(3,2) rational helical thread / coil-spring surface patch. */
typedef struct {
  BrepHxsCtrlPt pts[12];            /* offset 0..383: 4x3 net pts[i*3 + j] */
  BrepHxsBox3   aabb;               /* offset 384..439 */
  i64           quarter_idx;        /* offset 440 */
  i64           z_start_48;         /* offset 448: 48 * z_min_at_u0 */
  i64           z_min_48;           /* offset 456: 48 * z_min_on_patch */
  i64           z_max_48;           /* offset 464: 48 * z_max_on_patch */
  i64           pitch_clearance_48; /* offset 472: 48 * (P - profile_z_span) > 0 */
} BrepHxsThreadPatch;
_Static_assert(sizeof(BrepHxsThreadPatch) == 480, \"BrepHxsThreadPatch 480B\");
_Static_assert(offsetof(BrepHxsThreadPatch, aabb) == 384, \"BrepHxsThreadPatch.aabb\");
_Static_assert(offsetof(BrepHxsThreadPatch, quarter_idx) == 440, \"BrepHxsThreadPatch.q\");

/* 144-byte rational SO(2) twist-extrusion specification. */
typedef struct {
  BrepHxsFrame frame;     /* offset 0..103 */
  i64          z_base;    /* offset 104: |z_base| <= 16384 */
  i64          height;    /* offset 112: 1..16384 */
  i64          twist_num; /* offset 120: -twist_den..twist_den */
  i64          twist_den; /* offset 128: 1..16 */
  i64          pad;       /* offset 136 */
} BrepHxsTwistSpec;
_Static_assert(sizeof(BrepHxsTwistSpec) == 144, \"BrepHxsTwistSpec 144B\");
_Static_assert(offsetof(BrepHxsTwistSpec, z_base) == 104, \"BrepHxsTwistSpec.z_base\");

/* 32-byte 2D profile segment (x0,y0) -> (x1,y1) in the (U,V) workplane. */
typedef struct {
  i64 x0; /* offset 0  */
  i64 y0; /* offset 8  */
  i64 x1; /* offset 16 */
  i64 y1; /* offset 24 */
} BrepHxsSeg2;
_Static_assert(sizeof(BrepHxsSeg2) == 32, \"BrepHxsSeg2 32B\");

/* 272-byte exact degree-(2,1) rational twist-extruded helical gear flank patch. */
typedef struct {
  BrepHxsCtrlPt pts[6]; /* offset 0..191: 3x2 net pts[k*2 + j] */
  BrepHxsBox3   aabb;   /* offset 192..247 */
  i64           r0_sq;  /* offset 248: x0^2 + y0^2 */
  i64           r1_sq;  /* offset 256: x1^2 + y1^2 */
  i64           z_top;  /* offset 264: z_base + height */
} BrepHxsTwistPatch;
_Static_assert(sizeof(BrepHxsTwistPatch) == 272, \"BrepHxsTwistPatch 272B\");
_Static_assert(offsetof(BrepHxsTwistPatch, aabb) == 192, \"BrepHxsTwistPatch.aabb\");

/* 80-byte whole-helix multi-turn assembly seam & global AABB certificate. */
typedef struct {
  BrepHxsBox3 global_aabb;    /* offset 0..55 */
  u64         n_patches;      /* offset 56 */
  u64         n_seams_ok;     /* offset 64: n_patches - 1 */
  u64         n_turn_gaps_ok; /* offset 72: n_patches > 4 ? n_patches - 4 : 0 */
} BrepHxsAssemblyCert;
_Static_assert(sizeof(BrepHxsAssemblyCert) == 80, \"BrepHxsAssemblyCert 80B\");
_Static_assert(offsetof(BrepHxsAssemblyCert, n_patches) == 56, \"BrepHxsAssemblyCert.n_patches\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.HelixSweep
