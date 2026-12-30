/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader

/-!
# `NativeBRepShellOffset` LP64 ABI-Locked Header (`BRep/Src/ShellOffsetHeader.lean`)

Data-pure C0 header (`brep_shoff_types.h`) defining all LP64 `_Static_assert`-locked structs
and overflow-safe constants for Verified Thin-Wall Shelling, 3D Analytic Offset, 2D Wire Offset,
and Parting-Plane Face Drafting, byte-for-byte ABI-compatible with `brep_vkab_types.h`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.ShellOffset

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool

@[expose] public section

c0_header! "brep_shoff_types.h" "
#ifndef LEANQBE_BREP_SHOFF_TYPES_H
#define LEANQBE_BREP_SHOFF_TYPES_H

#include \"brep_vkab_types.h\"

/* Exact overflow-safe bounds matching Ref/ShellOffset.lean. */
#define BREP_SHOFF_SLAB_BOUND     281474976710656ULL
#define BREP_SHOFF_SLAB_SPAN      562949953421312ULL
#define BREP_SHOFF_MITER_BOUND    32768LL
#define BREP_SHOFF_MAX_COMMON_DEN 1048576ULL
#define BREP_SHOFF_MAX_WIRE_SEGS  256ULL
#define BREP_SHOFF_DRAFT_BOUND    1024ULL
#define BREP_SHOFF_DRAFT_SPAN     2048ULL

/* 48-byte writable CSG offset output bundle (surfs + nodes + out_sol). */
typedef struct {
  BrepVkabSurf      *surfs;     /* offset 0  */
  u64                surfs_cap; /* offset 8  */
  BrepVkabCsgNode   *nodes;     /* offset 16 */
  u64                nodes_cap; /* offset 24 */
  BrepVkabSolidDesc *out_sol;   /* offset 32 */
  u64                pad;       /* offset 40 */
} BrepShoffCsgOut;
_Static_assert(sizeof(BrepShoffCsgOut) == 48, \"BrepShoffCsgOut 48B\");
_Static_assert(offsetof(BrepShoffCsgOut, out_sol) == 32, \"BrepShoffCsgOut.out_sol\");

/* 48-byte 2D CCW wire vertex + outgoing edge outward unit normal & optional arc radius. */
typedef struct {
  i64 vx;      /* offset 0:  vertex V_i.x (|vx| <= 16384) */
  i64 vy;      /* offset 8:  vertex V_i.y (|vy| <= 16384) */
  i64 nx;      /* offset 16: outward normal * n_scale (|nx| <= 1024) */
  i64 ny;      /* offset 24: nx^2 + ny^2 == n_scale^2 */
  u64 n_scale; /* offset 32: 1 <= n_scale <= 1024 */
  i64 arc_r;   /* offset 40: 0 = line, > 0 = circular arc radius (<= 16384) */
} BrepShoffWireSeg2D;
_Static_assert(sizeof(BrepShoffWireSeg2D) == 48, \"BrepShoffWireSeg2D 48B\");
_Static_assert(offsetof(BrepShoffWireSeg2D, n_scale) == 32, \"BrepShoffWireSeg2D.n_scale\");
_Static_assert(offsetof(BrepShoffWireSeg2D, arc_r) == 40, \"BrepShoffWireSeg2D.arc_r\");

/* 32-byte 2D exact rational offset vertex (x_num / den, y_num / den). */
typedef struct {
  i64 x_num; /* offset 0  */
  i64 y_num; /* offset 8  */
  u64 den;   /* offset 16 */
  i64 arc_r; /* offset 24 */
} BrepShoffWireOutPt;
_Static_assert(sizeof(BrepShoffWireOutPt) == 32, \"BrepShoffWireOutPt 32B\");
_Static_assert(offsetof(BrepShoffWireOutPt, den) == 16, \"BrepShoffWireOutPt.den\");

/* 48-byte 2D miter offset output descriptor (pts/pts_cap read-only; tail written). */
typedef struct {
  BrepShoffWireOutPt *pts;        /* offset 0  */
  u64                 pts_cap;    /* offset 8  */
  u64                 n_pts;      /* offset 16 */
  u64                 common_den; /* offset 24 */
  u64                 area2_lo;   /* offset 32 */
  i64                 area2_hi;   /* offset 40 */
} BrepShoffWireOut;
_Static_assert(sizeof(BrepShoffWireOut) == 48, \"BrepShoffWireOut 48B\");
_Static_assert(offsetof(BrepShoffWireOut, n_pts) == 16, \"BrepShoffWireOut.n_pts\");
_Static_assert(offsetof(BrepShoffWireOut, area2_hi) == 40, \"BrepShoffWireOut.area2_hi\");

/* 96-byte thin-wall box shelling input (k in {0,1,2} open faces + optional stepped lip). */
typedef struct {
  i64 xmin;      /* offset 0  */
  i64 xmax;      /* offset 8  */
  i64 ymin;      /* offset 16 */
  i64 ymax;      /* offset 24 */
  i64 zmin;      /* offset 32 */
  i64 zmax;      /* offset 40 */
  i64 wall_t;    /* offset 48 */
  u64 open_mask; /* offset 56 */
  i64 lip_h;     /* offset 64 */
  i64 lip_w;     /* offset 72 */
  u64 pad0;      /* offset 80 */
  u64 pad1;      /* offset 88 */
} BrepShoffBoxShellIn;
_Static_assert(sizeof(BrepShoffBoxShellIn) == 96, \"BrepShoffBoxShellIn 96B\");
_Static_assert(offsetof(BrepShoffBoxShellIn, wall_t) == 48, \"BrepShoffBoxShellIn.wall_t\");
_Static_assert(offsetof(BrepShoffBoxShellIn, lip_h) == 64, \"BrepShoffBoxShellIn.lip_h\");

/* 128-byte thin-wall box shelling output (cavity bounds, stepped lip, volumes, clearance). */
typedef struct {
  i64 in_xmin;      /* offset 0   */
  i64 in_xmax;      /* offset 8   */
  i64 in_ymin;      /* offset 16  */
  i64 in_ymax;      /* offset 24  */
  i64 in_zmin;      /* offset 32  */
  i64 in_zmax;      /* offset 40  */
  i64 lip_xmin;     /* offset 48  */
  i64 lip_xmax;     /* offset 56  */
  i64 lip_ymin;     /* offset 64  */
  i64 lip_ymax;     /* offset 72  */
  i64 lip_zmin;     /* offset 80  */
  i64 lip_zmax;     /* offset 88  */
  u64 vol_outer;    /* offset 96  */
  u64 vol_inner;    /* offset 104 */
  u64 vol_shell;    /* offset 112 */
  u64 min_wall_clr; /* offset 120 */
} BrepShoffBoxShellOut;
_Static_assert(sizeof(BrepShoffBoxShellOut) == 128, \"BrepShoffBoxShellOut 128B\");
_Static_assert(offsetof(BrepShoffBoxShellOut, vol_outer) == 96, \"BrepShoffBoxShellOut.vol_outer\");
_Static_assert(offsetof(BrepShoffBoxShellOut, min_wall_clr) == 120, \"BrepShoffBoxShellOut.clr\");

/* 80-byte parting-plane & pull-direction draft specification. */
typedef struct {
  i64 part_x; /* offset 0  */
  i64 part_y; /* offset 8  */
  i64 part_z; /* offset 16 */
  i64 pull_x; /* offset 24 */
  i64 pull_y; /* offset 32 */
  i64 pull_z; /* offset 40 */
  u64 pull_s; /* offset 48 */
  i64 d_num;  /* offset 56 */
  i64 d_den;  /* offset 64 */
  u64 pad;    /* offset 72 */
} BrepShoffDraftSpec;
_Static_assert(sizeof(BrepShoffDraftSpec) == 80, \"BrepShoffDraftSpec 80B\");
_Static_assert(offsetof(BrepShoffDraftSpec, pull_s) == 48, \"BrepShoffDraftSpec.pull_s\");
_Static_assert(offsetof(BrepShoffDraftSpec, d_num) == 56, \"BrepShoffDraftSpec.d_num\");

/* 176-byte drafted cylinder-to-cone output. */
typedef struct {
  BrepVkabSurf cone;      /* offset 0..127 */
  i64          c_part_x;  /* offset 128 */
  i64          c_part_y;  /* offset 136 */
  i64          c_part_z;  /* offset 144 */
  i64          r_bot_num; /* offset 152 */
  i64          r_top_num; /* offset 160 */
  u64          r_den;     /* offset 168 */
} BrepShoffDraftConeOut;
_Static_assert(sizeof(BrepShoffDraftConeOut) == 176, \"BrepShoffDraftConeOut 176B\");
_Static_assert(offsetof(BrepShoffDraftConeOut, c_part_x) == 128, \"BrepShoffDraftConeOut.c_part\");
_Static_assert(offsetof(BrepShoffDraftConeOut, r_den) == 168, \"BrepShoffDraftConeOut.r_den\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.ShellOffset
