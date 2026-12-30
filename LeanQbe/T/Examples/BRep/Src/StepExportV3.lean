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
# Verified Pure-GPR Extended C0 Canonical AP214 Ed.3 / AP242 STEP Exporter v3
  (`BRep/Src/StepExportV3.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `rodata`, zero `externs`,
zero `exits`, zero `malloc`, zero `&local`, zero recursion, `33` functions (`<= 6` GPR args/fn):
* Exact Part 21:2002 integer fixed-point formatter (`scale_pow10 ∈ {3, 6}`, normalized `0.`).
* Canonical AP214 Ed.3 (year `2010`) & AP242 (year `2013`) headers + ASCII-sorted `#9..#18` roots
  (including 2D `PARAMETRIC_REPRESENTATION_CONTEXT` `#18` for optional `PCURVE`s).
* All 5 analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`,
  `CONICAL_SURFACE` with `0 < semi_angle < π/2`, non-spindle `TOROIDAL_SURFACE` `R > r > 0`).
* All 5 edge curve kinds (`LINE`, `CIRCLE`, `ELLIPSE` `a ≥ b > 0`, degree-1..3
  `B_SPLINE_CURVE_WITH_KNOTS`, strictly ASCII-sorted `RATIONAL_B_SPLINE_CURVE` complex entity)
  plus optional 2D `PCURVE` + `SURFACE_CURVE`.
* Multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION` and hollow cavities via `BREP_WITH_VOIDS` +
  AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`).
* Upfront watertightness validation (contiguous partition sums, single-cycle loops, twin
  involution, exact degree-2 opposite-sense edge pairing, non-collinear `AXIS2_PLACEMENT_3D`,
  positive radii/weights, NULL guards, sticky-sentinel `BREP_ERR_CAPACITY = 5`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.StepExportV3

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_step_export_v3_types.h" "
#ifndef LEANQBE_BREP_STEP_EXPORT_V3_TYPES_H
#define LEANQBE_BREP_STEP_EXPORT_V3_TYPES_H

#include \"brep_types.h\"

#define BREP_STEPV3_OVF          0xFFFFFFFFFFFFFFFFULL
#define BREP_STEPV3_MAX_COUNT    0x03FFFFFFULL
#define BREP_STEPV3_MAX_CAP      0x0FFFFFFFFFFFFFFFULL
#define BREP_STEPV3_DIR_MAX      1073741824LL
#define BREP_STEPV3_CONE_MAX_6   1570796ULL
#define BREP_STEPV3_CONE_MAX_3   1570ULL
#define BREP_STEPV3_MAX_FLAGS    3ULL

/* Analytic surface kinds (all 5 elementary ISO 10303-42 surfaces). */
#define BREP_STEPV3_SURF_PLANE    1u
#define BREP_STEPV3_SURF_CYLINDER 2u
#define BREP_STEPV3_SURF_SPHERE   3u
#define BREP_STEPV3_SURF_CONE     4u
#define BREP_STEPV3_SURF_TORUS    5u

/* Edge curve kinds. */
#define BREP_STEPV3_CURVE_LINE        1u
#define BREP_STEPV3_CURVE_CIRCLE      2u
#define BREP_STEPV3_CURVE_ELLIPSE     3u
#define BREP_STEPV3_CURVE_BSPLINE     4u
#define BREP_STEPV3_CURVE_RAT_BSPLINE 5u

/* 24-byte 3D fixed-point vector/point tuple (LP64 ABI locked). */
typedef struct {
  i64 x_s; /* offset 0  */
  i64 y_s; /* offset 8  */
  i64 z_s; /* offset 16 */
} BrepStepV3Vec3;

_Static_assert(sizeof(BrepStepV3Vec3) == 24, \"BrepStepV3Vec3 must be 24 bytes\");
_Static_assert(offsetof(BrepStepV3Vec3, y_s) == 8, \"BrepStepV3Vec3.y_s offset\");
_Static_assert(offsetof(BrepStepV3Vec3, z_s) == 16, \"BrepStepV3Vec3.z_s offset\");

/* 72-byte 3D AXIS2_PLACEMENT_3D frame (LP64 ABI locked). */
typedef struct {
  BrepStepV3Vec3 orig; /* offset 0  */
  BrepStepV3Vec3 ax;   /* offset 24 */
  BrepStepV3Vec3 ref_dir; /* offset 48 */
} BrepStepV3Frame;

_Static_assert(sizeof(BrepStepV3Frame) == 72, \"BrepStepV3Frame must be 72 bytes\");
_Static_assert(offsetof(BrepStepV3Frame, ax) == 24, \"BrepStepV3Frame.ax offset\");
_Static_assert(offsetof(BrepStepV3Frame, ref_dir) == 48, \"BrepStepV3Frame.ref_dir offset\");

/* 32-byte canonical GeomVert record (LP64 ABI locked). */
typedef struct {
  u64            geom_vert_id; /* offset 0  */
  BrepStepV3Vec3 pt;           /* offset 8  */
} BrepStepV3Vert;

_Static_assert(sizeof(BrepStepV3Vert) == 32, \"BrepStepV3Vert must be 32 bytes\");
_Static_assert(offsetof(BrepStepV3Vert, pt) == 8, \"BrepStepV3Vert.pt offset\");

/* 32-byte 3D B-spline control point + NURBS weight (LP64 ABI locked). */
typedef struct {
  BrepStepV3Vec3 pt;  /* offset 0  */
  u64            w_s; /* offset 24 */
} BrepStepV3CtrlPt;

_Static_assert(sizeof(BrepStepV3CtrlPt) == 32, \"BrepStepV3CtrlPt must be 32 bytes\");
_Static_assert(offsetof(BrepStepV3CtrlPt, w_s) == 24, \"BrepStepV3CtrlPt.w_s offset\");

/* 16-byte distinct B-spline knot + multiplicity (LP64 ABI locked). */
typedef struct {
  i64 u_s;  /* offset 0 */
  u64 mult; /* offset 8 */
} BrepStepV3Knot;

_Static_assert(sizeof(BrepStepV3Knot) == 16, \"BrepStepV3Knot must be 16 bytes\");
_Static_assert(offsetof(BrepStepV3Knot, mult) == 8, \"BrepStepV3Knot.mult offset\");

/* 16-byte 2D PCURVE control point (LP64 ABI locked). */
typedef struct {
  i64 u_s; /* offset 0 */
  i64 v_s; /* offset 8 */
} BrepStepV3Pt2;

_Static_assert(sizeof(BrepStepV3Pt2) == 16, \"BrepStepV3Pt2 must be 16 bytes\");
_Static_assert(offsetof(BrepStepV3Pt2, v_s) == 8, \"BrepStepV3Pt2.v_s offset\");

/* 32-byte 2D PCURVE record (LP64 ABI locked). */
typedef struct {
  u32 face_id;    /* offset 0  */
  u32 deg;        /* offset 4  */
  u32 pt_start;   /* offset 8  */
  u32 pt_cnt;     /* offset 12 */
  u32 knot_start; /* offset 16 */
  u32 knot_cnt;   /* offset 20 */
  u64 pad;        /* offset 24 */
} BrepStepV3Pcurve;

_Static_assert(sizeof(BrepStepV3Pcurve) == 32, \"BrepStepV3Pcurve must be 32 bytes\");
_Static_assert(offsetof(BrepStepV3Pcurve, knot_start) == 16, \"BrepStepV3Pcurve.knot_start\");

/* 144-byte canonical GeomEdge record (LP64 ABI locked). */
typedef struct {
  u32             geom_edge_id; /* offset 0   */
  u32             curve_kind;   /* offset 4   */
  u32             v_start;      /* offset 8   */
  u32             v_end;        /* offset 12  */
  u32             he_pos;       /* offset 16  */
  u32             he_neg;       /* offset 20  */
  u32             bs_deg;       /* offset 24  */
  u32             bs_ctrl_st;   /* offset 28  */
  u32             bs_ctrl_cnt;  /* offset 32  */
  u32             bs_knot_st;   /* offset 36  */
  u32             bs_knot_cnt;  /* offset 40  */
  u32             pc_start;     /* offset 44  */
  u32             pc_cnt;       /* offset 48  */
  u32             pad0;         /* offset 52  */
  BrepStepV3Frame frame;        /* offset 56  */
  u64             param0_s;     /* offset 128 */
  u64             param1_s;     /* offset 136 */
} BrepStepV3Edge;

_Static_assert(sizeof(BrepStepV3Edge) == 144, \"BrepStepV3Edge must be 144 bytes\");
_Static_assert(offsetof(BrepStepV3Edge, frame) == 56, \"BrepStepV3Edge.frame offset\");
_Static_assert(offsetof(BrepStepV3Edge, param0_s) == 128, \"BrepStepV3Edge.param0_s offset\");
_Static_assert(offsetof(BrepStepV3Edge, param1_s) == 136, \"BrepStepV3Edge.param1_s offset\");

/* 32-byte oriented half-edge with twin/next/prev/shell links (LP64 ABI locked). */
typedef struct {
  u32 geom_edge_id; /* offset 0  */
  u32 sense;        /* offset 4  */
  u32 loop_id;      /* offset 8  */
  u32 twin;         /* offset 12 */
  u32 next;         /* offset 16 */
  u32 prev;         /* offset 20 */
  u32 shell_id;     /* offset 24 */
  u32 pad;          /* offset 28 */
} BrepStepV3He;

_Static_assert(sizeof(BrepStepV3He) == 32, \"BrepStepV3He must be 32 bytes\");
_Static_assert(offsetof(BrepStepV3He, twin) == 12, \"BrepStepV3He.twin offset\");
_Static_assert(offsetof(BrepStepV3He, shell_id) == 24, \"BrepStepV3He.shell_id offset\");

/* 16-byte edge-loop record (LP64 ABI locked). */
typedef struct {
  u32 he_start; /* offset 0  */
  u32 he_cnt;   /* offset 4  */
  u32 is_outer; /* offset 8  */
  u32 face_id;  /* offset 12 */
} BrepStepV3Loop;

_Static_assert(sizeof(BrepStepV3Loop) == 16, \"BrepStepV3Loop must be 16 bytes\");
_Static_assert(offsetof(BrepStepV3Loop, face_id) == 12, \"BrepStepV3Loop.face_id offset\");

/* 128-byte analytic face record (LP64 ABI locked). */
typedef struct {
  u32             face_id;    /* offset 0   */
  u32             shell_id;   /* offset 4   */
  u32             surf_kind;  /* offset 8   */
  u32             orient;     /* offset 12  */
  u32             loop_start; /* offset 16  */
  u32             loop_cnt;   /* offset 20  */
  BrepStepV3Frame frame;      /* offset 24  */
  u64             r_major_s;  /* offset 96  */
  u64             r_minor_s;  /* offset 104 */
  u64             pad0;       /* offset 112 */
  u64             pad1;       /* offset 120 */
} BrepStepV3Face;

_Static_assert(sizeof(BrepStepV3Face) == 128, \"BrepStepV3Face must be 128 bytes\");
_Static_assert(offsetof(BrepStepV3Face, frame) == 24, \"BrepStepV3Face.frame offset\");
_Static_assert(offsetof(BrepStepV3Face, r_major_s) == 96, \"BrepStepV3Face.r_major_s offset\");

/* 32-byte closed shell record (LP64 ABI locked). */
typedef struct {
  u32 shell_id;   /* offset 0  */
  u32 solid_id;   /* offset 4  */
  u32 is_void;    /* offset 8  */
  u32 face_start; /* offset 12 */
  u32 face_cnt;   /* offset 16 */
  u32 pad0;       /* offset 20 */
  u64 pad1;       /* offset 24 */
} BrepStepV3Shell;

_Static_assert(sizeof(BrepStepV3Shell) == 32, \"BrepStepV3Shell must be 32 bytes\");
_Static_assert(offsetof(BrepStepV3Shell, face_start) == 12, \"BrepStepV3Shell.face_start\");

/* 16-byte solid record (LP64 ABI locked). */
typedef struct {
  u32 solid_id;    /* offset 0  */
  u32 shell_start; /* offset 4  */
  u32 shell_cnt;   /* offset 8  */
  u32 pad;         /* offset 12 */
} BrepStepV3Solid;

_Static_assert(sizeof(BrepStepV3Solid) == 16, \"BrepStepV3Solid must be 16 bytes\");
_Static_assert(offsetof(BrepStepV3Solid, shell_cnt) == 8, \"BrepStepV3Solid.shell_cnt offset\");

/* 192-byte top-level scene descriptor (LP64 ABI locked). */
typedef struct {
  const BrepStepV3Vert   *verts;        /* offset 0   */
  u64                     n_verts;      /* offset 8   */
  const BrepStepV3CtrlPt *ctrl_pts;     /* offset 16  */
  u64                     n_ctrl_pts;   /* offset 24  */
  const BrepStepV3Knot   *knots;        /* offset 32  */
  u64                     n_knots;      /* offset 40  */
  const BrepStepV3Pt2    *pcurve_pts;   /* offset 48  */
  u64                     n_pcurve_pts; /* offset 56  */
  const BrepStepV3Pcurve *pcurves;      /* offset 64  */
  u64                     n_pcurves;    /* offset 72  */
  const BrepStepV3Edge   *edges;        /* offset 80  */
  u64                     n_edges;      /* offset 88  */
  const BrepStepV3He     *hes;          /* offset 96  */
  u64                     n_hes;        /* offset 104 */
  const BrepStepV3Loop   *loops;        /* offset 112 */
  u64                     n_loops;      /* offset 120 */
  const BrepStepV3Face   *faces;        /* offset 128 */
  u64                     n_faces;      /* offset 136 */
  const BrepStepV3Shell  *shells;       /* offset 144 */
  u64                     n_shells;     /* offset 152 */
  const BrepStepV3Solid  *solids;       /* offset 160 */
  u64                     n_solids;     /* offset 168 */
  u64                     flags;        /* offset 176 */
  u64                     pad;          /* offset 184 */
} BrepStepV3Desc;

_Static_assert(sizeof(BrepStepV3Desc) == 192, \"BrepStepV3Desc must be 192 bytes\");
_Static_assert(offsetof(BrepStepV3Desc, edges) == 80, \"BrepStepV3Desc.edges offset\");
_Static_assert(offsetof(BrepStepV3Desc, faces) == 128, \"BrepStepV3Desc.faces offset\");
_Static_assert(offsetof(BrepStepV3Desc, solids) == 160, \"BrepStepV3Desc.solids offset\");
_Static_assert(offsetof(BrepStepV3Desc, flags) == 176, \"BrepStepV3Desc.flags offset\");

#endif
"

brep_c0! brepStepExportV3 "
#include \"brep_step_export_v3_types.h\"

/* ============================================================================
 * Tier A & B: Bounded Part 21:2002 Real, ASCII, Vec3 & Ax2 Emitters (1..11)
 * ============================================================================ */

/* 1. Write `len` (<= 8) little-endian ASCII bytes from `packed` into buf[pos..pos+len). */
u64 brep_stepv3_put_chunk(u8 *buf, u64 cap, u64 pos, u64 packed, u64 len) {
  if (pos == BREP_STEPV3_OVF || len > 8ULL || len > cap || pos > cap - len) {
    return BREP_STEPV3_OVF;
  }
  u64 v = packed;
  u64 k = 0ULL;
  while (k < len) {
    buf[pos + k] = (u8)(v & 0xFFULL);
    v = v >> 8ULL;
    k = k + 1ULL;
  }
  return pos + len;
}

/* 2. Write 16 packed little-endian ASCII bytes from two u64 words. */
u64 brep_stepv3_put_str16(u8 *buf, u64 cap, u64 pos, u64 w0, u64 w1) {
  pos = brep_stepv3_put_chunk(buf, cap, pos, w0, 8ULL);
  return brep_stepv3_put_chunk(buf, cap, pos, w1, 8ULL);
}

/* 3. Exact base-10 ASCII digit count of unsigned 64-bit integer `v` (1..20). */
u64 brep_stepv3_dec_len(u64 v) {
  if (v < 10ULL) {
    return 1ULL;
  }
  u64 n = 0ULL;
  while (v > 0ULL) {
    n = n + 1ULL;
    v = v / 10ULL;
  }
  return n;
}

/* 4. Write unsigned base-10 decimal ASCII digits of `v`. */
u64 brep_stepv3_put_u64(u8 *buf, u64 cap, u64 pos, u64 v) {
  u64 len = brep_stepv3_dec_len(v);
  if (pos == BREP_STEPV3_OVF || len > cap || pos > cap - len) {
    return BREP_STEPV3_OVF;
  }
  u64 end = pos + len;
  if (v == 0ULL) {
    buf[pos] = (u8)48;
    return end;
  }
  u64 cur = end;
  while (v > 0ULL) {
    cur = cur - 1ULL;
    u64 q = v / 10ULL;
    u64 rem = v - q * 10ULL;
    buf[cur] = (u8)(48ULL + rem);
    v = q;
  }
  return end;
}

/* 5. Write `digits` (1..6) zero-padded base-10 ASCII digits of `v mod 10^digits`. */
u64 brep_stepv3_put_u64_zpad(u8 *buf, u64 cap, u64 pos, u64 v, u64 digits) {
  if (pos == BREP_STEPV3_OVF || digits > cap || pos > cap - digits) {
    return BREP_STEPV3_OVF;
  }
  u64 cur = pos + digits;
  u64 k = 0ULL;
  while (k < digits) {
    cur = cur - 1ULL;
    u64 q = v / 10ULL;
    u64 rem = v - q * 10ULL;
    buf[cur] = (u8)(48ULL + rem);
    v = q;
    k = k + 1ULL;
  }
  return pos + digits;
}

/* 6. Write unsigned Part 21:2002 REAL (`0.` for 0; else `<w>.<zpad3/6>`). */
u64 brep_stepv3_put_u64_fixed(u8 *buf, u64 cap, u64 pos, u64 mag, u64 scale3) {
  if (mag == 0ULL) {
    return brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002E30ULL, 2ULL);
  }
  if (scale3 != 0ULL) {
    u64 whole = mag / 1000ULL;
    u64 frac = mag - whole * 1000ULL;
    pos = brep_stepv3_put_u64(buf, cap, pos, whole);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 46ULL, 1ULL);
    return brep_stepv3_put_u64_zpad(buf, cap, pos, frac, 3ULL);
  }
  u64 whole = mag / 1000000ULL;
  u64 frac = mag - whole * 1000000ULL;
  pos = brep_stepv3_put_u64(buf, cap, pos, whole);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 46ULL, 1ULL);
  return brep_stepv3_put_u64_zpad(buf, cap, pos, frac, 6ULL);
}

/* 7. Write signed Part 21:2002 REAL (normalizing 0 -> `0.`, safe at INT64_MIN). */
u64 brep_stepv3_put_fixed(u8 *buf, u64 cap, u64 pos, i64 v, u64 scale3) {
  if (v < 0LL) {
    pos = brep_stepv3_put_chunk(buf, cap, pos, 45ULL, 1ULL);
    u64 mag = 0ULL - (u64)v;
    return brep_stepv3_put_u64_fixed(buf, cap, pos, mag, scale3);
  }
  return brep_stepv3_put_u64_fixed(buf, cap, pos, (u64)v, scale3);
}

/* 8. Write canonical STEP entity reference `#<id>`. */
u64 brep_stepv3_put_ref(u8 *buf, u64 cap, u64 pos, u64 id) {
  pos = brep_stepv3_put_chunk(buf, cap, pos, 35ULL, 1ULL);
  return brep_stepv3_put_u64(buf, cap, pos, id);
}

/* 9. Write STEP Boolean literal `.T.` (b != 0) or `.F.` (b == 0). */
u64 brep_stepv3_put_bool(u8 *buf, u64 cap, u64 pos, u64 b) {
  if (b != 0ULL) {
    return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000002E542EULL, 3ULL);
  }
  return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000002E462EULL, 3ULL);
}

/* 10. Write 3D tuple `(<x>,<y>,<z>)`. */
u64 brep_stepv3_put_vec3(u8 *buf, u64 cap, u64 pos, const BrepStepV3Vec3 *vec, u64 scale3) {
  pos = brep_stepv3_put_chunk(buf, cap, pos, 40ULL, 1ULL);
  pos = brep_stepv3_put_fixed(buf, cap, pos, vec->x_s, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_fixed(buf, cap, pos, vec->y_s, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_fixed(buf, cap, pos, vec->z_s, scale3);
  return brep_stepv3_put_chunk(buf, cap, pos, 41ULL, 1ULL);
}

/* 11. Emit 4-entity AXIS2_PLACEMENT_3D block at base_id..base_id+3. */
u64 brep_stepv3_emit_ax2(u8 *buf, u64 cap, u64 pos, u64 base_id,
                         const BrepStepV3Frame *fr, u64 scale3) {
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000002C272728ULL, 4ULL);
  pos = brep_stepv3_put_vec3(buf, cap, pos, &fr->orig, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id + 1ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
  pos = brep_stepv3_put_vec3(buf, cap, pos, &fr->ax, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id + 2ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
  pos = brep_stepv3_put_vec3(buf, cap, pos, &fr->ref_dir, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id + 3ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x505F32534958413DULL, 0x544E454D4543414CULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x002C27272844335FULL, 7ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id + 1ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, base_id + 2ULL);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* ============================================================================
 * Tier C: ISO-10303-21 Headers / Roots / Footer & Upfront Validators (12..19)
 * ============================================================================ */

/* 12. Emit shared product & ASCII-sorted SI unit entities #3..#11 (437 bytes). */
u64 brep_stepv3_emit_roots_a(u8 *buf, u64 cap, u64 pos) {
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x55444F52503D3323ULL, 0x45544E4F435F5443ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x31232C2727285458ULL, 0x6E616863656D272CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x0A3B29276C616369ULL, 0x55444F52503D3423ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x7065726227285443ULL, 0x2770657262272C27ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x293323282C27272CULL, 0x52503D35230A3B29ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45445F544355444FULL, 0x4E4F4954494E4946ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4954414D524F465FULL, 0x27272C2727284E4FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x36230A3B2934232CULL, 0x544355444F52503DULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x54494E494645445FULL, 0x544E4F435F4E4F49ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x7261702728545845ULL, 0x696E696665642074ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x31232C276E6F6974ULL, 0x6E6769736564272CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x503D37230A3B2927ULL, 0x445F544355444F52ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4F4954494E494645ULL, 0x676973656427284EULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x35232C27272C276EULL, 0x38230A3B2936232CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x544355444F52503DULL, 0x54494E494645445FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x504148535F4E4F49ULL, 0x2C27272C27272845ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x3D39230A3B293723ULL, 0x5F4854474E454C28ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x414E292854494E55ULL, 0x54494E555F44454DULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E555F4953292A28ULL, 0x4C4C494D2E285449ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5254454D2E2C2E49ULL, 0x31230A3B29292E45ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x44454D414E283D30ULL, 0x292A2854494E555FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E415F454E414C50ULL, 0x54494E555F454C47ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x494E555F49532928ULL, 0x4441522E2C242854ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x0A3B29292E4E4149ULL, 0x4D414E283D313123ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x2854494E555F4445ULL, 0x494E555F4953292AULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4554532E2C242854ULL, 0x292E4E4149444152ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E415F44494C4F53ULL, 0x54494E555F454C47ULL);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x0000000A3B292928ULL, 5ULL);
}

/* 13. mode == 0: emit #12..#18 (536 B); mode != 0: emit ISO-10303-21 footer (26 B). */
u64 brep_stepv3_emit_roots_b(u8 *buf, u64 cap, u64 pos, u64 mode) {
  if (mode != 0ULL) {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x0A3B434553444E45ULL, 0x2D4F53492D444E45ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x31322D3330333031ULL, 8ULL);
    return brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000000A3BULL, 2ULL);
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45434E553D323123ULL, 0x5F59544E49415452ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F4552555341454DULL, 0x494E555F48544957ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4854474E454C2854ULL, 0x4552555341454D5FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x2937302D452E3128ULL, 0x736964272C39232CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x63615F65636E6174ULL, 0x765F796361727563ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x63272C2765756C61ULL, 0x6E6F697375666E6FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x6361727563636120ULL, 0x3331230A3B292779ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x54454D4F4547283DULL, 0x525045525F434952ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x495441544E455345ULL, 0x45544E4F435F4E4FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4F4C472933285458ULL, 0x45434E555F4C4142ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F59544E49415452ULL, 0x44454E4749535341ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x545845544E4F435FULL, 0x4729293231232828ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E555F4C41424F4CULL, 0x47495353415F5449ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x544E4F435F44454EULL, 0x2C39232828545845ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x293131232C303123ULL, 0x4553455250455229ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F4E4F495441544EULL, 0x28545845544E4F43ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x747865746E6F4327ULL, 0x4433272C27312320ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x747865746E6F4320ULL, 0x3431230A3B292927ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x2C2E30282C272728ULL, 0x3B29292E302C2E30ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5249443D3531230AULL, 0x27284E4F49544345ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x2E302C2E30282C27ULL, 0x230A3B29292E312CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x43455249443D3631ULL, 0x2C2727284E4F4954ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x302C2E302C2E3128ULL, 0x3731230A3B29292EULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x505F32534958413DULL, 0x544E454D4543414CULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x232C27272844335FULL, 0x232C3531232C3431ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x3831230A3B293631ULL, 0x54454D4F4547283DULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x525045525F434952ULL, 0x495441544E455345ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45544E4F435F4E4FULL, 0x5241502932285458ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F43495254454D41ULL, 0x4E45534552504552ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x435F4E4F49544154ULL, 0x2928545845544E4FULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E45534552504552ULL, 0x435F4E4F49544154ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x2728545845544E4FULL, 0x4543415053204432ULL);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x0A3B292927272C27ULL, 8ULL);
}

/* 14. Emit AP214 Ed.3 (year 2010) or AP242 (year 2013) header + #1..#18 roots. */
u64 brep_stepv3_emit_header(u8 *buf, u64 cap, u64 pos, u64 is_ap242) {
  if (is_ap242 != 0ULL) {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x303330312D4F5349ULL, 0x45480A3B31322D33ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x49460A3B52454441ULL, 0x52435345445F454CULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x28284E4F49545049ULL, 0x6562516E61654C27ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3356207065524220ULL, 0x2927323432504120ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3B2927313B32272CULL, 0x414E5F454C49460AULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x706572622728454DULL, 0x32272C277074732EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x322D32312D363230ULL, 0x3A30303A30305430ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x726227282C273030ULL, 0x2727282C29277065ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x2C27272C27272C29ULL, 0x4C49460A3B292727ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x414D454843535F45ULL, 0x3234325041272828ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x444547414E414D5FULL, 0x425F4C45444F4D5FULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F44335F44455341ULL, 0x5245454E49474E45ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F4D494D5F474E49ULL, 0x302031207B20464CULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3420333033303120ULL, 0x3420312031203234ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x450A3B2929277D20ULL, 0x440A3B434553444EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3D31230A3B415441ULL, 0x544143494C505041ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x544E4F435F4E4F49ULL, 0x6E616D2728545845ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x646F6D2064656761ULL, 0x6465736162206C65ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x69676E6520643320ULL, 0x27676E697265656EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x50413D32230A3B29ULL, 0x4F49544143494C50ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x434F544F52505F4EULL, 0x4E494645445F4C4FULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x6927284E4F495449ULL, 0x6974616E7265746EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x617473206C616E6FULL, 0x272C27647261646EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x616D5F3234327061ULL, 0x6F6D5F646567616EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x657361625F6C6564ULL, 0x676E655F64335F64ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x676E697265656E69ULL, 0x232C333130322C27ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000A3B2931ULL, 4ULL);
  } else {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x303330312D4F5349ULL, 0x45480A3B31322D33ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x49460A3B52454441ULL, 0x52435345445F454CULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x28284E4F49545049ULL, 0x6562516E61654C27ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3356207065524220ULL, 0x2927343132504120ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3B2927313B32272CULL, 0x414E5F454C49460AULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x706572622728454DULL, 0x32272C277074732EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x322D32312D363230ULL, 0x3A30303A30305430ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x726227282C273030ULL, 0x2727282C29277065ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x2C27272C27272C29ULL, 0x4C49460A3B292727ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x414D454843535F45ULL, 0x4D4F545541272828ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x45445F455649544FULL, 0x31207B204E474953ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3330333031203020ULL, 0x3120332034313220ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x3B2929277D203120ULL, 0x3B434553444E450AULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x230A3B415441440AULL, 0x43494C5050413D31ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4F435F4E4F495441ULL, 0x612728545845544EULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x7669746F6D6F7475ULL, 0x6E67697365642065ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x413D32230A3B2927ULL, 0x49544143494C5050ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4F544F52505F4E4FULL, 0x494645445F4C4F43ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x27284E4F4954494EULL, 0x74616E7265746E69ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x7473206C616E6F69ULL, 0x2C27647261646E61ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x746F6D6F74756127ULL, 0x697365645F657669ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x303130322C276E67ULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000A3B2931232CULL, 6ULL);
  }
  pos = brep_stepv3_emit_roots_a(buf, cap, pos);
  return brep_stepv3_emit_roots_b(buf, cap, pos, 0ULL);
}

/* 15. Validate bounded non-collinear AXIS2_PLACEMENT_3D frame
 *     (|ax|, |ref| <= 2^30, ax x ref != 0). */
u64 brep_stepv3_check_ax2(const BrepStepV3Frame *fr) {
  i64 ax = fr->ax.x_s;
  i64 ay = fr->ax.y_s;
  i64 az = fr->ax.z_s;
  i64 rx = fr->ref_dir.x_s;
  i64 ry = fr->ref_dir.y_s;
  i64 rz = fr->ref_dir.z_s;
  i64 lo = 0LL - BREP_STEPV3_DIR_MAX;
  i64 hi = BREP_STEPV3_DIR_MAX;
  if (ax < lo || ax > hi || ay < lo || ay > hi || az < lo || az > hi ||
      rx < lo || rx > hi || ry < lo || ry > hi || rz < lo || rz > hi) {
    return 0ULL;
  }
  i64 cx = ay * rz - az * ry;
  i64 cy = az * rx - ax * rz;
  i64 cz = ax * ry - ay * rx;
  if (cx == 0LL && cy == 0LL && cz == 0LL) {
    return 0ULL;
  }
  return 1ULL;
}

/* 16. Validate B-spline degree, ctrl/knot bounds, strictly increasing knots, mult sum & weights. */
u64 brep_stepv3_validate_bspline(const BrepStepV3Desc *desc, u64 is_pcurve, u64 idx) {
  u64 deg = 0ULL;
  u64 cst = 0ULL;
  u64 ccnt = 0ULL;
  u64 kst = 0ULL;
  u64 kcnt = 0ULL;
  u64 pool_len = 0ULL;
  u64 is_rat = 0ULL;
  if (is_pcurve == 0ULL) {
    const BrepStepV3Edge *edges = desc->edges;
    deg = (u64)edges[idx].bs_deg;
    cst = (u64)edges[idx].bs_ctrl_st;
    ccnt = (u64)edges[idx].bs_ctrl_cnt;
    kst = (u64)edges[idx].bs_knot_st;
    kcnt = (u64)edges[idx].bs_knot_cnt;
    pool_len = desc->n_ctrl_pts;
    if ((u64)edges[idx].curve_kind == (u64)BREP_STEPV3_CURVE_RAT_BSPLINE) {
      is_rat = 1ULL;
    }
  } else {
    const BrepStepV3Pcurve *pcurves = desc->pcurves;
    deg = (u64)pcurves[idx].deg;
    cst = (u64)pcurves[idx].pt_start;
    ccnt = (u64)pcurves[idx].pt_cnt;
    kst = (u64)pcurves[idx].knot_start;
    kcnt = (u64)pcurves[idx].knot_cnt;
    pool_len = desc->n_pcurve_pts;
  }
  u64 n_knots = desc->n_knots;
  if (deg < 1ULL || deg > 3ULL || ccnt < deg + 1ULL ||
      cst > pool_len || ccnt > pool_len - cst ||
      kcnt < 2ULL || kst > n_knots || kcnt > n_knots - kst) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepStepV3Knot *knots = desc->knots;
  u64 sum_m = 0ULL;
  u64 j = 0ULL;
  while (j < kcnt) {
    u64 m = knots[kst + j].mult;
    u64 max_m = deg;
    if (j == 0ULL || j + 1ULL == kcnt) {
      max_m = deg + 1ULL;
    }
    if (m < 1ULL || m > max_m) {
      return BREP_ERR_CERT_FAIL;
    }
    if (j > 0ULL) {
      if (knots[kst + j - 1ULL].u_s >= knots[kst + j].u_s) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    sum_m = sum_m + m;
    j = j + 1ULL;
  }
  if (sum_m != ccnt + deg + 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (is_rat != 0ULL) {
    const BrepStepV3CtrlPt *cpts = desc->ctrl_pts;
    u64 k = 0ULL;
    while (k < ccnt) {
      if (cpts[cst + k].w_s == 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
  }
  return BREP_OK;
}

/* 17. Validate counts, flags, non-NULL array pointers & vertex IDs. */
u64 brep_stepv3_validate_counts_verts(const BrepStepV3Desc *desc) {
  u64 flags = desc->flags;
  u64 nv = desc->n_verts;
  u64 nc = desc->n_ctrl_pts;
  u64 nk = desc->n_knots;
  u64 np2 = desc->n_pcurve_pts;
  u64 npc = desc->n_pcurves;
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nl = desc->n_loops;
  u64 nf = desc->n_faces;
  u64 nsh = desc->n_shells;
  u64 nsol = desc->n_solids;
  if (flags > BREP_STEPV3_MAX_FLAGS ||
      nv == 0ULL || nv > BREP_STEPV3_MAX_COUNT ||
      nc > BREP_STEPV3_MAX_COUNT || nk > BREP_STEPV3_MAX_COUNT ||
      np2 > BREP_STEPV3_MAX_COUNT || npc > BREP_STEPV3_MAX_COUNT ||
      ne == 0ULL || ne > BREP_STEPV3_MAX_COUNT ||
      nh == 0ULL || nh > BREP_STEPV3_MAX_COUNT || nh != ne * 2ULL ||
      nl == 0ULL || nl > BREP_STEPV3_MAX_COUNT ||
      nf == 0ULL || nf > BREP_STEPV3_MAX_COUNT ||
      nsh == 0ULL || nsh > BREP_STEPV3_MAX_COUNT ||
      nsol == 0ULL || nsol > BREP_STEPV3_MAX_COUNT) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((u64)desc->verts == 0ULL || (u64)desc->edges == 0ULL ||
      (u64)desc->hes == 0ULL || (u64)desc->loops == 0ULL ||
      (u64)desc->faces == 0ULL || (u64)desc->shells == 0ULL ||
      (u64)desc->solids == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if ((nc > 0ULL && (u64)desc->ctrl_pts == 0ULL) ||
      (nk > 0ULL && (u64)desc->knots == 0ULL) ||
      (np2 > 0ULL && (u64)desc->pcurve_pts == 0ULL) ||
      (npc > 0ULL && (u64)desc->pcurves == 0ULL)) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepStepV3Vert *verts = desc->verts;
  u64 i = 0ULL;
  while (i < nv) {
    if (verts[i].geom_vert_id != i) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 18. Validate all 5 edge curve kinds & 2D pcurves. */
u64 brep_stepv3_validate_edges_pcurves(const BrepStepV3Desc *desc) {
  u64 nv = desc->n_verts;
  u64 npc = desc->n_pcurves;
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nf = desc->n_faces;
  const BrepStepV3Edge *edges = desc->edges;
  u64 e = 0ULL;
  while (e < ne) {
    u64 eid = (u64)edges[e].geom_edge_id;
    u64 ck = (u64)edges[e].curve_kind;
    u64 vs = (u64)edges[e].v_start;
    u64 ve = (u64)edges[e].v_end;
    u64 hp = (u64)edges[e].he_pos;
    u64 hn = (u64)edges[e].he_neg;
    u64 pcs = (u64)edges[e].pc_start;
    u64 pcc = (u64)edges[e].pc_cnt;
    if (eid != e || vs >= nv || ve >= nv ||
        hp >= nh || hn >= nh || hp == hn || pcc > 2ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (pcc > 0ULL && (pcs > npc || pcc > npc - pcs)) {
      return BREP_ERR_CERT_FAIL;
    }
    if (ck == (u64)BREP_STEPV3_CURVE_LINE) {
      if (vs == ve || edges[e].param0_s == 0ULL ||
          (edges[e].frame.ax.x_s == 0LL && edges[e].frame.ax.y_s == 0LL &&
           edges[e].frame.ax.z_s == 0LL)) {
        return BREP_ERR_CERT_FAIL;
      }
    } else if (ck == (u64)BREP_STEPV3_CURVE_CIRCLE) {
      if (brep_stepv3_check_ax2(&edges[e].frame) == 0ULL || edges[e].param0_s == 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    } else if (ck == (u64)BREP_STEPV3_CURVE_ELLIPSE) {
      if (brep_stepv3_check_ax2(&edges[e].frame) == 0ULL ||
          edges[e].param1_s == 0ULL || edges[e].param0_s < edges[e].param1_s) {
        return BREP_ERR_CERT_FAIL;
      }
    } else if (ck == (u64)BREP_STEPV3_CURVE_BSPLINE ||
               ck == (u64)BREP_STEPV3_CURVE_RAT_BSPLINE) {
      if (brep_stepv3_validate_bspline(desc, 0ULL, e) != BREP_OK) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  const BrepStepV3Pcurve *pcurves = desc->pcurves;
  u64 p = 0ULL;
  while (p < npc) {
    if ((u64)pcurves[p].face_id >= nf) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_stepv3_validate_bspline(desc, 1ULL, p) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    p = p + 1ULL;
  }
  return BREP_OK;
}

/* 19. Validate all 5 analytic face surfaces. */
u64 brep_stepv3_validate_faces(const BrepStepV3Desc *desc) {
  u64 nl = desc->n_loops;
  u64 nf = desc->n_faces;
  u64 nsh = desc->n_shells;
  u64 cone_max = BREP_STEPV3_CONE_MAX_6;
  if ((desc->flags & 2ULL) != 0ULL) {
    cone_max = BREP_STEPV3_CONE_MAX_3;
  }
  const BrepStepV3Face *faces = desc->faces;
  u64 f = 0ULL;
  while (f < nf) {
    u64 fid = (u64)faces[f].face_id;
    u64 sid = (u64)faces[f].shell_id;
    u64 sk = (u64)faces[f].surf_kind;
    u64 ori = (u64)faces[f].orient;
    u64 ls = (u64)faces[f].loop_start;
    u64 lc = (u64)faces[f].loop_cnt;
    if (fid != f || sid >= nsh || ori > 1ULL || lc == 0ULL || ls > nl || lc > nl - ls) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_stepv3_check_ax2(&faces[f].frame) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 rmaj = faces[f].r_major_s;
    u64 rmin = faces[f].r_minor_s;
    if (sk == (u64)BREP_STEPV3_SURF_PLANE) {
      /* frame already validated */
    } else if (sk == (u64)BREP_STEPV3_SURF_CYLINDER || sk == (u64)BREP_STEPV3_SURF_SPHERE) {
      if (rmaj == 0ULL) { return BREP_ERR_CERT_FAIL; }
    } else if (sk == (u64)BREP_STEPV3_SURF_CONE) {
      if (rmin == 0ULL || rmin > cone_max) { return BREP_ERR_CERT_FAIL; }
    } else if (sk == (u64)BREP_STEPV3_SURF_TORUS) {
      if (rmin == 0ULL || rmaj <= rmin) { return BREP_ERR_CERT_FAIL; }
    } else {
      return BREP_ERR_CERT_FAIL;
    }
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 20. Validate contiguous solid -> shell -> face hierarchy & AIC 514 void shell structure. */
u64 brep_stepv3_validate_shells_solids(const BrepStepV3Desc *desc) {
  u64 nf = desc->n_faces;
  u64 nsh = desc->n_shells;
  u64 nsol = desc->n_solids;
  const BrepStepV3Face *faces = desc->faces;
  const BrepStepV3Shell *shells = desc->shells;
  u64 sum_f = 0ULL;
  u64 sh = 0ULL;
  while (sh < nsh) {
    u64 shid = (u64)shells[sh].shell_id;
    u64 slid = (u64)shells[sh].solid_id;
    u64 iv = (u64)shells[sh].is_void;
    u64 fs = (u64)shells[sh].face_start;
    u64 fc = (u64)shells[sh].face_cnt;
    if (shid != sh || slid >= nsol || iv > 1ULL || fc == 0ULL ||
        fs != sum_f || fs > nf || fc > nf - fs) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 k = 0ULL;
    while (k < fc) {
      if ((u64)faces[fs + k].shell_id != sh) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    sum_f = sum_f + fc;
    sh = sh + 1ULL;
  }
  if (sum_f != nf) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepStepV3Solid *solids = desc->solids;
  u64 sum_sh = 0ULL;
  u64 sol = 0ULL;
  while (sol < nsol) {
    u64 soid = (u64)solids[sol].solid_id;
    u64 ss = (u64)solids[sol].shell_start;
    u64 sc = (u64)solids[sol].shell_cnt;
    if (soid != sol || sc == 0ULL || ss != sum_sh || ss > nsh || sc > nsh - ss) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)shells[ss].solid_id != sol || (u64)shells[ss].is_void != 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 k = 1ULL;
    while (k < sc) {
      if ((u64)shells[ss + k].solid_id != sol || (u64)shells[ss + k].is_void != 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    sum_sh = sum_sh + sc;
    sol = sol + 1ULL;
  }
  if (sum_sh != nsh) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 21. Validate face->loop->he partitions, <= 1 outer bound, single-cycle loops & vertex closure. */
u64 brep_stepv3_validate_loops(const BrepStepV3Desc *desc) {
  const BrepStepV3Edge *edges = desc->edges;
  const BrepStepV3He *hes = desc->hes;
  const BrepStepV3Loop *loops = desc->loops;
  const BrepStepV3Face *faces = desc->faces;
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nl = desc->n_loops;
  u64 nf = desc->n_faces;
  u64 sum_l = 0ULL;
  u64 f = 0ULL;
  while (f < nf) {
    u64 ls = (u64)faces[f].loop_start;
    u64 lc = (u64)faces[f].loop_cnt;
    if (ls != sum_l) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 out_cnt = 0ULL;
    u64 k = 0ULL;
    while (k < lc) {
      u64 fid = (u64)loops[ls + k].face_id;
      u64 io = (u64)loops[ls + k].is_outer;
      if (fid != f || io > 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      if (io == 1ULL) {
        out_cnt = out_cnt + 1ULL;
      }
      k = k + 1ULL;
    }
    if (out_cnt > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    sum_l = sum_l + lc;
    f = f + 1ULL;
  }
  if (sum_l != nl) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 sum_h = 0ULL;
  u64 l = 0ULL;
  while (l < nl) {
    u64 hs = (u64)loops[l].he_start;
    u64 hc = (u64)loops[l].he_cnt;
    u64 io = (u64)loops[l].is_outer;
    u64 fid = (u64)loops[l].face_id;
    if (hc == 0ULL || hs != sum_h || hs > nh || hc > nh - hs || fid >= nf || io > 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 sh_exp = (u64)faces[fid].shell_id;
    u64 k = 0ULL;
    while (k < hc) {
      u64 h = hs + k;
      u64 h_next = hs;
      if (k + 1ULL < hc) {
        h_next = hs + k + 1ULL;
      }
      u64 h_prev = hs + hc - 1ULL;
      if (k > 0ULL) {
        h_prev = hs + k - 1ULL;
      }
      if ((u64)hes[h].loop_id != l || (u64)hes[h].shell_id != sh_exp ||
          (u64)hes[h].next != h_next || (u64)hes[h].prev != h_prev) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 e0 = (u64)hes[h].geom_edge_id;
      u64 s0 = (u64)hes[h].sense;
      u64 e1 = (u64)hes[h_next].geom_edge_id;
      u64 s1 = (u64)hes[h_next].sense;
      if (e0 >= ne || e1 >= ne || s0 > 1ULL || s1 > 1ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      u64 end0 = (u64)edges[e0].v_start;
      if (s0 != 0ULL) {
        end0 = (u64)edges[e0].v_end;
      }
      u64 start1 = (u64)edges[e1].v_end;
      if (s1 != 0ULL) {
        start1 = (u64)edges[e1].v_start;
      }
      if (end0 != start1) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    sum_h = sum_h + hc;
    l = l + 1ULL;
  }
  if (sum_h != nh) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 22. Validate twin involution & exact degree-2 opposite-sense edge pairing per closed shell. */
u64 brep_stepv3_validate_twins(const BrepStepV3Desc *desc) {
  const BrepStepV3Edge *edges = desc->edges;
  const BrepStepV3He *hes = desc->hes;
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nl = desc->n_loops;
  u64 nsh = desc->n_shells;
  u64 e = 0ULL;
  while (e < ne) {
    u64 hp = (u64)edges[e].he_pos;
    u64 hn = (u64)edges[e].he_neg;
    if ((u64)hes[hp].geom_edge_id != e || (u64)hes[hp].sense != 1ULL ||
        (u64)hes[hp].twin != hn ||
        (u64)hes[hn].geom_edge_id != e || (u64)hes[hn].sense != 0ULL ||
        (u64)hes[hn].twin != hp ||
        (u64)hes[hp].shell_id != (u64)hes[hn].shell_id) {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  u64 h = 0ULL;
  while (h < nh) {
    u64 ge = (u64)hes[h].geom_edge_id;
    u64 sn = (u64)hes[h].sense;
    u64 lp = (u64)hes[h].loop_id;
    u64 sh = (u64)hes[h].shell_id;
    u64 tw = (u64)hes[h].twin;
    if (ge >= ne || sn > 1ULL || lp >= nl || sh >= nsh || tw >= nh || tw == h) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)hes[tw].twin != h || (u64)hes[tw].geom_edge_id != ge ||
        (u64)hes[tw].sense != 1ULL - sn || (u64)hes[tw].shell_id != sh) {
      return BREP_ERR_CERT_FAIL;
    }
    if (sn == 1ULL) {
      if (h != (u64)edges[ge].he_pos) { return BREP_ERR_CERT_FAIL; }
    } else {
      if (h != (u64)edges[ge].he_neg) { return BREP_ERR_CERT_FAIL; }
    }
    h = h + 1ULL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Tier D: 10-Tier Canonical STEP v3 Entity Emitters (20..25)
 * ============================================================================ */

/* 20. Emit Tiers 1..3: verts, 3D B-spline ctrl_pts, and 2D pcurve_pts. */
u64 brep_stepv3_emit_verts_pts(const BrepStepV3Desc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  const BrepStepV3Vert *verts = desc->verts;
  u64 nv = desc->n_verts;
  u64 i = 0ULL;
  while (i < nv) {
    u64 cp = 20ULL + i * 2ULL;
    u64 vp = cp + 1ULL;
    pos = brep_stepv3_put_ref(buf, cap, pos, cp);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000005F76672728ULL, 5ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, i);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_vec3(buf, cap, pos, &verts[i].pt, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, vp);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F5845545245563DULL, 0x762728544E494F50ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000005F70ULL, 2ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, i);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, cp);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    if (pos == BREP_STEPV3_OVF) {
      return BREP_STEPV3_OVF;
    }
    i = i + 1ULL;
  }
  const BrepStepV3CtrlPt *cpts = desc->ctrl_pts;
  u64 nc = desc->n_ctrl_pts;
  u64 base_c = 20ULL + nv * 2ULL;
  u64 c = 0ULL;
  while (c < nc) {
    pos = brep_stepv3_put_ref(buf, cap, pos, base_c + c);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000002C272728ULL, 4ULL);
    pos = brep_stepv3_put_vec3(buf, cap, pos, &cpts[c].pt, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    if (pos == BREP_STEPV3_OVF) {
      return BREP_STEPV3_OVF;
    }
    c = c + 1ULL;
  }
  const BrepStepV3Pt2 *p2s = desc->pcurve_pts;
  u64 np2 = desc->n_pcurve_pts;
  u64 base_p2 = base_c + nc;
  u64 q = 0ULL;
  while (q < np2) {
    pos = brep_stepv3_put_ref(buf, cap, pos, base_p2 + q);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000282C272728ULL, 5ULL);
    pos = brep_stepv3_put_fixed(buf, cap, pos, p2s[q].u_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_fixed(buf, cap, pos, p2s[q].v_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
    if (pos == BREP_STEPV3_OVF) {
      return BREP_STEPV3_OVF;
    }
    q = q + 1ULL;
  }
  return pos;
}

/* 21. Emit Tier 4: 2D B_SPLINE_CURVE_WITH_KNOTS + DEFINITIONAL_REPRESENTATION + PCURVE. */
u64 brep_stepv3_emit_pcurves(const BrepStepV3Desc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  u64 base_p2 = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts;
  u64 base_pc = base_p2 + desc->n_pcurve_pts;
  u64 base_f = base_pc + desc->n_pcurves * 3ULL + desc->n_edges * 7ULL +
               desc->n_hes + desc->n_loops * 2ULL;
  const BrepStepV3Pcurve *pcurves = desc->pcurves;
  const BrepStepV3Knot *knots = desc->knots;
  u64 npc = desc->n_pcurves;
  u64 p = 0ULL;
  while (p < npc) {
    u64 crv_id = base_pc + p * 3ULL;
    u64 dr_id = crv_id + 1ULL;
    u64 pc_id = crv_id + 2ULL;
    u64 fid = (u64)pcurves[p].face_id;
    u64 deg = (u64)pcurves[p].deg;
    u64 pst = (u64)pcurves[p].pt_start;
    u64 pcnt = (u64)pcurves[p].pt_cnt;
    u64 kst = (u64)pcurves[p].knot_start;
    u64 kcnt = (u64)pcurves[p].knot_cnt;
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E494C50535F423DULL, 0x5F45565255435F45ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x4F4E4B5F48544957ULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00002C2727285354ULL, 6ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, deg);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000000282CULL, 2ULL);
    u64 k = 0ULL;
    while (k < pcnt) {
      if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_ref(buf, cap, pos, base_p2 + pst + k);
      k = k + 1ULL;
    }
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x2C2E444549464943ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x2C2E462E2C2E462EULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000000028ULL, 1ULL);
    u64 j = 0ULL;
    while (j < kcnt) {
      if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_u64(buf, cap, pos, knots[kst + j].mult);
      j = j + 1ULL;
    }
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282C29ULL, 3ULL);
    j = 0ULL;
    while (j < kcnt) {
      if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_fixed(buf, cap, pos, knots[kst + j].u_s, scale3);
      j = j + 1ULL;
    }
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x292E444549464943ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000000A3BULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, dr_id);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x54494E494645443DULL, 0x45525F4C414E4F49ULL);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x41544E4553455250ULL, 0x2C2727284E4F4954ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 40ULL, 1ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0A3B293831232C29ULL, 8ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, pc_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x284556525543503DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000002C2727ULL, 3ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, base_f + fid * 6ULL + 4ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, dr_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    if (pos == BREP_STEPV3_OVF) {
      return BREP_STEPV3_OVF;
    }
    p = p + 1ULL;
  }
  return pos;
}

/* 25. Emit Tier 5a: non-rational B_SPLINE_CURVE_WITH_KNOTS for edge ei. */
u64 brep_stepv3_emit_edge_bspline(const BrepStepV3Desc *desc, u64 ei,
                                  u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  u64 base_c = 20ULL + desc->n_verts * 2ULL;
  u64 base_e = base_c + desc->n_ctrl_pts + desc->n_pcurve_pts + desc->n_pcurves * 3ULL;
  u64 crv_id = base_e + ei * 7ULL + 4ULL;
  const BrepStepV3Edge *edges = desc->edges;
  const BrepStepV3Knot *knots = desc->knots;
  u64 deg = (u64)edges[ei].bs_deg;
  u64 cst = (u64)edges[ei].bs_ctrl_st;
  u64 ccnt = (u64)edges[ei].bs_ctrl_cnt;
  u64 kst = (u64)edges[ei].bs_knot_st;
  u64 kcnt = (u64)edges[ei].bs_knot_cnt;
  pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E494C50535F423DULL, 0x5F45565255435F45ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x4F4E4B5F48544957ULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x005F636727285354ULL, 7ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, ei);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, deg);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000000282CULL, 2ULL);
  u64 k = 0ULL;
  while (k < ccnt) {
    if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_ref(buf, cap, pos, base_c + cst + k);
    k = k + 1ULL;
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x2C2E444549464943ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x2C2E462E2C2E462EULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000000028ULL, 1ULL);
  u64 j = 0ULL;
  while (j < kcnt) {
    if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_u64(buf, cap, pos, knots[kst + j].mult);
    j = j + 1ULL;
  }
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282C29ULL, 3ULL);
  j = 0ULL;
  while (j < kcnt) {
    if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_fixed(buf, cap, pos, knots[kst + j].u_s, scale3);
    j = j + 1ULL;
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x292E444549464943ULL);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000000A3BULL, 2ULL);
}

/* 26. Emit Tier 5b: strictly ASCII-sorted RATIONAL_B_SPLINE_CURVE complex entity for edge ei. */
u64 brep_stepv3_emit_edge_rat_bspline(const BrepStepV3Desc *desc, u64 ei,
                                      u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  u64 base_c = 20ULL + desc->n_verts * 2ULL;
  u64 base_e = base_c + desc->n_ctrl_pts + desc->n_pcurve_pts + desc->n_pcurves * 3ULL;
  u64 crv_id = base_e + ei * 7ULL + 4ULL;
  const BrepStepV3Edge *edges = desc->edges;
  const BrepStepV3Knot *knots = desc->knots;
  const BrepStepV3CtrlPt *cpts = desc->ctrl_pts;
  u64 deg = (u64)edges[ei].bs_deg;
  u64 cst = (u64)edges[ei].bs_ctrl_st;
  u64 ccnt = (u64)edges[ei].bs_ctrl_cnt;
  u64 kst = (u64)edges[ei].bs_knot_st;
  u64 kcnt = (u64)edges[ei].bs_knot_cnt;
  pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45444E554F42283DULL, 0x2845565255435F44ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4E494C50535F4229ULL, 0x2845565255435F45ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, deg);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000000282CULL, 2ULL);
  u64 k = 0ULL;
  while (k < ccnt) {
    if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_ref(buf, cap, pos, base_c + cst + k);
    k = k + 1ULL;
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x2C2E444549464943ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x292E462E2C2E462EULL, 0x454E494C50535F42ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x575F45565255435FULL, 0x544F4E4B5F485449ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282853ULL, 3ULL);
  u64 j = 0ULL;
  while (j < kcnt) {
    if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_u64(buf, cap, pos, knots[kst + j].mult);
    j = j + 1ULL;
  }
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282C29ULL, 3ULL);
  j = 0ULL;
  while (j < kcnt) {
    if (j != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_fixed(buf, cap, pos, knots[kst + j].u_s, scale3);
    j = j + 1ULL;
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4550534E552E2C29ULL, 0x292E444549464943ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4729284556525543ULL, 0x43495254454D4F45ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x455345525045525FULL, 0x5F4E4F495441544EULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x415229284D455449ULL, 0x425F4C414E4F4954ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x5F454E494C50535FULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0028284556525543ULL, 7ULL);
  u64 w = 0ULL;
  while (w < ccnt) {
    if (w != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, cpts[cst + w].w_s, scale3);
    w = w + 1ULL;
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5345525045522929ULL, 0x4E4F495441544E45ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x6727284D4554495FULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000005F63ULL, 2ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, ei);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x0000000A3B292927ULL, 5ULL);
}

/* 27. Emit Tier 5c: one edge (LINE/CIRCLE/ELLIPSE/BSPLINE/RAT_BSPLINE + SURFACE_CURVE + EC). */
u64 brep_stepv3_emit_edge_one(const BrepStepV3Desc *desc, u64 ei,
                              u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  u64 base_c = 20ULL + desc->n_verts * 2ULL;
  u64 base_pc = base_c + desc->n_ctrl_pts + desc->n_pcurve_pts;
  u64 base_e = base_pc + desc->n_pcurves * 3ULL;
  u64 eb = base_e + ei * 7ULL;
  u64 crv_id = eb + 4ULL;
  u64 sc_id = eb + 5ULL;
  u64 ec_id = eb + 6ULL;
  const BrepStepV3Edge *edges = desc->edges;
  u64 ck = (u64)edges[ei].curve_kind;
  u64 vs = (u64)edges[ei].v_start;
  u64 ve = (u64)edges[ei].v_end;
  if (ck == (u64)BREP_STEPV3_CURVE_LINE) {
    pos = brep_stepv3_put_ref(buf, cap, pos, eb);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
    pos = brep_stepv3_put_vec3(buf, cap, pos, &edges[ei].frame.ax, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, eb + 1ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x28524F544345563DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000002C2727ULL, 3ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, eb);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, edges[ei].param0_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x672728454E494C3DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000005F63ULL, 2ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, ei);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, 20ULL + vs * 2ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, eb + 1ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  } else if (ck == (u64)BREP_STEPV3_CURVE_CIRCLE) {
    pos = brep_stepv3_emit_ax2(buf, cap, pos, eb, &edges[ei].frame, scale3);
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x28454C435249433DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000005F636727ULL, 4ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, ei);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, eb + 3ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, edges[ei].param0_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  } else if (ck == (u64)BREP_STEPV3_CURVE_ELLIPSE) {
    pos = brep_stepv3_emit_ax2(buf, cap, pos, eb, &edges[ei].frame, scale3);
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x455350494C4C453DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000005F63672728ULL, 5ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, ei);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, eb + 3ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, edges[ei].param0_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, edges[ei].param1_s, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  } else if (ck == (u64)BREP_STEPV3_CURVE_BSPLINE) {
    pos = brep_stepv3_emit_edge_bspline(desc, ei, buf, cap, pos);
  } else {
    pos = brep_stepv3_emit_edge_rat_bspline(desc, ei, buf, cap, pos);
  }
  u64 pcc = (u64)edges[ei].pc_cnt;
  u64 geom_ref = crv_id;
  if (pcc > 0ULL) {
    u64 pcs = (u64)edges[ei].pc_start;
    pos = brep_stepv3_put_ref(buf, cap, pos, sc_id);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x454341465255533DULL, 0x272845565255435FULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, crv_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000000282CULL, 2ULL);
    u64 k = 0ULL;
    while (k < pcc) {
      if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_ref(buf, cap, pos, base_pc + (pcs + k) * 3ULL + 2ULL);
      k = k + 1ULL;
    }
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x45565255432E2C29ULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000A3B292E44335FULL, 7ULL);
    geom_ref = sc_id;
  }
  pos = brep_stepv3_put_ref(buf, cap, pos, ec_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x55435F454744453DULL, 0x5F63652728455652ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, ei);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, 20ULL + vs * 2ULL + 1ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, 20ULL + ve * 2ULL + 1ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, geom_ref);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x000A3B292E542E2CULL, 7ULL);
}

/* 23. Emit Tiers 5..7: edges, ORIENTED_EDGEs, EDGE_LOOPs & FACE_*BOUNDs. */
u64 brep_stepv3_emit_edges_hes_loops(const BrepStepV3Desc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 ne = desc->n_edges;
  u64 e = 0ULL;
  while (e < ne) {
    pos = brep_stepv3_emit_edge_one(desc, e, buf, cap, pos);
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    e = e + 1ULL;
  }
  u64 base_e = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts +
               desc->n_pcurve_pts + desc->n_pcurves * 3ULL;
  u64 base_h = base_e + ne * 7ULL;
  const BrepStepV3He *hes = desc->hes;
  u64 nh = desc->n_hes;
  u64 h = 0ULL;
  while (h < nh) {
    u64 ge = (u64)hes[h].geom_edge_id;
    u64 sn = (u64)hes[h].sense;
    pos = brep_stepv3_put_ref(buf, cap, pos, base_h + h);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x45544E4549524F3DULL, 0x2728454744455F44ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00002C2A2C2A2C27ULL, 6ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, base_e + ge * 7ULL + 6ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_bool(buf, cap, pos, sn);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    h = h + 1ULL;
  }
  u64 base_l = base_h + nh;
  const BrepStepV3Loop *loops = desc->loops;
  u64 nl = desc->n_loops;
  u64 l = 0ULL;
  while (l < nl) {
    u64 el_id = base_l + l * 2ULL;
    u64 fb_id = el_id + 1ULL;
    u64 hs = (u64)loops[l].he_start;
    u64 hc = (u64)loops[l].he_cnt;
    u64 io = (u64)loops[l].is_outer;
    pos = brep_stepv3_put_ref(buf, cap, pos, el_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x4F4C5F454744453DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00282C272728504FULL, 7ULL);
    u64 k = 0ULL;
    while (k < hc) {
      if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_ref(buf, cap, pos, base_h + hs + k);
      k = k + 1ULL;
    }
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, fb_id);
    if (io != 0ULL) {
      pos = brep_stepv3_put_str16(buf, cap, pos, 0x554F5F454341463DULL, 0x4E554F425F524554ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000002C27272844ULL, 5ULL);
    } else {
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x4F425F454341463DULL, 8ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x002C272728444E55ULL, 7ULL);
    }
    pos = brep_stepv3_put_ref(buf, cap, pos, el_id);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000A3B292E542E2CULL, 7ULL);
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    l = l + 1ULL;
  }
  return pos;
}

/* 29. Emit Tier 8a: AXIS2_PLACEMENT_3D + analytic surface for face fi. */
u64 brep_stepv3_emit_face_surf(const BrepStepV3Desc *desc, u64 fi,
                               u8 *buf, u64 cap, u64 pos) {
  u64 scale3 = (desc->flags >> 1ULL) & 1ULL;
  u64 base_f = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts +
               desc->n_pcurve_pts + desc->n_pcurves * 3ULL +
               desc->n_edges * 7ULL + desc->n_hes + desc->n_loops * 2ULL;
  u64 fb = base_f + fi * 6ULL;
  u64 fax2 = fb + 3ULL;
  u64 fsurf = fb + 4ULL;
  const BrepStepV3Face *faces = desc->faces;
  pos = brep_stepv3_emit_ax2(buf, cap, pos, fb, &faces[fi].frame, scale3);
  u64 sk = (u64)faces[fi].surf_kind;
  u64 rmaj = faces[fi].r_major_s;
  u64 rmin = faces[fi].r_minor_s;
  pos = brep_stepv3_put_ref(buf, cap, pos, fsurf);
  if (sk == (u64)BREP_STEPV3_SURF_PLANE) {
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x2728454E414C503DULL, 8ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000005F66ULL, 2ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, fi);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, fax2);
    return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEPV3_SURF_CYLINDER) {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x52444E494C59433DULL, 0x5255535F4C414349ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x5F66272845434146ULL, 8ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, fi);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, fax2);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmaj, scale3);
    return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEPV3_SURF_SPHERE) {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x434952454850533DULL, 0x41465255535F4C41ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00005F6627284543ULL, 6ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, fi);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, fax2);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmaj, scale3);
    return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEPV3_SURF_CONE) {
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x4C4143494E4F433DULL, 0x454341465255535FULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000005F662728ULL, 4ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, fi);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, fax2);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmaj, scale3);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmin, scale3);
    return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x4144494F524F543DULL, 0x4341465255535F4CULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000005F66272845ULL, 5ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, fi);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, fax2);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmaj, scale3);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_u64_fixed(buf, cap, pos, rmin, scale3);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 30. Emit Tier 8b: one face (surface + ADVANCED_FACE). */
u64 brep_stepv3_emit_face_one(const BrepStepV3Desc *desc, u64 fi,
                              u8 *buf, u64 cap, u64 pos) {
  pos = brep_stepv3_emit_face_surf(desc, fi, buf, cap, pos);
  u64 base_l = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts +
               desc->n_pcurve_pts + desc->n_pcurves * 3ULL +
               desc->n_edges * 7ULL + desc->n_hes;
  u64 base_f = base_l + desc->n_loops * 2ULL;
  u64 fsurf = base_f + fi * 6ULL + 4ULL;
  u64 faf = fsurf + 1ULL;
  const BrepStepV3Face *faces = desc->faces;
  u64 ls = (u64)faces[fi].loop_start;
  u64 lc = (u64)faces[fi].loop_cnt;
  u64 ori = (u64)faces[fi].orient;
  pos = brep_stepv3_put_ref(buf, cap, pos, faf);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45434E415644413DULL, 0x2728454341465F44ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000005F6661ULL, 3ULL);
  pos = brep_stepv3_put_u64(buf, cap, pos, fi);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282C27ULL, 3ULL);
  u64 k = 0ULL;
  while (k < lc) {
    if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
    pos = brep_stepv3_put_ref(buf, cap, pos, base_l + (ls + k) * 2ULL + 1ULL);
    k = k + 1ULL;
  }
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C29ULL, 2ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, fsurf);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_stepv3_put_bool(buf, cap, pos, ori);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 31. Emit Tiers 8..9: faces & CLOSED_SHELL + void ORIENTED_CLOSED_SHELL(.F.). */
u64 brep_stepv3_emit_faces_shells(const BrepStepV3Desc *desc,
                                  u8 *buf, u64 cap, u64 pos) {
  u64 nf = desc->n_faces;
  u64 f = 0ULL;
  while (f < nf) {
    pos = brep_stepv3_emit_face_one(desc, f, buf, cap, pos);
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    f = f + 1ULL;
  }
  u64 base_f = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts +
               desc->n_pcurve_pts + desc->n_pcurves * 3ULL +
               desc->n_edges * 7ULL + desc->n_hes + desc->n_loops * 2ULL;
  u64 base_sh = base_f + nf * 6ULL;
  const BrepStepV3Shell *shells = desc->shells;
  u64 nsh = desc->n_shells;
  u64 sh = 0ULL;
  while (sh < nsh) {
    u64 cs_id = base_sh + sh * 2ULL;
    u64 ocs_id = cs_id + 1ULL;
    u64 fs = (u64)shells[sh].face_start;
    u64 fc = (u64)shells[sh].face_cnt;
    u64 iv = (u64)shells[sh].is_void;
    pos = brep_stepv3_put_ref(buf, cap, pos, cs_id);
    pos = brep_stepv3_put_str16(buf, cap, pos, 0x5F4445534F4C433DULL, 0x7327284C4C454853ULL);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000005F74656568ULL, 5ULL);
    pos = brep_stepv3_put_u64(buf, cap, pos, sh);
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000282C27ULL, 3ULL);
    u64 k = 0ULL;
    while (k < fc) {
      if (k != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
      pos = brep_stepv3_put_ref(buf, cap, pos, base_f + (fs + k) * 6ULL + 5ULL);
      k = k + 1ULL;
    }
    pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
    if (iv != 0ULL) {
      pos = brep_stepv3_put_ref(buf, cap, pos, ocs_id);
      pos = brep_stepv3_put_str16(buf, cap, pos, 0x45544E4549524F3DULL, 0x4445534F4C435F44ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x27284C4C4548535FULL, 8ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000002C2A2C27ULL, 4ULL);
      pos = brep_stepv3_put_ref(buf, cap, pos, cs_id);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000A3B292E462E2CULL, 7ULL);
    }
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    sh = sh + 1ULL;
  }
  return pos;
}

/* 32. Emit Tier 10: MANIFOLD_SOLID_BREP / BREP_WITH_VOIDS, ABSR & SDR roots. */
u64 brep_stepv3_emit_solids_absr(const BrepStepV3Desc *desc,
                                 u8 *buf, u64 cap, u64 pos) {
  u64 base_f = 20ULL + desc->n_verts * 2ULL + desc->n_ctrl_pts +
               desc->n_pcurve_pts + desc->n_pcurves * 3ULL +
               desc->n_edges * 7ULL + desc->n_hes + desc->n_loops * 2ULL;
  u64 base_sh = base_f + desc->n_faces * 6ULL;
  u64 nsh = desc->n_shells;
  u64 base_sol = base_sh + nsh * 2ULL;
  const BrepStepV3Solid *solids = desc->solids;
  u64 nsol = desc->n_solids;
  u64 sol = 0ULL;
  while (sol < nsol) {
    u64 sid = base_sol + sol;
    u64 ss = (u64)solids[sol].shell_start;
    u64 sc = (u64)solids[sol].shell_cnt;
    u64 outer_cs = base_sh + ss * 2ULL;
    pos = brep_stepv3_put_ref(buf, cap, pos, sid);
    if (sc <= 1ULL) {
      pos = brep_stepv3_put_str16(buf, cap, pos, 0x4C4F46494E414D3DULL, 0x5F44494C4F535F44ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x6F73272850455242ULL, 8ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000005F64696CULL, 4ULL);
      pos = brep_stepv3_put_u64(buf, cap, pos, sol);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
      pos = brep_stepv3_put_ref(buf, cap, pos, outer_cs);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    } else {
      pos = brep_stepv3_put_str16(buf, cap, pos, 0x49575F504552423DULL, 0x5344494F565F4854ULL);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x5F64696C6F732728ULL, 8ULL);
      pos = brep_stepv3_put_u64(buf, cap, pos, sol);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
      pos = brep_stepv3_put_ref(buf, cap, pos, outer_cs);
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000000282CULL, 2ULL);
      u64 v = 0ULL;
      u64 nvds = sc - 1ULL;
      while (v < nvds) {
        if (v != 0ULL) { pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL); }
        pos = brep_stepv3_put_ref(buf, cap, pos, base_sh + (ss + 1ULL + v) * 2ULL + 1ULL);
        v = v + 1ULL;
      }
      pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
    }
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    sol = sol + 1ULL;
  }
  u64 absr_id = base_sol + nsol;
  u64 sdr_id = absr_id + 1ULL;
  pos = brep_stepv3_put_ref(buf, cap, pos, absr_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x45434E415644413DULL, 0x535F504552425F44ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5045525F45504148ULL, 0x5441544E45534552ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x65726227284E4F49ULL, 8ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x00373123282C2770ULL, 7ULL);
  u64 s = 0ULL;
  while (s < nsol) {
    pos = brep_stepv3_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_stepv3_put_ref(buf, cap, pos, base_sol + s);
    if (pos == BREP_STEPV3_OVF) { return BREP_STEPV3_OVF; }
    s = s + 1ULL;
  }
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x0A3B293331232C29ULL, 8ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, sdr_id);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x445F45504148533DULL, 0x4F4954494E494645ULL);
  pos = brep_stepv3_put_str16(buf, cap, pos, 0x5345525045525F4EULL, 0x4E4F495441544E45ULL);
  pos = brep_stepv3_put_chunk(buf, cap, pos, 0x000000002C382328ULL, 4ULL);
  pos = brep_stepv3_put_ref(buf, cap, pos, absr_id);
  return brep_stepv3_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* ============================================================================
 * Tier E: Top-Level Verified Canonical STEP v3 Serializer Entrypoint (33)
 * ============================================================================ */

/* 33. Validate full B-Rep scene & emit canonical AP214 Ed.3 / AP242 STEP v3 bytes. */
u64 brep_stepv3_export(const BrepStepV3Desc *desc, u8 *buf, u64 cap, u64 *out_len) {
  if ((u64)out_len == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  *out_len = 0ULL;
  if ((u64)desc == 0ULL || (u64)buf == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (cap > BREP_STEPV3_MAX_CAP) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_stepv3_validate_counts_verts(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv3_validate_edges_pcurves(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv3_validate_faces(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv3_validate_shells_solids(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv3_validate_loops(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv3_validate_twins(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 pos = 0ULL;
  pos = brep_stepv3_emit_header(buf, cap, pos, desc->flags & 1ULL);
  pos = brep_stepv3_emit_verts_pts(desc, buf, cap, pos);
  pos = brep_stepv3_emit_pcurves(desc, buf, cap, pos);
  pos = brep_stepv3_emit_edges_hes_loops(desc, buf, cap, pos);
  pos = brep_stepv3_emit_faces_shells(desc, buf, cap, pos);
  pos = brep_stepv3_emit_solids_absr(desc, buf, cap, pos);
  pos = brep_stepv3_emit_roots_b(buf, cap, pos, 1ULL);
  if (pos == BREP_STEPV3_OVF) {
    return BREP_ERR_CAPACITY;
  }
  *out_len = pos;
  return BREP_OK;
}
"

def brepStepExportV3Mod : Module :=
  { fns := brepStepExportV3_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.StepExportV3
