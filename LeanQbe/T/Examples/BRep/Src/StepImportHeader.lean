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
# Verified Pure-GPR ISO 10303-21 STEP Importer ABI Types & Constants
  (`BRep/Src/StepImportHeader.lean`)

LP64 ABI-locked C0 header (`brep_step_import_types.h`) for `NativeBRepStepImport`:
* Status return codes reusing `brep_types.h` (`BREP_OK = 1`, `BREP_ERR_CAPACITY = 5`,
  `BREP_ERR_CERT_FAIL = 6` aliased as `STEPIMP_ERR_SYNTAX`).
* All 35 AP214/AP242 entity kind tags (`STEPIMP_K_*`), including geometry, analytic & B-spline
  surfaces, curves (`LINE`, `CIRCLE`, `ELLIPSE`, `B_SPLINE_CURVE`, `SURFACE_CURVE`), topology
  (`ADVANCED_FACE`, `CLOSED_SHELL`, `ORIENTED_CLOSED_SHELL`, `OPEN_SHELL`, `MANIFOLD_SOLID_BREP`,
  `BREP_WITH_VOIDS`), and assembly/presentation (`ITEM_DEFINED_TRANSFORMATION`,
  `NEXT_ASSEMBLY_USAGE_OCCURRENCE`, `REPRESENTATION_RELATIONSHIP_WITH_TRANSFORMATION`,
  `PRODUCT_DEFINITION`, `STYLED_ITEM`, `COLOUR_RGB`).
* Naturally aligned LP64 structs with `_Static_assert`s:
  - `BrepStepImpEnt` (`16 B`), `BrepStepImpIdx` (`32 B`), `BrepStepImpVec3` (`24 B`),
  - `BrepStepImpAx2` (`72 B`), `BrepStepImpSurf` (`104 B`), `BrepStepImpEdge` (`160 B`),
  - `BrepStepImpVert` (`32 B`), `BrepStepImpFace` (`128 B`), `BrepStepImpShell` (`24 B`),
  - `BrepStepImpSolid` (`16 B`), `BrepStepImpXform` (`160 B`), `BrepStepImpSceneOut` (`144 B`).

Strictly data-pure (`0` proof/spec/lemma/ISA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.StepImport

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_step_import_types.h" "
#ifndef LEANQBE_BREP_STEP_IMPORT_TYPES_H
#define LEANQBE_BREP_STEP_IMPORT_TYPES_H

#include \"brep_types.h\"

#define STEPIMP_ERR          0xFFFFFFFFFFFFFFFFULL
#define STEPIMP_ERR_CAPACITY BREP_ERR_CAPACITY
#define STEPIMP_ERR_SYNTAX   BREP_ERR_CERT_FAIL
#define STEPIMP_MAX_LEN      0x04000000ULL
#define STEPIMP_MAX_ENTS     0x00100000ULL
#define STEPIMP_MAX_OUT      0x00100000ULL
#define STEPIMP_MAX_S6       999999999999999999ULL
#define STEPIMP_MAX_S6_DIV10 99999999999999999ULL
#define STEPIMP_NONE_IDX     0xFFFFFFFFu

/* Entity kind tags stored in BrepStepImpEnt.kind (0 = unused). */
#define STEPIMP_K_NONE                  0u
#define STEPIMP_K_OTHER                 1u
#define STEPIMP_K_CARTESIAN_POINT       2u
#define STEPIMP_K_DIRECTION             3u
#define STEPIMP_K_VECTOR                4u
#define STEPIMP_K_AXIS2_PLACEMENT_3D    5u
#define STEPIMP_K_VERTEX_POINT          6u
#define STEPIMP_K_LINE                  7u
#define STEPIMP_K_CIRCLE                8u
#define STEPIMP_K_ELLIPSE               9u
#define STEPIMP_K_BSPLINE_CURVE        10u
#define STEPIMP_K_SURFACE_CURVE        11u
#define STEPIMP_K_EDGE_CURVE           12u
#define STEPIMP_K_ORIENTED_EDGE        13u
#define STEPIMP_K_EDGE_LOOP            14u
#define STEPIMP_K_FACE_OUTER_BOUND     15u
#define STEPIMP_K_FACE_BOUND           16u
#define STEPIMP_K_PLANE                17u
#define STEPIMP_K_CYLINDRICAL_SURFACE  18u
#define STEPIMP_K_CONICAL_SURFACE      19u
#define STEPIMP_K_SPHERICAL_SURFACE    20u
#define STEPIMP_K_TOROIDAL_SURFACE     21u
#define STEPIMP_K_BSPLINE_SURFACE      22u
#define STEPIMP_K_SURFACE_OTHER        23u
#define STEPIMP_K_ADVANCED_FACE        24u
#define STEPIMP_K_CLOSED_SHELL         25u
#define STEPIMP_K_ORIENTED_CLOSED_SHELL 26u
#define STEPIMP_K_MANIFOLD_SOLID_BREP  27u
#define STEPIMP_K_BREP_WITH_VOIDS      28u
#define STEPIMP_K_ITEM_DEFINED_XFORM   29u
#define STEPIMP_K_NAUO                 30u
#define STEPIMP_K_REP_REL_XFORM        31u
#define STEPIMP_K_PRODUCT_DEFINITION   32u
#define STEPIMP_K_STYLED_ITEM          33u
#define STEPIMP_K_COLOUR_RGB           34u
#define STEPIMP_K_OPEN_SHELL           35u

/* 16-byte sorted entity index record (LP64 ABI locked, stride << 4). */
typedef struct {
  u32 entity_id;   /* offset 0:  #id (>= 1) */
  u32 kind;        /* offset 4:  STEPIMP_K_* */
  u32 payload_off; /* offset 8:  offset in buf of '(' */
  u32 payload_len; /* offset 12: byte length of balanced '(...)' payload */
} BrepStepImpEnt;

_Static_assert(sizeof(BrepStepImpEnt) == 16, \"BrepStepImpEnt must be 16 bytes\");
_Static_assert(offsetof(BrepStepImpEnt, payload_off) == 8, \"BrepStepImpEnt.payload_off\");

/* 32-byte indexed STEP buffer handle (LP64 ABI locked). */
typedef struct {
  const u8             *buf;    /* offset 0:  raw ISO 10303-21 bytes */
  u64                   len;    /* offset 8:  byte length (<= STEPIMP_MAX_LEN) */
  const BrepStepImpEnt *ents;   /* offset 16: entity table sorted ascending by entity_id */
  u64                   n_ents; /* offset 24: active entity count (<= STEPIMP_MAX_ENTS) */
} BrepStepImpIdx;

_Static_assert(sizeof(BrepStepImpIdx) == 32, \"BrepStepImpIdx must be 32 bytes\");
_Static_assert(offsetof(BrepStepImpIdx, ents) == 16, \"BrepStepImpIdx.ents\");

/* 24-byte 3D S6 (10^-6 mm) vector/point tuple (LP64 ABI locked). */
typedef struct {
  i64 x_s6; /* offset 0  */
  i64 y_s6; /* offset 8  */
  i64 z_s6; /* offset 16 */
} BrepStepImpVec3;

_Static_assert(sizeof(BrepStepImpVec3) == 24, \"BrepStepImpVec3 must be 24 bytes\");
_Static_assert(offsetof(BrepStepImpVec3, z_s6) == 16, \"BrepStepImpVec3.z_s6\");

/* 72-byte AXIS2_PLACEMENT_3D struct (LP64 ABI locked). */
typedef struct {
  BrepStepImpVec3 orig;    /* offset 0  */
  BrepStepImpVec3 ax;      /* offset 24 */
  BrepStepImpVec3 ref_dir; /* offset 48 */
} BrepStepImpAx2;

_Static_assert(sizeof(BrepStepImpAx2) == 72, \"BrepStepImpAx2 must be 72 bytes\");
_Static_assert(offsetof(BrepStepImpAx2, ax) == 24, \"BrepStepImpAx2.ax\");
_Static_assert(offsetof(BrepStepImpAx2, ref_dir) == 48, \"BrepStepImpAx2.ref_dir\");

/* 104-byte resolved canonical surface struct (LP64 ABI locked). */
typedef struct {
  u32            kind;  /* offset 0:  STEPIMP_K_PLANE..STEPIMP_K_SURFACE_OTHER */
  u32            aux_u; /* offset 4:  B-spline u_degree or aux ref */
  u32            aux_v; /* offset 8:  B-spline v_degree or aux ref */
  u32            pad;   /* offset 12 */
  BrepStepImpAx2 ax2;   /* offset 16: placement (zeroed for B-spline/other) */
  i64            r1_s6; /* offset 88: radius / major_r / cone base_r */
  i64            r2_s6; /* offset 96: minor_r / cone semi_angle_s6 */
} BrepStepImpSurf;

_Static_assert(sizeof(BrepStepImpSurf) == 104, \"BrepStepImpSurf must be 104 bytes\");
_Static_assert(offsetof(BrepStepImpSurf, ax2) == 16, \"BrepStepImpSurf.ax2\");
_Static_assert(offsetof(BrepStepImpSurf, r1_s6) == 88, \"BrepStepImpSurf.r1_s6\");
_Static_assert(offsetof(BrepStepImpSurf, r2_s6) == 96, \"BrepStepImpSurf.r2_s6\");

/* 160-byte resolved EDGE_CURVE struct (LP64 ABI locked). */
typedef struct {
  u32             entity_id;  /* offset 0:   EDGE_CURVE #id */
  u32             curve_kind; /* offset 4:   STEPIMP_K_LINE..STEPIMP_K_BSPLINE_CURVE */
  u32             same_sense; /* offset 8:   1 = .T., 0 = .F. */
  u32             bs_deg;     /* offset 12:  B-spline degree (or 0) */
  BrepStepImpVec3 v0;         /* offset 16:  start vertex S6 */
  BrepStepImpVec3 v1;         /* offset 40:  end vertex S6 */
  BrepStepImpAx2  ax2;        /* offset 64:  curve placement (LINE: orig=pt, ax=dir) */
  i64             r1_s6;      /* offset 136: radius / semi_axis_1 / line vec mag */
  i64             r2_s6;      /* offset 144: semi_axis_2 (ELLIPSE) / 0 */
  u32             v0_id;      /* offset 152: start VERTEX_POINT #id */
  u32             v1_id;      /* offset 156: end VERTEX_POINT #id */
} BrepStepImpEdge;

_Static_assert(sizeof(BrepStepImpEdge) == 160, \"BrepStepImpEdge must be 160 bytes\");
_Static_assert(offsetof(BrepStepImpEdge, v0) == 16, \"BrepStepImpEdge.v0\");
_Static_assert(offsetof(BrepStepImpEdge, ax2) == 64, \"BrepStepImpEdge.ax2\");
_Static_assert(offsetof(BrepStepImpEdge, r1_s6) == 136, \"BrepStepImpEdge.r1_s6\");
_Static_assert(offsetof(BrepStepImpEdge, v0_id) == 152, \"BrepStepImpEdge.v0_id\");

/* 32-byte extracted VERTEX_POINT record (LP64 ABI locked). */
typedef struct {
  u32             entity_id; /* offset 0:  VERTEX_POINT #id */
  u32             cp_id;     /* offset 4:  CARTESIAN_POINT #id */
  BrepStepImpVec3 pt;        /* offset 8:  exact S6 coordinates */
} BrepStepImpVert;

_Static_assert(sizeof(BrepStepImpVert) == 32, \"BrepStepImpVert must be 32 bytes\");
_Static_assert(offsetof(BrepStepImpVert, pt) == 8, \"BrepStepImpVert.pt\");

/* 128-byte extracted ADVANCED_FACE record (LP64 ABI locked). */
typedef struct {
  u32             entity_id;  /* offset 0:  ADVANCED_FACE #id */
  u32             shell_idx;  /* offset 4:  owning shell index */
  u32             same_sense; /* offset 8:  1 = .T., 0 = .F. */
  u32             n_bounds;   /* offset 12: bound count (FACE_OUTER_BOUND + FACE_BOUND) */
  u32             n_edges;    /* offset 16: oriented edges extracted for this face */
  u32             edge_start; /* offset 20: first edge index in out->edges */
  BrepStepImpSurf surf;       /* offset 24: 104-byte resolved surface */
} BrepStepImpFace;

_Static_assert(sizeof(BrepStepImpFace) == 128, \"BrepStepImpFace must be 128 bytes\");
_Static_assert(offsetof(BrepStepImpFace, surf) == 24, \"BrepStepImpFace.surf\");

/* 24-byte extracted shell record (LP64 ABI locked). */
typedef struct {
  u32 entity_id;  /* offset 0:  CLOSED_SHELL / OPEN_SHELL #id */
  u32 solid_idx;  /* offset 4:  owning solid index (or STEPIMP_NONE_IDX for OPEN_SHELL) */
  u32 is_void;    /* offset 8:  1 if void ORIENTED_CLOSED_SHELL, else 0 */
  u32 orient;     /* offset 12: 1 = .T., 0 = .F. */
  u32 face_start; /* offset 16: first face index in out->faces */
  u32 face_cnt;   /* offset 20: face count in this shell */
} BrepStepImpShell;

_Static_assert(sizeof(BrepStepImpShell) == 24, \"BrepStepImpShell must be 24 bytes\");
_Static_assert(offsetof(BrepStepImpShell, face_start) == 16, \"BrepStepImpShell.face_start\");

/* 16-byte extracted solid record (LP64 ABI locked). */
typedef struct {
  u32 entity_id;   /* offset 0:  MANIFOLD_SOLID_BREP / BREP_WITH_VOIDS #id */
  u32 is_voids;    /* offset 4:  1 = BREP_WITH_VOIDS, 0 = MANIFOLD_SOLID_BREP */
  u32 shell_start; /* offset 8:  first shell index in out->shells */
  u32 shell_cnt;   /* offset 12: total shells (1 outer + k voids) */
} BrepStepImpSolid;

_Static_assert(sizeof(BrepStepImpSolid) == 16, \"BrepStepImpSolid must be 16 bytes\");
_Static_assert(offsetof(BrepStepImpSolid, shell_start) == 8, \"BrepStepImpSolid.shell_start\");

/* 160-byte extracted ITEM_DEFINED_TRANSFORMATION record (LP64 ABI locked). */
typedef struct {
  u32            entity_id; /* offset 0:  ITEM_DEFINED_TRANSFORMATION #id */
  u32            from_id;   /* offset 4:  source AXIS2_PLACEMENT_3D #id */
  u32            to_id;     /* offset 8:  target AXIS2_PLACEMENT_3D #id */
  u32            pad;       /* offset 12 */
  BrepStepImpAx2 from_ax2;  /* offset 16: source placement */
  BrepStepImpAx2 to_ax2;    /* offset 88: target placement */
} BrepStepImpXform;

_Static_assert(sizeof(BrepStepImpXform) == 160, \"BrepStepImpXform must be 160 bytes\");
_Static_assert(offsetof(BrepStepImpXform, from_ax2) == 16, \"BrepStepImpXform.from_ax2\");
_Static_assert(offsetof(BrepStepImpXform, to_ax2) == 88, \"BrepStepImpXform.to_ax2\");

/* 144-byte caller-supplied scene output buffer descriptor (LP64 ABI locked). */
typedef struct {
  BrepStepImpVert  *verts;      /* offset 0   */
  u64               cap_verts;  /* offset 8   */
  u64               n_verts;    /* offset 16  */
  BrepStepImpEdge  *edges;      /* offset 24  */
  u64               cap_edges;  /* offset 32  */
  u64               n_edges;    /* offset 40  */
  BrepStepImpFace  *faces;      /* offset 48  */
  u64               cap_faces;  /* offset 56  */
  u64               n_faces;    /* offset 64  */
  BrepStepImpShell *shells;     /* offset 72  */
  u64               cap_shells; /* offset 80  */
  u64               n_shells;   /* offset 88  */
  BrepStepImpSolid *solids;     /* offset 96  */
  u64               cap_solids; /* offset 104 */
  u64               n_solids;   /* offset 112 */
  BrepStepImpXform *xforms;     /* offset 120 */
  u64               cap_xforms; /* offset 128 */
  u64               n_xforms;   /* offset 136 */
} BrepStepImpSceneOut;

_Static_assert(sizeof(BrepStepImpSceneOut) == 144, \"BrepStepImpSceneOut must be 144 bytes\");
_Static_assert(offsetof(BrepStepImpSceneOut, edges) == 24, \"BrepStepImpSceneOut.edges\");
_Static_assert(offsetof(BrepStepImpSceneOut, faces) == 48, \"BrepStepImpSceneOut.faces\");
_Static_assert(offsetof(BrepStepImpSceneOut, shells) == 72, \"BrepStepImpSceneOut.shells\");
_Static_assert(offsetof(BrepStepImpSceneOut, solids) == 96, \"BrepStepImpSceneOut.solids\");
_Static_assert(offsetof(BrepStepImpSceneOut, xforms) == 120, \"BrepStepImpSceneOut.xforms\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.StepImport
