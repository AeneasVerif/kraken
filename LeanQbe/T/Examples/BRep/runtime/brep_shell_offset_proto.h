/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 C/C++ ABI Header for NativeBRepShellOffset
 * (6 exported pure-GPR dual-arch verified thin-wall shelling, 3D analytic
 * surface/CSG offset, 2D wire miter offset, and parting-plane face drafting
 * functions; 0 externs, 0 exits, 0 floats, 0 rodata, 0 relocations).
 */
#ifndef LEANQBE_BREP_SHELL_OFFSET_PROTO_H
#define LEANQBE_BREP_SHELL_OFFSET_PROTO_H

#include <stddef.h>
#include <stdint.h>
#include "brep_vkernel_analytic_bool_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_SHOFF_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_SHOFF_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact status codes returned by all 6 exported functions. */
#define BREP_SHOFF_OK             1ULL
#define BREP_SHOFF_ERR_DEGENERATE 3ULL
#define BREP_SHOFF_ERR_CAPACITY   5ULL

/* Exact overflow-safe bounds matching BRep/Ref/ShellOffset.lean. */
#define BREP_SHOFF_SLAB_BOUND     281474976710656ULL
#define BREP_SHOFF_SLAB_SPAN      562949953421312ULL
#define BREP_SHOFF_MITER_BOUND    32768LL
#define BREP_SHOFF_MAX_COMMON_DEN 1048576ULL
#define BREP_SHOFF_MAX_WIRE_SEGS  256ULL
#define BREP_SHOFF_DRAFT_BOUND    1024ULL
#define BREP_SHOFF_DRAFT_SPAN     2048ULL

/* 48-byte writable CSG offset output bundle (surfs + nodes + out_sol). */
typedef struct {
  BrepVkabSurf      *surfs;     /* offset 0:  caller-owned output surface array */
  uint64_t           surfs_cap; /* offset 8:  capacity in elements of BrepVkabSurf */
  BrepVkabCsgNode   *nodes;     /* offset 16: caller-owned output CSG node array */
  uint64_t           nodes_cap; /* offset 24: capacity in elements of BrepVkabCsgNode */
  BrepVkabSolidDesc *out_sol;   /* offset 32: caller-owned 32B output solid descriptor */
  uint64_t           pad;       /* offset 40 */
} BrepShoffCsgOut;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffCsgOut) == 48, "BrepShoffCsgOut 48B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffCsgOut, surfs_cap) == 8, "BrepShoffCsgOut.surfs_cap");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffCsgOut, nodes) == 16, "BrepShoffCsgOut.nodes");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffCsgOut, nodes_cap) == 24, "BrepShoffCsgOut.nodes_cap");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffCsgOut, out_sol) == 32, "BrepShoffCsgOut.out_sol");

/* 48-byte 2D CCW wire vertex + outgoing edge outward unit normal & optional arc radius. */
typedef struct {
  int64_t  vx;      /* offset 0:  vertex V_i.x (|vx| <= 16384) */
  int64_t  vy;      /* offset 8:  vertex V_i.y (|vy| <= 16384) */
  int64_t  nx;      /* offset 16: outward normal * n_scale (|nx| <= 1024) */
  int64_t  ny;      /* offset 24: nx^2 + ny^2 == n_scale^2 */
  uint64_t n_scale; /* offset 32: 1 <= n_scale <= 1024 */
  int64_t  arc_r;   /* offset 40: 0 = line segment, > 0 = circular arc radius (<= 16384) */
} BrepShoffWireSeg2D;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffWireSeg2D) == 48, "BrepShoffWireSeg2D 48B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireSeg2D, n_scale) == 32, "BrepShoffWireSeg2D.n_scale");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireSeg2D, arc_r) == 40, "BrepShoffWireSeg2D.arc_r");

/* 32-byte 2D exact rational offset vertex (x_num / den, y_num / den). */
typedef struct {
  int64_t  x_num; /* offset 0  */
  int64_t  y_num; /* offset 8  */
  uint64_t den;   /* offset 16 */
  int64_t  arc_r; /* offset 24 */
} BrepShoffWireOutPt;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffWireOutPt) == 32, "BrepShoffWireOutPt 32B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOutPt, den) == 16, "BrepShoffWireOutPt.den");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOutPt, arc_r) == 24, "BrepShoffWireOutPt.arc_r");

/* 48-byte 2D miter offset output descriptor (pts/pts_cap read-only; tail written on OK). */
typedef struct {
  BrepShoffWireOutPt *pts;        /* offset 0:  caller-owned output vertex array */
  uint64_t            pts_cap;    /* offset 8:  capacity in elements of BrepShoffWireOutPt */
  uint64_t            n_pts;      /* offset 16: written = n_segs */
  uint64_t            common_den; /* offset 24: written = common LCM denominator L <= 1048576 */
  uint64_t            area2_lo;   /* offset 32: written = low 64 bits of exact 2*A_out*L^2 */
  int64_t             area2_hi;   /* offset 40: written = high 64 bits (> 0 or == 0 && lo > 0) */
} BrepShoffWireOut;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffWireOut) == 48, "BrepShoffWireOut 48B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOut, n_pts) == 16, "BrepShoffWireOut.n_pts");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOut, common_den) == 24, "BrepShoffWireOut.common_den");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOut, area2_lo) == 32, "BrepShoffWireOut.area2_lo");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffWireOut, area2_hi) == 40, "BrepShoffWireOut.area2_hi");

/* 96-byte thin-wall box shelling input (k in {0,1,2} open faces + optional stepped lip). */
typedef struct {
  int64_t  xmin;      /* offset 0  */
  int64_t  xmax;      /* offset 8  */
  int64_t  ymin;      /* offset 16 */
  int64_t  ymax;      /* offset 24 */
  int64_t  zmin;      /* offset 32 */
  int64_t  zmax;      /* offset 40 */
  int64_t  wall_t;    /* offset 48: wall thickness t > 0, 2*t < min(dx, dy, dz) */
  uint64_t open_mask; /* offset 56: 6-bit mask (-X,+X,-Y,+Y,-Z,+Z), popcount <= 2 */
  int64_t  lip_h;     /* offset 64: optional stepped lip height on +Z open tray (mask == 32) */
  int64_t  lip_w;     /* offset 72: optional stepped lip recess width (0 < lip_w < wall_t) */
  uint64_t pad0;      /* offset 80 */
  uint64_t pad1;      /* offset 88 */
} BrepShoffBoxShellIn;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffBoxShellIn) == 96, "BrepShoffBoxShellIn 96B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellIn, wall_t) == 48, "BrepShoffBoxShellIn.wall_t");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellIn, open_mask) == 56, "BrepShoffBoxShellIn.open_mask");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellIn, lip_h) == 64, "BrepShoffBoxShellIn.lip_h");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellIn, lip_w) == 72, "BrepShoffBoxShellIn.lip_w");

/* 128-byte thin-wall box shelling output (cavity bounds, stepped lip, volumes, clearance). */
typedef struct {
  int64_t  in_xmin;      /* offset 0   */
  int64_t  in_xmax;      /* offset 8   */
  int64_t  in_ymin;      /* offset 16  */
  int64_t  in_ymax;      /* offset 24  */
  int64_t  in_zmin;      /* offset 32  */
  int64_t  in_zmax;      /* offset 40  */
  int64_t  lip_xmin;     /* offset 48  */
  int64_t  lip_xmax;     /* offset 56  */
  int64_t  lip_ymin;     /* offset 64  */
  int64_t  lip_ymax;     /* offset 72  */
  int64_t  lip_zmin;     /* offset 80  */
  int64_t  lip_zmax;     /* offset 88  */
  uint64_t vol_outer;    /* offset 96  */
  uint64_t vol_inner;    /* offset 104 */
  uint64_t vol_shell;    /* offset 112: exact vol_outer - vol_inner > 0 */
  uint64_t min_wall_clr; /* offset 120: exact wall_t - lip_w > 0 */
} BrepShoffBoxShellOut;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffBoxShellOut) == 128, "BrepShoffBoxShellOut 128B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellOut, lip_xmin) == 48, "BrepShoffBoxShellOut.lip_xmin");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellOut, vol_outer) == 96, "BrepShoffBoxShellOut.vol_outer");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffBoxShellOut, min_wall_clr) == 120, "BrepShoffBoxShellOut.clr");

/* 80-byte parting-plane & pull-direction draft specification. */
typedef struct {
  int64_t  part_x; /* offset 0:  point on parting plane (|coord| <= 16384) */
  int64_t  part_y; /* offset 8  */
  int64_t  part_z; /* offset 16 */
  int64_t  pull_x; /* offset 24: pull direction * pull_s (|pull_i| <= 1024) */
  int64_t  pull_y; /* offset 32 */
  int64_t  pull_z; /* offset 40 */
  uint64_t pull_s; /* offset 48: 1 <= pull_s <= 1024, |pull|^2 == pull_s^2 */
  int64_t  d_num;  /* offset 56: signed rational draft tan(alpha) = d_num / d_den (d_num != 0) */
  int64_t  d_den;  /* offset 64: 1 <= d_den <= 1024 */
  uint64_t pad;    /* offset 72 */
} BrepShoffDraftSpec;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffDraftSpec) == 80, "BrepShoffDraftSpec 80B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftSpec, pull_x) == 24, "BrepShoffDraftSpec.pull_x");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftSpec, pull_s) == 48, "BrepShoffDraftSpec.pull_s");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftSpec, d_num) == 56, "BrepShoffDraftSpec.d_num");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftSpec, d_den) == 64, "BrepShoffDraftSpec.d_den");

/* 176-byte drafted cylinder-to-cone output. */
typedef struct {
  BrepVkabSurf cone;      /* offset 0..127: drafted conical surface (kind = CONE) */
  int64_t      c_part_x;  /* offset 128: parting-plane base circle center X */
  int64_t      c_part_y;  /* offset 136: parting-plane base circle center Y */
  int64_t      c_part_z;  /* offset 144: parting-plane base circle center Z */
  int64_t      r_bot_num; /* offset 152: frustum bottom radius numerator (> 0) */
  int64_t      r_top_num; /* offset 160: frustum top radius numerator (> 0) */
  uint64_t     r_den;     /* offset 168: common positive radius denominator (= d_den) */
} BrepShoffDraftConeOut;
BREP_SHOFF_STATIC_ASSERT(sizeof(BrepShoffDraftConeOut) == 176, "BrepShoffDraftConeOut 176B");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftConeOut, c_part_x) == 128, "BrepShoffDraftConeOut.c_part");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftConeOut, r_bot_num) == 152, "BrepShoffDraftConeOut.r_bot");
BREP_SHOFF_STATIC_ASSERT(offsetof(BrepShoffDraftConeOut, r_den) == 168, "BrepShoffDraftConeOut.r_den");

/* ============================================================================
 * 6 Exported Verified NativeBRepShellOffset Entry Points (SysV x86-64 / AAPCS64)
 * ============================================================================ */

/*
 * 1. leanqbe_brep_shoff_offset_analytic_surf
 *    Exact signed constant-distance offset t = t_num / t_den across all 5 analytic
 *    surface kinds (Plane, Cylinder, Sphere, Torus, Pythagorean Cone).
 *
 * Caller contract:
 *   - Non-null `in_s` (128B readable) and `out_s` (128B writable) MUST NOT ALIAS.
 *   - `|t_num| <= 16384`, `1 <= t_den <= 1024`.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) iff `in_s` is valid, exact integer offset exists in bounds,
 *     and curved surface does not collapse (`R' > 0`, torus non-spindle `R_min' < R_maj`).
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) otherwise (leaving `out_s` unwritten).
 */
extern uint64_t leanqbe_brep_shoff_offset_analytic_surf(const BrepVkabSurf *in_s,
                                                        int64_t t_num, uint64_t t_den,
                                                        BrepVkabSurf *out_s);

/*
 * 2. leanqbe_brep_shoff_offset_csg_solid
 *    Offset every surface leaf and finite axial slab in a valid BrepVkabSolidDesc CSG DAG.
 *
 * Caller contract:
 *   - Non-null `in_sol` (32B readable + backing `surfs`/`nodes` arrays) and `out`
 *     (48B readable header + caller-owned writable `out->surfs[surfs_cap]`,
 *     `out->nodes[nodes_cap]`, `out->out_sol` (32B)).
 *   - All writable output buffers MUST NOT ALIAS any input buffer or header.
 *   - Explicit numeric bounds: `|t_num| <= 16384`, `1 <= t_den <= 1024`,
 *     `1 <= in_sol->n_surfs <= 16384`, `1 <= in_sol->n_nodes <= 256`, and for every
 *     finite-slab leaf `|z_lo|, |z_hi| <= BREP_SHOFF_SLAB_BOUND` (`2^48`) both before
 *     and after slab shifting.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) on exact non-collapsing offset across all leaves and slabs.
 *   - `BREP_SHOFF_ERR_CAPACITY` (5) if `in_sol->n_surfs > out->surfs_cap` or
 *     `in_sol->n_nodes > out->nodes_cap`.
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) if any input surface/node/slab is invalid or collapses.
 */
extern uint64_t leanqbe_brep_shoff_offset_csg_solid(const BrepVkabSolidDesc *in_sol,
                                                    int64_t t_num, uint64_t t_den,
                                                    const BrepShoffCsgOut *out);

/*
 * 3. leanqbe_brep_shoff_offset_2d_wire_miter
 *    Exact 2D closed CCW polygon & line+arc contour miter offset with strict
 *    non-inversion and 128-bit positive signed doubled area certificate.
 *
 * Caller contract:
 *   - Non-null `segs` (`n_segs * 48B` readable, `3 <= n_segs <= 256`) and `out`
 *     (`out->pts` non-null, `out->pts_cap * 32B` writable, tail 32B of `out` writable).
 *   - Writable `out->pts` and `out` tail MUST NOT ALIAS `segs` or `out->pts`/`pts_cap`.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) iff input wire is valid CCW, all miters bounded by `+-32768`,
 *     common denominator LCM `L <= 1048576`, every offset edge preserves positive
 *     orientation (no inversion), and exact 128-bit `2*A_out*L^2 > 0`.
 *   - `BREP_SHOFF_ERR_CAPACITY` (5) if `n_segs > out->pts_cap`.
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) otherwise.
 */
extern uint64_t leanqbe_brep_shoff_offset_2d_wire_miter(const BrepShoffWireSeg2D *segs,
                                                        uint64_t n_segs,
                                                        int64_t t_num, uint64_t t_den,
                                                        BrepShoffWireOut *out);

/*
 * 4. leanqbe_brep_shoff_shell_box_wall_cavities
 *    Verified constant-thickness thin-wall box shell generator (`k in {0,1,2}` open
 *    faces + optional stepped interlocking inner lip on `+Z` open tray `open_mask == 32`).
 *
 * Caller contract:
 *   - Non-null `inp` (96B readable) and `out` (128B writable) MUST NOT ALIAS.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) with exact inner cavity bounds, stepped lip bounds, exact
 *     `vol_shell = vol_outer - vol_inner > 0`, and `min_wall_clr = wall_t - lip_w > 0`.
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) on invalid box/thickness/mask/lip parameters.
 */
extern uint64_t leanqbe_brep_shoff_shell_box_wall_cavities(const BrepShoffBoxShellIn *inp,
                                                           BrepShoffBoxShellOut *out);

/*
 * 5. leanqbe_brep_shoff_draft_plane_face
 *    Verified parting-plane planar face drafting (`Plane -> oblique Plane`) preserving
 *    exact hinge-line incidence `L_hinge = Plane cap PartingPlane` and exact rational
 *    draft slope `tan(alpha) = d_num / d_den`.
 *
 * Caller contract:
 *   - Non-null `in_plane` (128B readable), `dr` (80B readable), and `out_plane`
 *     (128B writable); `out_plane` MUST NOT ALIAS `in_plane` or `dr`.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) iff `in_plane` is a valid Plane parallel to `dr->pull`
 *     (normal `W` perpendicular to `dr->pull`, i.e., `W . pull == 0`),
 *     `(d_num, d_den, h)` is Pythagorean (`h <= 1024`), hinge point is exact in bounds,
 *     and reduced right-handed frame scale `<= 1024`.
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) otherwise.
 */
extern uint64_t leanqbe_brep_shoff_draft_plane_face(const BrepVkabSurf *in_plane,
                                                    const BrepShoffDraftSpec *dr,
                                                    BrepVkabSurf *out_plane);

/*
 * 6. leanqbe_brep_shoff_draft_cyl_to_cone
 *    Verified cylindrical boss/hole drafting (`Cylinder -> Conical Surface`) anchored
 *    at the parting-plane circle `(c_part, R_cyl)` with strictly positive frustum radii.
 *
 * Caller contract:
 *   - Non-null `in_cyl` (128B readable), `dr` (80B readable), and `out` (176B writable);
 *     `out` MUST NOT ALIAS `in_cyl` or `dr`.
 *   - `|h_bot|, |h_top| <= 16384`, `h_bot < h_top`.
 * Returns:
 *   - `BREP_SHOFF_OK` (1) iff `in_cyl` is a valid Cylinder positively aligned with
 *     `dr->pull` (`W . pull == frame_scale * pull_s`; antiparallel axes are rejected),
 *     both frustum radii `r_bot_num, r_top_num > 0`, and parting-plane center & cone
 *     apex are exact integers in `[-16384, 16384]`.
 *   - `BREP_SHOFF_ERR_DEGENERATE` (3) otherwise.
 */
extern uint64_t leanqbe_brep_shoff_draft_cyl_to_cone(const BrepVkabSurf *in_cyl,
                                                     const BrepShoffDraftSpec *dr,
                                                     int64_t h_bot, int64_t h_top,
                                                     BrepShoffDraftConeOut *out);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_SHELL_OFFSET_PROTO_H */
