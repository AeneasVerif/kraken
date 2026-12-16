/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Algebraic Minkowski Sums, Sphere Rounding, Morphological Erosion /
 * Opening / Closing, Thin-Wall Shelling, Ball-Mill Swept Cuts, and OCCT-7.9 /
 * FreeCAD-1.1.3-compliant AP214 STEP Export over `brep_exact_core`.
 */
#ifndef BREP_MINKOWSKI_H
#define BREP_MINKOWSKI_H

#include "brep_exact_core.h"
#include "brep_minkowski_prod_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Diagnostics & Verification Report
 * ============================================================================ */
typedef struct {
    u64    status;
    u32    n_convex_parts;
    u32    n_boolean_ops;
    u32    n_cert_passed;
    bool   topo_watertight_ok;
    bool   mesh_watertight_ok;
    double exact_volume;
    double mesh_volume;
    char   detail[256];
} BrepMinkowskiReport;

typedef enum {
    BREP_MINK_SHELL_CLOSED     = 0,
    BREP_MINK_SHELL_OPEN_POS_Z = 1,
    BREP_MINK_SHELL_OPEN_NEG_Z = 2,
    BREP_MINK_SHELL_OPEN_POS_X = 3,
    BREP_MINK_SHELL_OPEN_NEG_X = 4,
    BREP_MINK_SHELL_OPEN_POS_Y = 5,
    BREP_MINK_SHELL_OPEN_NEG_Y = 6
} BrepMinkShellOpenFace;

/* Verify surface algebraic certification F(S)===0, 2-manifold edge twins,
 * Euler-Poincare chi on every sheet via live verified x86-64 check_sheet_topo,
 * and triangulated mesh watertightness via live verified x86-64 check_mesh_watertight. */
u64 brep_minkowski_verify_shell(BrepCtx *ctx, const BrepShell *sh, BrepMinkowskiReport *rep);

/* ============================================================================
 * 2. Wave 1 — Exact Polyhedral Minkowski Sums & Convex Decomposition
 * ============================================================================ */

/* Exact 3D convex hull of rational / integer points over Q (merges coplanar facets). */
u64 brep_minkowski_make_convex_hull_rat(BrepShell *out, const BrepBigRat (*pts)[3], u32 n_pts);
u64 brep_minkowski_make_convex_hull_i64(BrepShell *out, const i64 (*pts)[3], u32 n_pts);

/* Exact convex polyhedral Minkowski sum P (+) Q = conv{v + w : v in V(P), w in V(Q)}. */
u64 brep_minkowski_sum_convex_poly(BrepShell *out, const BrepShell *shA, const BrepShell *shB);

/* Exact convex decomposition of a (possibly non-convex) polyhedral shell via
 * certified reflex-edge half-space BSP splitting. */
u64 brep_minkowski_decompose_convex(BrepCtx *ctx, const BrepShell *sh,
                                    BrepShell **parts_out, u32 *n_parts_out);
void brep_minkowski_free_parts(BrepShell *parts, u32 n_parts);

/* Exact general polyhedral Minkowski sum A (+) B for convex or non-convex polyhedra
 * via convex decomposition + certified Boolean union. */
u64 brep_minkowski_sum_poly(BrepCtx *ctx, BrepShell *out,
                            const BrepShell *shA, const BrepShell *shB,
                            BrepMinkowskiReport *rep);

/* ============================================================================
 * 3. Wave 1 — Exact Analytical Sphere-Rounded Primitives & General Dilation A (+) B_r
 * ============================================================================ */

/* Exact rounded box [x0,x1]x[y0,y1]x[z0,z1] (+) B_r (26-face closed 2-manifold in Q:
 * 6 planar rectangles, 12 quarter-cylinders, 8 octant-spheres; chi = 2). */
u64 brep_minkowski_make_rounded_box_rat(BrepShell *out,
                                        BrepBigRat x0, BrepBigRat y0, BrepBigRat z0,
                                        BrepBigRat x1, BrepBigRat y1, BrepBigRat z1,
                                        BrepBigRat r);
u64 brep_minkowski_make_rounded_box_i64(BrepShell *out,
                                        i64 x0, i64 y0, i64 z0,
                                        i64 x1, i64 y1, i64 z1,
                                        i64 r_num, i64 r_den);

/* Exact 3D capsule [p0, p1] (+) B_r (12-face closed 2-manifold for ANY rational 3D segment,
 * automatically choosing minimal Q / Q(sqrt(d)) / Q(sqrt(d1)+sqrt(d2)) exact frame!). */
u64 brep_minkowski_make_capsule_rat(BrepShell *out,
                                    const BrepBigRat p0[3], const BrepBigRat p1[3],
                                    BrepBigRat r);
u64 brep_minkowski_make_capsule_i64(BrepShell *out,
                                    const i64 p0[3], const i64 p1[3],
                                    i64 r_num, i64 r_den);

/* Exact rounded convex Z-extruded polygon prism Q x [z0, z1] (+) B_r
 * (exact normal fields in Q, Q(sqrt(d)), or Q(sqrt(d1)+sqrt(d2)), zero SSI!). */
u64 brep_minkowski_make_rounded_prism_z_rat(BrepShell *out,
                                            const BrepBigRat *xs, const BrepBigRat *ys,
                                            u32 n_verts, BrepBigRat z0, BrepBigRat z1,
                                            BrepBigRat r);
u64 brep_minkowski_make_rounded_prism_z_i64(BrepShell *out,
                                            const i64 *xs, const i64 *ys,
                                            u32 n_verts, i64 z0, i64 z1,
                                            i64 r_num, i64 r_den);

/* Exact rounded Z-cylinder C(cx, cy, [z0, z1], R) (+) B_r with exact toroidal rim blends!
 * (14-face closed 2-manifold in Q: 2 disks, 4 cylinder quadrants, 8 quarter-torus blends). */
u64 brep_minkowski_make_rounded_cyl_z_rat(BrepShell *out,
                                          BrepBigRat cx, BrepBigRat cy,
                                          BrepBigRat z0, BrepBigRat z1,
                                          BrepBigRat R, BrepBigRat r);
u64 brep_minkowski_make_rounded_cyl_z_i64(BrepShell *out,
                                          i64 cx, i64 cy, i64 z0, i64 z1,
                                          i64 R, i64 r_num, i64 r_den);

/* Exact general sphere dilation A (+) B_r for convex/non-convex polyhedra, boxes,
 * prisms, cylinders, spheres, and tori (non-convex via convex decomposition + certified union). */
u64 brep_minkowski_dilate_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                              BrepBigRat r, BrepMinkowskiReport *rep);
u64 brep_minkowski_dilate_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                              i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* ============================================================================
 * 4. Wave 2 — Exact Erosion, Opening, Closing, Shelling & Ball-Mill Sweeps
 * ============================================================================ */

/* Exact Minkowski erosion A (-) B_r = A \ ((U \ A) (+) B_r) via exact duality & certified Booleans
 * (with direct exact fast paths for convex boxes, convex prisms, cylinders, spheres, and rounded boxes). */
u64 brep_minkowski_erode_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat r, BrepMinkowskiReport *rep);
u64 brep_minkowski_erode_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* Morphological opening / outer-preserving convex rounding:
 * - Exact (A (-) B_r) (+) B_r on convex boxes, Z-cylinders, spheres, and convex prisms.
 * - On non-convex rectilinear polyhedra, computes the certified maximal-box cover opening
 *   union_i Open(P_i^max, r) <= (A (-) B_r) (+) B_r (avoids OCCT-invalid degenerate
 *   horn-torus pinches at re-entrant top/bottom vertices); fails closed with
 *   BREP_ERR_UNSUPPORTED on non-rectilinear non-convex polyhedra. */
u64 brep_minkowski_open_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                            BrepBigRat r, BrepMinkowskiReport *rep);
u64 brep_minkowski_open_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                            i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* Exact morphological closing (A (+) B_r) (-) B_r = B_outer \ union_i Open(N_i^ext, r):
 * constant-radius concave filleting of re-entrant edges & 3D corners on convex solids
 * (identity) and polyhedra with single or disjoint convex axis-box notches (L-brackets,
 * U-channels, 3D corner pockets, blind pockets). Fails closed with BREP_ERR_UNSUPPORTED
 * if any connected notch component is non-convex (would require internal BSP seams). */
u64 brep_minkowski_close_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat r, BrepMinkowskiReport *rep);
u64 brep_minkowski_close_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* Combined outer-envelope convex rounding Open(B_outer, r_round) + concave re-entrant
 * notch filleting Open(N_i^ext, r_fillet) (notch-lip boundary edges remain crisp; same
 * convex-notch fail-closed contract as brep_minkowski_close_rat). */
u64 brep_minkowski_round_and_fillet_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                        BrepBigRat r_round, BrepBigRat r_fillet,
                                        BrepMinkowskiReport *rep);

/* Exact thin-wall shelling A \ (A (-) B_t) with uniform wall thickness t > 0
 * and optional open face (closed hollow cavity when open_face == BREP_MINK_SHELL_CLOSED).
 * Fails closed with BREP_ERR_DEGENERATE when t >= half-thickness (closed axes) or
 * t >= full-thickness (open axis). On any non-BREP_OK return, *out is freed and zeroed. */
u64 brep_minkowski_shell_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat wall_t, BrepMinkShellOpenFace open_face,
                             BrepMinkowskiReport *rep);
u64 brep_minkowski_shell_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 t_num, i64 t_den, BrepMinkShellOpenFace open_face,
                             BrepMinkowskiReport *rep);

/* Exact thin-wall hollow shell with a pierced cylindrical access port along +Z. */
u64 brep_minkowski_shell_pierced_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                     BrepBigRat wall_t,
                                     BrepBigRat port_cx, BrepBigRat port_cy,
                                     BrepBigRat port_r,
                                     BrepMinkowskiReport *rep);

/* Exact ball-mill polyline sweep union_k ([pts[k], pts[k+1]] (+) B_r). */
u64 brep_minkowski_polyline_sweep_rat(BrepCtx *ctx, BrepShell *out,
                                      const BrepBigRat (*pts)[3], u32 n_pts,
                                      BrepBigRat r, BrepMinkowskiReport *rep);

/* Exact ball-mill swept cut: workpiece \ union_k ([pts[k], pts[k+1]] (+) B_r). */
u64 brep_minkowski_ball_mill_cut_rat(BrepCtx *ctx, BrepShell *out,
                                     const BrepShell *workpiece,
                                     const BrepBigRat (*pts)[3], u32 n_pts,
                                     BrepBigRat r, BrepMinkowskiReport *rep);
u64 brep_minkowski_ball_mill_cut_i64(BrepCtx *ctx, BrepShell *out,
                                     const BrepShell *workpiece,
                                     const i64 (*pts)[3], u32 n_pts,
                                     i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* ============================================================================
 * 5. Wave 2 — OCCT 7.9 / FreeCAD 1.1.3 AP214 Ed.3 & AP242 STEP Exporter
 *    Emits full AP214 Ed.3 / AP242 product/unit/uncertainty context,
 *    ADVANCED_BREP_SHAPE_REPRESENTATION, AIC 514 WR5-compliant BREP_WITH_VOIDS
 *    (ORIENTED_CLOSED_SHELL .F.), and exact LINE / CIRCLE / ELLIPSE / cubic
 *    B_SPLINE_CURVE_WITH_KNOTS + PCURVE edge geometry for BRepCheck+BOPCheck=OK.
 * ============================================================================ */
u64 brep_minkowski_export_step_ap214(const BrepShell *sh, const char *path,
                                     const char *model_name);
u64 brep_minkowski_export_step_ap242(const BrepShell *sh, const char *path,
                                     const char *model_name);

/* ============================================================================
 * 6. Phase 6 Wave P6-4 — Verified NativeBRepMinkowskiProd Polyhedral Producers
 *    Live x86-64 silicon producers (`leanqbe_brep_minkp_*`) with exact Q^3
 *    Cramer polyhedral materialization & watertight topology certification.
 * ============================================================================ */

/* Exact L_inf rectilinear dilation A (+) [-r, r]^3 via verified `produce_dilate_box_bsp` /
 * `produce_dilate_conv_bsp`. */
u64 brep_minkowski_dilate_linf_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                   i64 r_num, i64 r_den, BrepMinkowskiReport *rep);

/* Exact L_inf (metric_kind=0) or L_1 octahedron (metric_kind=1) convex polyhedral erosion
 * A (-) B_r via verified `produce_erode_bsp`. */
u64 brep_minkowski_erode_linf_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                  i64 r_num, i64 r_den, u64 metric_kind,
                                  BrepMinkowskiReport *rep);

/* Exact integer-bevel polyhedral edge & corner chamfer of box [x0,x1]x[y0,y1]x[z0,z1]
 * via verified `make_edge_chamfer_plane`, `make_corner_chamfer_plane`, & `produce_chamfer_bsp`. */
u64 brep_minkowski_chamfer_box_i64(BrepCtx *ctx, BrepShell *out,
                                   i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1,
                                   u32 edge_mask, u32 corner_mask,
                                   i64 s1, i64 s2, i64 setback,
                                   BrepMinkowskiReport *rep);

/* Apply arbitrary exact integer chamfer bevel half-spaces to any convex rational polyhedron
 * via verified `produce_chamfer_bsp`. */
u64 brep_minkowski_chamfer_poly(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                const BrepMinkPlane *chamfer_planes, u64 n_chamfer,
                                BrepMinkowskiReport *rep);

/* Exact thin-wall polyhedral shelling A \ (A (-) _mask B_t) via verified `produce_shell_bsp`,
 * `produce_erode_bsp`, and `check_shell_cavity_sep`. */
u64 brep_minkowski_shell_verified_poly_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                           i64 wall_num, i64 wall_den, u64 metric_kind,
                                           u64 open_mask, BrepMinkowskiReport *rep);

#ifdef __cplusplus
}
#endif

#endif /* BREP_MINKOWSKI_H */
