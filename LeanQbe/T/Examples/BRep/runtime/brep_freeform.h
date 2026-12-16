/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Pure-C11, Zero-OCCT Freeform & Feature Solid-Modeling Runtime (`brep_freeform`):
 *   1. GroupChamfer  — `brep_chamfer_edges`: symmetric & asymmetric planar edge
 *                      chamfers (single edge, connected chains, convex/concave,
 *                      exact 3-edge corner bevel triangle) -> certified BrepShell.
 *   2. GroupFillet   — `brep_fillet_edges`, `brep_fillet_nonconvex_notch` (M14d),
 *                      `brep_fillet_r01_setback_box` (R01 bicubic G^1 vertex blend),
 *                      `brep_fillet_variable_canal_box` (linear-law rolling-ball).
 *   3. GroupPipe     — `brep_pipe_sweep_mitered` (planar & non-planar peaked-roof
 *                      3D polyline mitered sweeps -> certified BrepShell) and
 *                      `brep_pipe_sweep_cubic_rail` (3D cubic-rail Bishop RMF
 *                      SO(3, Q) rational Bezier sweep -> BrepFreeformSolid).
 *   4. GroupLoft     — `brep_loft_profiles_shell` (multi-section ruled/polygonal
 *                      loft -> certified BrepShell) and `brep_loft_profiles_smooth`
 *                      (multi-section natural C^2 / Hermite rational Bezier loft
 *                      including R04 square->octagon->exact-circle -> BrepFreeformSolid).
 *   5. EntityBezier2D— `brep_extrude_bezier2d_freeform` (exact deg-(3,1) rational
 *                      Bezier + Arc + Line extrusion -> BrepFreeformSolid) and
 *                      `brep_extrude_bezier2d_shell` (Boolean-ready BrepShell).
 *
 * Trust boundary: untrusted C11 geometric producer verified fail-closed by live
 * kernel-verified LeanQbe x86-64 checkers (`brep_cert_check`,
 * `leanqbe_brep_check_sheet_topo`, `brep_x64_verify_mesh_out_watertight`, and
 * `leanqbe_brep_bezier_*` when compiled with `-DBREP_LINK_VERIFIED_X64_CERTS`).
 */
#ifndef BREP_FREEFORM_H
#define BREP_FREEFORM_H

#include "brep_exact_core.h"
#include "brep_minkowski.h"
#include "brep_profiles.h"
#include "brep_superpowers_certs_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Shared Profile, Workplane, Edge-Selection & Verification Report Types
 * ============================================================================ */

typedef enum {
    BREP_FF_SEG_LINE     = 1,
    BREP_FF_SEG_ARC      = 2,
    BREP_FF_SEG_BEZIER2D = 3
} BrepFfSegKind;

typedef struct {
    BrepFfSegKind kind;
    double        p0[2];       /* Start point in 2D workplane coords */
    double        p1[2];       /* End point in 2D workplane coords */
    /* Used when kind == BREP_FF_SEG_ARC: */
    double        center[2];
    bool          ccw;
    /* Used when kind == BREP_FF_SEG_BEZIER2D (cubic Bezier P0, C1, C2, P1): */
    double        c1[2];
    double        c2[2];
    u64           face_entity; /* Optional host CAD entity provenance tag */
} BrepFfSeg2D;

typedef struct {
    bool               is_hole;
    bool               is_circle;        /* true -> full circle (circle_center, circle_radius) */
    double             circle_center[2];
    double             circle_radius;
    u64                circle_face_entity;
    u32                n_segs;           /* used when !is_circle */
    const BrepFfSeg2D *segs;
} BrepFfLoop2D;

typedef struct {
    double origin[3];
    double u_vec[3];
    double v_vec[3];
    double normal[3];
} BrepFfWorkplane;

void brep_ff_workplane_xy(BrepFfWorkplane *wp, double z);
void brep_ff_workplane_init(BrepFfWorkplane *wp,
                            const double origin[3],
                            const double u_vec[3],
                            const double v_vec[3]);

typedef struct {
    bool   by_curve_id;   /* true -> match geom_curve_id; false -> match 3D endpoints (p0, p1) */
    u32    geom_curve_id;
    double p0[3];
    double p1[3];
    double tol;           /* endpoint match tolerance (<= 0 -> default 1e-3) */
} BrepFfEdgeSel;

typedef struct {
    u64    status;
    bool   topo_ok;
    bool   mesh_watertight_ok;
    bool   bezier_cert_ok;
    u32    n_faces;
    u32    n_sheets;
    i32    euler_chi;
    u32    n_cert_passed;
    u32    n_bezier_checks;
    double volume;
    char   detail[256];
} BrepFfReport;

/* ============================================================================
 * 2. Exact Rational Bezier / NURBS B-Rep Container (`BrepFreeformSolid`)
 *    Pure-C11 exact rational tensor-product patches (deg <= 3x3 over Q(theta)),
 *    canonical GeomVert / GeomCurve sharing, watertight triangulation, live
 *    verified x86-64 topology + Bezier certification, and AP214 STEP export.
 * ============================================================================ */

typedef enum {
    BREP_FF_PATCH_PLANAR = 1,
    BREP_FF_PATCH_BEZIER = 2
} BrepFfPatchKind;

typedef struct {
    int        deg;        /* 1, 2, or 3 */
    bool       is_rational;
    BrepVec3Nf ctrl[4];
    BrepBigRat w[4];
} BrepFfRatCurve3;

typedef struct {
    BrepFfPatchKind kind;
    int             deg_u;
    int             deg_v;
    bool            is_rational;
    /* PLANAR frame (origin, e1, e2, axis = outward normal): */
    BrepVec3Nf      origin, e1, e2, axis;
    /* BEZIER control net (0..deg_u, 0..deg_v) & homogeneous weights: */
    BrepVec3Nf      ctrl[4][4];
    BrepBigRat      w[4][4];
} BrepFfPatch;

typedef struct {
    BrepVec3Nf exact;
    double     x, y, z;
} BrepFfVert;

typedef struct {
    u32             v0, v1;
    bool            has_exact_curve;
    BrepFfRatCurve3 exact_curve;
    u32             n_pts;
    double         *pts_xyz; /* 3 * n_pts doubles, pts[0] == v0, pts[n-1] == v1 */
} BrepFfCurve;

typedef struct {
    bool  is_hole;
    u32   n_curves;
    u32  *curve_ids;
    bool *reversed;
} BrepFfFaceLoop;

typedef struct {
    u32             patch_id;
    i32             orient;
    u32             sheet_id;
    u32             n_loops;
    BrepFfFaceLoop *loops;
    u32             n_tris;
    u32             cap_tris;
    BrepTri        *tris;
} BrepFfFace;

typedef struct {
    BrepNumField  nf;
    u32           n_patches, cap_patches;
    BrepFfPatch  *patches;
    u32           n_verts, cap_verts;
    BrepFfVert   *verts;
    u32           n_curves, cap_curves;
    BrepFfCurve  *curves;
    u32           n_faces, cap_faces;
    BrepFfFace   *faces;
} BrepFreeformSolid;

void brep_freeform_solid_init(BrepFreeformSolid *sol, BrepNfKind nf_kind);
void brep_freeform_solid_free(BrepFreeformSolid *sol);

/* Live verified x86-64 verification (check_sheet_topo + verify_mesh_out_watertight
 * + leanqbe_brep_bezier_check_ctrl_net_box / de_casteljau_mid / c1_join!). */
u64  brep_freeform_solid_verify_x64(BrepCtx *ctx, const BrepFreeformSolid *sol, BrepFfReport *rep);
u64  brep_freeform_solid_export_mesh(const BrepFreeformSolid *sol, BrepMeshOut *mesh_out);
u64  brep_freeform_solid_export_step_ap214(const BrepFreeformSolid *sol,
                                           const char *path,
                                           const char *model_name);
u64  brep_freeform_solid_export_step_ap242(const BrepFreeformSolid *sol,
                                           const char *path,
                                           const char *model_name);

/* ============================================================================
 * 3. Op 1: `GroupChamfer` — Exact Planar Edge & 3-Edge Corner Chamfering
 * ============================================================================ */

/* Constant (d1 == d2) or asymmetric (d1 != d2) exact planar chamfering of selected
 * sharp edges on a polyhedral/prismatic BrepShell (supports single edges, connected
 * edge chains, concave/reflex edges, and 3-edge convex corners with exact planar
 * corner bevel triangle!). Fails closed on invalid/excessive distances. */
u64 brep_chamfer_edges(BrepCtx *ctx,
                       BrepShell *out,
                       const BrepShell *src,
                       const BrepFfEdgeSel *edges,
                       u32 n_edges,
                       double d1,
                       double d2,
                       BrepFfReport *rep);

/* ============================================================================
 * 4. Op 2: `GroupFillet` — Rolling-Ball Edge, Connected-Notch, & R01 Vertex Fillets
 * ============================================================================ */

/* Exact rolling-ball constant-radius fillet on selected sharp edges of a BrepShell
 * (single convex/concave edge, parallel/adjacent edge chains, closed face-edge loop,
 * and 3-edge orthogonal convex corner with exact spherical octant corner blend!). */
u64 brep_fillet_edges(BrepCtx *ctx,
                      BrepShell *out,
                      const BrepShell *src,
                      const BrepFfEdgeSel *edges,
                      u32 n_edges,
                      double radius,
                      BrepFfReport *rep);

/* Production C11 Track-6 non-convex connected rectilinear notch exact concave fillet
 * (M14d stepped staircase, 3D L+T multi-elevation pockets, etc.) -> BrepShell. */
u64 brep_fillet_nonconvex_notch(BrepCtx *ctx,
                                BrepShell *out,
                                const BrepShell *src,
                                double radius,
                                BrepFfReport *rep);

/* Production C11 Track-6 R01 unequal-radius 3-edge setback bicubic (3,3) vertex
 * blend at the max corner of [box_min, box_max] (rx, ry, rz > 0, setback > max(r)):
 * exact G^1 tangency along all 3 planar box boundaries, all 3 unequal-radius
 * cylindrical fillet boundaries, and at central vertex P_c; C^0 watertight across
 * the 6 interior radial sector spokes. */
u64 brep_fillet_r01_setback_box(BrepCtx *ctx,
                                BrepFreeformSolid *out,
                                const double box_min[3],
                                const double box_max[3],
                                double rx,
                                double ry,
                                double rz,
                                double setback,
                                BrepFfReport *rep);

/* Production C11 Track-6 selective variable-radius linear-law rolling-ball canal
 * fillet (r0 -> r1 on NE edge, r_const_opp on NW edge, other 10 edges sharp). */
u64 brep_fillet_variable_canal_box(BrepCtx *ctx,
                                   BrepFreeformSolid *out,
                                   const double box_min[3],
                                   const double box_max[3],
                                   double r0,
                                   double r1,
                                   double r_const_opp,
                                   BrepFfReport *rep);

/* ============================================================================
 * 5. Op 3: `GroupPipe` — Mitered 3D Polyline & Cubic-Rail Bishop Sweeps
 * ============================================================================ */

typedef struct {
    u32            n_pts;        /* >= 2 */
    const double (*pts)[3];      /* 3D polyline stations */
    bool           closed;       /* true -> closed mitered pipe loop */
    bool           has_up_hint;  /* optional fixed up-axis (e.g. (0,0,1) for peaked roof!) */
    double         up_hint[3];
    u32            circle_segs;  /* polygonization segments if profile is circular (default 16) */
} BrepPipeMiterSpec;

/* (a) Exact rational ray-plane mitered sweep along an arbitrary planar or non-planar
 *     3D polyline (including peaked-roof / gable profiles matching Dune 3D GroupPipe)
 *     -> certified watertight BrepShell (pure Q, zero foldback fail-closed guard!). */
u64 brep_pipe_sweep_mitered(BrepCtx *ctx,
                            BrepShell *out,
                            const BrepFfLoop2D *profile,
                            const BrepPipeMiterSpec *path,
                            BrepFfReport *rep);

/* (b) Smooth non-planar 3D cubic-Bezier-rail sweep with Bishop (rotation-minimizing)
 *     exact rational SO(3, Q) station frames and C^1 rational Bezier patches ->
 *     BrepFreeformSolid verified live by leanqbe_brep_bezier_* & check_sheet_topo! */
u64 brep_pipe_sweep_cubic_rail(BrepCtx *ctx,
                               BrepFreeformSolid *out,
                               const double rail_ctrl[4][3],
                               const BrepFfLoop2D *profile,
                               u32 n_stations,
                               BrepFfReport *rep);

/* ============================================================================
 * 6. Op 4: `GroupLoft` — Multi-Section Ruled (BrepShell) & Smooth C^2 (Freeform)
 * ============================================================================ */

typedef struct {
    BrepFfWorkplane wp;
    BrepFfLoop2D    profile;
} BrepLoftSection;

/* (a) Multi-section ruled / polygonal loft across distinct 3D workplanes ->
 *     certified watertight BrepShell (Boolean-ready!). */
u64 brep_loft_profiles_shell(BrepCtx *ctx,
                             BrepShell *out,
                             const BrepLoftSection *sections,
                             u32 n_sections,
                             u32 circle_segs,
                             BrepFfReport *rep);

/* (b) Multi-section smooth natural C^2 / Hermite rational Bezier skin loft across
 *     distinct 3D workplanes (polygonal, arc, & exact rational circle profiles,
 *     generalizing Track-6 R04 square->octagon->circle) -> BrepFreeformSolid! */
u64 brep_loft_profiles_smooth(BrepCtx *ctx,
                              BrepFreeformSolid *out,
                              const BrepLoftSection *sections,
                              u32 n_sections,
                              BrepFfReport *rep);

/* ============================================================================
 * 7. Op 5: `EntityBezier2D` — Mixed Line + Arc + Cubic-Bezier2D Extrusion
 * ============================================================================ */

/* (a) Exact rational cubic-Bezier + Arc + Line multi-loop extrusion -> BrepFreeformSolid
 *     (exact deg-(3,1) cubic Bezier walls, deg-(2,1) rational arc walls, planar caps). */
u64 brep_extrude_bezier2d_freeform(BrepCtx *ctx,
                                   BrepFreeformSolid *out,
                                   const BrepFfWorkplane *wp,
                                   const double tbot[3],
                                   const double ttop[3],
                                   const BrepFfLoop2D *loops,
                                   u32 n_loops,
                                   BrepFfReport *rep);

/* (b) Exact native BrepShell extrusion of mixed Line + Arc + Bezier2D multi-loop
 *     profile (exact LINE & Cayley ARC + de Casteljau Bezier chordal conversion
 *     via brep_make_extrude_profile_rat -> immediately Boolean-cuttable!). */
u64 brep_extrude_bezier2d_shell(BrepCtx *ctx,
                                BrepShell *out,
                                const BrepFfWorkplane *wp,
                                const double tbot[3],
                                const double ttop[3],
                                const BrepFfLoop2D *loops,
                                u32 n_loops,
                                u32 bezier_subdivs,
                                BrepFfReport *rep);

#ifdef __cplusplus
}
#endif

#endif /* BREP_FREEFORM_H */
