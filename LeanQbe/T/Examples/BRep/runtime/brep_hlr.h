/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Native Analytical 2D Hidden-Line Removal (HLR) & Silhouette / Occluding-Contour
 * Projector over `brep_exact_core` (`BrepShell`).
 *
 * Pure C11, zero OpenCASCADE dependencies. Drop-in replacement for OCCT
 * `HLRBRep_Algo` in Dune 3D (`SolidModel::export_projections`):
 *   - Extracts real B-Rep topological edges (sharp creases + optional smooth seams)
 *     and projects lines -> BREP_HLR_LINE, circles -> exact BREP_HLR_ARC /
 *     BREP_HLR_ELLIPSE (or edge-on BREP_HLR_LINE), and general SSI curves ->
 *     BREP_HLR_POLYLINE with zero triangulation mesh-edge artifacts.
 *   - Computes exact analytical silhouette / occluding-contour loci (n(u,v) . N = 0)
 *     for CYLINDER, CONE, SPHERE, TORUS (axial, equatorial, and oblique explicit
 *     psi(phi) branches), and HYPERBOLOID, clipped directly against each face's
 *     exact UV trim loops (immune to OCCT's ElCLib::AdjustPeriodic +2*pi wrap bug
 *     on T60-T62 periodic slivers).
 *   - Splits projected curves at exact 2D curve-curve intersections, classifies each
 *     elementary sub-segment via analytical 3D ray-surface occlusion + exact UV
 *     containment, merges contiguous same-visibility segments, deduplicates
 *     coincident edges (preferring VISIBLE over HIDDEN), and supports exact
 *     Green's-theorem 2D projected silhouette area and SVG export.
 */
#ifndef BREP_HLR_H
#define BREP_HLR_H

#include "brep_exact_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Orthographic Projection Frame & Options
 * ============================================================================ */

typedef struct {
    double origin[3];            /* World origin O of the 2D projection plane */
    double axis_u[3];            /* Unit screen-right axis U */
    double axis_v[3];            /* Unit screen-up axis V */
    double view_dir[3];          /* Unit view direction N = U x V (pointing toward camera) */
    bool   include_hidden;       /* Emit HIDDEN sub-segments in addition to VISIBLE */
    bool   include_outlines;     /* Emit analytical silhouette / occluding contours */
    bool   include_smooth_edges; /* Emit smooth tangent/seam edges (default false) */
    double crease_cos_tol;       /* Sharp crease if n_L . n_R < crease_cos_tol (default 0.9995) */
    u32    curve_subdivs;        /* Polyline sampling count for oblique torus/SSI curves (default 48) */
} BrepHlrProj;

/* Initialize explicit orthonormal projection frame (normalizes & re-orthogonalizes). */
void brep_hlr_proj_init(BrepHlrProj *proj,
                        const double origin[3],
                        const double axis_u[3],
                        const double axis_v[3],
                        const double view_dir[3]);

/* Initialize canonical right-handed frame (U, V, N) from view direction (matches gp_Ax2). */
void brep_hlr_proj_from_dir(BrepHlrProj *proj,
                            const double origin[3],
                            const double view_dir[3]);

/* Initialize right-handed frame from unit quaternion (x, y, z, w) (Dune 3D glm::dquat fit). */
void brep_hlr_proj_from_quat(BrepHlrProj *proj,
                             const double origin[3],
                             const double quat_xyzw[4]);

/* ============================================================================
 * 2. Projected 2D Analytical Curve Primitives & Result Container
 * ============================================================================ */

typedef enum {
    BREP_HLR_LINE     = 1,
    BREP_HLR_ARC      = 2,
    BREP_HLR_ELLIPSE  = 3,
    BREP_HLR_POLYLINE = 4
} BrepHlrCurveKind;

typedef enum {
    BREP_HLR_EDGE_SHARP   = 1,
    BREP_HLR_EDGE_SMOOTH  = 2,
    BREP_HLR_EDGE_OUTLINE = 3
} BrepHlrEdgeClass;

typedef struct {
    BrepHlrCurveKind kind;
    BrepHlrEdgeClass edge_class;
    bool             visible;

    /* Exact 2D screen endpoints (u, v) */
    double           p0[2];
    double           p1[2];

    /* Exact 2D circle / ellipse parameters (for BREP_HLR_ARC and BREP_HLR_ELLIPSE):
     *   q(a) = center + rx*cos(a)*major_dir + ry*sin(a)*minor_dir,
     *   where minor_dir = (-major_dir[1], major_dir[0]), a in [a0, a1] (or [a1, a0]),
     *   with |a1 - a0| strictly <= 2*pi + 1e-12 (never wraps tiny spans by +2*pi). */
    double           center[2];
    double           major_dir[2];
    double           rx;
    double           ry;
    double           a0;
    double           a1;

    /* Sampled 2D polyline (always populated for POLYLINE; optional/on-demand for analytic) */
    u32              n_pts;
    double          *pts_2d; /* 2 * n_pts doubles */
    double          *pts_3d; /* 3 * n_pts doubles */

    /* Provenance */
    u32              shell_idx;
    u32              face_a;
    u32              face_b;
    u32              geom_curve_id;
} BrepHlrCurve2D;

typedef struct {
    u32             n_curves;
    u32             cap_curves;
    BrepHlrCurve2D *curves;

    /* Summary statistics */
    u32             n_visible;
    u32             n_hidden;
    u32             n_outlines;
    u32             n_sharp_edges;
    u32             n_smooth_edges;
    u32             n_splits;
    double          bbox_min[2];
    double          bbox_max[2];
    double          projected_area; /* Exact 2D visible silhouette area (Green's theorem) */
} BrepHlrResult;

void brep_hlr_result_init(BrepHlrResult *res);
void brep_hlr_result_free(BrepHlrResult *res);

/* ============================================================================
 * 3. Projection, Query, Area & SVG Export Entrypoints
 * ============================================================================ */

/* Run full analytical HLR projection over a single BrepShell. */
u64 brep_hlr_project_shell(const BrepShell *sh,
                           const BrepHlrProj *proj,
                           BrepHlrResult *out);

/* Run full analytical HLR projection over an array of BrepShells with inter-body occlusion. */
u64 brep_hlr_project_shells(const BrepShell *const *shells,
                            u32 n_shells,
                            const BrepHlrProj *proj,
                            BrepHlrResult *out);

/* Evaluate any projected 2D curve at normalized parameter t in [0, 1]. */
void brep_hlr_curve_eval_2d(const BrepHlrCurve2D *c, double t, double out_2d[2]);

/* Return exact 2D visible silhouette projected area (computed via exact Green's theorem
 * over the planar arrangement of visible curves, subtracting interior holes). */
double brep_hlr_projected_area(const BrepHlrResult *res);

/* Export projected 2D curves to clean standalone SVG (exact <line>, <path A>, <polyline>). */
u64 brep_hlr_export_svg(const BrepHlrResult *res,
                        const char *path,
                        double stroke_width,
                        bool draw_hidden_dashed);

#ifdef __cplusplus
}
#endif

#endif /* BREP_HLR_H */
