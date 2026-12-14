// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Standalone Exact Rational Builders & Solvers for R06, R07, and R08:
//   - R06 (SS-315): Cubic-Bezier Lathe (deg-(2,3) exact rational patches)
//     differenced against Off-Axis Box (R06a) and Off-Axis Cylinder (R06b)
//   - R07 (SS-1152): Exact Rational 2D Arrangement + Winding Regularizer
//     (NONZERO / EVEN_ODD) with Live x86-64 UvArrange/PointInFace checks
//     + Native BrepShell Extrusion via brep_make_extrude_general_rat
//   - R08a: Coincident Cubic-Bezier Extrude Union (same-normal wall merge
//     AND opposite-normal wall cancellation + coplanar cap merge)
//   - R08b: Hourglass Lathe with r = 0 Pinch Point (native 2-sheet cone
//     BrepShell AND 2-sheet curved degree-(2,3) RatBrep)
//
// Depends ONLY on runtime/brep_exact_core.h and cag_rat_patch.h (zero GPL headers).

#ifndef LEANQBE_SOLVESPACE_CAG_SKETCH_R06_R08_H
#define LEANQBE_SOLVESPACE_CAG_SKETCH_R06_R08_H

#include "brep_exact_core.h"
#include "cag_rat_patch.h"

#include <cstdint>
#include <vector>

namespace CagR06R08 {

// ============================================================================
// R06 (SS-315): Cubic-Bezier Lathe & Off-Axis Box / Cylinder Booleans
// ============================================================================
struct CubicMeridianProfile {
    CagRat::Rat r[4];
    CagRat::Rat z[4];

    double evalR(double v) const;
    double evalZ(double v) const;
    double evalDZ(double v) const;
    double exactFullLatheVolume() const;
};

struct BoxSpec {
    CagRat::Rat x0, y0, z0, x1, y1, z1;
};

struct OffAxisCylSpec {
    CagRat::Rat cx, cy, radius, z0, z1;
};

// Default smooth S-shaped cubic Bezier vase profile:
// (r, z) = (8,0), (12,4), (6,8), (9,12) -> monotonically increasing z, r(v) >= 7.80 everywhere.
CubicMeridianProfile MakeDefaultVaseProfile();

// Pure 360-deg cubic-Bezier lathe (4 exact stereographic (1,1,2) deg-(2,3) patches + bottom/top disks).
bool BuildCubicLathe(const CubicMeridianProfile &prof,
                     CagRat::RatBrep *out,
                     CagRat::CagDiagnostic *diag = nullptr,
                     u32 nu = 16u,
                     u32 nv = 32u);

// R06a: Exact Algebraic SSI & Boolean DIFFERENCE of Cubic-Bezier Lathe minus Off-Axis Box.
bool BuildCubicLatheMinusBox(const CubicMeridianProfile &prof,
                             const BoxSpec &box,
                             CagRat::RatBrep *out,
                             double *analytical_vol_out = nullptr,
                             CagRat::CagDiagnostic *diag = nullptr,
                             u32 nu = 16u,
                             u32 nv = 64u);

// R06b: Exact Algebraic SSI & Boolean DIFFERENCE of Cubic-Bezier Lathe minus Off-Axis Cylinder.
bool BuildCubicLatheMinusCylinder(const CubicMeridianProfile &prof,
                                  const OffAxisCylSpec &cyl,
                                  CagRat::RatBrep *out,
                                  double *analytical_vol_out = nullptr,
                                  CagRat::CagDiagnostic *diag = nullptr,
                                  u32 nu = 16u,
                                  u32 nv = 64u);

// ============================================================================
// R07 (SS-1152): Exact Rational 2D Arrangement, Winding Regularizer & Extrude
// ============================================================================
enum class WindingRule : uint32_t {
    NONZERO  = 0, // TrueType / PostScript non-zero winding rule (w != 0)
    EVEN_ODD = 1  // Parity winding rule ((w & 1) != 0)
};

struct RatPt2 {
    CagRat::Rat x, y;
    RatPt2() = default;
    RatPt2(i64 xn, i64 yn, i64 xd = 1, i64 yd = 1) : x(xn, xd), y(yn, yd) {}
    RatPt2(const CagRat::Rat &ax, const CagRat::Rat &ay) : x(ax), y(ay) {}
};

struct RatContour2D {
    std::vector<RatPt2> pts; // closed polygon: edges pts[i] -> pts[(i+1)%n]
};

struct RegularizedRegion2D {
    std::vector<RatPt2> outer_ccw;              // strictly CCW simple outer polygon
    std::vector<std::vector<RatPt2>> holes_cw;  // strictly CW simple nested holes
    double signedAreaDouble() const;
};

struct Regularize2DResult {
    bool ok = false;
    std::vector<RegularizedRegion2D> regions;
    u32 n_input_segments = 0;
    u32 n_intersections = 0;
    u32 n_arr_verts = 0;
    u32 n_arr_edges = 0;
    u32 n_kept_cells = 0;
    u32 n_merged_collinear = 0;
    bool x64_dcel_twins_ok = false;
    bool x64_nesting_ok = false;
    u64 x64_calls_delta = 0;
    double total_area = 0.0;
    CagRat::CagDiagnostic diag;
};

// Exact rational 2D planar arrangement + winding regularizer (zero float epsilons!).
// Exercises live verified x86-64 orient2d_i128, uv_dcel_check_twins,
// uv_can_merge_collinear, uv_check_face_nesting, and point_in_poly_uv_i128.
bool Regularize2DContoursExact(BrepCtx *ctx,
                               const std::vector<RatContour2D> &contours,
                               WindingRule rule,
                               Regularize2DResult *out);

// Feed regularized exact rational loops directly into native brep_make_extrude_general_rat.
bool ExtrudeRegularized2DToShell(BrepCtx *ctx,
                                 const Regularize2DResult &reg,
                                 const CagRat::Rat &z0,
                                 const CagRat::Rat &z1,
                                 BrepShell *out_shell,
                                 CagRat::CagDiagnostic *diag = nullptr);

// ============================================================================
// R08a: Coincident Cubic-Bezier Extrude Union
// ============================================================================
struct CubicCurve2D {
    RatPt2 p[4];
};

// Closed 2D contour composed of one cubic Bezier curve C(u) plus a polygonal closing chain.
// - If curve_reversed_in_loop == false: CCW loop is C(0)->C(1), then poly_chain[0..k-1] back to C(0).
// - If curve_reversed_in_loop == true:  CCW loop is C(1)->C(0), then poly_chain[0..k-1] back to C(1).
struct CubicExtrudeSpec {
    CubicCurve2D curve;
    std::vector<RatPt2> poly_chain;
    bool curve_reversed_in_loop = false;
    CagRat::Rat z0, z1;
};

struct CoincidentCubicUnionReport {
    bool ok = false;
    bool coincident_detected = false;
    i32  normal_dot = 0; // +1: same-normal wall merge, -1: opposite-normal wall cancellation
    bool x64_coplanar_mergeable_ok = false;
    u32  n_cubic_faces_out = 0;
    u32  n_total_faces_out = 0;
    double expected_volume = 0.0;
    u64  x64_calls_delta = 0;
    CagRat::CagDiagnostic diag;
};

// Exact algebraic coincidence detection for degree-(3,1) cubic-Bezier extruded walls.
bool DetectCubicExtrudeCoincidence(const BrepNumField *nf,
                                   const CagRat::RatPatch &wallA,
                                   const CagRat::RatPatch &wallB,
                                   i32 *normal_dot_out);

// Union two cubic-Bezier extrusions with coincident cubic walls:
//   - R08a-1 (same normal, overlapping/flush z): merges curved wall into 1 seamless deg-(3,1) patch
//   - R08a-2 (opposite normal, side-by-side): cancels both internal curved walls & merges coplanar caps
bool UnionCoincidentCubicExtrudes(BrepCtx *ctx,
                                  const CubicExtrudeSpec &extA,
                                  const CubicExtrudeSpec &extB,
                                  CagRat::RatBrep *out,
                                  CoincidentCubicUnionReport *rep = nullptr,
                                  u32 nu = 32u,
                                  u32 nv = 16u);

// ============================================================================
// R08b: Hourglass Lathe with r = 0 Pinch Point
// ============================================================================
struct HourglassConeReport {
    bool ok = false;
    bool pinch_detected = false;
    u32  n_sheets = 0;
    bool x64_sheets_ok = false;
    bool x64_watertight_ok = false;
    double analytical_volume = 0.0;
    double exact_shell_volume = 0.0;
    double mesh_volume = 0.0;
    CagRat::CagDiagnostic diag;
};

// R08b-1: Native two-layer BrepShell conical hourglass (2 closed 2-manifold sheets meeting at pinch vertex).
bool BuildHourglassConeShell(BrepCtx *ctx,
                             const CagRat::Rat &r_bot,
                             const CagRat::Rat &z_bot,
                             const CagRat::Rat &z_pinch,
                             const CagRat::Rat &r_top,
                             const CagRat::Rat &z_top,
                             BrepShell *out_shell,
                             HourglassConeReport *rep = nullptr);

// R08b-2: Curved cubic-Bezier hourglass (2 strictly 2-manifold closed deg-(2,3) RatBrep sheets sharing pinch pole).
bool BuildHourglassCubicRatBrep(const CubicMeridianProfile &lower_prof,
                                const CubicMeridianProfile &upper_prof,
                                CagRat::RatBrep *out,
                                bool *pinch_detected_out = nullptr,
                                double *analytical_vol_out = nullptr,
                                CagRat::CagDiagnostic *diag = nullptr,
                                u32 nu = 16u,
                                u32 nv = 24u);

// Full OCCT/FreeCAD BRepCheck=OK STEP AP214 exporter for native BrepShell (with full AP214
// PRODUCT/SHAPE_DEFINITION_REPRESENTATION boilerplate and exact analytic CIRCLE/LINE/PLANE/CONE/CYLINDER).
bool ExportBrepShellToStepAP214(const BrepShell *sh, const char *path);

} // namespace CagR06R08

#endif // LEANQBE_SOLVESPACE_CAG_SKETCH_R06_R08_H
