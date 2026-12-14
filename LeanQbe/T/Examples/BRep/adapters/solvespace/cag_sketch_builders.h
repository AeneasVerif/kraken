// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Drop-in SolveSpace Analytic Sketch-to-BrepShell Builders:
//   1. General Circular-Arc + Hole Extrusion (CagMakeExtrudeFromLoopSetEx)
//   2. Exact 360-deg Lathe & Partial Revolve (CagMakeLatheFromLoopSet)
//   3. Exact Rigid Transforms & Step-and-Repeat Booleans
//      (CagTransformTranslate, CagTransformRotate, CagTransformRigid,
//       CagStepAndRepeatUnion, CagStepAndRepeatDiff)

#ifndef SOLVESPACE_CAG_SKETCH_BUILDERS_H
#define SOLVESPACE_CAG_SKETCH_BUILDERS_H

#include "cag_bridge.h"

#include <cstdint>
#include <functional>
#include <vector>

namespace SolveSpace {

// Configuration for one-shot continued-fraction float->rational snap at sketch ingest.
// Applied strictly once on float inputs to avoid 200-bit denominator blowup while
// preserving exact integer / clean rational coordinates and exact standard angles.
struct CagSnapConfig {
    double  coord_tol   = 1e-9;    // coordinate snap tolerance (0.0 => exact IEEE-754)
    int64_t max_den     = 1000000; // maximum denominator for continued-fraction convergents
    double  angle_tol   = 1e-9;    // snap tolerance for exact multiples of 15 deg in Q(theta)
    double  planar_tol  = 1e-5;    // coplanarity / circularity tolerance for SolveSpace floats
};

// Per-face provenance role so SolveSpace Group::GenerateShellAndMesh can attach
// REMAP_TOP / REMAP_BOTTOM / REMAP_LINE_TO_FACE / REMAP_LATHE_START / REMAP_LATHE_END
// face picking metadata without geometric guessing.
enum class CagFaceRole : uint32_t {
    UNKNOWN        = 0,
    EXTRUDE_BOTTOM = 1, // maps to Group::REMAP_BOTTOM
    EXTRUDE_TOP    = 2, // maps to Group::REMAP_TOP
    EXTRUDE_SIDE   = 3, // maps to Group::REMAP_LINE_TO_FACE (via src_entity)
    LATHE_SIDE     = 4, // maps to Group::REMAP_LINE_TO_FACE (via src_entity)
    REVOLVE_START  = 5, // maps to Group::REMAP_LATHE_START
    REVOLVE_END    = 6  // maps to Group::REMAP_LATHE_END
};

struct CagFaceMeta {
    uint32_t    face_idx   = 0;   // index into out->sh.faces[]
    CagFaceRole role       = CagFaceRole::UNKNOWN;
    uint32_t    src_entity = 0;   // SBezier::entity (0 for caps)
    int32_t     src_auxA   = 0;   // SBezier::auxA (style / loop group)
    int32_t     src_loop   = -1;  // loop index in SBezierLoopSet::l (-1 for caps)
    int32_t     src_curve  = -1;  // curve index in SBezierLoop::l (-1 for caps)
};

using CagFaceTagCallback = std::function<void(const CagFaceMeta &)>;

// Bounded-denominator continued-fraction rational snap (applied once at float->exact ingest).
void CagSnapDoubleToRat(BrepBigRat *out, double x, const CagSnapConfig &cfg = {});

// Snap an angle in radians to exact (cos, sin) in the smallest canonical field Q(theta)
// for multiples of 15 deg (Q, Q(sqrt2), Q(sqrt3), Q(sqrt2+sqrt3)), or exact Cayley rational in Q.
BrepNfKind CagSnapAngleTrig(double angle_rad, BrepNfElem *cos_out, BrepNfElem *sin_out,
                            const CagSnapConfig &cfg = {});

// 1. General Circular-Arc Extrusion:
//    Extrudes an arbitrary closed planar SBezierLoopSet containing line segments,
//    full circles, general degree-2 rational circular arcs, and inner hole loops
//    from translation t0 to t1 into an exact watertight BrepShell (planar caps +
//    exact stereographic (1,1,2) cylindrical side walls).
bool CagMakeExtrudeFromLoopSetEx(const SBezierLoopSet *sbls,
                                 Vector t0, Vector t1,
                                 CagShell *out,
                                 const CagSnapConfig &cfg = {},
                                 std::vector<CagFaceMeta> *face_meta_out = nullptr,
                                 const CagFaceTagCallback &tag_cb = nullptr);

// 2. Exact 360-deg Lathe & Partial Revolve:
//    Revolves a closed SBezierLoopSet (lines parallel/perpendicular/slanted/skew to axis
//    and on-axis / off-axis circular arcs, with optional inner holes) around (pt, axis).
//    - Full 360-deg lathe: |angle_end_rad - angle_start_rad| >= 2*PI - 1e-7 (default 0..2*PI).
//    - Partial revolve: exact planar start/end caps + exact quadric/torus revolved patches.
bool CagMakeLatheFromLoopSet(const SBezierLoopSet *sbls,
                             Vector pt, Vector axis,
                             CagShell *out,
                             double angle_start_rad = 0.0,
                             double angle_end_rad   = 2.0 * PI,
                             const CagSnapConfig &cfg = {},
                             std::vector<CagFaceMeta> *face_meta_out = nullptr,
                             const CagFaceTagCallback &tag_cb = nullptr);

// 3. Exact Rigid Transformations (TRANSLATE, ROTATE, LINKED):
bool CagTransformTranslate(const CagShell &in, Vector delta, CagShell *out,
                           const CagSnapConfig &cfg = {});

bool CagTransformRotate(const CagShell &in, Vector center, Vector axis,
                        double angle_rad, CagShell *out,
                        const CagSnapConfig &cfg = {});

bool CagTransformRigid(const CagShell &in, Vector translation, Quaternion q,
                       CagShell *out, const CagSnapConfig &cfg = {});

// Convenience value-returning wrappers (sets out.initialized = false on failure):
CagShell CagTransformTranslate(const CagShell &in, Vector delta, const CagSnapConfig &cfg = {});
CagShell CagTransformRotate(const CagShell &in, Vector center, Vector axis,
                            double angle_rad, const CagSnapConfig &cfg = {});
CagShell CagTransformRigid(const CagShell &in, Vector translation, Quaternion q,
                           const CagSnapConfig &cfg = {});

// Step-and-Repeat pattern specification (mirrors SolveSpace Group::Type::TRANSLATE / ROTATE):
struct CagStepRepeatSpec {
    bool   is_rotate      = false; // false => TRANSLATE, true => ROTATE
    int    count          = 1;     // total copies n >= 1
    bool   one_sided      = true;  // true: 0,1,..,n-1; false: symmetric centered
    bool   skip_first     = false; // skip copy index 0 (when one_sided)
    Vector delta          = {0, 0, 0}; // step translation (if !is_rotate)
    Vector center         = {0, 0, 0}; // rotation center (if is_rotate)
    Vector axis           = {0, 0, 1}; // rotation axis (if is_rotate)
    double step_angle_rad = 0.0;       // step angle in radians (if is_rotate)
};

// Summary of live 5-part verified x86-64 brep_cert_check across all Boolean steps.
struct CagStepRepeatStats {
    uint32_t n_instances       = 0;
    uint32_t n_booleans        = 0;
    uint32_t n_certs_passed    = 0;
    bool     all_certs_ok      = false;
    uint64_t verified_x64_calls = 0;
    BrepX64CallStats x64_stats = {};
};

// Build all transformed instances for a linear or polar Step-and-Repeat pattern.
bool CagBuildStepAndRepeatInstances(const CagShell &proto,
                                    const CagStepRepeatSpec &spec,
                                    std::vector<CagShell> *instances_out,
                                    const CagSnapConfig &cfg = {});

// Compose instances via UNION (with optional base shell) and certify every Boolean
// live via brep_cert_check!
bool CagStepAndRepeatUnion(BrepCtx *ctx,
                           const CagShell *base_opt,
                           const std::vector<CagShell> &instances,
                           CagShell *out,
                           CagStepRepeatStats *stats_out = nullptr);

bool CagStepAndRepeatUnion(BrepCtx *ctx,
                           const CagShell *base_opt,
                           const CagShell &proto,
                           const CagStepRepeatSpec &spec,
                           CagShell *out,
                           CagStepRepeatStats *stats_out = nullptr,
                           const CagSnapConfig &cfg = {});

// Subtract step-and-repeat tool instances from target via brep_boolean_exec + brep_cert_check!
bool CagStepAndRepeatDiff(BrepCtx *ctx,
                          const CagShell &target,
                          const std::vector<CagShell> &tool_instances,
                          CagShell *out,
                          CagStepRepeatStats *stats_out = nullptr);

bool CagStepAndRepeatDiff(BrepCtx *ctx,
                          const CagShell &target,
                          const CagShell &tool_proto,
                          const CagStepRepeatSpec &spec,
                          CagShell *out,
                          CagStepRepeatStats *stats_out = nullptr,
                          const CagSnapConfig &cfg = {});

// Validate a standalone constructed BrepShell (surface certification, twin manifoldness,
// live verified x86-64 check_sheet_topo via self-union / topology audit, and watertightness).
bool CagCertifySingleShell(BrepCtx *ctx, const BrepShell *sh,
                           BrepCertReport *cert_rep_out = nullptr,
                           bool *x64_watertight_out = nullptr,
                           double *signed_vol_out = nullptr);

} // namespace SolveSpace

#endif // SOLVESPACE_CAG_SKETCH_BUILDERS_H
