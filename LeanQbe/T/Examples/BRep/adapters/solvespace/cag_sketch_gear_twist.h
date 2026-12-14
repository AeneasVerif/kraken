// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// R05a (SS-550 gear90): Exact Q(sqrt(2)) 8-tooth 45-deg-rotated 2-cubic-Bezier
// involute gear with exact bore & keyway hole and live 5-part BrepShell Boolean
// certification.
// R05b: Exact rational degree-(3,3) Bezier 90-deg helical gear-tooth twist +
// exact bore & keyway cut (exact Cavalieri volume match with R05a).
// R03 (helix.zip): Explicit fail-closed transcendental helix classifier & builder.
//
// Standalone C++17 depending ONLY on runtime/brep_exact_core.h and cag_rat_patch.h.

#ifndef LEANQBE_SOLVESPACE_CAG_SKETCH_GEAR_TWIST_H
#define LEANQBE_SOLVESPACE_CAG_SKETCH_GEAR_TWIST_H

#include "brep_exact_core.h"
#include "cag_rat_patch.h"

#include <cstdint>

namespace CagRat {

// ============================================================================
// 1. Gear & Helical Twist Parameters (R05a / R05b)
// ============================================================================
struct GearParams {
    u32 n_teeth       = 8u;         // Exact Q(sqrt(2)) 8-tooth gear (45-deg sectors)
    Rat r_root        = Rat(6, 1);  // Root circle nominal radius
    Rat r_pitch       = Rat(8, 1);  // Pitch circle nominal radius
    Rat r_tip         = Rat(10, 1); // Tip circle nominal radius
    Rat height        = Rat(10, 1); // Extrusion / twist axial height H > 0
    Rat r_bore        = Rat(3, 1);  // Central bore radius (< r_root)
    Rat keyway_half_w = Rat(1, 1);  // Half keyway width: (3,1) => y=2*sqrt(2) in Q(sqrt(2));
                                    // Pythagorean e.g. (3, 9/5) => y=12/5 in Q
    Rat keyway_depth  = Rat(1, 1);  // Keyway reaches y = r_bore + keyway_depth < r_root
    u32 curve_segs    = 12u;        // Polyline sampling per cubic Bezier / bore arc
    u32 twist_segs    = 16u;        // Axial sampling along v in [0,1] for R05b mesh
};

struct GearBuildReport {
    bool           ok                       = false;
    bool           exact_closure_ok         = false; // tooth[N-1].end == tooth[0].start in Q(sqrt(2))
    bool           c1_flank_continuity_ok   = false; // exact rational C1 join between 2 flank cubics
    bool           radial_monotone_ok       = false; // strictly increasing r(t) along involute flank
    bool           bore_keyway_exact_ok     = false; // exact corner in Q(sqrt(2)) and weights in Q
    bool           bore_corner_pure_q       = false; // true iff bore-keyway corner lies in Q
    u32            n_teeth                  = 0u;
    u32            n_cubic_flank_patches    = 0u;
    u32            n_rational_bore_patches  = 0u;
    double         analytical_outer_area    = 0.0;   // Exact Green's theorem area of 8-tooth profile
    double         analytical_hole_area     = 0.0;   // Exact area of bore U keyway
    double         analytical_volume        = 0.0;   // (outer_area - hole_area) * height
    double         rat_mesh_volume          = 0.0;   // Signed volume of RatBrep watertight mesh
    double         volume_rel_err           = 0.0;   // |rat_mesh_volume - analytical_volume| / analytical_volume
    RatTopoReport  topo_report;

    // Companion BrepShell live exact Boolean + 5-part brep_cert_check telemetry (BREP_NF_SQRT2)
    bool           companion_bool_ran       = false;
    bool           bore_union_cert_ok       = false; // cyl UNION keyway_box == BREP_OK
    bool           gear_diff_cert_ok        = false; // gear_prism - bore_keyway == BREP_OK
    BrepCertReport bore_union_cert{};
    BrepCertReport gear_diff_cert{};
    double         bore_union_volume        = 0.0;
    double         gear_diff_volume         = 0.0;
    u32            gear_diff_sheets         = 0u;
    i32            gear_diff_euler_chi      = 0;
};

// Exact analytical area & volume computation via closed-form Green's theorem on the
// 2-cubic-Bezier involute profile minus the exact circular-bore + keyway region.
bool ComputeGearAnalyticalMetrics(const GearParams &params,
                                  double *outer_area_out,
                                  double *hole_area_out,
                                  double *volume_out,
                                  CagDiagnostic *diag_out = nullptr);

// R05a (SS-550 gear90): Construct exact Q(sqrt(2)) 8-tooth 45-deg-rotated 2-cubic-Bezier
// involute gear extruded to z in [0, height], with exact stereographic bore + planar keyway
// hole, live x86-64 topology/watertight verification, and optional companion BrepShell
// exact UNION + DIFFERENCE 5-part certification over BREP_NF_SQRT2.
bool BuildGear90(BrepCtx *ctx,
                 const GearParams &params,
                 RatBrep *out,
                 GearBuildReport *rep_out = nullptr,
                 CagDiagnostic *diag_out = nullptr,
                 bool run_companion_boolean = true);

// Standalone companion BrepShell Boolean certifier over BREP_NF_SQRT2:
//   1. bore_union = bore_cyl UNION keyway_box  (+ 5-part brep_cert_check)
//   2. gear_diff  = gear_prism_nf - bore_union (+ 5-part brep_cert_check)
// Optionally hands ownership of the certified shells to bore_union_out / gear_diff_out
// (caller must call brep_shell_free on any non-null output shell).
bool CertifyGear90BrepShellBooleans(BrepCtx *ctx,
                                    const GearParams &params,
                                    GearBuildReport *rep_out,
                                    CagDiagnostic *diag_out = nullptr,
                                    BrepShell *bore_union_out = nullptr,
                                    BrepShell *gear_diff_out = nullptr);

// R05b: Construct exact rational degree-(3,3) Bezier 90-deg stereographic helical
// twisted 8-tooth involute gear + exact straight axial bore & keyway cut over BREP_NF_SQRT2.
// By Cavalieri's principle, every horizontal slice is an exact rigid rotation of the
// profile, so exact volume matches R05a identically.
bool BuildHelicalGear90(BrepCtx *ctx,
                        const GearParams &params,
                        RatBrep *out,
                        GearBuildReport *rep_out = nullptr,
                        CagDiagnostic *diag_out = nullptr);

// ============================================================================
// 2. R03 (helix.zip): Explicit Fail-Closed Transcendental Helix Rejection
// ============================================================================
struct HelixSpec {
    double sweep_rad         = 0.0;  // total angular sweep (radians)
    double axial_pitch       = 0.0;  // axial translation over sweep (mm)
    double max_profile_r     = 0.0;  // maximum radial distance of profile from axis
    bool   is_constant_pitch = true; // true for Group::Type::HELIX (z linear in theta)
};

// Returns true iff REJECTED fail-closed (transcendental non-rational constant-pitch helix),
// populating diag_out with:
//   status            = CagStatus::ERR_TRANSCENDENTAL_HELIX
//   code              = "FAIL_CLOSED_TRANSCENDENTAL_HELIX"
//   is_transcendental = true
// Returns false (not rejected as transcendental) ONLY for:
//   - |axial_pitch| <= 1e-12   (pure algebraic REVOLVE / LATHE)
//   - |sweep_rad| <= 1e-12     (pure algebraic EXTRUDE)
//   - max_profile_r <= 1e-12   (on-axis degenerate)
//   - !is_constant_pitch       (non-constant-pitch rational stereographic twist, e.g. R05b)
bool CagRejectTranscendentalHelix(const HelixSpec &spec, CagDiagnostic *diag_out);

// Checked helix builder: NEVER silently approximates a transcendental helix.
// Always fails closed returning false with CagStatus::ERR_TRANSCENDENTAL_HELIX when
// is_constant_pitch && |axial_pitch| > 1e-12 && |sweep_rad| > 1e-12 && max_profile_r > 1e-12.
// Distinguishes R05b rational stereographic helical twist (is_constant_pitch == false) and
// degenerate pure-extrude / pure-revolve cases cleanly from transcendental Group::Type::HELIX.
bool BuildExactHelixChecked(const HelixSpec &spec,
                            RatBrep *out,
                            CagDiagnostic *diag_out,
                            BrepCtx *ctx = nullptr);

} // namespace CagRat

#endif // LEANQBE_SOLVESPACE_CAG_SKETCH_GEAR_TWIST_H
