// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Standalone verification suite for:
//   - R05a (SS-550 gear90): Exact Q(sqrt(2)) 8-tooth 2-cubic-Bezier involute gear
//     + exact bore & keyway + live companion BrepShell 5-part Boolean certification
//   - R05b: Exact rational degree-(3,3) Bezier 90-deg helical gear twist + Cavalieri volume check
//   - R03 (helix.zip): Explicit fail-closed transcendental helix rejection & algebraic discrimination

#include "cag_sketch_gear_twist.h"

#include <cmath>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <sstream>
#include <string>

using namespace CagRat;

namespace {

int g_pass = 0;
int g_fail = 0;

void check(bool cond, const char *label) {
    if (cond) {
        std::printf("[PASS] %s\n", label);
        g_pass++;
    } else {
        std::printf("[FAIL] %s\n", label);
        g_fail++;
    }
}

std::string readFileText(const std::string &path) {
    std::ifstream ifs(path);
    if (!ifs) return {};
    std::ostringstream oss;
    oss << ifs.rdbuf();
    return oss.str();
}

// Explicitly verify exact boundary compatibility of all 48 twisted patches in R05b
// over BREP_NF_SQRT2: v=0 matches bottom curve, v=1 matches top curve, u=0/u=1 match
// shared degree-3 rational helical seam curves, and all weights are strictly positive!
bool verifyTwistedBoundaryCompatibility(const RatBrep &b) {
    if (b.faces.size() < 48u) return false;
    const BrepNumField *nf = &b.nf;
    for (u32 fi = 0; fi < 48u; fi++) {
        const RatFace &f = b.faces[fi];
        const RatPatch &p = b.patches[f.patch_id];
        if (p.kind != RatPatchKind::BEZIER || p.deg_v != 3 || !p.is_rational) return false;
        if (f.loops.empty() || f.loops[0].curve_ids.size() != 4u) return false;

        // All weights strictly positive
        for (int i = 0; i <= p.deg_u; i++) {
            for (int j = 0; j <= p.deg_v; j++) {
                if (p.w[i][j].sign() <= 0) return false;
            }
        }

        const RatGeomCurve &c_bot   = b.gcurves[f.loops[0].curve_ids[0]];
        const RatGeomCurve &c_right = b.gcurves[f.loops[0].curve_ids[1]];
        const RatGeomCurve &c_top   = b.gcurves[f.loops[0].curve_ids[2]];
        const RatGeomCurve &c_left  = b.gcurves[f.loops[0].curve_ids[3]];
        if (!c_bot.has_exact_curve || !c_top.has_exact_curve ||
            !c_right.has_exact_curve || !c_left.has_exact_curve) {
            return false;
        }
        if (c_bot.exact_curve.deg != p.deg_u || c_top.exact_curve.deg != p.deg_u) return false;
        if (c_right.exact_curve.deg != 3 || c_left.exact_curve.deg != 3) return false;

        // v=0 boundary matches bottom curve identically
        for (int i = 0; i <= p.deg_u; i++) {
            if (!v3_eq(nf, p.ctrl[i][0], c_bot.exact_curve.ctrl[i])) return false;
        }
        // v=1 boundary matches top curve identically (exact 90-deg rotation!)
        for (int i = 0; i <= p.deg_u; i++) {
            if (!v3_eq(nf, p.ctrl[i][3], c_top.exact_curve.ctrl[i])) return false;
        }
        // u=0 and u=1 boundaries match degree-3 rational helical seam curves identically!
        for (int j = 0; j <= 3; j++) {
            if (!v3_eq(nf, p.ctrl[0][j], c_left.exact_curve.ctrl[j])) return false;
            if (!r_eq(p.w[0][j], c_left.exact_curve.w[j])) return false;
            if (!v3_eq(nf, p.ctrl[p.deg_u][j], c_right.exact_curve.ctrl[j])) return false;
            if (!r_eq(p.w[p.deg_u][j], c_right.exact_curve.w[j])) return false;
        }
    }
    return true;
}

} // namespace

int main(int argc, char **argv) {
    std::string out_dir = "/tmp/leanqbe_r05_gear_out";
    for (int i = 1; i + 1 < argc; i++) {
        if (std::strcmp(argv[i], "--out-dir") == 0) {
            out_dir = argv[i + 1];
        }
    }
    std::error_code ec;
    std::filesystem::create_directories(out_dir, ec);
    if (ec) {
        std::fprintf(stderr, "Failed to create output directory '%s': %s\n",
                     out_dir.c_str(), ec.message().c_str());
        return 2;
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    // ========================================================================
    // T1: R05a (SS-550 gear90) — default exact Q(sqrt(2)) bore+keyway (kw=1)
    // ========================================================================
    GearParams gp_default; // n_teeth=8, r_root=6, r_pitch=8, r_tip=10, H=10, r_bore=3, kw=1, depth=1
    RatBrep gear90;
    GearBuildReport rep_a;
    CagDiagnostic diag;
    bool ok_a = BuildGear90(&ctx, gp_default, &gear90, &rep_a, &diag, /*run_companion_boolean=*/true);

    std::printf("\n--- R05a (gear90, default kw=1, exact Q(sqrt(2)) corner y=2*sqrt(2)) ---\n");
    std::printf("  ok=%d closure=%d c1=%d mono=%d bore_exact=%d pure_q=%d\n",
                ok_a, rep_a.exact_closure_ok, rep_a.c1_flank_continuity_ok,
                rep_a.radial_monotone_ok, rep_a.bore_keyway_exact_ok, rep_a.bore_corner_pure_q);
    std::printf("  RatBrep: sheets=%u faces=%u verts=%u edges=%u rings=%u chi=%d tris=%u\n",
                rep_a.topo_report.n_sheets, rep_a.topo_report.n_faces,
                rep_a.topo_report.n_topo_verts, rep_a.topo_report.n_topo_edges,
                rep_a.topo_report.n_hole_rings, rep_a.topo_report.total_euler_chi,
                rep_a.topo_report.n_tris);
    std::printf("  Volumes: analytical=%.6f (outerA=%.6f holeA=%.6f) mesh=%.6f rel_err=%.5f%%\n",
                rep_a.analytical_volume, rep_a.analytical_outer_area, rep_a.analytical_hole_area,
                rep_a.rat_mesh_volume, rep_a.volume_rel_err * 100.0);
    std::printf("  Companion BrepShell: union_cert=%d (vol=%.4f) diff_cert=%d (sheets=%u chi=%d vol=%.4f)\n",
                rep_a.bore_union_cert_ok, rep_a.bore_union_volume,
                rep_a.gear_diff_cert_ok, rep_a.gear_diff_sheets,
                rep_a.gear_diff_euler_chi, rep_a.gear_diff_volume);

    check(ok_a && diag.ok(), "T1.1: R05a BuildGear90 (kw=1) succeeds");
    check(rep_a.exact_closure_ok && rep_a.c1_flank_continuity_ok &&
          rep_a.radial_monotone_ok && rep_a.bore_keyway_exact_ok,
          "T1.2: R05a exact Q(sqrt(2)) closure, C1 flank join, radial monotonicity, exact bore corner");
    check(rep_a.topo_report.n_sheets == 1u && rep_a.topo_report.total_euler_chi == 0 &&
          rep_a.topo_report.n_faces == 57u && rep_a.topo_report.n_topo_verts == 110u &&
          rep_a.topo_report.n_topo_edges == 165u && rep_a.topo_report.n_hole_rings == 2u,
          "T1.3: R05a genus-1 Euler chi=0 (V=110, E=165, F=57, R=2, 1 sheet)");
    check(rep_a.topo_report.x64_sheet_topo_ok && rep_a.topo_report.x64_mesh_watertight_ok &&
          rep_a.topo_report.x64_uv_jacobian_ok,
          "T1.4: R05a verifyLiveX64 sheet_topo + mesh_watertight + uv_jacobian OK");
    check(rep_a.volume_rel_err < 0.005,
          "T1.5: R05a signed volume matches analytical Green's-theorem integral within < 0.5%");
    check(rep_a.companion_bool_ran && rep_a.bore_union_cert_ok && rep_a.gear_diff_cert_ok &&
          rep_a.bore_union_cert.cond1_uv_partition_ok && rep_a.bore_union_cert.cond2_cross_disjoint_ok &&
          rep_a.bore_union_cert.cond3_selection_bijection_ok && rep_a.bore_union_cert.cond4_manifold_embedded_ok &&
          rep_a.bore_union_cert.cond5_infinity_orient_ok &&
          rep_a.gear_diff_cert.cond1_uv_partition_ok && rep_a.gear_diff_cert.cond2_cross_disjoint_ok &&
          rep_a.gear_diff_cert.cond3_selection_bijection_ok && rep_a.gear_diff_cert.cond4_manifold_embedded_ok &&
          rep_a.gear_diff_cert.cond5_infinity_orient_ok &&
          rep_a.gear_diff_sheets == 1u && rep_a.gear_diff_euler_chi == 0,
          "T1.6: R05a companion BrepShell UNION + DIFFERENCE 5-part brep_cert_check == BREP_OK (chi=0)");

    std::string step_a = out_dir + "/r05a_gear90.step";
    bool exp_a = gear90.exportStepAP214(step_a.c_str());
    std::string step_a_txt = readFileText(step_a);
    check(exp_a &&
          step_a_txt.find("B_SPLINE_SURFACE_WITH_KNOTS") != std::string::npos &&
          step_a_txt.find("RATIONAL_B_SPLINE_SURFACE") != std::string::npos &&
          step_a_txt.find("PLANE") != std::string::npos &&
          step_a_txt.find("MANIFOLD_SOLID_BREP") != std::string::npos,
          "T1.7: R05a STEP AP214 exported with deg-(3,1) Bezier, rational bore, PLANE, MANIFOLD_SOLID_BREP");

    // ========================================================================
    // T2: R05a Pythagorean pure-Q bore+keyway variant (r_bore=3, kw=9/5 => y=12/5)
    // ========================================================================
    GearParams gp_pythag;
    gp_pythag.keyway_half_w = Rat(9, 5);
    RatBrep gear90_pythag;
    GearBuildReport rep_ap;
    bool ok_ap = BuildGear90(&ctx, gp_pythag, &gear90_pythag, &rep_ap, &diag, /*run_companion_boolean=*/true);

    std::printf("\n--- R05a Pythagorean pure-Q variant (kw=9/5, corner=(+-9/5, 12/5) in Q) ---\n");
    std::printf("  ok=%d pure_q=%d chi=%d analytical=%.6f mesh=%.6f rel_err=%.5f%% union=%d diff=%d\n",
                ok_ap, rep_ap.bore_corner_pure_q, rep_ap.topo_report.total_euler_chi,
                rep_ap.analytical_volume, rep_ap.rat_mesh_volume, rep_ap.volume_rel_err * 100.0,
                rep_ap.bore_union_cert_ok, rep_ap.gear_diff_cert_ok);

    check(ok_ap && rep_ap.bore_corner_pure_q && rep_ap.topo_report.total_euler_chi == 0 &&
          rep_ap.volume_rel_err < 0.005 && rep_ap.bore_union_cert_ok && rep_ap.gear_diff_cert_ok,
          "T2.1: R05a Pythagorean pure-Q bore+keyway (9/5, 12/5) passes full RatBrep + 5-part BrepShell certs");
    std::string step_ap = out_dir + "/r05a_gear90_pythag.step";
    check(gear90_pythag.exportStepAP214(step_ap.c_str()),
          "T2.2: R05a Pythagorean STEP AP214 exported");

    // ========================================================================
    // T3: R05b Exact Rational Degree-(3,3) Bezier 90-deg Helical Gear Twist (kw=1)
    // ========================================================================
    RatBrep helical90;
    GearBuildReport rep_b;
    bool ok_b = BuildHelicalGear90(&ctx, gp_default, &helical90, &rep_b, &diag);
    double cavalieri_rel = std::fabs(rep_b.rat_mesh_volume - rep_a.rat_mesh_volume) /
                           std::max(rep_a.rat_mesh_volume, 1e-12);

    std::printf("\n--- R05b (Rational deg-(3,3) 90-deg Helical Gear Twist, kw=1) ---\n");
    std::printf("  ok=%d sheets=%u faces=%u verts=%u edges=%u rings=%u chi=%d tris=%u\n",
                ok_b, rep_b.topo_report.n_sheets, rep_b.topo_report.n_faces,
                rep_b.topo_report.n_topo_verts, rep_b.topo_report.n_topo_edges,
                rep_b.topo_report.n_hole_rings, rep_b.topo_report.total_euler_chi,
                rep_b.topo_report.n_tris);
    std::printf("  Cavalieri volume: R05b=%.6f vs R05a=%.6f (diff=%.5f%%) vs analytical=%.6f (err=%.5f%%)\n",
                rep_b.rat_mesh_volume, rep_a.rat_mesh_volume, cavalieri_rel * 100.0,
                rep_b.analytical_volume, rep_b.volume_rel_err * 100.0);

    check(ok_b && diag.ok(), "T3.1: R05b BuildHelicalGear90 (kw=1) succeeds");
    check(rep_b.topo_report.n_sheets == 1u && rep_b.topo_report.total_euler_chi == 0 &&
          rep_b.topo_report.n_faces == 57u && rep_b.topo_report.n_topo_verts == 110u &&
          rep_b.topo_report.n_topo_edges == 165u && rep_b.topo_report.n_hole_rings == 2u,
          "T3.2: R05b genus-1 Euler chi=0 (V=110, E=165, F=57, R=2, 1 sheet)");
    check(rep_b.topo_report.x64_sheet_topo_ok && rep_b.topo_report.x64_mesh_watertight_ok &&
          rep_b.topo_report.x64_uv_jacobian_ok,
          "T3.3: R05b verifyLiveX64 sheet_topo + mesh_watertight + uv_jacobian OK");
    check(verifyTwistedBoundaryCompatibility(helical90),
          "T3.4: R05b all 48 deg-(3,3)/(1,3) patches match bottom, 90-deg top, & deg-3 helical seams BIT-IDENTICALLY");
    check(cavalieri_rel < 0.01 && rep_b.volume_rel_err < 0.01,
          "T3.5: R05b Cavalieri volume matches R05a and analytical integral within < 1%");

    std::string step_b = out_dir + "/r05b_helical_gear90.step";
    bool exp_b = helical90.exportStepAP214(step_b.c_str());
    std::string step_b_txt = readFileText(step_b);
    check(exp_b &&
          step_b_txt.find("RATIONAL_B_SPLINE_SURFACE") != std::string::npos &&
          step_b_txt.find("RATIONAL_B_SPLINE_CURVE") != std::string::npos &&
          step_b_txt.find("PLANE") != std::string::npos &&
          step_b_txt.find("MANIFOLD_SOLID_BREP") != std::string::npos,
          "T3.6: R05b STEP AP214 exported with RATIONAL_B_SPLINE_SURFACE (3x3), RATIONAL_B_SPLINE_CURVE (3), PLANE");

    // ========================================================================
    // T4: R05b Pythagorean pure-Q variant (kw=9/5)
    // ========================================================================
    RatBrep helical90_pythag;
    GearBuildReport rep_bp;
    bool ok_bp = BuildHelicalGear90(&ctx, gp_pythag, &helical90_pythag, &rep_bp, &diag);
    double cav_p = std::fabs(rep_bp.rat_mesh_volume - rep_ap.rat_mesh_volume) /
                   std::max(rep_ap.rat_mesh_volume, 1e-12);
    check(ok_bp && rep_bp.topo_report.total_euler_chi == 0 && cav_p < 0.01 &&
          verifyTwistedBoundaryCompatibility(helical90_pythag),
          "T4.1: R05b Pythagorean variant (kw=9/5) passes topology, boundary compatibility, & Cavalieri < 1%");
    std::string step_bp = out_dir + "/r05b_helical_gear90_pythag.step";
    check(helical90_pythag.exportStepAP214(step_bp.c_str()),
          "T4.2: R05b Pythagorean STEP AP214 exported");

    // ========================================================================
    // T5: R03 (helix.zip) Explicit Fail-Closed Transcendental Helix Rejection
    // ========================================================================
    std::printf("\n--- R03 (helix.zip Fail-Closed Transcendental Helix Rejection) ---\n");
    const HelixSpec transc_cases[] = {
        { 6.283185307179586, 10.0, 5.0, true },   // 1-turn helix.zip
        { 18.84955592153876, 30.0, 8.0, true },   // 3-turn screw helix
        { 1.570796326794897, 10.0, 10.0, true },  // 90-deg constant-pitch helix (NOT rational!)
        { -6.283185307179586, -5.0, 4.0, true },  // left-handed negative pitch helix
        { 0.01, 0.001, 1.0, true },               // small non-zero sweep & pitch
        { std::numeric_limits<double>::quiet_NaN(), 10.0, 5.0, true } // NaN fail-closed
    };
    bool all_rejected = true;
    for (size_t i = 0; i < sizeof(transc_cases) / sizeof(transc_cases[0]); i++) {
        CagDiagnostic d_rej;
        bool rej = CagRejectTranscendentalHelix(transc_cases[i], &d_rej);
        RatBrep dummy;
        CagDiagnostic d_bld;
        bool bld = BuildExactHelixChecked(transc_cases[i], &dummy, &d_bld, &ctx);
        bool ok_case = rej && !bld &&
                       d_rej.status == CagStatus::ERR_TRANSCENDENTAL_HELIX &&
                       d_rej.code == "FAIL_CLOSED_TRANSCENDENTAL_HELIX" &&
                       d_rej.is_transcendental &&
                       d_bld.status == CagStatus::ERR_TRANSCENDENTAL_HELIX &&
                       d_bld.code == "FAIL_CLOSED_TRANSCENDENTAL_HELIX" &&
                       d_bld.is_transcendental &&
                       dummy.faces.empty();
        if (!ok_case) all_rejected = false;
    }
    check(all_rejected,
          "T5.1: R03 all 6 constant-pitch transcendental helices (incl. helix.zip & NaN) REJECTED fail-closed");

    // Degenerate algebraic cases MUST NOT be rejected as transcendental!
    {
        HelixSpec pure_revolve{ 6.283185307179586, 0.0, 5.0, true };
        CagDiagnostic d1;
        RatBrep rev_brep;
        bool rej1 = CagRejectTranscendentalHelix(pure_revolve, &d1);
        bool bld1 = BuildExactHelixChecked(pure_revolve, &rev_brep, &d1, &ctx);
        RatTopoReport r1;
        check(!rej1 && bld1 && d1.ok() && !d1.is_transcendental && rev_brep.verifyLiveX64(&ctx, &r1),
              "T5.2: R03 zero-pitch (pure REVOLVE/LATHE) NOT rejected as transcendental");

        HelixSpec pure_extrude{ 0.0, 10.0, 5.0, true };
        CagDiagnostic d2;
        RatBrep ext_brep;
        bool rej2 = CagRejectTranscendentalHelix(pure_extrude, &d2);
        bool bld2 = BuildExactHelixChecked(pure_extrude, &ext_brep, &d2, &ctx);
        RatTopoReport r2;
        check(!rej2 && bld2 && d2.ok() && !d2.is_transcendental && ext_brep.verifyLiveX64(&ctx, &r2),
              "T5.3: R03 zero-sweep (pure EXTRUDE) NOT rejected as transcendental");

        HelixSpec on_axis{ 6.283185307179586, 10.0, 0.0, true };
        CagDiagnostic d3, d3b;
        RatBrep ax_brep;
        bool rej3 = CagRejectTranscendentalHelix(on_axis, &d3);
        bool bld3 = BuildExactHelixChecked(on_axis, &ax_brep, &d3b, &ctx);
        check(!rej3 && !d3.is_transcendental && !bld3 &&
              d3b.status == CagStatus::ERR_DEGENERATE_PINCH && !d3b.is_transcendental,
              "T5.4: R03 on-axis degenerate (max_profile_r=0) NOT transcendental; builder reports DEGENERATE_PINCH");

        // R05b rational stereographic twist (is_constant_pitch == false) accepted & builds exact R05b!
        HelixSpec rat_twist{ 1.570796326794897, 10.0, 10.0, false };
        CagDiagnostic d4;
        RatBrep twist_brep;
        bool rej4 = CagRejectTranscendentalHelix(rat_twist, &d4);
        bool bld4 = BuildExactHelixChecked(rat_twist, &twist_brep, &d4, &ctx);
        RatTopoReport r4;
        check(!rej4 && bld4 && d4.ok() && !d4.is_transcendental &&
              twist_brep.verifyLiveX64(&ctx, &r4) && r4.total_euler_chi == 0,
              "T5.5: R03 distinguishes R05b rational stereographic twist (is_constant_pitch=false) -> builds valid genus-1 solid");
    }

    // ========================================================================
    // T6: Negative Parameter Fail-Closed Guards
    // ========================================================================
    {
        GearParams bad_kw; bad_kw.keyway_half_w = Rat(2, 1); // sqrt(9-4)=sqrt(5) not in Q(sqrt(2))
        RatBrep b_bad; CagDiagnostic d_bad;
        bool ok_bad = BuildGear90(&ctx, bad_kw, &b_bad, nullptr, &d_bad, false);
        check(!ok_bad && d_bad.status == CagStatus::ERR_UNSUPPORTED_CURVE,
              "T6.1: Non-Q(sqrt(2)) bore-keyway corner (r=3, kw=2) fails closed");

        GearParams bad_depth; bad_depth.keyway_depth = Rat(4, 1); // y_top=7 > r_root=6
        bool ok_bad2 = BuildGear90(&ctx, bad_depth, &b_bad, nullptr, &d_bad, false);
        check(!ok_bad2 && d_bad.status == CagStatus::ERR_SELF_INTERSECTING_CONTOUR,
              "T6.2: Keyway protruding past root circle fails closed");

        GearParams bad_n; bad_n.n_teeth = 7u;
        bool ok_bad3 = BuildGear90(&ctx, bad_n, &b_bad, nullptr, &d_bad, false);
        check(!ok_bad3 && d_bad.status == CagStatus::ERR_UNSUPPORTED_CURVE,
              "T6.3: Non-8 tooth count fails closed");
    }

    // ========================================================================
    // T7: Live Verified x86-64 Call Telemetry
    // ========================================================================
    char stats_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, stats_buf, sizeof(stats_buf));
    std::printf("\n--- Live x86-64 Telemetry ---\n  %s\n", stats_buf);
#ifdef BREP_LINK_VERIFIED_X64
    check(brep_x64_stats_total(&ctx.x64_stats) > 0ULL &&
          brep_x64_stats_distinct(&ctx.x64_stats) > 0u,
          "T7.1: Live verified x86-64 kernels executed directly (BREP_LINK_VERIFIED_X64 active)");
#else
    std::printf("  [INFO] Built against C11 reference runtime (verified_brep_pure_gpr_full_x64.o not linked in this build)\n");
#endif

    std::printf("\n========================================================================\n");
    std::printf("SUMMARY (R05a gear90 + R05b deg-(3,3) Helical Twist + R03 Helix): %d / %d PASS\n",
                g_pass, g_pass + g_fail);
    std::printf("========================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
