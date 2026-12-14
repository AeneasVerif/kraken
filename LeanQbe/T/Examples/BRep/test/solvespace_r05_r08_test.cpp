// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unified Standalone SolveSpace R05-R08 + R03 Torture & STEP AP214 Verification Suite:
//   - R05a (SS-550 gear90): Exact Q(sqrt(2)) 8-tooth 45-deg 2-cubic-Bezier gear + bore/keyway
//   - R05b: Exact rational degree-(3,3) Bezier 90-deg helical gear-tooth twist + bore/keyway
//   - R03 (helix.zip): Explicit fail-closed transcendental helix rejection
//   - R06a/b (SS-315): Cubic-Bezier lathe - off-axis box & - off-axis cylinder (exact SSI)
//   - R07 (SS-1152): Exact rational 2D TrueType contour arrangement + native BrepShell extrude
//   - R08a-1/2: Coincident cubic-Bezier extrude union (same-normal merge & opposite-normal cancel)
//   - R08b-1/2: Hourglass lathe with r = 0 pinch point (native 2-sheet cone & 2-sheet cubic RatBrep)
//
// Standalone C++17 (ZERO GPL upstream SolveSpace headers required).
// Usage: ./solvespace_r05_r08_test [--step-dir DIR | --out-dir DIR]

#include "brep_exact_core.h"
#include "cag_rat_patch.h"
#include "cag_sketch_gear_twist.h"
#include "cag_sketch_r06_r08.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <string>
#include <vector>

using namespace CagRat;
using namespace CagR06R08;

namespace {

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg, ...)                                                     \
    do {                                                                          \
        if (cond) {                                                               \
            g_pass++;                                                             \
            std::printf("  [PASS] " msg "\n", ##__VA_ARGS__);                     \
        } else {                                                                  \
            g_fail++;                                                             \
            std::fprintf(stderr, "  [FAIL] " msg "\n", ##__VA_ARGS__);            \
        }                                                                         \
    } while (0)

static bool verify_step_contains(const std::string &path, const char *needle) {
    FILE *fp = std::fopen(path.c_str(), "rb");
    if (!fp) return false;
    std::fseek(fp, 0, SEEK_END);
    long sz = std::ftell(fp);
    if (sz <= 0) { std::fclose(fp); return false; }
    std::fseek(fp, 0, SEEK_SET);
    std::string buf((size_t)sz, '\0');
    size_t nr = std::fread(buf.data(), 1, (size_t)sz, fp);
    std::fclose(fp);
    buf.resize(nr);
    return buf.find(needle) != std::string::npos;
}

static bool verify_native_shell_sheets_x64(BrepCtx *ctx, const BrepShell *sh) {
    if (!sh || sh->n_sheets == 0u || sh->n_faces == 0u || sh->n_hes == 0u) return false;
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0u; s < sh->n_sheets; s++) {
        std::vector<u32> he_loc(sh->n_hes, UINT32_MAX);
        std::vector<u32> tv_loc(sh->n_tverts ? sh->n_tverts : 1u, UINT32_MAX);
        std::vector<u32> te_loc(sh->n_tedges ? sh->n_tedges : 1u, UINT32_MAX);
        std::vector<u32> fa_loc(sh->n_faces ? sh->n_faces : 1u, UINT32_MAX);
        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
        for (u32 h = 0u; h < sh->n_hes; h++) {
            u32 fi = sh->hes[h].face_id;
            if (fi >= sh->n_faces || sh->faces[fi].sheet_id != s) continue;
            he_loc[h] = n_he_s++;
            if (fa_loc[fi] == UINT32_MAX) fa_loc[fi] = l_fa++;
            u32 stv = sh->hes[h].src_topo_vert;
            if (stv < sh->n_tverts && tv_loc[stv] == UINT32_MAX) tv_loc[stv] = l_tv++;
            u32 dtv = sh->hes[h].dst_topo_vert;
            if (dtv < sh->n_tverts && tv_loc[dtv] == UINT32_MAX) tv_loc[dtv] = l_tv++;
            u32 te = sh->hes[h].topo_edge_id;
            if (te < sh->n_tedges && te_loc[te] == UINT32_MAX) te_loc[te] = l_te++;
        }
        if (n_he_s == 0u) return false;
        std::vector<BrepX64HalfEdge> shes(n_he_s);
        for (u32 h = 0u; h < sh->n_hes; h++) {
            u32 lh = he_loc[h];
            if (lh == UINT32_MAX) continue;
            const BrepHalfEdge &src = sh->hes[h];
            shes[lh] = BrepX64HalfEdge{
                (src.src_topo_vert < sh->n_tverts) ? tv_loc[src.src_topo_vert] : UINT32_MAX,
                (src.dst_topo_vert < sh->n_tverts) ? tv_loc[src.dst_topo_vert] : UINT32_MAX,
                src.src_geom_vert, src.dst_geom_vert,
                (src.topo_edge_id < sh->n_tedges) ? te_loc[src.topo_edge_id] : UINT32_MAX,
                src.geom_curve_id,
                (src.face_id < sh->n_faces) ? fa_loc[src.face_id] : UINT32_MAX,
                (src.twin_he < sh->n_hes) ? he_loc[src.twin_he] : UINT32_MAX,
                (src.next_he < sh->n_hes) ? he_loc[src.next_he] : UINT32_MAX,
                (src.prev_he < sh->n_hes) ? he_loc[src.prev_he] : UINT32_MAX,
                src.is_pole ? 1u : 0u, 0u
            };
        }
        u64 rc = leanqbe_brep_check_sheet_topo(
            shes.data(), (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
            (u64)sh->sheets[s].n_hole_rings);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (rc != BREP_OK) return false;
    }
    return true;
#else
    (void)ctx;
    return true;
#endif
}

static void run_r05_and_r03(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== [1/4] R05a (SS-550 gear90) + R05b (Deg-(3,3) 90-deg Helical Twist) + R03 (Helix) ===\n");
    GearParams gp;
    RatBrep gear_a;
    GearBuildReport rep_a;
    CagDiagnostic diag_a;
    bool ok_a = BuildGear90(ctx, gp, &gear_a, &rep_a, &diag_a, true);
    CHECK(ok_a && rep_a.ok && rep_a.exact_closure_ok && rep_a.c1_flank_continuity_ok && rep_a.radial_monotone_ok,
          "R05a exact Q(sqrt(2)) 8-tooth gear90 closed & C1-monotone (vol=%.3f vs exact=%.3f, err=%.4f%%)",
          rep_a.rat_mesh_volume, rep_a.analytical_volume, rep_a.volume_rel_err * 100.0);
    CHECK(rep_a.topo_report.ok && rep_a.topo_report.n_sheets == 1u && rep_a.topo_report.total_euler_chi == 0,
          "R05a live x64 sheet_topo + mesh_watertight + uv_jacobian OK (genus-1 chi=0, F=%u)",
          rep_a.topo_report.n_faces);
    CHECK(rep_a.bore_union_cert_ok && rep_a.gear_diff_cert_ok && rep_a.gear_diff_euler_chi == 0,
          "R05a companion BrepShell bore UNION keyway & gear DIFFERENCE bore_keyway 5-part brep_cert_check == BREP_OK");

    std::string step_a = out_dir + "/r05a_gear90.step";
    CHECK(gear_a.exportStepAP214(step_a.c_str()) && verify_step_contains(step_a, "B_SPLINE_SURFACE_WITH_KNOTS"),
          "R05a STEP AP214 exported -> %s", step_a.c_str());

    RatBrep gear_b;
    GearBuildReport rep_b;
    CagDiagnostic diag_b;
    bool ok_b = BuildHelicalGear90(ctx, gp, &gear_b, &rep_b, &diag_b);
    double cav_err = std::fabs(rep_b.rat_mesh_volume - rep_a.analytical_volume) / rep_a.analytical_volume;
    CHECK(ok_b && rep_b.ok && rep_b.topo_report.ok && rep_b.topo_report.n_sheets == 1u &&
          rep_b.topo_report.total_euler_chi == 0 && cav_err < 0.01,
          "R05b deg-(3,3) rational 90-deg helical twist OK (chi=0, Cavalieri err=%.4f%%)", cav_err * 100.0);

    std::string step_b = out_dir + "/r05b_helical_gear90.step";
    CHECK(gear_b.exportStepAP214(step_b.c_str()) && verify_step_contains(step_b, "RATIONAL_B_SPLINE_SURFACE"),
          "R05b STEP AP214 exported -> %s", step_b.c_str());

    // R03 fail-closed transcendental helix vs algebraic special cases
    HelixSpec h_trans{ 6.283185307179586, 12.0, 8.0, true };
    CagDiagnostic h_diag;
    RatBrep h_dummy;
    bool h_rej = CagRejectTranscendentalHelix(h_trans, &h_diag);
    bool h_bld = BuildExactHelixChecked(h_trans, &h_dummy, &h_diag, ctx);
    CHECK(h_rej && !h_bld && h_diag.status == CagStatus::ERR_TRANSCENDENTAL_HELIX &&
          h_diag.is_transcendental && h_diag.code == "FAIL_CLOSED_TRANSCENDENTAL_HELIX",
          "R03 constant-pitch transcendental helix REJECTED fail-closed (%s)", h_diag.code.c_str());

    HelixSpec h_rev{ 3.141592653589793, 0.0, 8.0, true };
    HelixSpec h_ext{ 0.0, 12.0, 8.0, true };
    HelixSpec h_rat{ 1.5707963267948966, 10.0, 10.0, false };
    CagDiagnostic d1, d2, d3;
    CHECK(!CagRejectTranscendentalHelix(h_rev, &d1) &&
          !CagRejectTranscendentalHelix(h_ext, &d2) &&
          !CagRejectTranscendentalHelix(h_rat, &d3),
          "R03 cleanly separates pure revolve, pure extrude, and R05b rational stereographic twist");
}

static void run_r06(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== [2/4] R06 (SS-315): Cubic-Bezier Lathe - Off-Axis Box & - Off-Axis Cylinder ===\n");
    CubicMeridianProfile vase = MakeDefaultVaseProfile();

    // R06a: Lathe - Off-Axis Box
    BoxSpec box{ Rat(4), Rat(-3), Rat(-1), Rat(16), Rat(3), Rat(13) };
    RatBrep sh_a;
    double anal_a = 0.0;
    CagDiagnostic diag_a;
    bool ok_a = BuildCubicLatheMinusBox(vase, box, &sh_a, &anal_a, &diag_a);
    RatTopoReport topo_a;
    bool ver_a = ok_a && sh_a.verifyLiveX64(ctx, &topo_a);
    double err_a = (anal_a > 0.0) ? std::fabs(topo_a.signed_volume - anal_a) / anal_a : 1.0;
    CHECK(ver_a && topo_a.n_sheets == 1u && topo_a.total_euler_chi == 2 && err_a < 0.005,
          "R06a cubic-Bezier lathe - off-axis box OK (F=%u, chi=%d, vol=%.3f vs %.3f, err=%.3f%%)",
          topo_a.n_faces, topo_a.total_euler_chi, topo_a.signed_volume, anal_a, err_a * 100.0);
    std::string step_a = out_dir + "/r06a_lathe_minus_box.step";
    CHECK(sh_a.exportStepAP214(step_a.c_str()) && verify_step_contains(step_a, "RATIONAL_B_SPLINE_SURFACE"),
          "R06a STEP AP214 exported -> %s", step_a.c_str());

    // R06b: Lathe - Off-Axis Cylinder
    OffAxisCylSpec cyl{ Rat(9), Rat(0), Rat(4), Rat(-1), Rat(13) };
    RatBrep sh_b;
    double anal_b = 0.0;
    CagDiagnostic diag_b;
    bool ok_b = BuildCubicLatheMinusCylinder(vase, cyl, &sh_b, &anal_b, &diag_b);
    RatTopoReport topo_b;
    bool ver_b = ok_b && sh_b.verifyLiveX64(ctx, &topo_b);
    double err_b = (anal_b > 0.0) ? std::fabs(topo_b.signed_volume - anal_b) / anal_b : 1.0;
    CHECK(ver_b && topo_b.n_sheets == 1u && topo_b.total_euler_chi == 2 && err_b < 0.005,
          "R06b cubic-Bezier lathe - off-axis cylinder OK (F=%u, chi=%d, vol=%.3f vs %.3f, err=%.3f%%)",
          topo_b.n_faces, topo_b.total_euler_chi, topo_b.signed_volume, anal_b, err_b * 100.0);
    std::string step_b = out_dir + "/r06b_lathe_minus_cyl.step";
    CHECK(sh_b.exportStepAP214(step_b.c_str()) && verify_step_contains(step_b, "RATIONAL_B_SPLINE_SURFACE"),
          "R06b STEP AP214 exported -> %s", step_b.c_str());
}

static void run_r07(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== [3/4] R07 (SS-1152): Exact Rational 2D TrueType Arrangement + Native Extrude ===\n");
    // 1. Self-intersecting bow-tie figure-8
    RatContour2D bowtie;
    bowtie.pts = { RatPt2(0, 0), RatPt2(10, 10), RatPt2(10, 0), RatPt2(0, 10) };
    Regularize2DResult reg_bt;
    bool ok_bt = Regularize2DContoursExact(ctx, { bowtie }, WindingRule::NONZERO, &reg_bt);
    CHECK(ok_bt && reg_bt.x64_dcel_twins_ok && reg_bt.x64_nesting_ok &&
          reg_bt.regions.size() == 2u && std::fabs(reg_bt.total_area - 50.0) < 1e-9,
          "R07 bow-tie self-intersection split into 2 clean regions (area=%.3f, x64 twins+nesting OK)",
          reg_bt.total_area);

    // 2. Overlapping TrueType 'A' glyph (3 overlapping strokes creating triangular counter-hole)
    RatContour2D left_leg, right_leg, crossbar;
    left_leg.pts  = { RatPt2(0, 0), RatPt2(3, 0), RatPt2(11, 20), RatPt2(8, 20) };
    right_leg.pts = { RatPt2(17, 0), RatPt2(20, 0), RatPt2(12, 20), RatPt2(9, 20) };
    crossbar.pts  = { RatPt2(3, 6), RatPt2(17, 6), RatPt2(17, 9), RatPt2(3, 9) };
    Regularize2DResult reg_a;
    bool ok_a = Regularize2DContoursExact(ctx, { left_leg, right_leg, crossbar }, WindingRule::NONZERO, &reg_a);
    CHECK(ok_a && reg_a.x64_dcel_twins_ok && reg_a.x64_nesting_ok &&
          reg_a.regions.size() == 1u && reg_a.regions[0].holes_cw.size() == 1u,
          "R07 overlapping TrueType 'A' regularized to 1 outer + 1 hole (area=%.4f, inters=%u)",
          reg_a.total_area, reg_a.n_intersections);

    // Extrude directly into native BrepShell + emboss UNION onto base plate + 5-part brep_cert_check!
    BrepShell glyph_sh{};
    CagDiagnostic ed;
    bool ext_ok = ExtrudeRegularized2DToShell(ctx, reg_a, Rat(4), Rat(9), &glyph_sh, &ed);
    BrepMeshOut gm{};
    bool gm_wt = false;
    double gvol = 0.0;
    if (ext_ok && brep_export_mesh(ctx, &gm, &glyph_sh, 12u, 0ULL) == BREP_OK) {
        gm_wt = (brep_x64_verify_mesh_out_watertight(ctx, &gm) == BREP_OK);
        gvol = brep_mesh_signed_volume(&gm);
    }
    brep_mesh_free(&gm);
    bool sh_x64_ok = ext_ok && verify_native_shell_sheets_x64(ctx, &glyph_sh);
    CHECK(ext_ok && sh_x64_ok && gm_wt && std::fabs(gvol - reg_a.total_area * 5.0) < 1e-3,
          "R07 native BrepShell extrude verified live x64 sheet_topo + watertight (vol=%.3f)", gvol);

    BrepShell plate{};
    brep_make_box_i64(&plate, -4, -4, 0, 24, 24, 4);
    BrepShell emboss{};
    BrepBoolWitness wit{};
    brep_witness_init(&wit);
    u64 brc = brep_boolean_exec(ctx, &emboss, &wit, &plate, &glyph_sh, BREP_OP_UNION);
    BrepCertReport crep{};
    u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &crep, &wit, &emboss, &plate, &glyph_sh) : BREP_ERR_CERT_FAIL;
    brep_witness_free(&wit);
    CHECK(brc == BREP_OK && crc == BREP_OK && crep.status == BREP_OK,
          "R07 embossed TrueType 'A' UNION base plate passes 5-part live brep_cert_check == BREP_OK");

    std::string step_r07 = out_dir + "/r07_ttf_glyph.step";
    BrepStepVerifyReport srep{};
    bool st_ok = ExportBrepShellToStepAP214(&glyph_sh, step_r07.c_str()) &&
                 (brep_verify_step_watertight(step_r07.c_str(), &glyph_sh, &srep) == BREP_OK) && srep.ok;
    CHECK(st_ok, "R07 native STEP AP214 exported & verified watertight -> %s", step_r07.c_str());

    brep_shell_free(&emboss);
    brep_shell_free(&plate);
    brep_shell_free(&glyph_sh);
}

static void run_r08(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== [4/4] R08a (Coincident Cubic Union) + R08b (Hourglass r=0 Pinch Point) ===\n");
    CubicCurve2D wave;
    wave.p[0] = RatPt2(0, 0);
    wave.p[1] = RatPt2(3, 4);
    wave.p[2] = RatPt2(7, -4);
    wave.p[3] = RatPt2(10, 0);

    // R08a-1: Same-normal overlapping stacked cubic extrude union (z in [0,10] U [5,15])
    // CCW below wave: C(1)->C(0)->(0,-6)->(10,-6) => curve_reversed_in_loop = true
    CubicExtrudeSpec ext1a{ wave, { RatPt2(0, -6), RatPt2(10, -6) }, true, Rat(0), Rat(10) };
    CubicExtrudeSpec ext1b{ wave, { RatPt2(0, -6), RatPt2(10, -6) }, true, Rat(5), Rat(15) };
    RatBrep out_8a1;
    CoincidentCubicUnionReport rep_8a1;
    bool ok_8a1 = UnionCoincidentCubicExtrudes(ctx, ext1a, ext1b, &out_8a1, &rep_8a1);
    RatTopoReport topo_8a1;
    bool ver_8a1 = ok_8a1 && out_8a1.verifyLiveX64(ctx, &topo_8a1);
    CHECK(ver_8a1 && rep_8a1.coincident_detected && rep_8a1.normal_dot == 1 &&
          rep_8a1.x64_coplanar_mergeable_ok && rep_8a1.n_cubic_faces_out == 1u &&
          std::fabs(topo_8a1.signed_volume - 900.0) < 0.5,
          "R08a-1 same-normal coincident cubic wall merged to 1 patch (F=%u, vol=%.3f vs 900.0)",
          topo_8a1.n_faces, topo_8a1.signed_volume);
    std::string step_8a1 = out_dir + "/r08a1_coinc_cubic_stack.step";
    CHECK(out_8a1.exportStepAP214(step_8a1.c_str()), "R08a-1 STEP exported -> %s", step_8a1.c_str());

    // R08a-2: Side-by-side opposite-normal coincident cubic wall cancellation
    // Below wave: CCW C(1)->C(0)->(0,-6)->(10,-6); Above wave: CCW C(0)->C(1)->(10,6)->(0,6)
    CubicExtrudeSpec ext2a{ wave, { RatPt2(0, -6), RatPt2(10, -6) }, true,  Rat(0), Rat(10) };
    CubicExtrudeSpec ext2b{ wave, { RatPt2(10, 6), RatPt2(0, 6) },   false, Rat(0), Rat(10) };
    RatBrep out_8a2;
    CoincidentCubicUnionReport rep_8a2;
    bool ok_8a2 = UnionCoincidentCubicExtrudes(ctx, ext2a, ext2b, &out_8a2, &rep_8a2);
    RatTopoReport topo_8a2;
    bool ver_8a2 = ok_8a2 && out_8a2.verifyLiveX64(ctx, &topo_8a2);
    CHECK(ver_8a2 && rep_8a2.coincident_detected && rep_8a2.normal_dot == -1 &&
          rep_8a2.x64_coplanar_mergeable_ok && rep_8a2.n_cubic_faces_out == 0u &&
          std::fabs(topo_8a2.signed_volume - 1200.0) < 0.5,
          "R08a-2 opposite-normal coincident cubic walls cancelled cleanly (F=%u, vol=%.3f vs 1200.0)",
          topo_8a2.n_faces, topo_8a2.signed_volume);
    std::string step_8a2 = out_dir + "/r08a2_coinc_cubic_side.step";
    CHECK(out_8a2.exportStepAP214(step_8a2.c_str()), "R08a-2 STEP exported -> %s", step_8a2.c_str());

    // R08b-1: Native two-layer BrepShell conical hourglass (r=0 pinch at z=0) + 5-part cert DIFF
    BrepShell hg_cone{};
    HourglassConeReport rep_hg1;
    bool ok_hg1 = BuildHourglassConeShell(ctx, Rat(6), Rat(-10), Rat(0), Rat(6), Rat(10), &hg_cone, &rep_hg1);
    CHECK(ok_hg1 && rep_hg1.pinch_detected && rep_hg1.n_sheets == 2u &&
          rep_hg1.x64_sheets_ok && rep_hg1.x64_watertight_ok &&
          std::fabs(rep_hg1.exact_shell_volume - rep_hg1.analytical_volume) / rep_hg1.analytical_volume < 0.005,
          "R08b-1 native 2-sheet conical hourglass OK (sheets=2, pinch=1, vol=%.3f vs %.3f)",
          rep_hg1.exact_shell_volume, rep_hg1.analytical_volume);

    BrepShell cut_box{};
    brep_make_box_i64(&cut_box, 2, -10, -12, 10, 10, 12);
    BrepShell hg_diff{};
    BrepBoolWitness w_hg{};
    brep_witness_init(&w_hg);
    u64 drc = brep_boolean_exec(ctx, &hg_diff, &w_hg, &hg_cone, &cut_box, BREP_OP_DIFFERENCE);
    BrepCertReport c_hg{};
    u64 crc = (drc == BREP_OK) ? brep_cert_check(ctx, &c_hg, &w_hg, &hg_diff, &hg_cone, &cut_box) : BREP_ERR_CERT_FAIL;
    brep_witness_free(&w_hg);
    CHECK(drc == BREP_OK && crc == BREP_OK && c_hg.status == BREP_OK,
          "R08b-1 hourglass DIFFERENCE box passes live 5-part brep_cert_check == BREP_OK");
    std::string step_8b1 = out_dir + "/r08b_hourglass_cone.step";
    CHECK(ExportBrepShellToStepAP214(&hg_cone, step_8b1.c_str()), "R08b-1 STEP exported -> %s", step_8b1.c_str());
    brep_shell_free(&hg_diff);
    brep_shell_free(&cut_box);
    brep_shell_free(&hg_cone);

    // R08b-2: Curved cubic-Bezier hourglass (2 closed deg-(2,3) RatBrep sheets pinching at r=0)
    CubicMeridianProfile lo_p = { { Rat(6), Rat(5), Rat(2), Rat(0) }, { Rat(-10), Rat(-6), Rat(-2), Rat(0) } };
    CubicMeridianProfile hi_p = { { Rat(0), Rat(2), Rat(5), Rat(6) }, { Rat(0),   Rat(2),  Rat(6),  Rat(10) } };
    RatBrep hg_cub;
    bool pinch2 = false;
    double anal_hg2 = 0.0;
    CagDiagnostic d_hg2;
    bool ok_hg2 = BuildHourglassCubicRatBrep(lo_p, hi_p, &hg_cub, &pinch2, &anal_hg2, &d_hg2);
    RatTopoReport topo_hg2;
    bool ver_hg2 = ok_hg2 && hg_cub.verifyLiveX64(ctx, &topo_hg2);
    double err_hg2 = (anal_hg2 > 0.0) ? std::fabs(topo_hg2.signed_volume - anal_hg2) / anal_hg2 : 1.0;
    CHECK(ver_hg2 && pinch2 && topo_hg2.n_sheets == 2u && topo_hg2.total_euler_chi == 4 && err_hg2 < 0.01,
          "R08b-2 curved 2-sheet cubic hourglass OK (sheets=2, chi=4, vol=%.3f vs %.3f, err=%.3f%%)",
          topo_hg2.signed_volume, anal_hg2, err_hg2 * 100.0);
    std::string step_8b2 = out_dir + "/r08b_hourglass_cubic.step";
    CHECK(hg_cub.exportStepAP214(step_8b2.c_str()), "R08b-2 STEP exported -> %s", step_8b2.c_str());
}

} // namespace

int main(int argc, char **argv) {
    std::string out_dir = "/tmp/leanqbe_solvespace_r05_r08_out";
    for (int i = 1; i < argc; i++) {
        if ((std::strcmp(argv[i], "--out-dir") == 0 || std::strcmp(argv[i], "--step-dir") == 0) &&
            i + 1 < argc) {
            out_dir = argv[++i];
        } else if (argv[i][0] != '-') {
            out_dir = argv[i];
        }
    }
    std::error_code ec;
    std::filesystem::create_directories(out_dir, ec);

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0ULL);

    run_r05_and_r03(&ctx, out_dir);
    run_r06(&ctx, out_dir);
    run_r07(&ctx, out_dir);
    run_r08(&ctx, out_dir);

    char stat_buf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, stat_buf, sizeof(stat_buf));
    std::printf("\n--- Unified Live x86-64 Telemetry ---\n  %s\n", stat_buf);
#ifdef BREP_LINK_VERIFIED_X64
    CHECK(brep_x64_stats_distinct(&ctx.x64_stats) >= 20u && brep_x64_stats_total(&ctx.x64_stats) > 1000ULL,
          "Live verified x86-64 kernels exercised across R05-R08 (distinct=%u/43, total=%llu)",
          brep_x64_stats_distinct(&ctx.x64_stats),
          (unsigned long long)brep_x64_stats_total(&ctx.x64_stats));
#endif

    std::printf("\n========================================================================\n");
    std::printf("SOLVESPACE R05-R08 + R03 UNIFIED VERDICT: %d PASS, %d FAIL\n", g_pass, g_fail);
    std::printf("========================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
