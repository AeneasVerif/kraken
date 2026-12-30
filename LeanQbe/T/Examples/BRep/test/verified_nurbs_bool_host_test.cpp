/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Extension 2 — Standalone C++20 Strict Verified-Only Test Suite & Real-World
 * Mixed Analytic+NURBS Flagship Demo Generator (`verified_nurbs_bool_host_test.cpp`):
 * Linked EXCLUSIVELY against the 26-object verified `libvbrep.a` (`323` B-Rep syms,
 * `0` OCCT, `0` unverified C11), verifying:
 *   1. Positive Analytic ⊕ NURBS & NURBS ⊕ NURBS Boolean algebraic volume identities
 *   2. Negative fail-closed rejection (disjoint INTER, self-folding pipe, invalid NURBS, etc.)
 *   3. Live telemetry assertions across ALL 7 `leanqbe_brep_nurbs_*` exports,
 *      `leanqbe_brep_ffp_*`, `leanqbe_brep_vkcb_*`, `leanqbe_brep_vkce_*`, & `step_verify_bytes`
 *   4. 4 Flagship Mixed Analytic+NURBS Real-World STEP Exports (for FreeCAD 1.1.3 Oracle & Gallery v4):
 *        01_freecad_engine_block_nurbs_clip.step
 *        02_b123d_tea_cup_revolved_handle.step
 *        03_dune3d_cyclotron_bezier_housing.step
 *        04_nurbs_saddle_cyl_boolean.step
 */
#include "vkernel_strict_v5d_nurbs_bool_host.hpp"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace dune3d::vkstrict;

namespace {

int g_pass = 0;
int g_fail = 0;

void check(bool cond, const std::string &msg) {
    if (cond) {
        g_pass++;
        std::cout << "  [PASS] " << msg << "\n";
    } else {
        g_fail++;
        std::cerr << "  [FAIL] " << msg << "\n";
    }
}

struct DemoRecord {
    std::string id;
    std::string filename;
    std::string title;
    double      volume = 0.0;
    double      area = 0.0;
    GcBox3      bbox{};
    size_t      n_faces = 0;
    size_t      n_analytic_faces = 0;
    size_t      n_nurbs_faces = 0;
    size_t      step_bytes = 0;
};

void count_face_kinds(const StrictMixedNurbsSolid &s, size_t &n_ana, size_t &n_nurbs) {
    n_ana = 0; n_nurbs = 0;
    for (const auto &f : s.faces) {
        if (f.surf.is_nurbs) n_nurbs++;
        else                 n_ana++;
    }
}

/* Helper: build a smooth closed 4-segment cubic Bezier peanut profile for EngineBlock clip
 * (`x in [2, 138]`, `y in [-36, 36]`, waist ~`±28` at `x=70`, `z in [0, 110]`, scale=1.0 mm)! */
bool build_engine_peanut_nurbs(StrictMixedNurbsSolid &out, std::string &err) {
    BrepFfpFrame wp{0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1, 0};
    /* 4 symmetric cubic Bezier arcs forming a smooth C1 figure-8 / peanut contour around
     * twin bores at (40,0) and (100,0) (scale_mm = 1.0, height = 110)! */
    std::vector<BrepFfpBezier2DSeg> segs = {
        /* Top-left lobe: (2, 0) -> (70, 29) */
        {  2,   0, 1,    2,  38, 1,   42,  42, 1,   70,  29, 1, BREP_FFP_SEG_CUBIC, 0ULL},
        /* Top-right lobe: (70, 29) -> (138, 0) */
        { 70,  29, 1,   98,  42, 1,  138,  38, 1,  138,   0, 1, BREP_FFP_SEG_CUBIC, 0ULL},
        /* Bottom-right lobe: (138, 0) -> (70, -29) */
        {138,   0, 1,  138, -38, 1,   98, -42, 1,   70, -29, 1, BREP_FFP_SEG_CUBIC, 0ULL},
        /* Bottom-left lobe: (70, -29) -> (2, 0) */
        { 70, -29, 1,   42, -42, 1,    2, -38, 1,    2,   0, 1, BREP_FFP_SEG_CUBIC, 0ULL},
    };
    return make_mixed_extruded_bezier_solid(wp, segs, 110LL, 1.0, out, err);
}

/* Helper: build Dune 3D `cyclotron-smart` ergonomic rounded cubic-Bezier bike computer body
 * (`x in [-40, 40]`, `y in [-26, 26]`, `z in [0, 18]`, scale=1.0 mm) via `ffp_extrude_bezier2d`! */
bool build_cyclotron_bezier_body(StrictMixedNurbsSolid &out, std::string &err) {
    BrepFfpFrame wp{0, 0, 0,  1, 0, 0,  0, 1, 0,  0, 0, 1,  1, 0};
    /* Aerodynamic shield/stadium contour: gently tapered nose (+X) and wider rounded tail (-X) */
    std::vector<BrepFfpBezier2DSeg> segs = {
        /* Upper flank: (-40, 0) -> (40, 0) via smooth cubic arch */
        {-40,   0, 1,  -40,  34, 1,   28,  30, 1,   40,   0, 1, BREP_FFP_SEG_CUBIC, 0ULL},
        /* Lower flank: (40, 0) -> (-40, 0) via symmetric smooth cubic arch */
        { 40,   0, 1,   28, -30, 1,  -40, -34, 1,  -40,   0, 1, BREP_FFP_SEG_CUBIC, 0ULL},
    };
    return make_mixed_extruded_bezier_solid(wp, segs, 18LL, 1.0, out, err);
}

/* Helper: build 7-station Pythagorean-frame swept bicubic NURBS cup handle via `ffp_pipe_sweep_frames`! */
bool build_teacup_swept_handle(StrictMixedNurbsSolid &out, std::string &err) {
    /* scale_mm = 0.5 mm/unit -> exact integer 3-4-5 Pythagorean Bishop frames in XZ plane (v = (0,5,0))!
     * Cup outer wall at z=52..16 has r ~ 36..31 mm = 72..62 units; handle stubs anchor inside wall at x=24..26 mm! */
    std::vector<BrepFfpFrame> frames = {
        { 52, 0, 104,   0, 0, -5,   0, 5, 0,   5, 0,  0,  5, 1},
        { 86, 0, 102,  -3, 0, -4,   0, 5, 0,   4, 0, -3,  5, 1},
        {108, 0,  86,  -4, 0, -3,   0, 5, 0,   3, 0, -4,  5, 1},
        {114, 0,  62,  -5, 0,  0,   0, 5, 0,   0, 0, -5,  5, 1},
        {106, 0,  38,  -4, 0,  3,   0, 5, 0,  -3, 0, -4,  5, 1},
        { 82, 0,  26,  -3, 0,  4,   0, 5, 0,  -4, 0, -3,  5, 1},
        { 46, 0,  26,   0, 0,  5,   0, 5, 0,  -5, 0,  0,  5, 1},
    };
    /* Smooth 4-segment cubic-Bezier circular cross-section (deg_u=3, 12 pts, R = 9 units = 4.5 mm, kappa=5) */
    const int64_t R = 9, K = 5;
    std::vector<BrepFfpRatPt2> prof = {
        { R,  0, 1, 0}, { R,  K, 1, 0}, { K,  R, 1, 0},
        { 0,  R, 1, 0}, {-K,  R, 1, 0}, {-R,  K, 1, 0},
        {-R,  0, 1, 0}, {-R, -K, 1, 0}, {-K, -R, 1, 0},
        { 0, -R, 1, 0}, { K, -R, 1, 0}, { R, -K, 1, 0},
    };
    return make_mixed_swept_pipe_solid(frames, prof, 3ULL, 20ULL, BREP_FFP_MODE_CUBIC, 0.5, out, err);
}

/* ============================================================================
 * Suite 1: Negative & Fail-Closed Tests across ALL Verified NURBS APIs
 * ============================================================================ */
void run_negative_fail_closed_tests() {
    std::cout << "\n[Suite 1] Fail-Closed Negative & Precondition Tests\n";
    std::string err;
    StrictMixedNurbsSolid empty{}, box{}, out{};
    check(make_mixed_box(0, 0, 0, 10, 10, 10, box, err), "make valid reference box");
    check(!mixed_nurbs_boolean(empty, box, BREP_VKCB_OP_UNION, out, err), "reject empty operand A");
    check(!mixed_nurbs_boolean(box, empty, BREP_VKCB_OP_DIFF, out, err), "reject empty operand B");
    check(!mixed_nurbs_boolean(box, box, 99ULL, out, err), "reject invalid Boolean opcode");

    StrictMixedNurbsSolid far_box{};
    check(make_mixed_box(100, 100, 100, 110, 110, 110, far_box, err), "make disjoint far box");
    check(!mixed_nurbs_boolean(box, far_box, BREP_VKCB_OP_INTER, out, err), "reject disjoint INTER fail-closed");

    /* Self-folding pipe must fail closed with BREP_FFP_ERR_FOLDBACK (7)! */
    std::vector<BrepFfpFrame> fold_fr = {
        {0, 0, 0,   5, 0, 0,   0, 5, 0,   0, 0, 5,  5, 5},
        {0, 0, 20,  5, 0, 0,   0, 5, 0,   0, 0, 5,  5, 5},
    };
    std::vector<BrepFfpRatPt2> fold_pr = {
        {10, 0, 1, 0}, {0, 10, 1, 0}, {-10, 0, 1, 0}, {0, -10, 1, 0}
    };
    check(!make_mixed_swept_pipe_solid(fold_fr, fold_pr, 1ULL, 50ULL, BREP_FFP_MODE_CUBIC, 1.0, out, err),
          "reject self-folding pipe sweep (ERR_FOLDBACK=7)");

    /* Direct fail-closed checks on verified NativeBRepNurbsSsi NULL / degenerate inputs */
    BrepNurbsPatch bad_p{};
    BrepNurbsEvalOut eo{};
    int64_t cls = 0;
    BrepNurbsPairOut po{};
    BrepNurbsRayOut ro{};
    check(leanqbe_brep_nurbs_eval_rat_curve(nullptr, 0, 1, &eo) == BREP_NURBS_FAIL,
          "eval_rat_curve rejects NULL fail-closed");
    check(leanqbe_brep_nurbs_analytic_hull_prune(nullptr, &bad_p, &cls) == BREP_NURBS_FAIL,
          "analytic_hull_prune rejects NULL fail-closed");
    check(leanqbe_brep_nurbs_patch_pair_prune_and_cone(&bad_p, &bad_p, &po) == BREP_NURBS_FAIL,
          "patch_pair_prune_and_cone rejects zero-degree patch fail-closed");
    check(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(nullptr, &bad_p, nullptr, nullptr, &ro) == BREP_NURBS_FAIL,
          "ray_patch_krawczyk_cert rejects NULL fail-closed");
}

/* ============================================================================
 * Suite 2: Algebraic Boolean Volume Identities & Ray-Krawczyk Point Classification
 * ============================================================================ */
void run_core_mixed_boolean_identities() {
    std::cout << "\n[Suite 2] Mixed Analytic ⊕ NURBS & NURBS ⊕ NURBS Boolean Identities\n";
    std::string err;

    /* 2A. Doubly-curved bicubic rational NURBS saddle slab ⊕ orthogonal analytic Cylinder! */
    StrictMixedNurbsSolid saddle{}, cyl{}, u_ab{}, i_ab{}, d_ab{};
    check(make_mixed_nurbs_saddle_slab(28.0, 0.0, 20.0, 3.0, 6.0, saddle, err),
          "build bicubic rational NURBS saddle slab (deg=(3,3), non-unit weights)");
    check(make_mixed_cylinder({3.0, -2.0, 0.0}, {0.0, 0.0, 1.0}, 10.0, -8.0, 32.0, cyl, err),
          "build orthogonal piercing analytic cylinder");

    /* Ray-Krawczyk point classification check on bicubic rational NURBS saddle! */
    uint64_t c_in = classify_point_in_mixed_solid(saddle, {0.0, 0.0, 10.0}, {0, 0, 1}, false);
    uint64_t c_out = classify_point_in_mixed_solid(saddle, {0.0, 0.0, 35.0}, {0, 0, 1}, false);
    check(c_in == BREP_VKCB_CLS_INSIDE, "ray-Krawczyk classifies saddle interior (0,0,10) INSIDE");
    check(c_out == BREP_VKCB_CLS_OUTSIDE, "ray-Krawczyk classifies exterior (0,0,35) OUTSIDE");

    check(mixed_nurbs_boolean(saddle, cyl, BREP_VKCB_OP_UNION, u_ab, err), "Saddle UNION Cylinder");
    check(mixed_nurbs_boolean(saddle, cyl, BREP_VKCB_OP_INTER, i_ab, err), "Saddle INTER Cylinder");
    check(mixed_nurbs_boolean(saddle, cyl, BREP_VKCB_OP_DIFF,  d_ab, err), "Saddle DIFF Cylinder");

    double lhs_u = u_ab.volume + i_ab.volume;
    double rhs_u = saddle.volume + cyl.volume;
    double rel_u = std::abs(lhs_u - rhs_u) / rhs_u;
    double rel_d = std::abs((d_ab.volume + i_ab.volume) - saddle.volume) / saddle.volume;
    std::cout << "    V(saddle)=" << saddle.volume << " V(cyl)=" << cyl.volume
              << " V(U)=" << u_ab.volume << " V(I)=" << i_ab.volume << " V(D)=" << d_ab.volume
              << " rel_U=" << rel_u << " rel_D=" << rel_d << "\n";
    check(rel_u < 1e-3, "inclusion-exclusion V(S∪C)+V(S∩C)==V(S)+V(C) < 1e-3");
    check(rel_d < 1e-3, "partition identity V(S\\C)+V(S∩C)==V(S) < 1e-3");

    /* Export BOTH Saddle DIFF Cyl and Saddle UNION Cyl to memory & verify StepVerify --strict! */
    std::vector<uint8_t> step_d, step_u;
    check(export_mixed_nurbs_step_bytes(d_ab, BREP_STEP_FLAG_AP214, step_d, err),
          "export Saddle DIFF Cyl STEP bytes + StepVerify --strict");
    check(export_mixed_nurbs_step_bytes(u_ab, BREP_STEP_FLAG_AP214, step_u, err),
          "export Saddle UNION Cyl STEP bytes + StepVerify --strict");

    /* 2B. Analytic Box ⊕ Extruded Cubic Bezier (`UNION`, `INTER`, `DIFF`) */
    StrictMixedNurbsSolid bez{}, box{}, bu{}, bi{}, bd{};
    check(build_cyclotron_bezier_body(bez, err), "build extruded cubic Bezier body");
    check(make_mixed_box(-20.0, -14.0, -5.0, 20.0, 14.0, 24.0, box, err), "build intersecting analytic box");
    check(mixed_nurbs_boolean(bez, box, BREP_VKCB_OP_UNION, bu, err), "BezierExtrude UNION Box");
    check(mixed_nurbs_boolean(bez, box, BREP_VKCB_OP_INTER, bi, err), "BezierExtrude INTER Box");
    check(mixed_nurbs_boolean(bez, box, BREP_VKCB_OP_DIFF,  bd, err), "BezierExtrude DIFF Box");
    double rel_bu = std::abs((bu.volume + bi.volume) - (bez.volume + box.volume)) / (bez.volume + box.volume);
    double rel_bd = std::abs((bd.volume + bi.volume) - bez.volume) / bez.volume;
    check(rel_bu < 1e-3, "BezierExtrude⊕Box inclusion-exclusion < 1e-3");
    check(rel_bd < 1e-3, "BezierExtrude⊕Box partition identity < 1e-3");
}

/* ============================================================================
 * Suite 3: 4 Flagship Mixed Analytic+NURBS Real-World Demos (Gallery v4 / Oracle)
 * ============================================================================ */
void run_flagship_demos(const fs::path &out_dir) {
    std::cout << "\n[Suite 3] 4 Flagship Mixed Analytic+NURBS Real-World Demos\n";
    if (!out_dir.empty()) fs::create_directories(out_dir);

    std::vector<DemoRecord> manifest;
    auto save_demo = [&](const std::string &id, const std::string &fname, const std::string &title,
                         const StrictMixedNurbsSolid &sol) {
        std::string err;
        std::vector<uint8_t> bytes;
        bool exp_ok = export_mixed_nurbs_step_bytes(sol, BREP_STEP_FLAG_AP214, bytes, err);
        check(exp_ok, "STEP export + StepVerify --strict: " + fname + (exp_ok ? "" : (" [" + err + "]")));
        if (!exp_ok) return;
        size_t n_ana = 0, n_nurbs = 0;
        count_face_kinds(sol, n_ana, n_nurbs);
        check(n_ana > 0 && n_nurbs > 0, fname + " has genuine mixed analytic (" + std::to_string(n_ana)
              + ") + NURBS (" + std::to_string(n_nurbs) + ") faces");
        check(sol.volume > 1.0, fname + " positive volume = " + std::to_string(sol.volume) + " mm^3");
        if (!out_dir.empty()) {
            fs::path p = out_dir / fname;
            bool w_ok = write_bytes_atomic(p, bytes.data(), bytes.size(), err);
            check(w_ok, "wrote " + p.string() + " (" + std::to_string(bytes.size()) + " B)");
        }
        manifest.push_back({id, fname, title, sol.volume, sol.area, sol.bbox,
                            sol.faces.size(), n_ana, n_nurbs, bytes.size()});
    };

    /* ------------------------------------------------------------------------
     * Demo 1: FreeCAD `EngineBlock` Twin-Cylinder Crankcase Clipped by Extruded NURBS Spline
     *   (Box [0,140]x[-40,40]x[0,110] DIFF Bore1(40,0,R=25) DIFF Bore2(100,0,R=25))
     *   INTER Extruded_Cubic_NURBS_Peanut
     *   DIFF Transverse_OilGallery_Cyl(x=70, z=55, axis=Y, R=10)
     * ------------------------------------------------------------------------ */
    {
        std::string err;
        StrictMixedNurbsSolid deck{}, bore1{}, bore2{}, peanut{}, oil_cyl{};
        StrictMixedNurbsSolid s1{}, s2{}, s3{}, final_eng{};
        bool ok = make_mixed_box(0.0, -40.0, 0.0, 140.0, 40.0, 110.0, deck, err)
               && make_mixed_cylinder({40.0, 0.0, 0.0}, {0.0, 0.0, 1.0}, 25.0, -10.0, 120.0, bore1, err)
               && make_mixed_cylinder({100.0, 0.0, 0.0}, {0.0, 0.0, 1.0}, 25.0, -10.0, 120.0, bore2, err)
               && build_engine_peanut_nurbs(peanut, err)
               && make_mixed_cylinder({70.0, 0.0, 55.0}, {0.0, 1.0, 0.0}, 10.0, -45.0, 45.0, oil_cyl, err)
               && mixed_nurbs_boolean(deck, bore1, BREP_VKCB_OP_DIFF, s1, err)
               && mixed_nurbs_boolean(s1, bore2, BREP_VKCB_OP_DIFF, s2, err)
               && mixed_nurbs_boolean(s2, peanut, BREP_VKCB_OP_INTER, s3, err)
               && mixed_nurbs_boolean(s3, oil_cyl, BREP_VKCB_OP_DIFF, final_eng, err);
        check(ok, "Demo 1 build: FreeCAD EngineBlock twin-bore crankcase INTER NURBS spline DIFF oil gallery"
                  + (ok ? "" : (" [" + err + "]")));
        if (ok) save_demo("01_engine_block", "01_freecad_engine_block_nurbs_clip.step",
                          "FreeCAD EngineBlock Twin-Cylinder Crankcase Clipped by Extruded NURBS Spline",
                          final_eng);
    }

    /* ------------------------------------------------------------------------
     * Demo 2: build123d `tea_cup` Revolved NURBS Cup Hollowed & Unioned with Swept Handle
     *   Outer_Revolved_NURBS_Cup (`nurbs_revolve_curve_patch`)
     *   UNION Swept_Bicubic_NURBS_Handle (`ffp_pipe_sweep_frames`)  [NURBS ⊕ NURBS!]
     *   DIFF  Inner_Revolved_NURBS_Cavity (`nurbs_revolve_curve_patch`)
     * ------------------------------------------------------------------------ */
    {
        std::string err;
        BrepVkabSurf z_ax{};
        z_ax.surf_id = 1u; z_ax.kind = BREP_VKAB_SURF_CYLINDER; z_ax.frame_scale = 1ULL;
        z_ax.ux = 1; z_ax.vy = 1; z_ax.wz = 1;
        /* scale_mm = 0.5 mm/unit: outer cup height 66 mm (132 u), r=22..38..36 mm (44..76..72 u) */
        std::vector<BrepNurbsCtrlPt> prof_out = {
            {44,   0, 0, 1},
            {70,  40, 0, 1},
            {78,  96, 0, 1},
            {72, 132, 0, 1},
        };
        /* inner cavity offset ~5 mm inward, bottom z=6 mm (12 u), extending above rim to z=74 mm (148 u) */
        std::vector<BrepNurbsCtrlPt> prof_in = {
            {34,  12, 0, 1},
            {58,  46, 0, 1},
            {66,  98, 0, 1},
            {62, 148, 0, 1},
        };
        StrictMixedNurbsSolid cup_out{}, cup_in{}, handle{}, with_handle{}, final_cup{};
        bool ok = make_mixed_revolved_nurbs_solid(z_ax, prof_out, 3ULL, 0.5, cup_out, err)
               && make_mixed_revolved_nurbs_solid(z_ax, prof_in,  3ULL, 0.5, cup_in,  err)
               && build_teacup_swept_handle(handle, err)
               && mixed_nurbs_boolean(cup_out, handle, BREP_VKCB_OP_UNION, with_handle, err)
               && mixed_nurbs_boolean(with_handle, cup_in, BREP_VKCB_OP_DIFF, final_cup, err);
        check(ok, "Demo 2 build: build123d tea_cup revolved NURBS UNION swept NURBS handle DIFF inner cavity"
                  + (ok ? "" : (" [" + err + "]")));
        if (ok) save_demo("02_tea_cup", "02_b123d_tea_cup_revolved_handle.step",
                          "build123d Tea Cup: Revolved Rational NURBS Hollowed & Unioned with Swept NURBS Handle",
                          final_cup);
    }

    /* ------------------------------------------------------------------------
     * Demo 3: Dune 3D `cyclotron-smart` Mixed Bezier-Extrude Bike Computer Shell
     *   Cubic-Bezier Extruded Body (`ffp_extrude_bezier2d`)
     *   DIFF Lateral Button Cyl 1 (y > 0, axis=Y, piercing NURBS wall!)
     *   DIFF Lateral Button Cyl 2 (y < 0, axis=Y, piercing NURBS wall!)
     *   DIFF Rear Sensor Port Cyl (x < 0, axis=X, piercing curved tail wall!)
     *   DIFF Top Planar Display Recess Box + Optical Sensor Bore Cyl!
     * ------------------------------------------------------------------------ */
    {
        std::string err;
        StrictMixedNurbsSolid body{}, btn1{}, btn2{}, port{}, recess{}, optic{};
        StrictMixedNurbsSolid s1{}, s2{}, s3{}, s4{}, final_cyc{};
        bool ok = build_cyclotron_bezier_body(body, err)
               && make_mixed_cylinder({-6.0, 0.0, 9.0}, {0.0, 1.0, 0.0}, 3.5, 16.0, 36.0, btn1, err)
               && make_mixed_cylinder({-6.0, 0.0, 9.0}, {0.0, 1.0, 0.0}, 3.5, -36.0, -16.0, btn2, err)
               && make_mixed_cylinder({0.0, 0.0, 9.0}, {1.0, 0.0, 0.0}, 4.0, -48.0, -28.0, port, err)
               && make_mixed_box(-22.0, -13.0, 15.0, 18.0, 13.0, 24.0, recess, err)
               && make_mixed_cylinder({26.0, 0.0, 0.0}, {0.0, 0.0, 1.0}, 4.5, -4.0, 24.0, optic, err)
               && mixed_nurbs_boolean(body, btn1, BREP_VKCB_OP_DIFF, s1, err)
               && mixed_nurbs_boolean(s1, btn2, BREP_VKCB_OP_DIFF, s2, err)
               && mixed_nurbs_boolean(s2, port, BREP_VKCB_OP_DIFF, s3, err)
               && mixed_nurbs_boolean(s3, recess, BREP_VKCB_OP_DIFF, s4, err)
               && mixed_nurbs_boolean(s4, optic, BREP_VKCB_OP_DIFF, final_cyc, err);
        check(ok, "Demo 3 build: Dune 3D cyclotron-smart cubic Bezier housing DIFF buttons/port/recess/optic"
                  + (ok ? "" : (" [" + err + "]")));
        if (ok) save_demo("03_cyclotron_housing", "03_dune3d_cyclotron_bezier_housing.step",
                          "Dune 3D Cyclotron-Smart Mixed Cubic-Bezier Bike Computer Housing",
                          final_cyc);
    }

    /* ------------------------------------------------------------------------
     * Demo 4: Cylinder-Pierced Doubly-Curved Bicubic Rational NURBS Saddle Housing
     *   Bicubic Rational NURBS Saddle Slab (deg=(3,3), non-unit weights)
     *   UNION Off-Center Analytic Mounting Boss Cylinder (-15, 11, R=6.5, z=[6, 28])
     *   DIFF  Central Orthogonal Piercing Analytic Cylinder (2, -2, R=10.5, z=[-10, 36])
     * ------------------------------------------------------------------------ */
    {
        std::string err;
        StrictMixedNurbsSolid saddle{}, boss{}, hole{}, s1{}, final_sad{};
        bool ok = make_mixed_nurbs_saddle_slab(28.0, 0.0, 20.0, 3.0, 6.0, saddle, err)
               && make_mixed_cylinder({-15.0, 11.0, 0.0}, {0.0, 0.0, 1.0}, 6.5, 6.0, 28.0, boss, err)
               && make_mixed_cylinder({2.0, -2.0, 0.0}, {0.0, 0.0, 1.0}, 10.5, -10.0, 36.0, hole, err)
               && mixed_nurbs_boolean(saddle, boss, BREP_VKCB_OP_UNION, s1, err)
               && mixed_nurbs_boolean(s1, hole, BREP_VKCB_OP_DIFF, final_sad, err);
        check(ok, "Demo 4 build: Doubly-curved bicubic rational NURBS saddle UNION boss DIFF central cylinder"
                  + (ok ? "" : (" [" + err + "]")));
        if (ok) save_demo("04_nurbs_saddle_cyl", "04_nurbs_saddle_cyl_boolean.step",
                          "Doubly-Curved Bicubic Rational NURBS Saddle Housing with Boss & Central Bore",
                          final_sad);
    }

    /* Write manifest.json for Gallery v4 & FreeCAD 1.1.3 oracle verification! */
    if (!out_dir.empty() && !manifest.empty()) {
        fs::path mp = out_dir / "manifest.json";
        std::ofstream ofs(mp);
        ofs << std::fixed << std::setprecision(6);
        ofs << "{\n  \"extension\": \"ext2_analytic_nurbs_booleans\",\n  \"demos\": [\n";
        for (size_t i = 0; i < manifest.size(); i++) {
            const auto &d = manifest[i];
            ofs << "    {\n"
                << "      \"id\": \"" << d.id << "\",\n"
                << "      \"file\": \"" << d.filename << "\",\n"
                << "      \"title\": \"" << d.title << "\",\n"
                << "      \"volume_mm3\": " << d.volume << ",\n"
                << "      \"area_mm2\": " << d.area << ",\n"
                << "      \"bbox_min\": [" << d.bbox.lo[0] << ", " << d.bbox.lo[1] << ", " << d.bbox.lo[2] << "],\n"
                << "      \"bbox_max\": [" << d.bbox.hi[0] << ", " << d.bbox.hi[1] << ", " << d.bbox.hi[2] << "],\n"
                << "      \"n_faces\": " << d.n_faces << ",\n"
                << "      \"n_analytic_faces\": " << d.n_analytic_faces << ",\n"
                << "      \"n_nurbs_faces\": " << d.n_nurbs_faces << ",\n"
                << "      \"step_bytes\": " << d.step_bytes << "\n"
                << "    }" << (i + 1 < manifest.size() ? "," : "") << "\n";
        }
        const auto &t = nurbs_bool_telemetry();
        ofs << "  ],\n  \"verified_telemetry\": {\n"
            << "    \"total_x64_calls\": " << total_x64_calls() << ",\n"
            << "    \"nurbs_eval_rat_curve\": " << t.eval_rat_curve.load() << ",\n"
            << "    \"nurbs_knot_insert_curve\": " << t.knot_insert_curve.load() << ",\n"
            << "    \"nurbs_subdivide_patch_uv\": " << t.subdivide_patch_uv.load() << ",\n"
            << "    \"nurbs_revolve_curve_patch\": " << t.revolve_curve_patch.load() << ",\n"
            << "    \"nurbs_analytic_hull_prune\": " << t.analytic_hull_prune.load() << ",\n"
            << "    \"nurbs_analytic_hull_pruned_hits\": " << t.analytic_hull_pruned_hits.load() << ",\n"
            << "    \"nurbs_patch_pair_prune_and_cone\": " << t.patch_pair_prune_and_cone.load() << ",\n"
            << "    \"nurbs_patch_pair_disjoint_hits\": " << t.patch_pair_disjoint_hits.load() << ",\n"
            << "    \"nurbs_patch_pair_transverse_hits\": " << t.patch_pair_transverse_hits.load() << ",\n"
            << "    \"nurbs_ray_patch_krawczyk_cert\": " << t.ray_patch_krawczyk_cert.load() << ",\n"
            << "    \"nurbs_ray_krawczyk_unique_hits\": " << t.ray_krawczyk_unique_hits.load() << ",\n"
            << "    \"nurbs_ray_krawczyk_no_hits\": " << t.ray_krawczyk_no_hits.load() << ",\n"
            << "    \"ffp_extrude_bezier2d\": " << t.ffp_extrude_bezier2d.load() << ",\n"
            << "    \"ffp_pipe_sweep_frames\": " << t.ffp_pipe_sweep_frames.load() << ",\n"
            << "    \"ffp_eval_bezier_surf_box\": " << t.ffp_eval_bezier_surf_box.load() << ",\n"
            << "    \"vkcb_select_bool_faces\": " << t.vkcb_select_bool_faces.load() << ",\n"
            << "    \"vkcb_verify_curved_stitch\": " << t.vkcb_verify_curved_stitch.load() << ",\n"
            << "    \"vkce_arrange_uv_2d\": " << t.vkce_arrange_uv_2d.load() << ",\n"
            << "    \"vkce_uv_point_winding\": " << t.vkce_uv_point_winding.load() << ",\n"
            << "    \"vkce_accumulate_poly_vol_area\": " << t.vkce_accumulate_poly_vol_area.load() << ",\n"
            << "    \"step_verify_bytes\": " << t.step_verify_bytes.load() << "\n"
            << "  }\n}\n";
        check(ofs.good(), "wrote manifest.json (" + mp.string() + ")");
    }
}

/* ============================================================================
 * Suite 4: Live Verified Kernel Telemetry Gate
 * ============================================================================ */
void run_telemetry_assertions() {
    std::cout << "\n[Suite 4] Live Verified Kernel Call Counter Assertions\n";
    const auto &t = nurbs_bool_telemetry();
    std::cout << "    total_x64_calls               = " << total_x64_calls() << "\n"
              << "    nurbs_eval_rat_curve          = " << t.eval_rat_curve.load() << "\n"
              << "    nurbs_knot_insert_curve       = " << t.knot_insert_curve.load() << "\n"
              << "    nurbs_subdivide_patch_uv      = " << t.subdivide_patch_uv.load() << "\n"
              << "    nurbs_revolve_curve_patch     = " << t.revolve_curve_patch.load() << "\n"
              << "    nurbs_analytic_hull_prune     = " << t.analytic_hull_prune.load()
              << " (pruned=" << t.analytic_hull_pruned_hits.load() << ")\n"
              << "    nurbs_patch_pair_prune_cone   = " << t.patch_pair_prune_and_cone.load()
              << " (disjoint=" << t.patch_pair_disjoint_hits.load()
              << ", transverse=" << t.patch_pair_transverse_hits.load() << ")\n"
              << "    nurbs_ray_patch_krawczyk_cert = " << t.ray_patch_krawczyk_cert.load()
              << " (unique=" << t.ray_krawczyk_unique_hits.load()
              << ", no_hit=" << t.ray_krawczyk_no_hits.load() << ")\n"
              << "    ffp_extrude_bezier2d          = " << t.ffp_extrude_bezier2d.load() << "\n"
              << "    ffp_pipe_sweep_frames         = " << t.ffp_pipe_sweep_frames.load() << "\n"
              << "    ffp_eval_bezier_surf_box      = " << t.ffp_eval_bezier_surf_box.load() << "\n"
              << "    vkcb_select_bool_faces        = " << t.vkcb_select_bool_faces.load() << "\n"
              << "    vkcb_verify_curved_stitch     = " << t.vkcb_verify_curved_stitch.load() << "\n"
              << "    vkce_arrange_uv_2d            = " << t.vkce_arrange_uv_2d.load() << "\n"
              << "    vkce_uv_point_winding         = " << t.vkce_uv_point_winding.load() << "\n"
              << "    vkce_accumulate_poly_vol_area = " << t.vkce_accumulate_poly_vol_area.load() << "\n"
              << "    step_verify_bytes             = " << t.step_verify_bytes.load() << "\n";

    check(t.eval_rat_curve.load() > 0,          "live calls > 0: leanqbe_brep_nurbs_eval_rat_curve");
    check(t.knot_insert_curve.load() > 0,       "live calls > 0: leanqbe_brep_nurbs_knot_insert_curve");
    check(t.subdivide_patch_uv.load() > 0,      "live calls > 0: leanqbe_brep_nurbs_subdivide_patch_uv");
    check(t.revolve_curve_patch.load() > 0,     "live calls > 0: leanqbe_brep_nurbs_revolve_curve_patch");
    check(t.analytic_hull_prune.load() > 0,     "live calls > 0: leanqbe_brep_nurbs_analytic_hull_prune");
    check(t.analytic_hull_pruned_hits.load() > 0, "live hull pruning actually pruned sub-patches");
    check(t.patch_pair_prune_and_cone.load() > 0, "live calls > 0: leanqbe_brep_nurbs_patch_pair_prune_and_cone");
    check(t.ray_patch_krawczyk_cert.load() > 0, "live calls > 0: leanqbe_brep_nurbs_ray_patch_krawczyk_cert");
    check(t.ray_krawczyk_unique_hits.load() > 0, "live Krawczyk certified >= 1 UNIQUE_HIT on NURBS");
    check(t.ffp_extrude_bezier2d.load() > 0,    "live calls > 0: leanqbe_brep_ffp_extrude_bezier2d");
    check(t.ffp_pipe_sweep_frames.load() > 0,   "live calls > 0: leanqbe_brep_ffp_pipe_sweep_frames");
    check(t.ffp_eval_bezier_surf_box.load() > 0,"live calls > 0: leanqbe_brep_ffp_eval_bezier_surf_box");
    check(t.vkcb_select_bool_faces.load() > 0,  "live calls > 0: leanqbe_brep_vkcb_select_bool_faces");
    check(t.vkcb_verify_curved_stitch.load() > 0, "live calls > 0: leanqbe_brep_vkcb_verify_curved_stitch");
    check(t.vkce_arrange_uv_2d.load() > 0,      "live calls > 0: leanqbe_brep_vkce_arrange_uv_2d");
    check(t.vkce_uv_point_winding.load() > 0,   "live calls > 0: leanqbe_brep_vkce_uv_point_winding");
    check(t.vkce_accumulate_poly_vol_area.load() > 0, "live calls > 0: leanqbe_brep_vkce_accumulate_poly_vol_area");
    check(t.step_verify_bytes.load() >= 6,      "live calls >= 6: leanqbe_brep_step_verify_bytes --strict");
}

} // namespace

int main(int argc, char **argv) {
    fs::path out_dir;
    for (int i = 1; i < argc; i++) {
        if (std::strcmp(argv[i], "--out-dir") == 0 && i + 1 < argc) {
            out_dir = argv[++i];
        }
    }
    reset_x64_calls();
    nurbs_bool_telemetry().reset();

    run_negative_fail_closed_tests();
    run_core_mixed_boolean_identities();
    run_flagship_demos(out_dir);
    run_telemetry_assertions();

    std::cout << "\n=== Extension 2 Summary: " << g_pass << " PASS, " << g_fail << " FAIL ===\n";
    return (g_fail == 0) ? 0 : 1;
}
