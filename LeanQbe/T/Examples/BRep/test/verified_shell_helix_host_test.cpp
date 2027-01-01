/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE.
 *
 * Extension 1 Standalone Strict Verified-Only Host Test & Real-World Mechanical
 * CAD Demo Generator (`verified_shell_helix_host_test.cpp`):
 *
 * Exercises ALL 6 live `leanqbe_brep_shoff_*` (`NativeBRepShellOffset`) exports AND
 * ALL 5 live `leanqbe_brep_hxs_*` (`NativeBRepHelixSweep`) exports through
 * `vkernel_strict_v5d_shell_helix_host.hpp` (linked `--whole-archive libvbrep.a`,
 * ZERO OpenCASCADE, ZERO unverified C11), and generates 6 real-world watertight
 * STEP mechanical assemblies gated by `StepVerify --strict` + FreeCAD 1.1.3 BRepCheck:
 *   01_kcl_enclosure_tray_and_lid.step   - Thin-wall interlocking electronics enclosure
 *   02_cq_ex026_interlocking_case.step   - CadQuery Ex026 rounded stepped-lip 2-part case
 *   03_b123d_drafted_cast_bearing.step   - Cast drafted flanged bearing housing
 *   04_iso_m8_bolt_and_nut.step          - ISO M8x1.25 threaded bolt & mating hex nut
 *   05_helical_coil_spring.step          - Multi-turn circular-section helical coil spring
 *   06_kcl_helical_planetary_gearset.step - 6-gear meshing helical planetary gearset
 */
#include "vkernel_strict_host.hpp"
#include "vkernel_strict_v5d_shell_helix_host.hpp"

#include <cmath>
#include <cstdio>
#include <cstdlib>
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

struct DemoManifestEntry {
    std::string name;
    std::string file;
    double      expected_vol = 0.0;
    int         expected_solids = 1;
    int         expected_shells = 1;
    double      rel_tol = 0.02;
};

std::vector<DemoManifestEntry> g_manifest;

void check(bool cond, const std::string &msg) {
    if (cond) {
        g_pass++;
        std::cout << "  [PASS] " << msg << "\n";
    } else {
        g_fail++;
        std::cerr << "  [FAIL] " << msg << "\n";
    }
}

BrepVkabSurf make_cardinal_surf(uint32_t id, uint32_t kind,
                                int64_t cx, int64_t cy, int64_t cz,
                                int64_t r1, int64_t r2) {
    BrepVkabSurf s{};
    s.surf_id = id; s.kind = kind; s.frame_scale = 1ULL;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1; s.vy = 1; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

bool make_z_cylinder(double cx, double cy, double z0, double z1, double r,
                     StrictAnalyticSolid &out, std::string &err) {
    AnalyticLoop2D lp{};
    lp.is_circle = true; lp.is_hole = false;
    lp.cx = cx; lp.cy = cy; lp.r = r;
    const double orig[3] = {0.0, 0.0, 0.0};
    const double wu[3] = {1.0, 0.0, 0.0}, wv[3] = {0.0, 1.0, 0.0}, wn[3] = {0.0, 0.0, 1.0};
    return produce_analytic_extrude({lp}, orig, wu, wv, wn, z0, z1, out, err);
}

/* ============================================================================
 * Part 1: Positive & Negative Fail-Closed Unit Tests (All 11 Verified Exports)
 * ============================================================================ */

void run_shoff_unit_tests() {
    std::cout << "[Unit 1] NativeBRepShellOffset host wrappers (all 6 live exports)...\n";
    std::string err;

    /* 1. offset_analytic_surf: all 5 kinds + fail-closed collapse/spindle/non-Pyth */
    {
        BrepVkabSurf in_pl{};
        in_pl.surf_id = 1u; in_pl.kind = BREP_VKAB_SURF_PLANE; in_pl.frame_scale = 5ULL;
        in_pl.cx = 1; in_pl.cy = 2; in_pl.cz = 3;
        in_pl.ux = -4; in_pl.uy = 3; in_pl.uz = 0;
        in_pl.vx = 0;  in_pl.vy = 0; in_pl.vz = 5;
        in_pl.wx = 3;  in_pl.wy = 4; in_pl.wz = 0;
        BrepVkabSurf out_s{};
        check(shoff_offset_analytic_surf(in_pl, 10, 1, out_s, err)
                  && out_s.cx == 7 && out_s.cy == 10 && out_s.cz == 3,
              "shoff_offset_analytic_surf: Pythagorean Plane +10 -> (7,10,3)");

        BrepVkabSurf cyl = make_cardinal_surf(2u, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 8, 0);
        check(shoff_offset_analytic_surf(cyl, -3, 1, out_s, err) && out_s.r1 == 5,
              "shoff_offset_analytic_surf: Cylinder R=8 -3 -> R'=5");
        check(!shoff_offset_analytic_surf(cyl, -8, 1, out_s, err),
              "shoff_offset_analytic_surf: fail-closed Cylinder collapse R=8 -8");

        BrepVkabSurf sph = make_cardinal_surf(3u, BREP_VKAB_SURF_SPHERE, 1, 2, 3, 10, 0);
        check(shoff_offset_analytic_surf(sph, 4, 1, out_s, err) && out_s.r1 == 14,
              "shoff_offset_analytic_surf: Sphere R=10 +4 -> R'=14");

        BrepVkabSurf tor = make_cardinal_surf(4u, BREP_VKAB_SURF_TORUS, 0, 0, 0, 12, 4);
        check(shoff_offset_analytic_surf(tor, 2, 1, out_s, err) && out_s.r1 == 12 && out_s.r2 == 6,
              "shoff_offset_analytic_surf: Torus (12,4) +2 -> (12,6)");
        check(!shoff_offset_analytic_surf(tor, 8, 1, out_s, err),
              "shoff_offset_analytic_surf: fail-closed Torus spindle (12,4) +8");

        BrepVkabSurf cone = make_cardinal_surf(5u, BREP_VKAB_SURF_CONE, 0, 0, 20, 3, 4);
        check(shoff_offset_analytic_surf(cone, 3, 1, out_s, err) && out_s.cz == 15,
              "shoff_offset_analytic_surf: Pyth(3,4,5) Cone +3 -> apex z=15");
        BrepVkabSurf bad_cone = make_cardinal_surf(6u, BREP_VKAB_SURF_CONE, 0, 0, 0, 1, 1);
        check(!shoff_offset_analytic_surf(bad_cone, 1, 1, out_s, err),
              "shoff_offset_analytic_surf: fail-closed non-Pythagorean Cone (1,1)");
        check(!shoff_offset_analytic_surf(cyl, 1, 0, out_s, err),
              "shoff_offset_analytic_surf: fail-closed t_den == 0");
    }

    /* 2. offset_csg_solid: curved CSG DAG + axial slab adjustment + collapse rejection */
    {
        std::vector<BrepVkabSurf> surfs = {
            make_cardinal_surf(0u, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 10, 0),
            make_cardinal_surf(1u, BREP_VKAB_SURF_SPHERE,   0, 0, 0, 14, 0)
        };
        std::vector<BrepVkabCsgNode> nodes(3);
        nodes[0] = {BREP_VKAB_CSG_LEAF, 0, 0, 1, -4, 16, 0, 0};
        nodes[1] = {BREP_VKAB_CSG_LEAF, 1, 0, 0,  0,  0, 0, 0};
        nodes[2] = {BREP_VKAB_CSG_INTER, 0, 1, 0, 0,  0, 0, 0};

        std::vector<BrepVkabSurf> os;
        std::vector<BrepVkabCsgNode> on;
        BrepVkabSolidDesc odesc{};
        check(shoff_offset_csg_solid(surfs, nodes, -2, 1, os, on, odesc, err)
                  && os[0].r1 == 8 && os[1].r1 == 12 && on[0].z_lo == -2 && on[0].z_hi == 14,
              "shoff_offset_csg_solid: inward -2 exact radii (8,12) & slab [-2,14]");
        check(!shoff_offset_csg_solid(surfs, nodes, -10, 1, os, on, odesc, err),
              "shoff_offset_csg_solid: fail-closed cylinder collapse at t=-10");
    }

    /* 3. offset_2d_wire_miter: rectangle + arc radius + chamfered pentagon + inversion reject */
    {
        std::vector<BrepShoffWireSeg2D> rect = {
            { 0,  0,  0, -1, 1, 0},
            {40,  0,  1,  0, 1, 6},
            {40, 20,  0,  1, 1, 0},
            { 0, 20, -1,  0, 1, 0}
        };
        ShoffWireOffsetResult wr{};
        check(shoff_offset_2d_wire_miter(rect, -2, 1, wr, err)
                  && wr.common_den == 1ULL && wr.pts[0].x_num == 2 && wr.pts[0].y_num == 2
                  && wr.pts[1].arc_r == 4,
              "shoff_offset_2d_wire_miter: rect inward -2 exact miters & arc_r 6->4");
        check(!shoff_offset_2d_wire_miter(rect, -10, 1, wr, err),
              "shoff_offset_2d_wire_miter: fail-closed inward collapse t=-10");

        std::vector<BrepShoffWireSeg2D> pent = {
            { 0,  0,  0, -1, 1, 0},
            {16,  0,  3, -4, 5, 0},
            {20,  3,  1,  0, 1, 0},
            {20, 12,  0,  1, 1, 0},
            { 0, 12, -1,  0, 1, 0}
        };
        AnalyticLoop2D lp{};
        check(shoff_offset_2d_wire_miter(pent, 1, 2, wr, err)
                  && shoff_wire_result_to_analytic_loop(wr, 1.0, false, lp, err)
                  && lp.segs.size() == 5u,
              "shoff_offset_2d_wire_miter: Pyth(3,4,5) pentagon +1/2 -> AnalyticLoop2D");
    }

    /* 4. shell_box_wall_cavities: closed, stepped tray, tube + fail-closed rejects */
    {
        BrepShoffBoxShellIn bi{};
        bi.xmin = 0; bi.xmax = 40; bi.ymin = 0; bi.ymax = 30; bi.zmin = 0; bi.zmax = 20;
        bi.wall_t = 3; bi.open_mask = 32ULL; bi.lip_h = 4; bi.lip_w = 1;
        BrepShoffBoxShellOut bo{};
        check(shoff_shell_box_wall_cavities(bi, bo, err)
                  && bo.in_xmin == 3 && bo.in_xmax == 37 && bo.lip_zmin == 16
                  && bo.min_wall_clr == 2ULL && bo.vol_shell > 0ULL,
              "shoff_shell_box_wall_cavities: open-top stepped lip tray OK");
        bi.open_mask = 7ULL; /* 3 faces open > 2 */
        check(!shoff_shell_box_wall_cavities(bi, bo, err),
              "shoff_shell_box_wall_cavities: fail-closed popcount(open_mask) > 2");
        bi.open_mask = 32ULL; bi.wall_t = 10; /* 2*10 == dz */
        check(!shoff_shell_box_wall_cavities(bi, bo, err),
              "shoff_shell_box_wall_cavities: fail-closed 2*wall_t >= dz");
    }

    /* 5 & 6. draft_plane_face & draft_cyl_to_cone + fail-closed rejects */
    {
        BrepVkabSurf in_p{};
        in_p.surf_id = 1u; in_p.kind = BREP_VKAB_SURF_PLANE; in_p.frame_scale = 1ULL;
        in_p.cx = 20; in_p.cy = 0; in_p.cz = 5;
        in_p.ux = 0; in_p.uy = 1; in_p.uz = 0;
        in_p.vx = 0; in_p.vy = 0; in_p.vz = 1;
        in_p.wx = 1; in_p.wy = 0; in_p.wz = 0;
        BrepShoffDraftSpec dr{0, 0, 0, 0, 0, 1, 1ULL, 9, 40, 0ULL};
        BrepVkabSurf out_p{};
        check(shoff_draft_plane_face(in_p, dr, out_p, err)
                  && out_p.frame_scale == 41ULL && out_p.wx == 40 && out_p.wz == 9
                  && out_p.cx == 20 && out_p.cz == 0,
              "shoff_draft_plane_face: Pyth(9,40,41) plane draft exact normal (40,0,9) & hinge");
        dr.d_num = 1; dr.d_den = 1;
        check(!shoff_draft_plane_face(in_p, dr, out_p, err),
              "shoff_draft_plane_face: fail-closed non-Pythagorean draft (1,1)");

        BrepVkabSurf cyl = make_cardinal_surf(2u, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 20, 0);
        dr.d_num = 1; dr.d_den = 8;
        BrepShoffDraftConeOut dc{};
        check(shoff_draft_cyl_to_cone(cyl, dr, 0, 32, dc, err)
                  && dc.cone.cz == 160 && dc.r_bot_num == 160 && dc.r_top_num == 128 && dc.r_den == 8ULL,
              "shoff_draft_cyl_to_cone: R=20 boss drafted 1/8 -> apex z=160, R_top=16");
        check(!shoff_draft_cyl_to_cone(cyl, dr, 0, 160, dc, err),
              "shoff_draft_cyl_to_cone: fail-closed apex pinch r_top == 0");
    }
}

void run_hxs_unit_tests() {
    std::cout << "[Unit 2] NativeBRepHelixSweep host wrappers (all 5 live exports)...\n";
    std::string err;

    /* 1. Helix spec & rail validation + fail-closed pitch overlap & reflected frame */
    BrepHxsSpec spec{};
    spec.frame = make_hxs_unit_frame(0, 0, 0);
    spec.radius = 400; spec.pitch = 125; spec.n_quarters = 8; spec.handedness = 1;
    spec.profile_r_min = 68; spec.profile_r_max = 0; spec.profile_z_height = 105;

    BrepHxsCert cert{};
    std::vector<BrepHxsQuarterArc> rail;
    check(hxs_check_helix_params(spec, cert, err) && cert.r_inner == 332 && cert.pitch_clearance == 20
              && hxs_gen_helix_rail(spec, rail, err) && rail.size() == 8u,
          "hxs_check_helix_params + hxs_gen_helix_rail: 2-turn ISO M8 rail OK");

    BrepHxsSpec bad = spec;
    bad.profile_z_height = bad.pitch;
    check(!hxs_check_helix_params(bad, cert, err),
          "hxs_check_helix_params: fail-closed self-intersecting pitch (zh == P)");
    bad = spec; bad.frame.wz = -1;
    check(!hxs_check_helix_params(bad, cert, err),
          "hxs_check_helix_params: fail-closed reflected frame");

    /* 2. Adversarial assembly seam tampering rejection via eval_helix_aabb_and_seams */
    BrepHxsProfile vprof{BREP_HXS_PROF_LINEAR, 332, 0, 1, 0, 0, 1, 400, 50, 1};
    std::vector<BrepHxsThreadPatch> pats(8);
    bool sw_ok = true;
    for (uint64_t q = 0; q < 8; q++) {
        count_x64();
        if (leanqbe_brep_hxs_sweep_thread_patch(&spec, q, &vprof, &pats[(size_t)q]) != BREP_HXS_OK)
            sw_ok = false;
    }
    BrepHxsAssemblyCert ac{};
    count_x64();
    bool ac_ok = sw_ok && (leanqbe_brep_hxs_eval_helix_aabb_and_seams(pats.data(), 8ULL, &ac) == BREP_HXS_OK);
    pats[3].pts[1].wx += 1;
    count_x64();
    bool ac_rej = (leanqbe_brep_hxs_eval_helix_aabb_and_seams(pats.data(), 8ULL, &ac) == BREP_HXS_ERR_TOPO);
    check(ac_ok && ac_rej,
          "hxs_eval_helix_aabb_and_seams: valid 8-quarter assembly OK + 1-unit seam tamper rejected (ERR_TOPO)");

    /* 3. Twist extrude fail-closed checks */
    BrepHxsTwistSpec ts{make_hxs_unit_frame(), 0, 1000, 1, 6, 0};
    std::vector<BrepHxsSeg2> sq = build_regular_polygon_2d(6, 500.0, 0.0, true);
    StrictFreeformSolid tw_sol;
    check(produce_twist_extruded_solid(ts, sq, nullptr, nullptr, 0.01, tw_sol, err)
              && tw_sol.patches.size() == 6u,
          "produce_twist_extruded_solid: twisted hexagon +1/6 OK");
    ts.twist_num = 7; ts.twist_den = 6;
    check(!produce_twist_extruded_solid(ts, sq, nullptr, nullptr, 0.01, tw_sol, err),
          "produce_twist_extruded_solid: fail-closed |twist_num| > twist_den");
}

/* ============================================================================
 * Part 2: Build & Verify All 6 Real-World Mechanical CAD Models!
 * ============================================================================ */

/* Model 1: KittyCAD `kcl-samples/enclosure` Thin-Wall Interlocking Electronics Enclosure
 *   - Open-top tray (`shoff_shell_box_wall_cavities` with stepped lip `open_mask=32`)
 *   - 4 internal screw bosses (outer R=4 derived from M3 bore R=2 via `shoff_offset_analytic_surf`)
 *   - Verified CSG offset certificate via `shoff_offset_csg_solid`
 *   - Mating interlocking lid with seam tongue derived via `shoff_offset_2d_wire_miter`
 *   - 4 through mounting holes in lid */
void build_demo_01_kcl_enclosure(const fs::path &demo_dir) {
    std::cout << "[Demo 01] KittyCAD Thin-Wall Interlocking Electronics Enclosure...\n";
    std::string err;

    /* Step A: Certify tray wall cavities & stepped lip via live `shoff_shell_box_wall_cavities`. */
    BrepShoffBoxShellIn bi{};
    bi.xmin = 0; bi.xmax = 80; bi.ymin = 0; bi.ymax = 60; bi.zmin = 0; bi.zmax = 24;
    bi.wall_t = 3; bi.open_mask = 32ULL; bi.lip_h = 4; bi.lip_w = 1;
    BrepShoffBoxShellOut bo{};
    bool ok = shoff_shell_box_wall_cavities(bi, bo, err);
    check(ok && bo.in_xmin == 3 && bo.in_xmax == 77 && bo.in_ymin == 3 && bo.in_ymax == 57
              && bo.in_zmin == 3 && bo.in_zmax == 24 && bo.lip_zmin == 20 && bo.vol_shell == 30244ULL,
          "01a. Live shoff_shell_box_wall_cavities certified tray vol_shell=30244, min_wall_clr=2");

    /* Step B: Derive screw boss outer cylinder R=4 from M3 bore R=2 via `shoff_offset_analytic_surf`
     * AND certify a boss CSG solid offset via `shoff_offset_csg_solid`! */
    BrepVkabSurf bore_surf = make_cardinal_surf(0u, BREP_VKAB_SURF_CYLINDER, 10, 10, 0, 2, 0);
    BrepVkabSurf boss_surf{};
    ok = ok && shoff_offset_analytic_surf(bore_surf, 2, 1, boss_surf, err) && boss_surf.r1 == 4;
    check(ok, "01b. Live shoff_offset_analytic_surf derived boss R=4 from M3 bore R=2 (+2 mm)");

    std::vector<BrepVkabSurf> csg_s = {boss_surf};
    std::vector<BrepVkabCsgNode> csg_n = {{BREP_VKAB_CSG_LEAF, 0, 0, 1, 2, 20, 0, 0}};
    std::vector<BrepVkabSurf> csg_os; std::vector<BrepVkabCsgNode> csg_on;
    BrepVkabSolidDesc csg_od{};
    ok = ok && shoff_offset_csg_solid(csg_s, csg_n, -1, 1, csg_os, csg_on, csg_od, err)
            && csg_os[0].r1 == 3 && csg_on[0].z_lo == 3 && csg_on[0].z_hi == 19;
    check(ok, "01c. Live shoff_offset_csg_solid certified boss CSG inward offset R=4->3, slab [3,19]");

    /* Step C: Build stepped open-top tray WITH 4 internal cylindrical screw bosses & blind M3 bores
     * directly from verified `bo` cavity/lip bounds and verified `boss_surf.r1`! */
    const double r_boss = (double)boss_surf.r1;
    const double r_bore = (double)bore_surf.r1;
    std::vector<EnclosureBossSpec> bosses = {
        {11.0, 11.0, r_boss, r_bore, 20.0, 5.0},
        {69.0, 11.0, r_boss, r_bore, 20.0, 5.0},
        {11.0, 49.0, r_boss, r_bore, 20.0, 5.0},
        {69.0, 49.0, r_boss, r_bore, 20.0, 5.0}
    };
    StrictAnalyticSolid tray;
    ok = ok && build_enclosure_tray_with_bosses(bi, bo, 1.0, bosses, tray, err);
    check(ok && check_analytic_watertight(tray, err),
          "01d. Tray + 4 internal screw bosses + 4 M3 bores watertight" + (err.empty() ? "" : (" [" + err + "]")));

    /* Step D: Compute mating lid seam tongue outer/inner perimeters LIVE via `shoff_offset_2d_wire_miter`! */
    std::vector<BrepShoffWireSeg2D> outer_wire = {
        { 0,  0,  0, -1, 1, 0},
        {80,  0,  1,  0, 1, 0},
        {80, 60,  0,  1, 1, 0},
        { 0, 60, -1,  0, 1, 0}
    };
    ShoffWireOffsetResult lip_out_w{}, lip_in_w{};
    ok = ok && shoff_offset_2d_wire_miter(outer_wire, -21, 10, lip_out_w, err)
            && shoff_offset_2d_wire_miter(outer_wire, -41, 10, lip_in_w, err);
    check(ok && lip_out_w.common_den == 10ULL && lip_in_w.common_den == 10ULL,
          "01e. Live shoff_offset_2d_wire_miter derived lid tongue outer (-2.1mm) & inner (-4.1mm)");

    /* Build mating lid [0,80]x[0,60]x[32,36] + miter-offset tongue [2.1,77.9]x[2.1,57.9] (hole [4.1,75.9])
     * at z in [29, 32] + 4 through mounting holes! */
    std::vector<EnclosureHoleSpec> lid_holes = {
        {11.0, 11.0, r_bore}, {69.0, 11.0, r_bore}, {11.0, 49.0, r_bore}, {69.0, 49.0, r_bore}
    };
    StrictAnalyticSolid lid;
    ok = ok && build_enclosure_lid_with_holes(
        0.0, 0.0, 80.0, 60.0, 29.0, 32.0, 36.0, lip_out_w, lip_in_w, 1.0, lid_holes, lid, err);
    check(ok && check_analytic_watertight(lid, err),
          "01f. Mating lid + miter-offset tongue + 4 mounting holes watertight" + (err.empty() ? "" : (" [" + err + "]")));

    /* Step E: Merge tray + lid into 2-solid assembly & export via StepExportV3 + StepVerify --strict! */
    StrictAnalyticSolid assembly;
    ok = ok && merge_disjoint_analytic(tray, lid, assembly, err);
    /* Exact analytical volume:
     *   Tray: 30244 + 4*(pi*16*17 - pi*4*15) = 30244 + 4*pi*(272 - 60) = 30244 + 848*pi
     *   Lid:  (80*60*4) + ((75.8*55.8 - 71.8*51.8)*3) - 4*(pi*4*4) */
    const double vol_tray = 30244.0 + 4.0 * kPiV5d * (16.0 * 17.0 - 4.0 * 15.0);
    const double vol_lid  = 80.0 * 60.0 * 4.0 + (75.8 * 55.8 - 71.8 * 51.8) * 3.0 - 4.0 * kPiV5d * 4.0 * 4.0;
    const double exp_vol  = vol_tray + vol_lid;

    std::vector<uint8_t> step_bytes;
    ok = ok && export_analytic_step_bytes(assembly, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok, "01g. Exported 01_kcl_enclosure_tray_and_lid.step via StepExportV3 + StepVerify --strict"
                  + (err.empty() ? "" : (" [" + err + "]")));
    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "01_kcl_enclosure_tray_and_lid.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "01h. Wrote " + p.filename().string());
        g_manifest.push_back({"01_kcl_enclosure_tray_and_lid", p.filename().string(), exp_vol, 2, 2, 0.002});
    }
}

/* Model 2: CadQuery `Ex026` Two-Part Interlocking Case w/ Rounded Corners & Stepped Seam Lip */
void build_demo_02_cq_ex026_case(const fs::path &demo_dir) {
    std::cout << "[Demo 02] CadQuery Ex026 Two-Part Rounded Interlocking Case...\n";
    std::string err;

    /* Certify bottom half shelling & stepped lip via live `shoff_shell_box_wall_cavities`! */
    BrepShoffBoxShellIn bi{};
    bi.xmin = 0; bi.xmax = 90; bi.ymin = 0; bi.ymax = 60; bi.zmin = 0; bi.zmax = 26;
    bi.wall_t = 3; bi.open_mask = 32ULL; bi.lip_h = 4; bi.lip_w = 1;
    BrepShoffBoxShellOut bo{};
    bool ok = shoff_shell_box_wall_cavities(bi, bo, err);
    check(ok && bo.in_xmin == 3 && bo.lip_xmin == 2 && bo.lip_zmin == 22 && bo.min_wall_clr == 2ULL,
          "02a. Live shoff_shell_box_wall_cavities certified Ex026 stepped lip (mask=32)");

    /* Certify concentric corner fillet radii (R=8 -> lip R=6 -> inner R=5) via BOTH
     * `shoff_offset_2d_wire_miter` (arc_r field) AND `shoff_offset_analytic_surf`! */
    std::vector<BrepShoffWireSeg2D> rounded_wire = {
        { 0,  0,  0, -1, 1, 8},
        {90,  0,  1,  0, 1, 8},
        {90, 60,  0,  1, 1, 8},
        { 0, 60, -1,  0, 1, 8}
    };
    ShoffWireOffsetResult w_lip{}, w_in{};
    ok = ok && shoff_offset_2d_wire_miter(rounded_wire, -2, 1, w_lip, err) && w_lip.pts[0].arc_r == 6
            && shoff_offset_2d_wire_miter(rounded_wire, -3, 1, w_in,  err) && w_in.pts[0].arc_r  == 5;
    BrepVkabSurf corner_cyl = make_cardinal_surf(0u, BREP_VKAB_SURF_CYLINDER, 8, 8, 0, 8, 0);
    BrepVkabSurf lip_cyl{}, in_cyl{};
    ok = ok && shoff_offset_analytic_surf(corner_cyl, -2, 1, lip_cyl, err) && lip_cyl.r1 == 6
            && shoff_offset_analytic_surf(corner_cyl, -3, 1, in_cyl,  err) && in_cyl.r1  == 5;
    check(ok, "02b. Live shoff_offset_2d_wire_miter + offset_analytic_surf certified R=8 -> R_lip=6 -> R_in=5");

    /* Build bottom half (z in [0, 26]) & mating top half (exploded at z in [32, 48])! */
    StrictAnalyticSolid bot_half, top_half, assembly;
    ok = ok && build_stepped_rounded_enclosure_half(
                    0.0, 0.0, 90.0, 60.0, 0.0, 26.0, 3.0, 4.0, 1.0, 8.0, false, bot_half, err)
            && build_stepped_rounded_enclosure_half(
                    0.0, 0.0, 90.0, 60.0, 32.0, 48.0, 3.0, 4.0, 1.0, 8.0, true, top_half, err)
            && merge_disjoint_analytic(bot_half, top_half, assembly, err);

    std::vector<uint8_t> step_bytes;
    ok = ok && export_analytic_step_bytes(assembly, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok && assembly.faces.size() == 56u,
          "02c. Exported 02_cq_ex026_interlocking_case.step (56 exact analytic faces) via StepExportV3 + StepVerify"
              + (err.empty() ? "" : (" [" + err + "]")));
    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "02_cq_ex026_interlocking_case.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "02d. Wrote " + p.filename().string());
        g_manifest.push_back({"02_cq_ex026_interlocking_case", p.filename().string(),
                              assembly.exact_volume, 2, 2, 0.002});
    }
}

/* Model 3: `build123d cast_bearing_unit` Cast Drafted Flanged Bearing Housing
 *   - 4 oblique drafted flange side walls verbatim from `shoff_draft_plane_face` (Pyth 9/40/41)
 *   - Drafted conical central bearing boss from `shoff_draft_cyl_to_cone` (R=20, 1/8 taper)
 *   - Central through-bore (R=10) + 4 mounting bolt holes (R=3.5) via `analytic_boolean_op` */
void build_demo_03_drafted_cast_bearing(const fs::path &demo_dir) {
    std::cout << "[Demo 03] Cast Drafted Flanged Bearing Housing...\n";
    std::string err;

    /* Grid: 10 units = 1 mm (`grid_den = 10`, exact 0.1 mm resolution so flange draft inset 1.8 mm is exact!). */
    std::array<BrepVkabSurf, 4> drafted_walls{};
    StrictAnalyticSolid flange;
    bool ok = produce_drafted_box_frustum(
        420, 280, 0, 80, 9, 40, 10ULL, flange, &drafted_walls, err);
    check(ok && drafted_walls[1].frame_scale == 41ULL && drafted_walls[1].wx == 40 && drafted_walls[1].wz == 9,
          "03a. Live shoff_draft_plane_face built drafted flange (Pyth 9/40/41, z=[0,8]mm)"
              + (err.empty() ? "" : (" [" + err + "]")));

    /* Drafted conical bearing boss: vertical cylinder R=20mm at parting z=0, drafted 1/8 over z in [4, 32]mm! */
    BrepVkabSurf boss_cyl = make_cardinal_surf(0u, BREP_VKAB_SURF_CYLINDER, 0, 0, 0, 200, 0);
    BrepShoffDraftSpec dr_boss{0, 0, 0, 0, 0, 1, 1ULL, 1, 8, 0ULL};
    BrepShoffDraftConeOut dc{};
    StrictAnalyticSolid cone_boss;
    ok = ok && produce_drafted_cyl_boss_cone(boss_cyl, dr_boss, 40, 320, 10ULL, cone_boss, dc, err);
    check(ok && dc.cone.cz == 1600 && dc.r_bot_num == 1560 && dc.r_top_num == 1280 && dc.r_den == 8ULL,
          "03b. Live shoff_draft_cyl_to_cone built conical boss R=19.5->16.0mm, apex z=160mm"
              + (err.empty() ? "" : (" [" + err + "]")));

    /* Verify bore offset R_bore=10mm from outer reference via `shoff_offset_analytic_surf`! */
    BrepVkabSurf bore_check{};
    ok = ok && shoff_offset_analytic_surf(boss_cyl, -100, 1, bore_check, err) && bore_check.r1 == 100;

    /* Union flange + drafted cone boss, subtract central through-bore R=10mm & 4 bolt holes R=3.5mm! */
    StrictAnalyticSolid body, bore, tmp;
    ok = ok && analytic_boolean_op(flange, cone_boss, BREP_VKAB_OP_UNION, body, err);
    ok = ok && make_z_cylinder(0.0, 0.0, -2.0, 36.0, 10.0, bore, err)
            && analytic_boolean_op(body, bore, BREP_VKAB_OP_DIFF, tmp, err);
    if (ok) body = std::move(tmp);

    const double bolts[4][2] = {{-31.0, -17.0}, {31.0, -17.0}, {31.0, 17.0}, {-31.0, 17.0}};
    for (int i = 0; i < 4 && ok; i++) {
        StrictAnalyticSolid bc;
        ok = make_z_cylinder(bolts[i][0], bolts[i][1], -2.0, 12.0, 3.5, bc, err)
          && analytic_boolean_op(body, bc, BREP_VKAB_OP_DIFF, tmp, err);
        if (ok) body = std::move(tmp);
    }

    /* Exact analytical volume:
     *   Flange [0,8] + Cone [8,32] (R_at_8 = 19.0 -> R_at_32 = 16.0) - Bore(R=10, H=32) - 4*Bolt(R=3.5, H=8) */
    const double vol_flange = flange.exact_volume;
    const double vol_cone_above = (kPiV5d * 24.0 / 3.0) * (19.0 * 19.0 + 19.0 * 16.0 + 16.0 * 16.0);
    const double vol_bore   = kPiV5d * 10.0 * 10.0 * 32.0;
    const double vol_bolts  = 4.0 * kPiV5d * 3.5 * 3.5 * 8.0;
    const double exp_vol    = vol_flange + vol_cone_above - vol_bore - vol_bolts;

    std::vector<uint8_t> step_bytes;
    ok = ok && export_analytic_step_bytes(body, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok, "03c. Exported 03_b123d_drafted_cast_bearing.step via StepExportV3 + StepVerify --strict"
                  + (err.empty() ? "" : (" [" + err + "]")));
    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "03_b123d_drafted_cast_bearing.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "03d. Wrote " + p.filename().string());
        g_manifest.push_back({"03_b123d_drafted_cast_bearing", p.filename().string(), exp_vol, 1, 1, 0.002});
    }
}

/* Model 4: ISO M8x1.25 Metric Threaded Bolt & Mating Hex Nut
 *   - Solid 1: Hex Bolt Head (AF=13mm, z=[-5.5,0]) + Cylindrical Core Shank (R=3.30mm, z=[0,14])
 *   - Solid 2: 6-Turn (24-quarter) External ISO M8 Helical V-Thread (live `sweep_thread_patch` + `eval_helix_aabb_and_seams`)
 *   - Solid 3: Mating ISO M8 Hex Nut Body (AF=13mm, z=[17.0,23.5], bore R=4.10mm)
 *   - Solid 4: 4-Turn (16-quarter) Internal ISO M8 Helical V-Thread inside Nut */
void build_demo_04_iso_m8_bolt_and_nut(const fs::path &demo_dir) {
    std::cout << "[Demo 04] ISO M8x1.25 Metric Threaded Bolt & Mating Hex Nut...\n";
    std::string err;

    /* Grid: 0.01 mm (`coord_scale_mm = 0.01`): 1 mm = 100 units. */
    constexpr double kScale = 0.01;
    const double r_hex_g = 750.555; /* AF = 13.0 mm -> R_circum = 13 / sqrt(3) = 7.50555 mm */

    /* Solid 1: Bolt Hex Head (z in [-550, 0]) + Cylindrical Core Shank (R=330, z in [0, 1400]) */
    StrictFreeformSolid bolt_body;
    BrepHxsTwistSpec head_ts{make_hxs_unit_frame(), -550, 550, 0, 1, 0};
    auto hex_ccw = build_regular_polygon_2d(6, r_hex_g, 0.0, true);
    bool ok = produce_twist_extruded_solid(head_ts, hex_ccw, nullptr, nullptr, kScale, bolt_body, err)
           && build_nurbs_cyl_shell_patches(0.0, 0.0, 0.0, 14.0, 3.30, false, kScale, bolt_body.patches, err);
    check(ok && bolt_body.patches.size() == 10u,
          "04a. Built ISO M8 Bolt Head + Cylindrical Core Shank (10 NURBS patches + 3 caps)");

    /* Solid 2: 6-turn (24 quarters) External ISO M8x1.25 RH V-Thread (`z_start = 3.50 mm`) */
    StrictFreeformSolid ext_thread;
    std::vector<BrepHxsAssemblyCert> ext_certs;
    ok = ok && produce_helical_vthread_solid(
        make_hxs_unit_frame(0, 0, 350),
        332, 400, 125, 24, 1, 45, 60, 105, false, kScale, ext_thread, ext_certs, err);
    check(ok && ext_thread.patches.size() == 120u && ext_certs.size() == 5u
              && ext_certs[0].n_seams_ok == 23ULL && ext_certs[0].n_turn_gaps_ok == 20ULL,
          "04b. Live hxs_sweep_thread_patch + eval_helix_aabb_and_seams built 6-turn M8 external thread (120 patches)");

    /* Solid 3: Mating Hex Nut Body (AF=13mm, z in [17.0, 23.5], coaxial bore R=4.10mm) */
    StrictFreeformSolid nut_body;
    BrepHxsTwistSpec nut_ts{make_hxs_unit_frame(), 1700, 650, 0, 1, 0};
    ok = ok && produce_twist_extruded_solid(nut_ts, hex_ccw, nullptr, nullptr, kScale, nut_body, err)
            && build_nurbs_cyl_shell_patches(0.0, 0.0, 17.0, 23.5, 4.10, true, kScale, nut_body.patches, err);
    check(ok && nut_body.patches.size() == 10u,
          "04c. Built Mating ISO M8 Hex Nut Body (10 NURBS patches + 2 holed hex caps)");

    /* Solid 4: 4-turn (16 quarters) Internal ISO M8x1.25 RH V-Thread inside Hex Nut (`z_start = 17.40 mm`) */
    StrictFreeformSolid int_thread;
    std::vector<BrepHxsAssemblyCert> int_certs;
    ok = ok && produce_helical_vthread_solid(
        make_hxs_unit_frame(0, 0, 1740),
        342, 408, 125, 16, 1, 45, 60, 105, true, kScale, int_thread, int_certs, err);
    check(ok && int_thread.patches.size() == 80u && int_certs.size() == 5u
              && int_certs[0].n_seams_ok == 15ULL && int_certs[0].n_turn_gaps_ok == 12ULL,
          "04d. Live hxs_sweep_thread_patch + eval_helix_aabb_and_seams built 4-turn M8 internal nut thread (80 patches)");

    std::vector<NamedFreeformSolid> asm_solids = {
        {"ISO_M8_Bolt_Body", bolt_body},
        {"ISO_M8_External_Thread", ext_thread},
        {"ISO_M8_Hex_Nut_Body", nut_body},
        {"ISO_M8_Internal_Thread", int_thread}
    };
    std::vector<uint8_t> step_bytes;
    ok = ok && export_freeform_assembly_step_bytes(asm_solids, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok, "04e. Exported 04_iso_m8_bolt_and_nut.step (4 watertight NURBS solids) gated by StepVerify --strict"
                  + (err.empty() ? "" : (" [" + err + "]")));

    /* Approximate analytical Pappus volume (hex head + shank + ext thread + nut body + int thread). */
    const double a_hex = 0.5 * std::sqrt(3.0) * 13.0 * 13.0;
    const double v_bolt_body = a_hex * 5.5 + kPiV5d * 3.30 * 3.30 * 14.0;
    /* External thread trapezoid area = 0.5*(1.05 + 0.15)*(4.00 - 3.32) = 0.408 mm^2, centroid r ≈ 3.575 mm */
    const double v_ext_th = 6.0 * (2.0 * kPiV5d * 3.575) * 0.408;
    const double v_nut_body = (a_hex - kPiV5d * 4.10 * 4.10) * 6.5;
    const double v_int_th = 4.0 * (2.0 * kPiV5d * 3.83) * (0.5 * (1.05 + 0.15) * (4.08 - 3.42));
    const double exp_vol = v_bolt_body + v_ext_th + v_nut_body + v_int_th;

    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "04_iso_m8_bolt_and_nut.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "04f. Wrote " + p.filename().string());
        g_manifest.push_back({"04_iso_m8_bolt_and_nut", p.filename().string(), exp_vol, 4, 4, 0.03});
    }
}

/* Model 5: Helical Coil Compression Spring (4 turns, circular-section `BREP_HXS_PROF_QUAD_ARC`) */
void build_demo_05_helical_coil_spring(const fs::path &demo_dir) {
    std::cout << "[Demo 05] Multi-Turn Circular-Section Helical Coil Compression Spring...\n";
    std::string err;

    /* Grid: 0.01 mm (`coord_scale_mm = 0.01`): R = 12.0 mm, wire radius a = 1.5 mm, pitch P = 6.0 mm, 4 turns! */
    constexpr double kScale = 0.01;
    StrictFreeformSolid spring;
    std::vector<BrepHxsAssemblyCert> certs;
    bool ok = produce_helical_coil_spring(
        make_hxs_unit_frame(0, 0, 0), 1200, 150, 600, 16, 1, kScale, spring, certs, err);
    check(ok && spring.patches.size() == 64u && certs.size() == 4u
              && certs[0].n_patches == 16ULL && certs[0].n_seams_ok == 15ULL && certs[0].n_turn_gaps_ok == 12ULL,
          "05a. Live hxs_sweep_thread_patch (QUAD_ARC) + eval_helix_aabb_and_seams built 4-turn coil spring (64 patches)");

    std::vector<NamedFreeformSolid> asm_solids = {{"Helical_Coil_Spring", spring}};
    std::vector<uint8_t> step_bytes;
    ok = ok && export_freeform_assembly_step_bytes(asm_solids, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok, "05b. Exported 05_helical_coil_spring.step (watertight 66-face NURBS solid) gated by StepVerify --strict"
                  + (err.empty() ? "" : (" [" + err + "]")));

    /* Pappus volume for 4 turns of R=12mm, wire_r=1.5mm (weights 4,3,4 area ≈ 1.02 * pi * r^2) */
    const double exp_vol = 4.0 * (2.0 * kPiV5d * 12.0) * (1.02 * kPiV5d * 1.5 * 1.5);
    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "05_helical_coil_spring.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "05c. Wrote " + p.filename().string());
        g_manifest.push_back({"05_helical_coil_spring", p.filename().string(), exp_vol, 1, 1, 0.05});
    }
}

/* Model 6: KittyCAD `planetary-gearset` 6-Gear Helical Planetary Gearset
 *   - Z_sun = 16 (t = +1/6 RH), 4 x Z_planet = 12 (t = -2/9 LH), Z_ring = 40 (t = -1/15 LH)
 *   - Exact helix lead match: 12*(1/6) = 9*(2/9) = 30*(1/15) = 2.00 mm!
 *   - Every flank certified LIVE by `leanqbe_brep_hxs_twist_extrude_patch`! */
void build_demo_06_helical_planetary_gearset(const fs::path &demo_dir) {
    std::cout << "[Demo 06] 6-Gear Helical Planetary Gearset (Sun + 4 Planets + Ring)...\n";
    std::string err;

    /* Grid: 0.01 mm (`coord_scale_mm = 0.01`): face width H = 10.0 mm (`1000`). */
    constexpr double kScale = 0.01;
    const int64_t H_g = 1000;
    std::vector<NamedFreeformSolid> gears;
    gears.reserve(6);

    auto segs_signed_area_mm2 = [&](const std::vector<BrepHxsSeg2> &segs) -> double {
        double a2 = 0.0;
        for (const auto &s : segs) a2 += (double)s.x0 * (double)s.y1 - (double)s.x1 * (double)s.y0;
        return 0.5 * a2 * kScale * kScale;
    };

    bool ok = true;
    double exp_vol = 0.0;
    const double h_mm = (double)H_g * kScale;
    /* 1. Helical Sun Gear (Z=16, R_p=12.0mm, R_root=10.2mm, R_tip=13.4mm, bore R=4.0mm, twist=+1/6) */
    {
        StrictFreeformSolid sun;
        BrepHxsTwistSpec ts_out{make_hxs_unit_frame(0, 0, 0), 0, H_g, 1, 6, 0};
        BrepHxsTwistSpec ts_in {make_hxs_unit_frame(0, 0, 0), 0, H_g, 0, 1, 0};
        auto out_segs = build_helical_gear_profile_2d(16, 1020.0, 1200.0, 1340.0, 0.0, false);
        auto in_segs  = build_regular_polygon_2d(12, 400.0, 0.0, false);
        exp_vol += (segs_signed_area_mm2(out_segs) + segs_signed_area_mm2(in_segs)) * h_mm;
        ok = ok && produce_twist_extruded_solid(ts_out, out_segs, &ts_in, &in_segs, kScale, sun, err);
        gears.push_back({"Helical_Sun_Gear_Z16", std::move(sun)});
    }

    /* 2-5. Four Meshing Helical Planet Gears (Z=12, R_p=9.0mm, R_root=7.2mm, R_tip=10.4mm, bore R=3.0mm, twist=-2/9) */
    const int64_t p_xy[4][2] = {{2100, 0}, {0, 2100}, {-2100, 0}, {0, -2100}};
    for (int p = 0; p < 4 && ok; p++) {
        StrictFreeformSolid planet;
        BrepHxsTwistSpec ts_out{make_hxs_unit_frame(p_xy[p][0], p_xy[p][1], 0), 0, H_g, -2, 9, 0};
        BrepHxsTwistSpec ts_in {make_hxs_unit_frame(p_xy[p][0], p_xy[p][1], 0), 0, H_g,  0, 1, 0};
        auto out_segs = build_helical_gear_profile_2d(12, 720.0, 900.0, 1040.0, kPiV5d / 12.0, false);
        auto in_segs  = build_regular_polygon_2d(12, 300.0, 0.0, false);
        exp_vol += (segs_signed_area_mm2(out_segs) + segs_signed_area_mm2(in_segs)) * h_mm;
        ok = ok && produce_twist_extruded_solid(ts_out, out_segs, &ts_in, &in_segs, kScale, planet, err);
        gears.push_back({"Helical_Planet_Gear_" + std::to_string(p + 1), std::move(planet)});
    }

    /* 6. Helical Internal Ring Gear (Z=40, R_tip_in=28.6mm, R_p=30.0mm, R_root_in=31.8mm, R_outer=36.0mm, twist=-1/15) */
    {
        StrictFreeformSolid ring;
        BrepHxsTwistSpec ts_out{make_hxs_unit_frame(0, 0, 0), 0, H_g,  0,  1, 0};
        BrepHxsTwistSpec ts_in {make_hxs_unit_frame(0, 0, 0), 0, H_g, -1, 15, 0};
        auto out_segs = build_regular_polygon_2d(40, 3600.0, 0.0, true);
        auto in_segs  = build_helical_gear_profile_2d(40, 3180.0, 3000.0, 2860.0, 0.0, true);
        exp_vol += (segs_signed_area_mm2(out_segs) + segs_signed_area_mm2(in_segs)) * h_mm;
        ok = ok && produce_twist_extruded_solid(ts_out, out_segs, &ts_in, &in_segs, kScale, ring, err);
        gears.push_back({"Helical_Ring_Gear_Z40", std::move(ring)});
    }

    size_t total_patches = 0u;
    for (const auto &g : gears) total_patches += g.solid.patches.size();
    check(ok && gears.size() == 6u && total_patches > 500u,
          "06a. Live hxs_twist_extrude_patch built 6 meshing helical gears ("
              + std::to_string(total_patches) + " certified degree-(2,1) patches)");

    std::vector<uint8_t> step_bytes;
    ok = ok && export_freeform_assembly_step_bytes(gears, BREP_STEP_FLAG_AP214, step_bytes, err);
    check(ok, "06b. Exported 06_kcl_helical_planetary_gearset.step (6 watertight NURBS solids) gated by StepVerify --strict"
                  + (err.empty() ? "" : (" [" + err + "]")));

    if (ok && !demo_dir.empty()) {
        fs::path p = demo_dir / "06_kcl_helical_planetary_gearset.step";
        check(write_bytes_atomic(p, step_bytes.data(), step_bytes.size(), err), "06c. Wrote " + p.filename().string());
        g_manifest.push_back({"06_kcl_helical_planetary_gearset", p.filename().string(), exp_vol, 6, 6, 0.005});
    }
}

void write_manifest_json(const fs::path &demo_dir) {
    if (demo_dir.empty() || g_manifest.empty()) return;
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::fixed << std::setprecision(6);
    oss << "{\n  \"cases\": [\n";
    for (size_t i = 0; i < g_manifest.size(); i++) {
        const auto &c = g_manifest[i];
        oss << "    {\"name\": \"" << c.name
            << "\", \"file\": \"" << c.file
            << "\", \"expected_vol\": " << c.expected_vol
            << ", \"expected_solids\": " << c.expected_solids
            << ", \"expected_shells\": " << c.expected_shells
            << ", \"rel_tol\": " << c.rel_tol << "}"
            << (i + 1u < g_manifest.size() ? "," : "") << "\n";
    }
    oss << "  ]\n}\n";
    std::string s = oss.str();
    std::string err;
    fs::path mp = demo_dir / "manifest.json";
    check(write_bytes_atomic(mp, reinterpret_cast<const uint8_t *>(s.data()), s.size(), err),
          "Wrote manifest.json (" + std::to_string(g_manifest.size()) + " models)");
}

} // namespace

int main(int argc, char **argv) {
    fs::path demo_dir;
    for (int i = 1; i + 1 < argc; i++) {
        if (std::string(argv[i]) == "--demo-dir") {
            demo_dir = fs::path(argv[i + 1]);
            break;
        }
    }
    if (!demo_dir.empty()) fs::create_directories(demo_dir);

    reset_x64_calls();
    std::cout << "=== Extension 1 Strict Verified-Only Shell/Offset & Helix/Sweep Host Suite ===\n";

    run_shoff_unit_tests();
    run_hxs_unit_tests();

    build_demo_01_kcl_enclosure(demo_dir);
    build_demo_02_cq_ex026_case(demo_dir);
    build_demo_03_drafted_cast_bearing(demo_dir);
    build_demo_04_iso_m8_bolt_and_nut(demo_dir);
    build_demo_05_helical_coil_spring(demo_dir);
    build_demo_06_helical_planetary_gearset(demo_dir);

    write_manifest_json(demo_dir);

    std::cout << "=== Summary: " << g_pass << " passed, " << g_fail << " failed"
              << " (verified x86-64 calls: " << total_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
