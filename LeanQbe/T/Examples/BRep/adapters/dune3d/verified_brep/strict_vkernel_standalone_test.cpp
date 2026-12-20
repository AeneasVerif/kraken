/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Standalone Stage V1b Strict Verified-Only Host Test Suite (`make strict_test`):
 * Tests `vkernel_strict_host.hpp` directly under `-Wall -Wextra -Werror` and
 * ASan+UBSan+LSan linked EXCLUSIVELY against the 9 verified B-Rep SysV x86-64
 * `.o` images (ZERO OpenCASCADE, ZERO `brep_exact_core.c`, ZERO GTK4/Dune 3D!).
 */
#include "verified_brep/vkernel_strict_host.hpp"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace dune3d::vkstrict;

namespace {
int g_pass = 0, g_fail = 0;

struct StepCase { std::string name, file; double vol; int solids; };
std::vector<StepCase> g_step_cases;

void check(bool cond, const std::string &msg) {
    if (cond) { g_pass++; std::cout << "  [PASS] " << msg << "\n"; }
    else      { g_fail++; std::cerr << "  [FAIL] " << msg << "\n"; }
}

bool make_box(int64_t x0, int64_t y0, int64_t z0, int64_t x1, int64_t y1, int64_t z1,
              int64_t sd, StrictShell &out, std::string &err) {
    std::vector<BrepProfSeg> segs = {
        {BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL},
        {BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL},
        {BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL},
        {BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL},
    };
    std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}};
    return produce_extrude(lps, segs, z0, z1, sd, 10ULL, 11ULL, out, err);
}

void maybe_export(const fs::path &step_dir, const StrictShell &sh, const std::string &name, double vol, int solids = 1) {
    if (step_dir.empty()) return;
    std::string err;
    fs::path p = step_dir / (name + ".step");
    check(export_step_file(sh, p, BREP_STEP_FLAG_AP214, err), "STEP export " + name);
    g_step_cases.push_back({name, p.filename().string(), vol, solids});
}
} // namespace

int main(int argc, char **argv)
{
    fs::path step_dir = (argc > 2 && std::string(argv[1]) == "--step-dir") ? fs::path(argv[2]) : fs::path();
    if (!step_dir.empty()) fs::create_directories(step_dir);

    reset_x64_calls();
    std::string err;

    /* 1. NativeBRepDcel2D + Earclip2D */
    check(validate_loop_dcel2d(4ULL) && validate_loop_dcel2d(8ULL) && !validate_loop_dcel2d(2ULL),
          "1. NativeBRepDcel2D loop validation (positive + fail-closed n=2)");

    /* 2. Multi-loop holed prism extrude + STEP AP214 & AP242 */
    StrictShell holed;
    {
        std::vector<BrepProfSeg> segs = {
            {BREP_PPROD_SEG_LINE, 0, 0, 10, 0, 0, 0, 1ULL}, {BREP_PPROD_SEG_LINE, 10, 0, 10, 10, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, 10, 10, 0, 10, 0, 0, 3ULL}, {BREP_PPROD_SEG_LINE, 0, 10, 0, 0, 0, 0, 4ULL},
            {BREP_PPROD_SEG_LINE, 3, 3, 3, 7, 0, 0, 5ULL}, {BREP_PPROD_SEG_LINE, 3, 7, 7, 7, 0, 0, 6ULL},
            {BREP_PPROD_SEG_LINE, 7, 7, 7, 3, 0, 0, 7ULL}, {BREP_PPROD_SEG_LINE, 7, 3, 3, 3, 0, 0, 8ULL},
        };
        std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}, {4ULL, 4ULL, 1ULL, 2ULL}};
        check(produce_extrude(lps, segs, 0, 10, 1, 100ULL, 101ULL, holed, err)
                  && std::abs(shell_signed_volume(holed) - 840.0) < 1e-9,
              "2. Multi-loop holed prism extrude exact vol=840");
        std::vector<uint8_t> ap214, ap242;
        check(export_step_bytes(holed, BREP_STEP_FLAG_AP214, ap214, err)
                  && export_step_bytes(holed, BREP_STEP_FLAG_AP242, ap242, err),
              "2b. Holed prism STEP AP214 + AP242 verified by NativeBRepStepVerify --strict");
        maybe_export(step_dir, holed, "st_holed", 840.0);
    }

    /* 3. Polygonal Revolve (360-deg washer, 90-deg wedge, & P0-2 non-convex L-shape!) */
    {
        std::vector<BrepProfSeg> wash = {
            {BREP_PPROD_SEG_LINE, 10, 0, 20, 0, 0, 0, 1ULL}, {BREP_PPROD_SEG_LINE, 20, 0, 20, 5, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, 20, 5, 10, 5, 0, 0, 3ULL}, {BREP_PPROD_SEG_LINE, 10, 5, 10, 0, 0, 0, 4ULL},
        };
        std::vector<BrepProfLoop> lp = {{0ULL, 4ULL, 0ULL, 1ULL}};
        BrepProfRevolveParams r360{1ULL, 0ULL, 0LL, 1LL, 50ULL, 51ULL, 0ULL, 0ULL};
        StrictShell wsh, w90;
        check(produce_revolve_planar(lp, wash, r360, 1, wsh, err) && std::abs(shell_signed_volume(wsh) - 3000.0) < 1e-6,
              "3a. 360-deg ProfileProd revolve planar shell exact vol=3000");
        BrepProfRevolveParams r90{0ULL, 1ULL, 0LL, 1LL, 60ULL, 61ULL, 0ULL, 0ULL};
        check(produce_revolve_planar(lp, wash, r90, 1, w90, err) && std::abs(shell_signed_volume(w90) - 750.0) < 1e-6,
              "3b. 90-deg partial ProfileProd revolve exact vol=750");

        /* P0-2 regression: 90-deg revolve of non-convex CCW L-shape starting at reflex corner (20,5)->(15,5)->(15,10) */
        std::vector<BrepProfSeg> lshape = {
            {BREP_PPROD_SEG_LINE, 20,  5, 15,  5, 0, 0, 1ULL},
            {BREP_PPROD_SEG_LINE, 15,  5, 15, 10, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, 15, 10, 10, 10, 0, 0, 3ULL},
            {BREP_PPROD_SEG_LINE, 10, 10, 10,  0, 0, 0, 4ULL},
            {BREP_PPROD_SEG_LINE, 10,  0, 20,  0, 0, 0, 5ULL},
            {BREP_PPROD_SEG_LINE, 20,  0, 20,  5, 0, 0, 6ULL},
        };
        std::vector<BrepProfLoop> llp = {{0ULL, 6ULL, 0ULL, 1ULL}};
        StrictShell lrev, lcut, ldiff;
        bool lok = produce_revolve_planar(llp, lshape, r90, 1, lrev, err);
        /* Start cap is face 0 on y=0: outward normal MUST be (0, -1, 0), NEVER inverted (0, +1, 0)! */
        bool cap0_outward = lok && lrev.surfs[0].p0 == 0 && lrev.surfs[0].p1 == -1 && lrev.surfs[0].p2 == 0;
        std::vector<BrepBsp3DNode> lbsp;
        bool lbsp_ok = lok && shell_to_bsp(lrev, lbsp, err);
        /* Exact 90-deg 4-station prism volume:
         * bottom slab r in [10,20], z in [0,5]: 0.5*(20^2 - 10^2)*5 = 750
         * top step   r in [10,15], z in [5,10]: 0.5*(15^2 - 10^2)*5 = 312.5 -> total = 1062.5! */
        double lvol = lok ? shell_signed_volume(lrev) : 0.0;
        check(lok && cap0_outward && lbsp_ok && std::abs(lvol - 1062.5) < 1e-6,
              "3c. [P0-2] Non-convex L-shape 90-deg revolve: outward cap0=(0,-1,0), shell_to_bsp OK, vol=1062.5");
        check(make_box(0, 0, 5, 25, 25, 12, 1, lcut, err)
                  && boolean_op(lrev, lcut, BREP_BSP3D_OP_DIFF, ldiff, err)
                  && std::abs(shell_signed_volume(ldiff) - 750.0) < 1e-6,
              "3d. [P0-2] Boolean DIFF on non-convex L-shape revolve exact vol=750");
        maybe_export(step_dir, lrev, "st_p02_lshape_revolve90", 1062.5);
        maybe_export(step_dir, ldiff, "st_p02_lshape_revolve_diff", 750.0);
    }

    /* 4. Mirror (det=-1) + Linear Array (3x) + Polar Array (4x) + P1-1 w=4 shifted array */
    {
        StrictShell base, mir, larr, parr;
        check(make_box(0, 0, 0, 10, 5, 8, 1, base, err), "4a. Base box 10x5x8 (vol=400)");
        BrepXformMat3 mm{};
        check(leanqbe_brep_xform_make_mirror_plane(1, -1, 0, 0, &mm) == BREP_OK
                  && apply_xform_mat(base, mm, mir, err) && std::abs(shell_signed_volume(mir) - 400.0) < 1e-9,
              "4b. Diagonal det=-1 mirror preserves exact +400 volume");
        check(produce_linear_array(mir, 12, 0, 0, 3, larr, err) && larr.hdr.n_shells == 3ULL
                  && std::abs(shell_signed_volume(larr) - 1200.0) < 1e-9,
              "4c. 3-copy linear array multi-shell exact vol=1200");

        std::vector<BrepXformMat3> pmats(4);
        check(leanqbe_brep_xform_make_cayley_quat(1, 0, 0, 0, &pmats[0]) == BREP_OK
                  && leanqbe_brep_xform_make_cayley_quat(1, 0, 0, 1, &pmats[1]) == BREP_OK
                  && leanqbe_brep_xform_make_cayley_quat(0, 0, 0, 1, &pmats[2]) == BREP_OK
                  && leanqbe_brep_xform_make_cayley_quat(1, 0, 0, -1, &pmats[3]) == BREP_OK,
              "4d. 4-copy 90-deg polar matrices built via verified XformProd");
        StrictShell off_box;
        check(make_box(10, 2, 0, 14, 6, 5, 1, off_box, err)
                  && produce_polar_array(off_box, pmats, parr, err)
                  && parr.hdr.n_shells == 4ULL && std::abs(shell_signed_volume(parr) - 320.0) < 1e-9,
              "4e. 4-copy polar array exact vol=320");

        /* P1-1 regression: w=4 homogeneous shell shifted by exact dx=10 -> min_x == 10.0 */
        StrictShell b1, r4, sh4;
        BrepXformMat3 q4{};
        /* Rotate [0,1]x[0,1]x[0,1] by 120-deg quaternion (1,1,1,1) -> s=4, with shift (1,0,0) -> w=4! */
        check(make_box(0, 0, 0, 2, 2, 2, 1, b1, err)
                  && leanqbe_brep_xform_make_cayley_quat(1, 1, 1, 1, &q4) == BREP_OK,
              "4f. [P1-1] Prepared s=4 Cayley quaternion");
        q4.tx = 1; /* shifts x by +1/4 -> vertices at 1/4 and 9/4 with w=4! */
        check(apply_xform_mat(b1, q4, r4, err) && r4.verts[0].w == 4LL,
              "4g. [P1-1] Produced genuine w=4 homogeneous shell (min_x = 0.25)");
        int64_t eff_sd = compute_w1_scale_den(r4);
        BrepXformMat3 shift10{{1, 0, 0, 0, 1, 0, 0, 0, 1}, 1, 10 * eff_sd, 0, 0, 1, 0, 0};
        check(eff_sd == 4LL && apply_xform_mat(r4, shift10, sh4, err),
              "4h. [P1-1] Shifted w=4 shell by +10.0 using eff_sd=4");
        double min_x = 1e30;
        for (uint64_t i = 0; i < sh4.hdr.n_verts; i++) {
            double vx, vy, vz; vert_to_double(sh4, i, vx, vy, vz);
            min_x = std::min(min_x, vx);
        }
        check(std::abs(min_x - 10.25) < 1e-9, "4i. [P1-1] Shifted w=4 shell exact min_x == 10.25 (0.25 + 10.0)");
    }

    /* 5. Minkowski 4-edge chamfer + L_inf erosion */
    {
        StrictShell cube, ch, er;
        check(make_box(0, 0, 0, 20, 20, 20, 1, cube, err), "5a. Cube [0,20]^3 (vol=8000)");
        std::vector<ChamferEdgeSpec> specs = {{1, 2, 1, 1, 3}, {1, 3, 1, 1, 3}, {1, 4, 1, 1, 3}, {1, 5, 1, 1, 3}};
        check(produce_chamfer_convex(cube, specs, ch, err) && std::abs(shell_signed_volume(ch) - 7676.0) < 1e-9,
              "5b. 4-edge chamfer via MinkowskiProd -> materialize_hspaces exact vol=7676");
        check(produce_erode_convex(cube, 2, BREP_MINKP_METRIC_LINF, 0ULL, er, err)
                  && std::abs(shell_signed_volume(er) - 4096.0) < 1e-9,
              "5c. L_inf erosion radius=2 exact vol=4096");
    }

    /* 6. Total Polyhedral Booleans + ALL 4 P0-1 Multi-Shell Regressions */
    {
        StrictShell bA, bB, u, i_sh, d, hcut, hd;
        check(make_box(0, 0, 0, 10, 10, 10, 1, bA, err) && make_box(5, 5, 0, 15, 15, 10, 1, bB, err),
              "6a. Two overlapping 10^3 boxes");
        check(boolean_op(bA, bB, BREP_BSP3D_OP_UNION, u, err) && std::abs(shell_signed_volume(u) - 1750.0) < 1e-9,
              "6b. PolyBoolTotal UNION exact vol=1750");
        check(boolean_op(bA, bB, BREP_BSP3D_OP_INTER, i_sh, err) && std::abs(shell_signed_volume(i_sh) - 250.0) < 1e-9,
              "6c. PolyBoolTotal INTER exact vol=250");
        check(boolean_op(bA, bB, BREP_BSP3D_OP_DIFF, d, err) && std::abs(shell_signed_volume(d) - 750.0) < 1e-9,
              "6d. PolyBoolTotal DIFF exact vol=750");
        StrictShell empty_out;
        check(!boolean_op(bA, bA, BREP_BSP3D_OP_DIFF, empty_out, err),
              "6e. PolyBoolTotal A \\ A = empty fails closed cleanly");
        check(make_box(0, 0, 5, 10, 10, 10, 1, hcut, err)
                  && boolean_op(holed, hcut, BREP_BSP3D_OP_DIFF, hd, err)
                  && std::abs(shell_signed_volume(hd) - 420.0) < 1e-9,
              "6f. PolyBoolTotal DIFF on multi-loop holed plate exact vol=420");

        /* P0-1a: Rational w=3 multi-cut box (exact vol = 245!)
         * Base [0,10]x[0,10]x[0,3] (vol=300) minus 2-shell tool:
         *   cut0 = box [1/3, 10/3]x[0, 5]x[0, 2] (w=3 vertices! vol = 3*5*2 = 30)
         *   cut1 = box [5, 10]x[0, 5]x[0, 1]     (vol = 25)
         *   remaining vol = 300 - 30 - 25 = 245 exact! */
        StrictShell base300, c0_raw, c0_w3, c1, tool2, res245;
        check(make_box(0, 0, 0, 10, 10, 3, 1, base300, err)
                  && make_box(0, 0, 0, 3, 5, 2, 1, c0_raw, err)
                  && make_box(5, 0, 0, 10, 5, 1, 1, c1, err),
              "6g. [P0-1a] Prepared base300 + cuts");
        /* Produce genuine w=3 box [1/3, 10/3]x[0,5]x[0,2] via verified XformProd (s=3, tx=1)! */
        BrepXformMat3 shift_third{{3, 0, 0, 0, 3, 0, 0, 0, 3}, 3, 1, 0, 0, 1, 0, 0};
        check(apply_xform_mat(c0_raw, shift_third, c0_w3, err) && c0_w3.verts[0].w == 3LL,
              "6g2. [P0-1a] Produced genuine w=3 box [1/3, 10/3]x[0,5]x[0,2] via XformProd");
        check(merge_disjoint_shells(c0_w3, c1, tool2, err)
                  && boolean_op(base300, tool2, BREP_BSP3D_OP_DIFF, res245, err)
                  && std::abs(shell_signed_volume(res245) - 245.0) < 1e-6,
              "6h. [P0-1a] Rational w=3 multi-cut DIFF exact vol=245");
        maybe_export(step_dir, res245, "st_p01a_w3_multicut", 245.0);

        /* P0-1b: Bar cut into 3 disjoint pieces by 2-copy linear array (vol = 1200 - 120 = 1080, n_shells == 3!) */
        StrictShell bar, slot0, slots2, bar_cut;
        check(make_box(0, 0, 0, 20, 10, 6, 1, bar, err)
                  && make_box(4, 0, 0, 5, 10, 6, 1, slot0, err)
                  && produce_linear_array(slot0, 10, 0, 0, 2, slots2, err)
                  && boolean_op(bar, slots2, BREP_BSP3D_OP_DIFF, bar_cut, err)
                  && bar_cut.hdr.n_shells == 3ULL
                  && std::abs(shell_signed_volume(bar_cut) - 1080.0) < 1e-6,
              "6i. [P0-1b] Bar split by 2-copy linear array -> 3 shells exact vol=1080");
        maybe_export(step_dir, bar_cut, "st_p01b_bar_2cut_array", 1080.0, 3);

        /* P0-1c: Bridging UNION [0,10]^3 U {[20,30]x[0,10]x[0,10], [5,25]x[0,10]x[0,10]} -> 1 shell vol=3000! */
        StrictShell left, right, bridge, rhs2, fused;
        check(make_box(0, 0, 0, 10, 10, 10, 1, left, err)
                  && make_box(20, 0, 0, 30, 10, 10, 1, right, err)
                  && make_box(5, 0, 0, 25, 10, 10, 1, bridge, err)
                  && merge_disjoint_shells(left, right, rhs2, err) /* disjoint pair {left, right} */
                  && boolean_op(rhs2, bridge, BREP_BSP3D_OP_UNION, fused, err)
                  && fused.hdr.n_shells == 1ULL
                  && std::abs(shell_signed_volume(fused) - 3000.0) < 1e-6,
              "6j. [P0-1c] Bridging UNION {left, right} U bridge -> 1 fused shell exact vol=3000");
        maybe_export(step_dir, fused, "st_p01c_bridging_union", 3000.0, 1);

        /* Also test left U {right, bridge} (multi-shell B bridging into A!) */
        StrictShell rhs_rb, fused2;
        check(boolean_op(left, right, BREP_BSP3D_OP_UNION, rhs_rb, err)
                  && rhs_rb.hdr.n_shells == 2ULL
                  && boolean_op(rhs_rb, bridge, BREP_BSP3D_OP_UNION, fused2, err)
                  && fused2.hdr.n_shells == 1ULL
                  && std::abs(shell_signed_volume(fused2) - 3000.0) < 1e-6,
              "6k. [P0-1c] Bridging UNION (left U right) U bridge -> 1 shell exact vol=3000");

        /* P0-1d: DIFF error propagation (invalid/overflowed tool component MUST fail closed, never silently drop!) */
        StrictShell ok_box, bad_tool, bad_res;
        check(make_box(0, 0, 0, 10, 10, 10, 1, ok_box, err), "6l. [P0-1d] Prepared ok_box");
        /* Craft a tool with an inverted face winding (negative volume -> shell_to_bsp fails!) overlapping ok_box */
        bad_tool = ok_box;
        for (auto &he : bad_tool.hes) { std::swap(he.v0, he.v1); std::swap(he.next, he.prev); }
        StrictShell two_tools;
        check(merge_disjoint_shells(c1, bad_tool, two_tools, err), "6l2. [P0-1d] Built 2-shell tool with corrupted 2nd shell");
        err.clear();
        check(!boolean_op(ok_box, two_tools, BREP_BSP3D_OP_DIFF, bad_res, err) && !err.empty(),
              "6m. [P0-1d] DIFF propagates Error fail-closed instead of silently dropping component");
    }

    /* 7. P1-2 NaN / Inf & overflow guards */
    {
        int64_t dummy = 0;
        check(!checked_round_i64(std::numeric_limits<double>::quiet_NaN(), 1, VKPOLY_COORD_BOUND, dummy, err),
              "7a. [P1-2] checked_round_i64 rejects NaN");
        check(!checked_round_i64(std::numeric_limits<double>::infinity(), 1, VKPOLY_COORD_BOUND, dummy, err),
              "7b. [P1-2] checked_round_i64 rejects Inf");
        check(!checked_round_i64(1e12, 1, VKPOLY_COORD_BOUND, dummy, err),
              "7c. [P1-2] checked_round_i64 rejects out-of-range double");
    }

    if (!step_dir.empty()) {
        fs::path mp = step_dir / "manifest.json";
        std::ofstream mf(mp, std::ios::trunc);
        mf << "{\n  \"cases\": [\n" << std::setprecision(10);
        for (size_t i = 0; i < g_step_cases.size(); i++) {
            const auto &c = g_step_cases[i];
            mf << "    {\"name\": \"" << c.name << "\", \"path\": \"" << c.file
               << "\", \"expected_volume\": " << c.vol << ", \"rel_tol\": 1e-5, \"expected_solids\": "
               << c.solids << ", \"max_tol\": 1e-7}" << ((i + 1 < g_step_cases.size()) ? "," : "") << "\n";
        }
        mf << "  ]\n}\n";
    }

    std::cout << "\n=== STANDALONE STRICT HOST SUMMARY: " << g_pass << " / " << (g_pass + g_fail)
              << " PASS (total verified x64 calls = " << total_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
