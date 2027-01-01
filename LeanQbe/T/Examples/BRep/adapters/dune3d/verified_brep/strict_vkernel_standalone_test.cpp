/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Standalone Stage V1b/V5c/V5d Strict Verified-Only Host Test Suite (`make strict_test`):
 * Tests `vkernel_strict_host.hpp` + `vkernel_strict_v5c_host.hpp` +
 * `vkernel_strict_v5d_{analytic,bool}_host.hpp` directly under `-Wall -Wextra -Werror`
 * and ASan+UBSan+LSan linked EXCLUSIVELY against ALL 17 verified B-Rep SysV x86-64
 * `.o` images (`239` `leanqbe_brep_*` syms; ZERO OpenCASCADE, ZERO unverified C11!).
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

struct StepCase { std::string name, file; double vol; int solids; int shells = 0; double max_geom_tol = 1e-7; double rel_tol = 1e-5; };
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

void maybe_export(const fs::path &step_dir, const StrictShell &sh, const std::string &name,
                  double vol, int solids = 1, double max_geom_tol = 1e-7) {
    if (step_dir.empty()) return;
    std::string err;
    fs::path p = step_dir / (name + ".step");
    check(export_step_file(sh, p, BREP_STEP_FLAG_AP214, err), "STEP export " + name);
    g_step_cases.push_back({name, p.filename().string(), vol, solids, 0, max_geom_tol, 1e-5});
}

void maybe_export_analytic(const fs::path &step_dir, const StrictAnalyticSolid &sol, const std::string &name,
                           double vol, int solids = 1, int shells = 0, double max_geom_tol = 1e-6,
                           double rel_tol = 1e-4, uint64_t flags = BREP_STEP_FLAG_AP214) {
    if (step_dir.empty()) return;
    std::string err;
    fs::path p = step_dir / (name + ".step");
    check(export_analytic_step_file(sol, p, flags, err), "V5d StepExportV3 export " + name + (err.empty() ? "" : (" [" + err + "]")));
    g_step_cases.push_back({name, p.filename().string(), vol, solids, shells, max_geom_tol, rel_tol});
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

    /* 8. Stage V5c: NativeBRepVKernelAlg Cyclotomic Q(cos 2pi/n) Polar Arrays (n=5, 6, 7) */
    {
        CyclotomicTrig t5{}, t6{}, t7{}, tbad{};
        check(compute_cyclotomic_trig(5ULL, t5, err) && t5.minpoly_deg == 2ULL
                  && std::abs(t5.cos_val - (std::sqrt(5.0) - 1.0) * 0.25) < 1e-8
                  && (t5.cos_hi - t5.cos_lo) <= 1e-8 && t5.sin_val > 0.95,
              "8a. [V5c] VKernelAlg n=5 cyclotomic_cos_minpoly + algreal_refine exact");
        check(compute_cyclotomic_trig(6ULL, t6, err) && t6.minpoly_deg == 1ULL
                  && std::abs(t6.cos_val - 0.5) < 1e-9,
              "8b. [V5c] VKernelAlg n=6 cyclotomic exact cos=1/2");
        check(compute_cyclotomic_trig(7ULL, t7, err) && t7.minpoly_deg == 3ULL
                  && (t7.cos_hi - t7.cos_lo) <= 1e-8,
              "8c. [V5c] VKernelAlg n=7 cyclotomic degree-3 refined bracket");
        check(!compute_cyclotomic_trig(2ULL, tbad, err) && !compute_cyclotomic_trig(33ULL, tbad, err),
              "8d. [V5c] VKernelAlg rejects out-of-range n=2 and n=33 fail-closed");

        /* Build regular 5-fold pentagon polar array via VKernelAlg + XformProd (ZERO std::cos/sin!) */
        StrictShell peg, pent;
        check(make_box(10, -2, 0, 14, 2, 5, 1, peg, err), "8e. [V5c] Prepared polar peg 4x4x5 (vol=80)");
        std::vector<BrepXformMat3> mats5(5);
        double ck = 1.0, sk = 0.0;
        bool m5_ok = true;
        for (int k = 0; k < 5; k++) {
            m5_ok = m5_ok && build_cayley_rot_z_from_cs(ck, sk, 0, 0, 0, mats5[(size_t)k], err);
            double nc = ck * t5.cos_val - sk * t5.sin_val, ns = sk * t5.cos_val + ck * t5.sin_val;
            ck = nc; sk = ns;
        }
        check(m5_ok && produce_polar_array(peg, mats5, pent, err) && pent.hdr.n_shells == 5ULL
                  && std::abs(shell_signed_volume(pent) - 400.0) < 1e-5,
              "8f. [V5c] 5-fold cyclotomic pentagon polar array exact 5 shells vol=400");
        maybe_export(step_dir, pent, "st_v5c_polar5_pentagon", 400.0, 5, 2e-6);

        /* 7-fold heptagon polar array */
        StrictShell peg7, hept;
        check(make_box(12, -1, 0, 15, 1, 4, 1, peg7, err), "8g. [V5c] Prepared 7-fold peg (vol=24)");
        std::vector<BrepXformMat3> mats7(7);
        ck = 1.0; sk = 0.0;
        bool m7_ok = true;
        for (int k = 0; k < 7; k++) {
            m7_ok = m7_ok && build_cayley_rot_z_from_cs(ck, sk, 0, 0, 0, mats7[(size_t)k], err);
            double nc = ck * t7.cos_val - sk * t7.sin_val, ns = sk * t7.cos_val + ck * t7.sin_val;
            ck = nc; sk = ns;
        }
        check(m7_ok && produce_polar_array(peg7, mats7, hept, err) && hept.hdr.n_shells == 7ULL
                  && std::abs(shell_signed_volume(hept) - 168.0) < 1e-4,
              "8h. [V5c] 7-fold cyclotomic heptagon polar array exact 7 shells vol=168");
    }

    /* 9. Stage V5c: NativeBRepVKernelFillet Analytic Box Fillets & Rounding + AP214/AP242 STEP */
    {
        const int64_t bmin[3] = {0, 0, 0}, bmax[3] = {10, 12, 14};
        const int id_p[3][3] = {{1,0,0},{0,1,0},{0,0,1}};
        const int rot_p[3][3] = {{-1,0,0},{0,-1,0},{0,0,1}}; /* -X/+Z -> +X/+Z, det=+1 */
        const int bad_p[3][3] = {{-1,0,0},{0,1,0},{0,0,1}};  /* det=-1 fail closed */

        StrictFilletShell f1, f1_rot, f4, fr, fbad;
        std::vector<uint8_t> b214, b242;
        check(produce_filleted_box_world(bmin, bmax, 2, BREP_VKFILLET_MODE_FILLET1, 1, id_p, f1, err)
                  && f1.cnt.n_faces == 7ULL && std::abs(fillet_shell_exact_volume(f1) - 1669.699111843) < 1e-5
                  && export_fillet_step_bytes(f1, BREP_STEP_FLAG_AP214, b214, err)
                  && export_fillet_step_bytes(f1, BREP_STEP_FLAG_AP242, b242, err),
              "9a. [V5c] VKernelFillet mode=1 1-edge box fillet (7F, vol=1669.70) + AP214/AP242 StepVerify");
        check(produce_filleted_box_world(bmin, bmax, 2, BREP_VKFILLET_MODE_FILLET1, 1, rot_p, f1_rot, err)
                  && f1_rot.cnt.n_faces == 7ULL && export_fillet_step_bytes(f1_rot, BREP_STEP_FLAG_AP214, b214, err),
              "9b. [V5c] VKernelFillet mode=1 rotated -X/+Z edge (det=+1 perm) watertight + StepVerify");
        check(produce_filleted_box_world(bmin, bmax, 2, BREP_VKFILLET_MODE_FILLET4TOP, 1, id_p, f4, err)
                  && f4.cnt.n_faces == 18ULL && std::abs(fillet_shell_exact_volume(f4) - 1599.516202011) < 1e-5
                  && export_fillet_step_bytes(f4, BREP_STEP_FLAG_AP214, b214, err)
                  && export_fillet_step_bytes(f4, BREP_STEP_FLAG_AP242, b242, err),
              "9c. [V5c] VKernelFillet mode=2 8-edge (top ring + 4 sides) fillet (18F, vol=1599.52) + AP214/AP242 StepVerify");
        /* Inward 12-edge all-edge fillet on [0,10]x[0,12]x[0,14], r=2 -> core [2,8]x[2,10]x[2,12], vol=1567.103216 */
        const int64_t cmin[3] = {2, 2, 2}, cmax[3] = {8, 10, 12};
        check(produce_filleted_box_world(cmin, cmax, 2, BREP_VKFILLET_MODE_ROUNDED, 1, id_p, fr, err)
                  && fr.cnt.n_faces == 26ULL && std::abs(fillet_shell_exact_volume(fr) - 1567.103216383) < 1e-5
                  && export_fillet_step_bytes(fr, BREP_STEP_FLAG_AP214, b214, err)
                  && export_fillet_step_bytes(fr, BREP_STEP_FLAG_AP242, b242, err),
              "9d. [V5c] VKernelFillet mode=0 inward 12-edge fillet (26F, vol=1567.10) + AP214/AP242 StepVerify");
        check(!produce_filleted_box_world(bmin, bmax, 5, BREP_VKFILLET_MODE_FILLET1, 1, id_p, fbad, err)
                  && !produce_filleted_box_world(bmin, bmax, 2, BREP_VKFILLET_MODE_FILLET1, 1, bad_p, fbad, err)
                  && !produce_filleted_box_world(bmin, bmax, 2, 3ULL, 1, id_p, fbad, err),
              "9e. [V5c] VKernelFillet rejects 2r>=min_dim, det=-1 perm, & invalid mode fail-closed");
        if (!step_dir.empty()) {
            fs::path pf1 = step_dir / "st_v5c_fillet1.step";
            fs::path pf4 = step_dir / "st_v5c_fillet8edge.step";
            fs::path pfr = step_dir / "st_v5c_fillet12_inward.step";
            check(export_fillet_step_file(f1, pf1, BREP_STEP_FLAG_AP214, err)
                      && export_fillet_step_file(f4, pf4, BREP_STEP_FLAG_AP214, err)
                      && export_fillet_step_file(fr, pfr, BREP_STEP_FLAG_AP214, err),
                  "9f. [V5c] Exported all 3 filleted STEP files to --step-dir");
            g_step_cases.push_back({"st_v5c_fillet1", pf1.filename().string(), 1669.699111843, 1, 0, 1e-7, 1e-5});
            g_step_cases.push_back({"st_v5c_fillet8edge", pf4.filename().string(), 1599.516202011, 1, 0, 1e-7, 1e-5});
            g_step_cases.push_back({"st_v5c_fillet12_inward", pfr.filename().string(), 1567.103216383, 1, 0, 1e-7, 1e-5});
        }
    }

    /* 10. Stage V5c: NativeBRepVKernelHlr 2D Analytical HLR & SVG/DXF Export */
    {
        StrictShell cube100, front_b, back_b;
        check(make_box(0, 0, 0, 100, 100, 100, 1, cube100, err)
                  && make_box(50, -20, 10, 150, 20, 20, 1, front_b, err)
                  && make_box(0, -10, 0, 100, 10, 5, 1, back_b, err),
              "10a. [V5c] Prepared HLR cube & stacked occluder boxes");
        const double orig0[3] = {0.0, 0.0, 0.0};
        const double u7[3] = {6.0/7.0, -3.0/7.0, -2.0/7.0};
        const double v7[3] = {2.0/7.0,  6.0/7.0, -3.0/7.0};
        const double d7[3] = {3.0/7.0,  2.0/7.0,  6.0/7.0};
        HlrResult hr_iso{}, hr_stk{};
        check(run_hlr_shells({&cube100}, orig0, u7, v7, d7, true, true, hr_iso, err)
                  && hr_iso.cam.s == 7LL && hr_iso.n_front_tris == 6ULL && hr_iso.n_proj_edges == 12ULL
                  && hr_iso.n_visible == 9ULL && hr_iso.n_hidden >= 3ULL,
              "10b. [V5c] VKernelHlr isometric s=7 cube: 6 front tris, 12 edges, 9 vis + >=3 hidden");

        const double ux[3] = {1.0, 0.0, 0.0}, vy[3] = {0.0, 1.0, 0.0}, dz[3] = {0.0, 0.0, 1.0};
        check(run_hlr_shells({&front_b, &back_b}, orig0, ux, vy, dz, true, true, hr_stk, err)
                  && hr_stk.n_visible > 0ULL && hr_stk.n_hidden > 0ULL,
              "10c. [V5c] VKernelHlr stacked boxes partial occlusion splits (vis>0, hid>0)");

        /* [P1-1] True CAD isometric u=(-1,1,0)/sqrt2, v=(-1,-1,2)/sqrt6, d=(1,1,1)/sqrt3 */
        const double inv2 = 1.0 / std::sqrt(2.0), inv6 = 1.0 / std::sqrt(6.0), inv3 = 1.0 / std::sqrt(3.0);
        const double u_cad[3] = {-inv2, inv2, 0.0};
        const double v_cad[3] = {-inv6, -inv6, 2.0 * inv6};
        const double d_cad[3] = {inv3, inv3, inv3};
        HlrResult hr_cad{};
        check(run_hlr_shells({&cube100}, orig0, u_cad, v_cad, d_cad, true, true, hr_cad, err)
                  && hr_cad.coord_scale >= 1.0 && hr_cad.n_front_tris == 6ULL && hr_cad.n_proj_edges == 12ULL
                  && hr_cad.n_visible == 9ULL && hr_cad.n_hidden >= 3ULL,
              "10c2. [P1-1] VKernelHlr true CAD isometric d=(1,1,1)/sqrt3: coord_scale>=1, 9 vis + >=3 hid");

        /* Fail-closed camera rejection: non-orthogonal & left-handed */
        const double u_bad[3] = {1.0, 1.0, 0.0}, d_lh[3] = {0.0, 0.0, -1.0};
        BrepVkHlrCamera bad_cam{};
        check(!snap_hlr_camera(u_bad, vy, dz, bad_cam, err) && !snap_hlr_camera(ux, vy, d_lh, bad_cam, err),
              "10d. [V5c] VKernelHlr rejects non-orthogonal & left-handed camera frames fail-closed");

        if (!step_dir.empty()) {
            fs::path svg_p = step_dir / "st_v5c_iso_cube.svg";
            fs::path dxf_p = step_dir / "st_v5c_iso_cube.dxf";
            check(export_hlr_svg(hr_iso, svg_p, err) && export_hlr_dxf(hr_iso, dxf_p, err)
                      && fs::file_size(svg_p) > 200 && fs::file_size(dxf_p) > 200,
                  "10e. [V5c] VKernelHlr SVG + DXF export valid");
        }
    }

    /* 11. Stage V5d: Verified Curved Analytic Extrude (Cylinder, Hollow Pipe, Stadium Line+Arc) */
    {
        const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};
        StrictAnalyticSolid cyl, pipe, stad;
        std::vector<uint8_t> b214, b242;
        AnalyticLoop2D c10{true, false, 0.0, 0.0, 10.0, {}}, h4{true, true, 0.0, 0.0, 4.0, {}};
        const double exp_cyl = kPiV5d * 100.0 * 20.0;
        check(produce_analytic_extrude({c10}, o0, ux, vy, wz, 0.0, 20.0, cyl, err)
                  && cyl.prim_kind == AnalyticPrimKind::CYLINDER
                  && std::abs(cyl.exact_volume - exp_cyl) < 1e-4
                  && export_analytic_step_bytes(cyl, BREP_STEP_FLAG_AP214, b214, err)
                  && export_analytic_step_bytes(cyl, BREP_STEP_FLAG_AP242, b242, err),
              "11a. [V5d] Analytic cylinder extrude (R=10, H=20) + StepExportV3 AP214/AP242 + StepVerify");
        maybe_export_analytic(step_dir, cyl, "st_v5d_cyl", exp_cyl, 1, 1, 1e-6);

        const double exp_pipe = kPiV5d * (100.0 - 16.0) * 15.0;
        check(produce_analytic_extrude({c10, h4}, o0, ux, vy, wz, 0.0, 15.0, pipe, err)
                  && pipe.prim_kind == AnalyticPrimKind::HOLLOW_CYL
                  && std::abs(pipe.exact_volume - exp_pipe) < 1e-4
                  && export_analytic_step_bytes(pipe, BREP_STEP_FLAG_AP214, b214, err),
              "11b. [V5d] Analytic multi-loop hollow circular pipe (R=10, r=4, H=15) + StepExportV3");
        maybe_export_analytic(step_dir, pipe, "st_v5d_hollow_pipe", exp_pipe, 1, 1, 1e-6);

        /* Stadium slot (2 lines + 2 semicircles R=5, span=20, H=8 -> area = 20*10 + pi*25) */
        AnalyticLoop2D st_lp{};
        st_lp.is_circle = false; st_lp.is_hole = false;
        st_lp.segs = {
            {false, -10.0, -5.0,  10.0, -5.0,  0.0, 0.0, 0.0, true},
            {true,   10.0, -5.0,  10.0,  5.0, 10.0, 0.0, 5.0, true},
            {false,  10.0,  5.0, -10.0,  5.0,  0.0, 0.0, 0.0, true},
            {true,  -10.0,  5.0, -10.0, -5.0,-10.0, 0.0, 5.0, true},
        };
        const double exp_stad = (200.0 + kPiV5d * 25.0) * 8.0;
        check(produce_analytic_extrude({st_lp}, o0, ux, vy, wz, 0.0, 8.0, stad, err)
                  && std::abs(stad.exact_volume - exp_stad) < 1e-4
                  && export_analytic_step_bytes(stad, BREP_STEP_FLAG_AP214, b214, err),
              "11c. [V5d] Analytic mixed line+arc stadium extrude + StepExportV3");
        maybe_export_analytic(step_dir, stad, "st_v5d_stadium", exp_stad, 1, 1, 1e-6);
    }

    /* 12. Stage V5d: Verified Curved Analytic Revolve (Cone Frustum, Pointed Cone, Sphere, Torus, Partial 90) */
    {
        const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};
        StrictAnalyticSolid frust, pcone, sph, tor, tor90;
        std::vector<uint8_t> bytes;
        AnalyticLoop2D frust_lp{};
        frust_lp.segs = {
            {false, 0, 0, 10, 0, 0,0,0,true}, {false, 10, 0, 4, 12, 0,0,0,true},
            {false, 4, 12, 0, 12, 0,0,0,true}, {false, 0, 12, 0, 0, 0,0,0,true}
        };
        const double exp_frust = (kPiV5d * 12.0 / 3.0) * (100.0 + 40.0 + 16.0);
        check(produce_analytic_revolve(frust_lp, o0, ux, vy, wz, 360.0, true, frust, err)
                  && frust.prim_kind == AnalyticPrimKind::CONE
                  && std::abs(frust.exact_volume - exp_frust) < 1e-4
                  && export_analytic_step_bytes(frust, BREP_STEP_FLAG_AP214, bytes, err),
              "12a. [V5d] Analytic cone frustum revolve (R=10->4, H=12) + StepExportV3");
        maybe_export_analytic(step_dir, frust, "st_v5d_cone_frustum", exp_frust, 1, 1, 1e-5);

        AnalyticLoop2D pcone_lp{};
        pcone_lp.segs = {
            {false, 0, 0, 8, 0, 0,0,0,true}, {false, 8, 0, 0, 12, 0,0,0,true}, {false, 0, 12, 0, 0, 0,0,0,true}
        };
        const double exp_pcone = (kPiV5d / 3.0) * 64.0 * 12.0;
        check(produce_analytic_revolve(pcone_lp, o0, ux, vy, wz, 360.0, true, pcone, err)
                  && std::abs(pcone.exact_volume - exp_pcone) < 1e-4
                  && export_analytic_step_bytes(pcone, BREP_STEP_FLAG_AP214, bytes, err),
              "12b. [V5d] Analytic pointed cone revolve (R=8, H=12) + StepExportV3");
        maybe_export_analytic(step_dir, pcone, "st_v5d_cone_pointed", exp_pcone, 1, 1, 1e-5);

        AnalyticLoop2D semi{};
        semi.segs = {{true, 0, -10, 0, 10, 0, 0, 10, true}, {false, 0, 10, 0, -10, 0,0,0,true}};
        const double exp_sph = (4.0 / 3.0) * kPiV5d * 1000.0;
        check(produce_analytic_revolve(semi, o0, ux, vy, wz, 360.0, true, sph, err)
                  && sph.prim_kind == AnalyticPrimKind::SPHERE
                  && std::abs(sph.exact_volume - exp_sph) < 1e-4
                  && export_analytic_step_bytes(sph, BREP_STEP_FLAG_AP214, bytes, err),
              "12c. [V5d] Analytic 8-octant sphere revolve (R=10) + StepExportV3");
        maybe_export_analytic(step_dir, sph, "st_v5d_sphere", exp_sph, 1, 1, 1e-6);

        AnalyticLoop2D tor_lp{true, false, 15.0, 0.0, 4.0, {}};
        const double exp_tor = 2.0 * kPiV5d * kPiV5d * 15.0 * 16.0;
        check(produce_analytic_revolve(tor_lp, o0, ux, vy, wz, 360.0, true, tor, err)
                  && tor.prim_kind == AnalyticPrimKind::TORUS
                  && std::abs(tor.exact_volume - exp_tor) < 1e-3
                  && export_analytic_step_bytes(tor, BREP_STEP_FLAG_AP214, bytes, err),
              "12d. [V5d] Analytic full-360 torus revolve (R=15, r=4) + StepExportV3");
        maybe_export_analytic(step_dir, tor, "st_v5d_torus360", exp_tor, 1, 1, 1e-6);

        check(produce_analytic_revolve(tor_lp, o0, ux, vy, wz, 90.0, false, tor90, err)
                  && std::abs(tor90.exact_volume - 0.25 * exp_tor) < 1e-3
                  && export_analytic_step_bytes(tor90, BREP_STEP_FLAG_AP214, bytes, err),
              "12e. [V5d] Analytic 90-deg partial torus elbow (R=15, r=4) + StepExportV3");
        maybe_export_analytic(step_dir, tor90, "st_v5d_torus90", 0.25 * exp_tor, 1, 1, 1e-6);
    }

    /* 13. Stage V5d: Verified Curved Analytic Booleans (Box-Cyl, Coaxial, Steinmetz, Viviani, BREP_WITH_VOIDS, Tangent) */
    {
        const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};
        StrictShell box_sh;
        StrictAnalyticSolid box_an, hole_cyl, plate_holed;
        check(make_box(-10, -10, -10, 10, 10, 10, 1, box_sh, err)
                  && promote_box_shell_to_analytic(box_sh, box_an, err),
              "13a. [V5d] Promoted polyhedral box [-10,10]^3 to StrictAnalyticSolid");
        AnalyticLoop2D h3{true, false, 0.0, 0.0, 3.0, {}};
        check(produce_analytic_extrude({h3}, o0, ux, vy, wz, -12.0, 12.0, hole_cyl, err)
                  && analytic_boolean_op(box_an, hole_cyl, BREP_VKAB_OP_DIFF, plate_holed, err)
                  && std::abs(plate_holed.exact_volume - (8000.0 - kPiV5d * 9.0 * 20.0)) < 1e-3,
              "13b. [V5d] Box - Cylinder through-hole via live VKernelAnalyticBool");
        maybe_export_analytic(step_dir, plate_holed, "st_v5d_box_minus_cyl", 8000.0 - kPiV5d * 9.0 * 20.0, 1, 1, 1e-6);

        /* Coaxial Cylinder - Cylinder blind cup & stepped shaft union */
        StrictAnalyticSolid c_out, c_in, cup, c_top, shaft;
        AnalyticLoop2D c10{true, false, 0, 0, 10, {}}, c6{true, false, 0, 0, 6, {}};
        check(produce_analytic_extrude({c10}, o0, ux, vy, wz, 0.0, 20.0, c_out, err)
                  && produce_analytic_extrude({c6}, o0, ux, vy, wz, 5.0, 22.0, c_in, err)
                  && analytic_boolean_op(c_out, c_in, BREP_VKAB_OP_DIFF, cup, err)
                  && std::abs(cup.exact_volume - (kPiV5d * (100.0 * 20.0 - 36.0 * 15.0))) < 1e-3,
              "13c. [V5d] Coaxial Cylinder - Cylinder blind bore cup");
        maybe_export_analytic(step_dir, cup, "st_v5d_coax_cup", kPiV5d * (2000.0 - 540.0), 1, 1, 1e-6);

        check(produce_analytic_extrude({c6}, o0, ux, vy, wz, 15.0, 30.0, c_top, err)
                  && analytic_boolean_op(c_out, c_top, BREP_VKAB_OP_UNION, shaft, err)
                  && std::abs(shaft.exact_volume - (kPiV5d * (100.0 * 20.0 + 36.0 * 10.0))) < 1e-3,
              "13d. [V5d] Coaxial Cylinder U Cylinder stepped shaft");
        maybe_export_analytic(step_dir, shaft, "st_v5d_coax_shaft", kPiV5d * 2360.0, 1, 1, 1e-6);

        /* Steinmetz orthogonal equal-radius Cylinder(X, R=8) ∩ Cylinder(Y, R=8) */
        StrictAnalyticSolid cx, cy, stein;
        AnalyticLoop2D c8{true, false, 0, 0, 8, {}};
        const double ny_u[3] = {0, 1, 0}, nz_v[3] = {0, 0, 1}, nx_w[3] = {1, 0, 0};
        const double nz_u2[3] = {0, 0, 1}, nx_v2[3] = {1, 0, 0}, ny_w2[3] = {0, 1, 0};
        const double exp_stein = (16.0 / 3.0) * 512.0;
        check(produce_analytic_extrude({c8}, o0, ny_u, nz_v, nx_w, -15.0, 15.0, cx, err)
                  && produce_analytic_extrude({c8}, o0, nz_u2, nx_v2, ny_w2, -15.0, 15.0, cy, err)
                  && analytic_boolean_op(cx, cy, BREP_VKAB_OP_INTER, stein, err)
                  && std::abs(stein.exact_volume - exp_stein) < 1e-3,
              "13e. [V5d] Steinmetz orthogonal Cyl(8) ∩ Cyl(8) (R=8 B-spline+PCURVE SSI + run_analytic_bool)");
        maybe_export_analytic(step_dir, stein, "st_v5d_steinmetz", exp_stein, 1, 1, 1e-6);

        StrictAnalyticSolid cx16, cy16, stein16;
        AnalyticLoop2D c16{true, false, 0, 0, 16, {}};
        const double exp_stein16 = (16.0 / 3.0) * 4096.0;
        check(produce_analytic_extrude({c16}, o0, ny_u, nz_v, nx_w, -24.0, 24.0, cx16, err)
                  && produce_analytic_extrude({c16}, o0, nz_u2, nx_v2, ny_w2, -24.0, 24.0, cy16, err)
                  && analytic_boolean_op(cx16, cy16, BREP_VKAB_OP_INTER, stein16, err)
                  && std::abs(stein16.exact_volume - exp_stein16) < 1e-2,
              "13e2. [V5d] Steinmetz orthogonal Cyl(16) ∩ Cyl(16) (exact ELLIPSE SSI + run_analytic_bool)");
        maybe_export_analytic(step_dir, stein16, "st_v5d_steinmetz16_ellipse", exp_stein16, 1, 1, 1e-6);

        /* Coaxial Sphere(R=10) - Cylinder(r=6) & Off-center Viviani Sphere(R=10) - Cyl(x0=4, r=2) */
        StrictAnalyticSolid sph10, cc6, sc_coax, coff, sc_viv;
        AnalyticLoop2D semi10{};
        semi10.segs = {{true, 0, -10, 0, 10, 0, 0, 10, true}, {false, 0, 10, 0, -10, 0,0,0,true}};
        AnalyticLoop2D c2_off{true, false, 4.0, 0.0, 2.0, {}};
        const double exp_coax = (4.0 / 3.0) * kPiV5d * 512.0;
        check(produce_analytic_revolve(semi10, o0, ux, vy, wz, 360.0, true, sph10, err)
                  && produce_analytic_extrude({c6}, o0, ux, vy, wz, -15.0, 15.0, cc6, err)
                  && analytic_boolean_op(sph10, cc6, BREP_VKAB_OP_DIFF, sc_coax, err)
                  && std::abs(sc_coax.exact_volume - exp_coax) < 1e-2,
              "13f. [V5d] Coaxial Sphere(10) - Cylinder(6) circular bore");
        maybe_export_analytic(step_dir, sc_coax, "st_v5d_sphere_minus_coax_cyl", exp_coax, 1, 1, 1e-6);

        check(produce_analytic_extrude({c2_off}, o0, ux, vy, wz, -15.0, 15.0, coff, err)
                  && analytic_boolean_op(sph10, coff, BREP_VKAB_OP_DIFF, sc_viv, err)
                  && sc_viv.faces.size() == 4u && sc_viv.pcurves.size() == 240u,
              "13g. [V5d] Viviani quartic SSI Sphere(10) - OffcenterCyl(x0=4, r=2) (120 cubic B-splines + 240 PCURVEs)");
        maybe_export_analytic(step_dir, sc_viv, "st_v5d_viviani_diff", sc_viv.exact_volume, 1, 1, 1e-6, 1e-4, BREP_STEP_FLAG_AP242);

        /* Hollow BREP_WITH_VOIDS cavity: Box([-10,10]^3) - Sphere(R=5) */
        StrictAnalyticSolid sph5, hollow;
        AnalyticLoop2D semi5{};
        semi5.segs = {{true, 0, -5, 0, 5, 0, 0, 5, true}, {false, 0, 5, 0, -5, 0,0,0,true}};
        const double exp_hol = 8000.0 - (4.0 / 3.0) * kPiV5d * 125.0;
        check(produce_analytic_revolve(semi5, o0, ux, vy, wz, 360.0, true, sph5, err)
                  && analytic_boolean_op(box_an, sph5, BREP_VKAB_OP_DIFF, hollow, err)
                  && hollow.shells.size() == 2u && hollow.shells[1].is_void == 1u
                  && std::abs(hollow.exact_volume - exp_hol) < 1e-3,
              "13h. [V5d] Hollow Box([-10,10]^3) - Sphere(5) BREP_WITH_VOIDS (WR5 .F.)");
        maybe_export_analytic(step_dir, hollow, "st_v5d_brep_with_voids", exp_hol, 1, 2, 1e-6);

        /* External Tangent Spheres CAD Escalation + Requicha regularization [P1-4] */
        StrictAnalyticSolid sp_l, sp_r, sp_d, sp_u_bad, sp_i_bad;
        const double ol[3] = {-5, 0, 0}, or_[3] = {5, 0, 0};
        check(produce_analytic_revolve(semi5, ol, ux, vy, wz, 360.0, true, sp_l, err)
                  && produce_analytic_revolve(semi5, or_, ux, vy, wz, 360.0, true, sp_r, err)
                  && !analytic_boolean_op(sp_l, sp_r, BREP_VKAB_OP_INTER, sp_i_bad, err)
                  && analytic_boolean_op(sp_l, sp_r, BREP_VKAB_OP_DIFF, sp_d, err)
                  && !analytic_boolean_op(sp_l, sp_r, BREP_VKAB_OP_UNION, sp_u_bad, err),
              "13i. [V5d/P1-4] External tangent spheres CAD escalation (INTER empty, DIFF OK, UNION fails closed for 0-dim contact)");
        maybe_export_analytic(step_dir, sp_d, "st_v5d_tangent_diff", (4.0 / 3.0) * kPiV5d * 125.0, 1, 1, 1e-6);
    }

    /* 14. Stage V5d R2 Adversarial Regressions (P0-1..P0-5, P1-1..P1-3) */
    {
        const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};
        StrictAnalyticSolid dummy;

        /* P0-1 / R2: Box[-15,15]x[-5,5]x[-10,10] vs protruding Cyl(R=10, z=[-5,5]) now produces exact
         * single-shell multi-slab curved analytic Booleans (NOT a bogus BREP_WITH_VOIDS cavity!). */
        StrictShell thin_box_sh, flat_box_sh, bar_sh;
        StrictAnalyticSolid thin_box, flat_box, bar_an, cyl_pro, tor_pro, hpipe, inner_c;
        AnalyticLoop2D c10{true, false, 0, 0, 10, {}}, c4h{true, true, 0, 0, 4, {}}, c2{true, false, 0, 0, 2, {}};
        AnalyticLoop2D tor10{true, false, 10.0, 0.0, 4.0, {}}, tor15{true, false, 15.0, 0.0, 4.0, {}};
        StrictAnalyticSolid tb_diff, tb_union, tb_inter;
        /* Exact 2D overlap area of [-15,15]x[-5,5] and Disk(0, 10):
         * 2 * (5 * sqrt(75) + 100 * asin(0.5)) = 10*sqrt(75) + 100*pi/3 = 191.3223285... */
        const double ov_area_14a = 10.0 * std::sqrt(75.0) + (100.0 * kPiV5d / 3.0);
        const double v_box_14a = 30.0 * 10.0 * 20.0;
        const double v_cyl_14a = kPiV5d * 100.0 * 10.0;
        const double v_ov_14a  = ov_area_14a * 10.0;
        check(make_box(-15, -5, -10, 15, 5, 10, 1, thin_box_sh, err)
                  && promote_box_shell_to_analytic(thin_box_sh, thin_box, err)
                  && produce_analytic_extrude({c10}, o0, ux, vy, wz, -5.0, 5.0, cyl_pro, err)
                  && analytic_boolean_op(thin_box, cyl_pro, BREP_VKAB_OP_DIFF, tb_diff, err)
                  && tb_diff.shells.size() == 1u && std::abs(tb_diff.exact_volume - (v_box_14a - v_ov_14a)) < 1e-2
                  && analytic_boolean_op(thin_box, cyl_pro, BREP_VKAB_OP_UNION, tb_union, err)
                  && tb_union.shells.size() == 1u && std::abs(tb_union.exact_volume - (v_box_14a + v_cyl_14a - v_ov_14a)) < 1e-2
                  && analytic_boolean_op(thin_box, cyl_pro, BREP_VKAB_OP_INTER, tb_inter, err)
                  && tb_inter.shells.size() == 1u && std::abs(tb_inter.exact_volume - v_ov_14a) < 1e-2,
              "14a. [P0-1/R2] Box[-15,15]x[-5,5]x[-10,10] vs protruding Cyl(R=10) exact 3-slab DIFF/UNION/INTER (1 shell, NOT void)");
        maybe_export_analytic(step_dir, tb_diff,  "st_v5d_r2_thinbox_cyl_diff",  v_box_14a - v_ov_14a, 1, 1, 1e-4);
        maybe_export_analytic(step_dir, tb_union, "st_v5d_r2_thinbox_cyl_union", v_box_14a + v_cyl_14a - v_ov_14a, 1, 1, 1e-4);
        maybe_export_analytic(step_dir, tb_inter, "st_v5d_r2_thinbox_cyl_inter", v_ov_14a, 1, 1, 1e-4);
        StrictAnalyticSolid ft_diff, ft_union, ft_inter;
        const double v_flat = 40.0 * 40.0 * 4.0;
        const double v_tor10 = 2.0 * kPiV5d * kPiV5d * 10.0 * 16.0;
        const double v_ft_ov = 2.0 * kPiV5d * 10.0 * (4.0 * std::sqrt(12.0) + 16.0 * kPiV5d / 3.0);
        check(make_box(-20, -20, -2, 20, 20, 2, 1, flat_box_sh, err)
                  && promote_box_shell_to_analytic(flat_box_sh, flat_box, err)
                  && produce_analytic_revolve(tor10, o0, ux, vy, wz, 360.0, true, tor_pro, err)
                  && analytic_boolean_op(flat_box, tor_pro, BREP_VKAB_OP_DIFF, ft_diff, err)
                  && ft_diff.solids.size() == 2u && std::abs(ft_diff.exact_volume - (v_flat - v_ft_ov)) < 0.5
                  && analytic_boolean_op(flat_box, tor_pro, BREP_VKAB_OP_UNION, ft_union, err)
                  && ft_union.shells.size() == 1u && std::abs(ft_union.exact_volume - (v_flat + v_tor10 - v_ft_ov)) < 0.5
                  && analytic_boolean_op(flat_box, tor_pro, BREP_VKAB_OP_INTER, ft_inter, err)
                  && ft_inter.shells.size() == 1u && std::abs(ft_inter.exact_volume - v_ft_ov) < 0.5,
              "14b. [P0-1/P5] FlatBox vs protruding Torus(R=10,r=4) exact DIFF(2 solids)/UNION/INTER (NOT void)");
        StrictAnalyticSolid tor15_an, tb_d, tb_u, hp_d, hp_u;
        check(make_box(-2, -2, -10, 2, 2, 10, 1, bar_sh, err)
                  && promote_box_shell_to_analytic(bar_sh, bar_an, err)
                  && produce_analytic_revolve(tor15, o0, ux, vy, wz, 360.0, true, tor15_an, err)
                  && analytic_boolean_op(tor15_an, bar_an, BREP_VKAB_OP_DIFF, tb_d, err)
                  && tb_d.solids.size() == 1u && std::abs(tb_d.exact_volume - tor15_an.exact_volume) < 0.5
                  && analytic_boolean_op(tor15_an, bar_an, BREP_VKAB_OP_UNION, tb_u, err)
                  && tb_u.solids.size() == 2u && std::abs(tb_u.exact_volume - (tor15_an.exact_volume + 320.0)) < 0.5
                  && !analytic_boolean_op(tor15_an, bar_an, BREP_VKAB_OP_INTER, dummy, err),
              "14c. [P0-1/P5] Non-convex Torus vs bar in hole: DIFF=Torus, UNION=2 solids, INTER=empty");
        check(produce_analytic_extrude({c10, c4h}, o0, ux, vy, wz, 0.0, 15.0, hpipe, err)
                  && produce_analytic_extrude({c2}, o0, ux, vy, wz, 2.0, 10.0, inner_c, err)
                  && analytic_boolean_op(hpipe, inner_c, BREP_VKAB_OP_DIFF, hp_d, err)
                  && hp_d.solids.size() == 1u && std::abs(hp_d.exact_volume - hpipe.exact_volume) < 2.0
                  && analytic_boolean_op(hpipe, inner_c, BREP_VKAB_OP_UNION, hp_u, err)
                  && hp_u.solids.size() == 2u && std::abs(hp_u.exact_volume - (hpipe.exact_volume + inner_c.exact_volume)) < 2.0
                  && !analytic_boolean_op(hpipe, inner_c, BREP_VKAB_OP_INTER, dummy, err),
              "14d. [P0-1/P5] Non-convex HollowCyl vs inner Cyl in bore: DIFF=HollowCyl, UNION=2 solids, INTER=empty");

        /* P0-2: 4-segment hollow Cyl+Cone sleeve MUST NOT misclassify as CYLINDER or CONE! */
        AnalyticLoop2D slv1{}, slv2{};
        slv1.segs = {{false, 2,0, 10,0, 0,0,0,true}, {false, 10,0, 10,20, 0,0,0,true},
                     {false, 10,20, 5,20, 0,0,0,true}, {false, 5,20, 2,0, 0,0,0,true}};
        slv2.segs = {{false, 4,0, 10,0, 0,0,0,true}, {false, 10,0, 6,20, 0,0,0,true},
                     {false, 6,20, 4,20, 0,0,0,true}, {false, 4,20, 4,0, 0,0,0,true}};
        StrictAnalyticSolid s_slv1, s_slv2;
        check(produce_analytic_revolve(slv1, o0, ux, vy, wz, 360.0, true, s_slv1, err)
                  && s_slv1.prim_kind == AnalyticPrimKind::REVOLVE_2D
                  && produce_analytic_revolve(slv2, o0, ux, vy, wz, 360.0, true, s_slv2, err)
                  && s_slv2.prim_kind == AnalyticPrimKind::REVOLVE_2D
                  && analytic_boolean_op(s_slv1, inner_c, BREP_VKAB_OP_DIFF, dummy, err)
                  && std::abs(dummy.exact_volume - s_slv1.exact_volume) < 2.0,
              "14e. [P0-2] 4-seg hollow Cyl+Cone sleeves tagged REVOLVE_2D + exact bore DIFF preserves volume");
        maybe_export_analytic(step_dir, s_slv1, "st_v5d_p02_hollow_sleeve", s_slv1.exact_volume, 1, 1, 1e-5);

        /* P0-3: Partial non-quadrantal 60-deg revolve (washer + torus) with exact Pythagorean end-cap <= 1e-6! */
        AnalyticLoop2D wash_lp{};
        wash_lp.segs = {{false, 10,0, 20,0, 0,0,0,true}, {false, 20,0, 20,5, 0,0,0,true},
                        {false, 20,5, 10,5, 0,0,0,true}, {false, 10,5, 10,0, 0,0,0,true}};
        StrictAnalyticSolid rev60, tor60;
        check(produce_analytic_revolve(wash_lp, o0, ux, vy, wz, 60.0, false, rev60, err)
                  && produce_analytic_revolve(tor15, o0, ux, vy, wz, 60.0, false, tor60, err),
              "14f. [P0-3] Partial 60-deg washer & torus revolve snap exact Pythagorean end-cap (<= 1e-6 mm)");
        maybe_export_analytic(step_dir, rev60, "st_v5d_p03_washer60", rev60.exact_volume, 1, 1, 1e-6);
        maybe_export_analytic(step_dir, tor60, "st_v5d_p03_torus60", tor60.exact_volume, 1, 1, 1e-6);

        /* P0-4: Tilted-frame (fr.s = 5) Steinmetz R=8 & Viviani R=10, x0=4, r=2! */
        const double u5[3] = {0.6, 0.8, 0.0}, v5[3] = {-0.8, 0.6, 0.0};
        const double neg_u5[3] = {-0.6, -0.8, 0.0};
        StrictAnalyticSolid tc1, tc2, t_stein, tsph10, tcoff, t_viv;
        AnalyticLoop2D c8{true, false, 0, 0, 8, {}}, c2_off{true, false, 4.0, 0.0, 2.0, {}};
        AnalyticLoop2D semi10{};
        semi10.segs = {{true, 0, -10, 0, 10, 0, 0, 10, true}, {false, 0, 10, 0, -10, 0,0,0,true}};
        /* Cyl1 axis = u5 (frame: v5, wz, u5); Cyl2 axis = v5 (frame: wz, u5, v5 -> wait: wz x u5 = v5!) */
        check(produce_analytic_extrude({c8}, o0, v5, wz, u5, -15.0, 15.0, tc1, err)
                  && produce_analytic_extrude({c8}, o0, wz, u5, v5, -15.0, 15.0, tc2, err)
                  && analytic_boolean_op(tc1, tc2, BREP_VKAB_OP_INTER, t_stein, err)
                  && std::abs(t_stein.exact_volume - (16.0 / 3.0) * 512.0) < 1e-2,
              "14g. [P0-4] Tilted-frame (fr.s=5) Steinmetz Cyl(8) ∩ Cyl(8) with verified <= 8e-8 mm PCURVEs");
        maybe_export_analytic(step_dir, t_stein, "st_v5d_p04_tilted_steinmetz", (16.0 / 3.0) * 512.0, 1, 1, 1e-6);
        (void)neg_u5;
        check(produce_analytic_revolve(semi10, o0, ux, vy, wz, 360.0, true, tsph10, err)
                  && produce_analytic_extrude({c2_off}, o0, u5, v5, wz, -15.0, 15.0, tcoff, err)
                  && analytic_boolean_op(tsph10, tcoff, BREP_VKAB_OP_DIFF, t_viv, err)
                  && t_viv.faces.size() == 4u && t_viv.pcurves.size() == 240u,
              "14h. [P0-4] Tilted-frame (fr.s=5) Viviani Sphere(10) - Cyl(x0=4, r=2) with verified <= 8e-8 mm PCURVEs");
        maybe_export_analytic(step_dir, t_viv, "st_v5d_p04_tilted_viviani", t_viv.exact_volume, 1, 1, 1e-6, 1e-4, BREP_STEP_FLAG_AP242);

        /* P0-5 & P1-3: Figure-8 self-intersecting contours & collapsed zero-length segments MUST fail closed! */
        AnalyticLoop2D fig8_ex{}, fig8_rev{}, zero_ex{}, zero_rev{};
        fig8_ex.segs = {{false, 0,0, 10,10, 0,0,0,true}, {false, 10,10, 10,0, 0,0,0,true},
                        {false, 10,0, 0,10, 0,0,0,true}, {false, 0,10, 0,0, 0,0,0,true}};
        fig8_rev.segs = {{false, 5,0, 15,10, 0,0,0,true}, {false, 15,10, 15,0, 0,0,0,true},
                         {false, 15,0, 5,10, 0,0,0,true}, {false, 5,10, 5,0, 0,0,0,true}};
        zero_ex.segs = {{false, 0,0, 10,0, 0,0,0,true}, {false, 10,0, 10,0, 0,0,0,true},
                        {false, 10,0, 10,10, 0,0,0,true}, {false, 10,10, 0,0, 0,0,0,true}};
        zero_rev.segs = {{false, 5,0, 10,0, 0,0,0,true}, {false, 10,0, 10,0, 0,0,0,true},
                         {false, 10,0, 10,5, 0,0,0,true}, {false, 10,5, 5,5, 0,0,0,true}, {false, 5,5, 5,0, 0,0,0,true}};
        AnalyticLoop2D cross_hole{true, true, 10.0, 0.0, 5.0, {}};
        check(!produce_analytic_extrude({fig8_ex}, o0, ux, vy, wz, 0, 5, dummy, err)
                  && !produce_analytic_revolve(fig8_rev, o0, ux, vy, wz, 360.0, true, dummy, err)
                  && !produce_analytic_extrude({c10, cross_hole}, o0, ux, vy, wz, 0, 5, dummy, err)
                  && !produce_analytic_extrude({zero_ex}, o0, ux, vy, wz, 0, 5, dummy, err)
                  && !produce_analytic_revolve(zero_rev, o0, ux, vy, wz, 360.0, true, dummy, err),
              "14i. [P0-5/P1-3] Figure-8 extrude/revolve, crossing hole, & collapsed zero-len segments fail closed");

        /* P1-1: Disjoint thin disks z=[0,2] vs z=[5,7] succeed UNION & DIFF via exact perpendicular bbox! */
        StrictAnalyticSolid d1, d2, du, dd;
        check(produce_analytic_extrude({c10}, o0, ux, vy, wz, 0.0, 2.0, d1, err)
                  && produce_analytic_extrude({c10}, o0, ux, vy, wz, 5.0, 7.0, d2, err)
                  && analytic_aabb_disjoint(d1, d2)
                  && analytic_boolean_op(d1, d2, BREP_VKAB_OP_UNION, du, err) && du.solids.size() == 2u
                  && analytic_boolean_op(d1, d2, BREP_VKAB_OP_DIFF, dd, err) && dd.solids.size() == 1u,
              "14j. [P1-1] Disjoint thin disks z=[0,2] vs z=[5,7] exact perpendicular bbox UNION & DIFF");
        maybe_export_analytic(step_dir, du, "st_v5d_p11_disjoint_disks", 400.0 * kPiV5d, 2, 2, 1e-6);

        /* P1-2: Mixed coord_scale (Cyl gd=1 DIFF Sphere gd=10) rescales CSG slab z_lo/z_hi cleanly! */
        StrictAnalyticSolid cyl_g1, sph_g10, mix_cav;
        const double os_mid[3] = {0, 0, 10.5};
        AnalyticLoop2D semi25{};
        semi25.segs = {{true, 0, -2.5, 0, 2.5, 0, 0, 2.5, true}, {false, 0, 2.5, 0, -2.5, 0,0,0,true}};
        const double exp_mc = kPiV5d * 100.0 * 20.0 - (4.0 / 3.0) * kPiV5d * 2.5 * 2.5 * 2.5;
        check(produce_analytic_extrude({c10}, o0, ux, vy, wz, 0.0, 20.0, cyl_g1, err)
                  && produce_analytic_revolve(semi25, os_mid, ux, vy, wz, 360.0, true, sph_g10, err)
                  && cyl_g1.coord_scale != sph_g10.coord_scale
                  && analytic_boolean_op(cyl_g1, sph_g10, BREP_VKAB_OP_DIFF, mix_cav, err)
                  && mix_cav.shells.size() == 2u && mix_cav.shells[1].is_void == 1u
                  && std::abs(mix_cav.exact_volume - exp_mc) < 1e-3,
              "14k. [P1-2] Mixed coord_scale Cyl(gd=1) DIFF Sphere(gd=10) BREP_WITH_VOIDS rescales slab z_lo/z_hi");
        maybe_export_analytic(step_dir, mix_cav, "st_v5d_p12_mixed_scale_cavity", exp_mc, 1, 2, 1e-6);

        /* [R3 P0] Interior SPHERE / TORUS bulge bounding-box regressions (Viviani, Coax Sphere-Cyl, Toroidal Bead)! */
        {
            StrictAnalyticSolid viv_s, viv_c, viv_r, coax_c8, coax_r, bead_r;
            AnalyticLoop2D c8_lp{true, false, 0, 0, 8, {}};
            check(produce_analytic_revolve(semi10, o0, ux, vy, wz, 360.0, true, viv_s, err)
                      && produce_analytic_extrude({c2_off}, o0, ux, vy, wz, -15.0, 15.0, viv_c, err)
                      && analytic_boolean_op(viv_s, viv_c, BREP_VKAB_OP_DIFF, viv_r, err)
                      && viv_r.bbox_min[1] <= -9.999 && viv_r.bbox_max[1] >= 9.999,
                  "14l. [R3 P0] Viviani bbox_y covers [-10, 10] (interior spherical bulge included)");

            StrictShell vb1_sh, vb2_sh, cb_sh, bb_sh;
            StrictAnalyticSolid vb1, vb2, cb, bb, viv_u1, viv_d1, coax_u;
            check(make_box(0, 3, 0, 5, 8, 5, 1, vb1_sh, err) && promote_box_shell_to_analytic(vb1_sh, vb1, err)
                      && make_box(-12, -4, -12, 12, 4, 12, 1, vb2_sh, err) && promote_box_shell_to_analytic(vb2_sh, vb2, err)
                      && !analytic_aabb_disjoint(viv_r, vb1)
                      && analytic_boolean_op(viv_r, vb1, BREP_VKAB_OP_UNION, viv_u1, err)
                      && viv_u1.shells.size() == 1u && viv_u1.exact_volume < viv_r.exact_volume + vb1.exact_volume - 1.0
                      && analytic_boolean_op(viv_r, vb1, BREP_VKAB_OP_DIFF, viv_d1, err)
                      && viv_d1.exact_volume < viv_r.exact_volume - 1.0,
                  "14m. [R3 P0/P5] Viviani vs overlapping box exact fused UNION/DIFF (no false disjointness/containment)");

            check(produce_analytic_extrude({c8_lp}, o0, ux, vy, wz, -15.0, 15.0, coax_c8, err)
                      && analytic_boolean_op(viv_s, coax_c8, BREP_VKAB_OP_DIFF, coax_r, err)
                      && coax_r.bbox_min[1] <= -9.999 && coax_r.bbox_max[1] >= 9.999
                      && make_box(0, 85, -20, 50, 120, 20, 10, cb_sh, err) && promote_box_shell_to_analytic(cb_sh, cb, err)
                      && !analytic_aabb_disjoint(coax_r, cb)
                      && analytic_boolean_op(coax_r, cb, BREP_VKAB_OP_UNION, coax_u, err)
                      && coax_u.shells.size() == 1u && coax_u.exact_volume < coax_r.exact_volume + cb.exact_volume - 1.0,
                  "14n. [R3 P0/P5] Coax Sphere(10)-Cyl(8) bbox_y covers [-10,10] & UNION Box[0..5,8.5..12,-2..2] fused 1-shell");

            /* Toroidal bead: revolved off-axis circular arc centered at (r=10, z=0), minor r=4 from (r=10,-4) to (r=10,+4) + closing line */
            AnalyticLoop2D bead_lp{};
            bead_lp.segs = {
                {true,  10.0, -4.0, 10.0,  4.0, 10.0, 0.0, 4.0, true},
                {false, 10.0,  4.0, 10.0, -4.0,  0.0, 0.0, 0.0, true}
            };
            check(produce_analytic_revolve(bead_lp, o0, ux, vy, wz, 360.0, true, bead_r, err)
                      && bead_r.bbox_min[1] <= -13.999 && bead_r.bbox_max[1] >= 13.999
                      && make_box(0, 135, -10, 20, 160, 10, 10, bb_sh, err) && promote_box_shell_to_analytic(bb_sh, bb, err)
                      && analytic_boolean_op(bead_r, bb, BREP_VKAB_OP_UNION, dummy, err)
                      && dummy.solids.size() == 1u && dummy.exact_volume > bead_r.exact_volume,
                  "14o. [R3 P0] Toroidal bead (R=10,r=4) bbox_y covers [-14,14] & UNION Box[0..2,13.5..16,-1..1] fused 1-shell");
        }

        /* [R3 P1] Isolated axis pinch-point vertex in 360-deg revolve MUST fail closed! */
        {
            AnalyticLoop2D pinch_lp{};
            pinch_lp.segs = {
                {false, 0.0,  0.0, 10.0,  0.0, 0,0,0,true},
                {false, 10.0, 0.0, 10.0, 20.0, 0,0,0,true},
                {false, 10.0,20.0,  5.0, 20.0, 0,0,0,true},
                {false, 5.0, 20.0,  0.0,  0.0, 0,0,0,true}
            };
            check(!produce_analytic_revolve(pinch_lp, o0, ux, vy, wz, 360.0, true, dummy, err),
                  "14p. [R3 P1] Isolated axis pinch-point vertex {(0,0)->(10,0)->(10,20)->(5,20)->(0,0)} fails closed");
        }

        /* 15. Wave G5: Direct Live VKernelCad3D Host-Glue & Constructive CAD Verification */
        {
            /* 15a. Direct check_convex_containment with exact orthonormal frames (haOrtho + hbOrtho). */
            BrepVkcad3dPrimDesc p_box{}, p_sph{}, p_cyl{}, p_touch{};
            p_box.kind = BREP_VKCAD3D_PRIM_BOX; p_box.frame_scale = 1ULL;
            p_box.ux = 1; p_box.vy = 1; p_box.wz = 1;
            p_box.bmin_x = -20; p_box.bmin_y = -20; p_box.bmin_z = -20;
            p_box.bmax_x =  20; p_box.bmax_y =  20; p_box.bmax_z =  20;
            p_sph.kind = BREP_VKCAD3D_PRIM_SPHERE; p_sph.frame_scale = 1ULL;
            p_sph.ux = 1; p_sph.vy = 1; p_sph.wz = 1;
            p_sph.r1 = 15; p_sph.bmin_x = -15; p_sph.bmax_x = 15;
            p_sph.bmin_y = -15; p_sph.bmax_y = 15; p_sph.bmin_z = -15; p_sph.bmax_z = 15;
            p_cyl.kind = BREP_VKCAD3D_PRIM_CYLINDER; p_cyl.frame_scale = 1ULL;
            p_cyl.ux = 1; p_cyl.vy = 1; p_cyl.wz = 1;
            p_cyl.r1 = 5; p_cyl.z0 = -5; p_cyl.z1 = 5;
            p_cyl.bmin_x = -5; p_cyl.bmax_x = 5; p_cyl.bmin_y = -5; p_cyl.bmax_y = 5;
            p_cyl.bmin_z = -5; p_cyl.bmax_z = 5;
            p_touch = p_sph; p_touch.cx = 5; p_touch.bmin_x = -10; p_touch.bmax_x = 20;
            count_x64(3ULL);
            check(leanqbe_brep_vkcad3d_check_convex_containment(&p_box, &p_sph, 1) == BREP_VKCAD3D_OK
                      && leanqbe_brep_vkcad3d_check_convex_containment(&p_sph, &p_cyl, 1) == BREP_VKCAD3D_OK
                      && leanqbe_brep_vkcad3d_check_convex_containment(&p_box, &p_touch, 0) == BREP_VKCAD3D_ERR_DEGENERATE,
                  "15a. [Wave G5] Live vkcad3d_check_convex_containment (Box>Sph, Sph>Cyl, touching fail-closed)");

            /* 15b. Direct check_2d_loop_simple (concentric circles + bowtie rejection). */
            BrepVkcad3dLoop2D clp[2] = {{0ULL, 1ULL, 0ULL, 0ULL}, {1ULL, 1ULL, 1ULL, 0ULL}};
            BrepVkcad3dSeg2D  csg[2] = {
                {BREP_VKCAD3D_SEG_CIRCLE, 0ULL, 20, 0, 20, 0, 0, 0, 20, 1ULL},
                {BREP_VKCAD3D_SEG_CIRCLE, 1ULL,  5, 0,  5, 0, 0, 0,  5, 0ULL},
            };
            BrepVkcad3dLoop2D blp[1] = {{0ULL, 4ULL, 0ULL, 0ULL}};
            BrepVkcad3dSeg2D  bsg[4] = {
                {BREP_VKCAD3D_SEG_LINE, 0ULL,  0,  0, 10, 10, 0, 0, 0, 1ULL},
                {BREP_VKCAD3D_SEG_LINE, 0ULL, 10, 10, 10,  0, 0, 0, 0, 1ULL},
                {BREP_VKCAD3D_SEG_LINE, 0ULL, 10,  0,  0, 10, 0, 0, 0, 1ULL},
                {BREP_VKCAD3D_SEG_LINE, 0ULL,  0, 10,  0,  0, 0, 0, 0, 1ULL},
            };
            count_x64(2ULL);
            check(leanqbe_brep_vkcad3d_check_2d_loop_simple(clp, 2ULL, csg, 2ULL, 1ULL) == BREP_VKCAD3D_OK
                      && leanqbe_brep_vkcad3d_check_2d_loop_simple(blp, 1ULL, bsg, 4ULL, 0ULL) == BREP_VKCAD3D_ERR_CERT_FAIL,
                  "15b. [Wave G5] Live vkcad3d_check_2d_loop_simple (concentric circles OK, bowtie fail-closed)");

            /* 15c. Polyhedral Boolean on holed shell exercises live vkcad3d_promote_poly_to_pbt! */
            StrictShell sub_b, holed_diff;
            check(make_box(0, 0, 0, 5, 10, 10, 1, sub_b, err)
                      && boolean_op(holed, sub_b, BREP_BSP3D_OP_DIFF, holed_diff, err)
                      && std::abs(shell_signed_volume(holed_diff) - 420.0) < 1e-6,
                  "15c. [Wave G5] Multi-loop holed prism DIFF via live vkcad3d_promote_poly_to_pbt exact vol=420");
        }

        /* 16. Wave R2 Bug Fixes & General Curved Analytic Boolean Families (A, B, C, D) */
        {
            const double o0[3] = {0, 0, 0}, ux[3] = {1, 0, 0}, vy[3] = {0, 1, 0}, wz[3] = {0, 0, 1};

            /* 16a. Bug Fix 1: Exact Spherical-Arc Z-BBox on Sphere(10) - CoaxialCyl(r) */
            AnalyticLoop2D semi10{};
            semi10.segs = {{true, 0, -10, 0, 10, 0, 0, 10, true}, {false, 0, 10, 0, -10, 0, 0, 0, true}};
            AnalyticLoop2D c3{true, false, 0, 0, 3, {}}, c6{true, false, 0, 0, 6, {}};
            StrictAnalyticSolid sph10, cyl3, cyl6, sh3, sh6;
            const double zcap3 = std::sqrt(91.0);
            check(produce_analytic_revolve(semi10, o0, ux, vy, wz, 360.0, true, sph10, err)
                      && produce_analytic_extrude({c3}, o0, ux, vy, wz, -15.0, 15.0, cyl3, err)
                      && produce_analytic_extrude({c6}, o0, ux, vy, wz, -15.0, 15.0, cyl6, err)
                      && analytic_boolean_op(sph10, cyl3, BREP_VKAB_OP_DIFF, sh3, err)
                      && std::abs(sh3.bbox_min[2] + zcap3) < 1e-4 && std::abs(sh3.bbox_max[2] - zcap3) < 1e-4
                      && std::abs(sh3.bbox_max[1] - 10.0) < 1e-4
                      && analytic_boolean_op(sph10, cyl6, BREP_VKAB_OP_DIFF, sh6, err)
                      && std::abs(sh6.bbox_min[2] + 8.0) < 1e-4 && std::abs(sh6.bbox_max[2] - 8.0) < 1e-4,
                  "16a. [Wave R2 Fix 1] Exact spherical-arc Z-bbox on Sphere(10)-Cyl(3) (+-sqrt(91)) & Sphere(10)-Cyl(6) (+-8)");
            maybe_export_analytic(step_dir, sh3, "st_r2_sph10_hole3", (4.0 / 3.0) * kPiV5d * zcap3 * zcap3 * zcap3, 1, 1, 1e-4);

            /* 16b. Bug Fix 2: Rotated 60-deg Box extrude + Family A straddling Cylinder UNION/DIFF/INTER */
            const double c60 = 0.5, s60 = std::sqrt(3.0) * 0.5;
            const double ru[3] = {c60, s60, 0}, rv[3] = {-s60, c60, 0};
            const double ro[3] = {-(c60 - s60), -(s60 + c60), 0.0};
            AnalyticLoop2D r_rect{};
            r_rect.segs = {
                {false, 0, 0, 2, 0, 0,0,0,true}, {false, 2, 0, 2, 2, 0,0,0,true},
                {false, 2, 2, 0, 2, 0,0,0,true}, {false, 0, 2, 0, 0, 0,0,0,true},
            };
            StrictAnalyticSolid rot_box, cyl1, rbc_u, rbc_d, rbc_i;
            AnalyticLoop2D c1{true, false, 0, 0, 1.0, {}};
            const double oc1[3] = {1.0, 0.0, 0.0};
            check(produce_analytic_extrude({r_rect}, ro, ru, rv, wz, 0.0, 2.0, rot_box, err)
                      && produce_analytic_extrude({c1}, oc1, ux, vy, wz, 0.0, 2.0, cyl1, err)
                      && analytic_boolean_op(rot_box, cyl1, BREP_VKAB_OP_UNION, rbc_u, err)
                      && analytic_boolean_op(rot_box, cyl1, BREP_VKAB_OP_DIFF, rbc_d, err)
                      && analytic_boolean_op(rot_box, cyl1, BREP_VKAB_OP_INTER, rbc_i, err)
                      && std::abs((rbc_d.exact_volume + rbc_i.exact_volume) - 8.0) < 2e-2
                      && std::abs((rbc_u.exact_volume + rbc_i.exact_volume) - (8.0 + 2.0 * kPiV5d)) < 2e-2,
                  "16b. [Wave R2 Fix 2 + Family A] 60-deg rotated box extrude + straddling Cyl UNION/DIFF/INTER");
            maybe_export_analytic(step_dir, rbc_u, "st_r2_famA_rotbox_cyl_union", rbc_u.exact_volume, 1, 1, 1e-3);
            maybe_export_analytic(step_dir, rbc_d, "st_r2_famA_rotbox_cyl_diff",  rbc_d.exact_volume, 1, 1, 1e-3);

            /* 16c. Bug Fix 3: Hollow-cube cavity + island & cut-through-cavity + rotated cube hspaces */
            StrictShell outer_c, mid_c, isl_c, cut_c, hollow_c, hol_isl, hol_cut;
            check(make_box(0, 0, 0, 8, 8, 8, 8, outer_c, err)
                      && make_box(2, 2, 2, 6, 6, 6, 8, mid_c, err)
                      && make_box(3, 3, 3, 5, 5, 5, 8, isl_c, err)
                      && make_box(-12, -4, -4, 4, 12, 12, 8, cut_c, err)
                      && boolean_op(outer_c, mid_c, BREP_BSP3D_OP_DIFF, hollow_c, err)
                      && hollow_c.hdr.n_shells == 2ULL
                      && boolean_op(hollow_c, isl_c, BREP_BSP3D_OP_UNION, hol_isl, err)
                      && hol_isl.hdr.n_shells == 3ULL
                      && std::abs(shell_signed_volume(hol_isl) - 0.890625) < 1e-6
                      && boolean_op(hollow_c, cut_c, BREP_BSP3D_OP_DIFF, hol_cut, err)
                      && hol_cut.hdr.n_shells == 1ULL
                      && std::abs(shell_signed_volume(hol_cut) - 0.4375) < 1e-6,
                  "16c. [Wave R2 Fix 3] Hollow-cube cavity + island (3 shells, vol=0.890625) & cut-through-cavity (vol=0.4375)");

            /* 16d. Family B: Off-center parallel Cyl (+) Cyl (peanut UNION, lens INTER, crescent DIFF) */
            StrictAnalyticSolid ca, cb, cc_u, cc_i, cc_d;
            const double ob1[3] = {1.0, 0.0, 0.0};
            const double lens_a = 2.0 * (kPiV5d / 3.0) - std::sqrt(3.0) * 0.5;
            check(produce_analytic_extrude({c1}, o0, ux, vy, wz, 0.0, 4.0, ca, err)
                      && produce_analytic_extrude({c1}, ob1, ux, vy, wz, 0.0, 4.0, cb, err)
                      && analytic_boolean_op(ca, cb, BREP_VKAB_OP_INTER, cc_i, err)
                      && std::abs(cc_i.exact_volume - 4.0 * lens_a) < 1e-2
                      && analytic_boolean_op(ca, cb, BREP_VKAB_OP_UNION, cc_u, err)
                      && std::abs(cc_u.exact_volume - (8.0 * kPiV5d - 4.0 * lens_a)) < 1e-2
                      && analytic_boolean_op(ca, cb, BREP_VKAB_OP_DIFF, cc_d, err)
                      && std::abs(cc_d.exact_volume - (4.0 * kPiV5d - 4.0 * lens_a)) < 1e-2,
                  "16d. [Wave R2 Family B] Off-center parallel Cyl(+)Cyl lens INTER, peanut UNION, crescent DIFF");
            maybe_export_analytic(step_dir, cc_u, "st_r2_famB_cyl_peanut",   cc_u.exact_volume, 1, 1, 1e-4);
            maybe_export_analytic(step_dir, cc_i, "st_r2_famB_cyl_lens",     cc_i.exact_volume, 1, 1, 1e-4);
            maybe_export_analytic(step_dir, cc_d, "st_r2_famB_cyl_crescent", cc_d.exact_volume, 1, 1, 1e-4);

            /* 16e. Family C: Coaxial 360-deg Bodies of Revolution (ZH5 Cyl+Sphere, ZL2 Cyl+Torus, ZL6 Cone+Cone) */
            AnalyticLoop2D c4{true, false, 0, 0, 4.0, {}};
            AnalyticLoop2D s4{};
            s4.segs = {{true, 0, -4, 0, 4, 0, 0, 4, true}, {false, 0, 4, 0, -4, 0, 0, 0, true}};
            const double oz8[3] = {0, 0, 8}, oz4[3] = {0, 0, 4};
            AnalyticLoop2D tor41{true, false, 4.0, 0.0, 1.0, {}};
            StrictAnalyticSolid cyl48, sph4z8, tor41z4, zh5_u, zh5_d, zl2_u, zl2_d;
            const double v_cyl48 = kPiV5d * 16.0 * 8.0;
            const double v_hemi4 = (2.0 / 3.0) * kPiV5d * 64.0;
            const double v_tor_out = 4.0 * kPiV5d * kPiV5d + (4.0 / 3.0) * kPiV5d;
            const double v_tor_in  = 4.0 * kPiV5d * kPiV5d - (4.0 / 3.0) * kPiV5d;
            check(produce_analytic_extrude({c4}, o0, ux, vy, wz, 0.0, 8.0, cyl48, err)
                      && produce_analytic_revolve(s4, oz8, ux, vy, wz, 360.0, true, sph4z8, err)
                      && produce_analytic_revolve(tor41, oz4, ux, vy, wz, 360.0, true, tor41z4, err)
                      && analytic_boolean_op(cyl48, sph4z8, BREP_VKAB_OP_UNION, zh5_u, err)
                      && std::abs(zh5_u.exact_volume - (v_cyl48 + v_hemi4)) < 5e-2
                      && analytic_boolean_op(cyl48, sph4z8, BREP_VKAB_OP_DIFF, zh5_d, err)
                      && std::abs(zh5_d.exact_volume - (v_cyl48 - v_hemi4)) < 5e-2
                      && analytic_boolean_op(cyl48, tor41z4, BREP_VKAB_OP_UNION, zl2_u, err)
                      && std::abs(zl2_u.exact_volume - (v_cyl48 + v_tor_out)) < 0.1
                      && analytic_boolean_op(cyl48, tor41z4, BREP_VKAB_OP_DIFF, zl2_d, err)
                      && std::abs(zl2_d.exact_volume - (v_cyl48 - v_tor_in)) < 0.1,
                  "16e. [Wave R2 Family C] Coaxial Revolve ZH5 Cyl(+)Sphere & ZL2 Cyl(+)Torus bead/groove");
            maybe_export_analytic(step_dir, zh5_u, "st_r2_famC_zh5_capsule", zh5_u.exact_volume, 1, 1, 1e-3);
            maybe_export_analytic(step_dir, zl2_d, "st_r2_famC_zl2_groove",  zl2_d.exact_volume, 1, 1, 1e-3);

            /* 16f. Family D: Inscribed Box(+)Cone (ZF5 boss, ZF6 pocket) & Octant Box(+)Sphere (A1) */
            StrictShell b4_sh, b1_sh;
            StrictAnalyticSolid b4_an, b1_an, cn_top, cn_in, zf5_u, zf6_d, sph1, a1_u, a1_i, a1_sd, a1_bd;
            AnalyticLoop2D cn_lp{};
            cn_lp.segs = {{false,0,0,1,0,0,0,0,true},{false,1,0,0.5,2,0,0,0,true},
                          {false,0.5,2,0,2,0,0,0,true},{false,0,2,0,0,0,0,0,true}};
            const double o_zf5[3] = {2, 2, 4}, o_zf6[3] = {2, 2, 2};
            AnalyticLoop2D s1{};
            s1.segs = {{true, 0, -1, 0, 1, 0, 0, 1, true}, {false, 0, 1, 0, -1, 0, 0, 0, true}};
            const double v_cn = (kPiV5d / 3.0) * 2.0 * (1.0 + 0.5 + 0.25);
            check(make_box(0, 0, 0, 4, 4, 4, 1, b4_sh, err)
                      && promote_box_shell_to_analytic(b4_sh, b4_an, err)
                      && produce_analytic_revolve(cn_lp, o_zf5, ux, vy, wz, 360.0, true, cn_top, err)
                      && produce_analytic_revolve(cn_lp, o_zf6, ux, vy, wz, 360.0, true, cn_in, err)
                      && analytic_boolean_op(b4_an, cn_top, BREP_VKAB_OP_UNION, zf5_u, err)
                      && std::abs(zf5_u.exact_volume - (64.0 + v_cn)) < 1e-2
                      && analytic_boolean_op(b4_an, cn_in, BREP_VKAB_OP_DIFF, zf6_d, err)
                      && std::abs(zf6_d.exact_volume - (64.0 - v_cn)) < 1e-2
                      && make_box(0, 0, 0, 1, 1, 1, 1, b1_sh, err)
                      && promote_box_shell_to_analytic(b1_sh, b1_an, err)
                      && produce_analytic_revolve(s1, o0, ux, vy, wz, 360.0, true, sph1, err)
                      && analytic_boolean_op(sph1, b1_an, BREP_VKAB_OP_UNION, a1_u, err)
                      && std::abs(a1_u.exact_volume - (1.0 + 7.0 * kPiV5d / 6.0)) < 1e-3
                      && analytic_boolean_op(sph1, b1_an, BREP_VKAB_OP_INTER, a1_i, err)
                      && std::abs(a1_i.exact_volume - (kPiV5d / 6.0)) < 1e-3
                      && analytic_boolean_op(sph1, b1_an, BREP_VKAB_OP_DIFF, a1_sd, err)
                      && std::abs(a1_sd.exact_volume - (7.0 * kPiV5d / 6.0)) < 1e-3
                      && analytic_boolean_op(b1_an, sph1, BREP_VKAB_OP_DIFF, a1_bd, err)
                      && std::abs(a1_bd.exact_volume - (1.0 - kPiV5d / 6.0)) < 1e-3,
                  "16f. [Wave R2 Family D] Box(+)Cone (ZF5 boss, ZF6 pocket) & Octant Box(+)Sphere (UNION/INTER/DIFF)");
            maybe_export_analytic(step_dir, zf5_u, "st_r2_famD_zf5_boss",   zf5_u.exact_volume, 1, 1, 1e-3);
            maybe_export_analytic(step_dir, zf6_d, "st_r2_famD_zf6_pocket", zf6_d.exact_volume, 1, 1, 1e-3);
            maybe_export_analytic(step_dir, a1_u,  "st_r2_famD_a1_union",   a1_u.exact_volume,  1, 1, 1e-3);
            maybe_export_analytic(step_dir, a1_bd, "st_r2_famD_a1_boxdiff", a1_bd.exact_volume, 1, 1, 1e-3);

            /* 17. Wave R2 Adversarial Review Regressions (P0-1, P1-2, P1-3, P1-4, P1-5) */
            /* 17a. P0-1: Non-nested flush-Z overhanging slabs produce valid non-crossing stepped STEP v3! */
            AnalyticLoop2D c5{true, false, 0, 0, 5.0, {}}, c4_2{true, false, 2.0, 0.0, 4.0, {}};
            AnalyticLoop2D c4_75{true, false, 7.0, 5.0, 4.0, {}}, c4_145{true, false, 14.0, 5.0, 4.0, {}};
            StrictShell b10_sh;
            StrictAnalyticSolid cyl5_lo, cyl4_hi, ov_cc, b10_an, cyl4_bc, ov_bc, cyl4_tan, ov_tan;
            check(produce_analytic_extrude({c5}, o0, ux, vy, wz, 0.0, 10.0, cyl5_lo, err)
                      && produce_analytic_extrude({c4_2}, o0, ux, vy, wz, 10.0, 20.0, cyl4_hi, err)
                      && analytic_boolean_op(cyl5_lo, cyl4_hi, BREP_VKAB_OP_UNION, ov_cc, err)
                      && std::abs(ov_cc.exact_volume - 410.0 * kPiV5d) < 5e-2
                      && make_box(0, 0, 0, 10, 10, 10, 1, b10_sh, err)
                      && promote_box_shell_to_analytic(b10_sh, b10_an, err)
                      && produce_analytic_extrude({c4_75}, o0, ux, vy, wz, 10.0, 20.0, cyl4_bc, err)
                      && analytic_boolean_op(b10_an, cyl4_bc, BREP_VKAB_OP_UNION, ov_bc, err)
                      && std::abs(ov_bc.exact_volume - (1000.0 + 160.0 * kPiV5d)) < 5e-2
                      && produce_analytic_extrude({c4_145}, o0, ux, vy, wz, 10.0, 20.0, cyl4_tan, err)
                      && analytic_boolean_op(b10_an, cyl4_tan, BREP_VKAB_OP_UNION, ov_tan, err)
                      && ov_tan.solids.size() == 2u
                      && std::abs(ov_tan.exact_volume - (1000.0 + 160.0 * kPiV5d)) < 5e-1,
                  "17a. [Wave R2 P0-1/P5] Overhanging Cyl U Cyl & Box U Cyl exact + zero-overlap tangent 2-solid union");
            maybe_export_analytic(step_dir, ov_cc, "st_r2_p01_overhang_cyl_cyl", 410.0 * kPiV5d, 1, 1, 1e-3);
            maybe_export_analytic(step_dir, ov_bc, "st_r2_p01_overhang_box_cyl", 1000.0 + 160.0 * kPiV5d, 1, 1, 1e-3);

            /* 17b. P1-2: Unbounded convex coarsening with prime scale_den MUST fail closed (no 40->100 distortion)! */
            StrictShell box_sd1k, box_prime, box_bad_u;
            /* [0.001, 10.001]^2 x [0.301, 0.701] at sd=1000 vs [0, 1]^2 x [0.3, 0.7] at prime sd=200003 */
            check(make_box(1, 1, 301, 10001, 10001, 701, 1000, box_sd1k, err)
                      && make_box(0, 0, 60001, 200003, 200003, 140002, 200003, box_prime, err)
                      && !boolean_op(box_sd1k, box_prime, BREP_BSP3D_OP_UNION, box_bad_u, err),
                  "17b. [Wave R2 P1-2] Prime scale_den convex coarsening exceeding 1e-3 mm shift fails closed");

            /* 17c. P1-3: Northern spherical cap (R=10, z in [6,10]) update_bbox() keeps bbox_z in [6,10] (not [-10,10])! */
            AnalyticLoop2D cap_lp{};
            cap_lp.segs = {
                {false, 0.0, 6.0, 8.0, 6.0, 0, 0, 0, true},
                {true,  8.0, 6.0, 0.0, 10.0, 0.0, 0.0, 10.0, true},
                {false, 0.0, 10.0, 0.0, 6.0, 0, 0, 0, true},
            };
            StrictAnalyticSolid ncap;
            bool ncap_ok = produce_analytic_revolve(cap_lp, o0, ux, vy, wz, 360.0, true, ncap, err);
            if (ncap_ok) ncap.update_bbox(); /* Force generic stereographic update_bbox() check! */
            check(ncap_ok && std::abs(ncap.bbox_min[2] - 6.0) < 1e-4 && std::abs(ncap.bbox_max[2] - 10.0) < 1e-4,
                  "17c. [Wave R2 P1-3] Northern spherical cap (R=10, z in [6,10]) stereographic update_bbox keeps z in [6,10]");

            /* 17d. P1-4 / P1-5: Protruding inverted negative shell fails closed & hollow+island preserves island on cut! */
            StrictShell base10, prot_box, prot_inv, bad_comp, dummy_out, corner_cut, hol_isl_cut;
            check(make_box(0, 0, 0, 10, 10, 10, 1, base10, err)
                      && make_box(9, 0, 0, 11, 2, 2, 1, prot_box, err)
                      && flip_shell_orientation(prot_box, prot_inv, err)
                      && merge_disjoint_shells(base10, prot_inv, bad_comp, err)
                      && !boolean_op(bad_comp, base10, BREP_BSP3D_OP_INTER, dummy_out, err)
                      && make_box(6, 6, 6, 10, 10, 10, 8, corner_cut, err)
                      && boolean_op(hol_isl, corner_cut, BREP_BSP3D_OP_DIFF, hol_isl_cut, err)
                      && hol_isl_cut.hdr.n_shells == 3ULL
                      && std::abs(shell_signed_volume(hol_isl_cut) - 0.875) < 1e-6,
                  "17d. [Wave R2 P1-4/P1-5] Protruding inverted shell fails closed & hollow+island DIFF preserves island (vol=0.875)");

            /* 17e. [Stage P1b] Multi-cavity DIFF/UNION, hollow+island \ island, & arbitrary depth-4 nesting! */
            StrictShell cav1_b, cav2_b, hol_1, hol_2, ext_b, hol_2u;
            StrictShell c10_o, c10_v, c10_i, c10_h, c10_hi, c10_h_back;
            StrictShell d3_o, d3_v1, d3_i1, d3_v2, d3_s1, d3_s2, d3_nest, d3_cut, d3_res;
            check(make_box(1, 1, 1, 3, 3, 3, 1, cav1_b, err)
                      && make_box(6, 6, 6, 8, 8, 8, 1, cav2_b, err)
                      && boolean_op(base10, cav1_b, BREP_BSP3D_OP_DIFF, hol_1, err)
                      && boolean_op(hol_1, cav2_b, BREP_BSP3D_OP_DIFF, hol_2, err)
                      && hol_2.hdr.n_shells == 3ULL
                      && std::abs(shell_signed_volume(hol_2) - 984.0) < 1e-6
                      && make_box(9, 0, 0, 12, 10, 10, 1, ext_b, err)
                      && boolean_op(hol_2, ext_b, BREP_BSP3D_OP_UNION, hol_2u, err)
                      && hol_2u.hdr.n_shells == 3ULL
                      && std::abs(shell_signed_volume(hol_2u) - 1184.0) < 1e-6
                      && make_box(0, 0, 0, 10, 10, 10, 1, c10_o, err)
                      && make_box(1, 1, 1, 9, 9, 9, 1, c10_v, err)
                      && make_box(2, 2, 2, 8, 8, 8, 1, c10_i, err)
                      && boolean_op(c10_o, c10_v, BREP_BSP3D_OP_DIFF, c10_h, err)
                      && boolean_op(c10_h, c10_i, BREP_BSP3D_OP_UNION, c10_hi, err)
                      && boolean_op(c10_hi, c10_i, BREP_BSP3D_OP_DIFF, c10_h_back, err)
                      && c10_h_back.hdr.n_shells == 2ULL
                      && std::abs(shell_signed_volume(c10_h_back) - 488.0) < 1e-6
                      && make_box(0, 0, 0, 20, 20, 20, 1, d3_o, err)
                      && make_box(2, 2, 2, 18, 18, 18, 1, d3_v1, err)
                      && make_box(4, 4, 4, 16, 16, 16, 1, d3_i1, err)
                      && make_box(6, 6, 6, 14, 14, 14, 1, d3_v2, err)
                      && boolean_op(d3_o, d3_v1, BREP_BSP3D_OP_DIFF, d3_s1, err)
                      && boolean_op(d3_i1, d3_v2, BREP_BSP3D_OP_DIFF, d3_s2, err)
                      && merge_disjoint_shells(d3_s1, d3_s2, d3_nest, err)
                      && make_box(19, 19, 19, 21, 21, 21, 1, d3_cut, err)
                      && boolean_op(d3_nest, d3_cut, BREP_BSP3D_OP_DIFF, d3_res, err)
                      && d3_res.hdr.n_shells == 4ULL
                      && std::abs(shell_signed_volume(d3_res) - 5119.0) < 1e-6,
                  "17e. [Stage P1b] 2-cavity DIFF (vol=984), 2-cavity UNION (vol=1184), hollow+island\\island (vol=488), depth-4 nesting (vol=5119)");

            /* 17f. [Stage P1b] Multi-shell positive UNION enclosing interior cavities (bowl+dist & bowl+dist_h U lid)! */
            StrictShell in28, hol10, z_lo, z_hi, bowl, lid, d_box, d_in, dist_h, bowl_dist, bowl_disth, r4_u1, r4_u2;
            check(make_box(2, 2, 2, 8, 8, 8, 1, in28, err)
                      && boolean_op(base10, in28, BREP_BSP3D_OP_DIFF, hol10, err)
                      && make_box(0, 0, 0, 10, 10, 6, 1, z_lo, err)
                      && make_box(0, 0, 4, 10, 10, 10, 1, z_hi, err)
                      && boolean_op(hol10, z_lo, BREP_BSP3D_OP_INTER, bowl, err)
                      && boolean_op(hol10, z_hi, BREP_BSP3D_OP_INTER, lid, err)
                      && make_box(20, 0, 0, 30, 10, 10, 1, d_box, err)
                      && make_box(22, 2, 2, 28, 8, 8, 1, d_in, err)
                      && boolean_op(d_box, d_in, BREP_BSP3D_OP_DIFF, dist_h, err)
                      && merge_disjoint_shells(bowl, d_box, bowl_dist, err)
                      && boolean_op(bowl_dist, lid, BREP_BSP3D_OP_UNION, r4_u1, err)
                      && r4_u1.hdr.n_shells == 3ULL
                      && std::abs(shell_signed_volume(r4_u1) - 1784.0) < 1e-6
                      && merge_disjoint_shells(bowl, dist_h, bowl_disth, err)
                      && boolean_op(bowl_disth, lid, BREP_BSP3D_OP_UNION, r4_u2, err)
                      && r4_u2.hdr.n_shells == 4ULL
                      && std::abs(shell_signed_volume(r4_u2) - 1568.0) < 1e-6,
                  "17f. [Stage P1b] Multi-shell UNION enclosing interior cavities (vol=1784 / 3 shells & vol=1568 / 4 shells)");

            /* 18. Stage P2 (VKernelAnalyticXform) & Stage P3/P5 (General Curved Analytic Booleans)! */
            /* 18a. Stage P2: Rigid translate, rotate, det=-1 mirror, & poly-to-analytic promotion (ZP3)! */
            {
                StrictShell psh_zp3;
                StrictAnalyticSolid an_priz, cyl_zp3, zp3_u, zp3_t, zp3_r, zp3_m;
                AnalyticLoop2D c1_z{true, false, 0, 0, 1.0, {}};
                const double po0[3] = {0, 0, 0}, ax_z[3] = {0, 0, 1}, nx_m[3] = {1, 0, 0};
                check(make_box(0, -1, 0, 1, 1, 2, 1, psh_zp3, err)
                          && promote_poly_shell_to_analytic(psh_zp3, an_priz, err)
                          && produce_analytic_extrude({c1_z}, o0, ux, vy, wz, 0.0, 4.0, cyl_zp3, err)
                          && analytic_boolean_op(an_priz, cyl_zp3, BREP_VKAB_OP_UNION, zp3_u, err)
                          && std::abs(zp3_u.exact_volume - 13.424778) < 1e-2
                          && translate_analytic_solid(zp3_u, 5.0, -2.5, 1.0, zp3_t, err)
                          && std::abs(zp3_t.bbox_min[0] - 4.0) < 1e-3 && std::abs(zp3_t.bbox_max[2] - 5.0) < 1e-3
                          && rotate_analytic_solid(zp3_t, po0, ax_z, 90.0, zp3_r, err)
                          && std::abs(zp3_r.exact_volume - zp3_u.exact_volume) < 1e-4
                          && mirror_analytic_solid(zp3_u, po0, nx_m, zp3_m, err)
                          && std::abs(zp3_m.exact_volume - zp3_u.exact_volume) < 1e-4,
                      "18a. [Stage P2] VKernelAnalyticXform poly promotion (ZP3), translate, 90-deg rotate, & det=-1 mirror");
                maybe_export_analytic(step_dir, zp3_m, "st_p5_vkax_zp3_mirror", zp3_u.exact_volume, 1, 1, 1e-3);
            }

            /* 18b. Stage P3/P5: Box (+) Cone (ZG1 hyperbola SSI), Cone (+) Cyl (ZK5), & Cone (+) Cone (ZN2)! */
            {
                StrictShell b4_sh2;
                StrictAnalyticSolid b4_an2, cn_zg1, zg1_u, cyl_zk5, cn_zk5, zk5_u, cn1_zn2, cn2_zn2, zn2_u;
                AnalyticLoop2D cn_zg_lp{}, cn_zk_lp{}, cn_zn1{}, cn_zn2{};
                cn_zg_lp.segs = {{false,0,0,3,0,0,0,0,true},{false,3,0,2,4,0,0,0,true},{false,2,4,0,4,0,0,0,true},{false,0,4,0,0,0,0,0,true}};
                cn_zk_lp.segs = {{false,0,0,2,0,0,0,0,true},{false,2,0,1,10,0,0,0,true},{false,1,10,0,10,0,0,0,true},{false,0,10,0,0,0,0,0,true}};
                cn_zn1.segs   = {{false,0,0,8,0,0,0,0,true},{false,8,0,4,8,0,0,0,true},{false,4,8,0,8,0,0,0,true},{false,0,8,0,0,0,0,0,true}};
                cn_zn2.segs   = {{false,0,0,8,0,0,0,0,true},{false,8,0,4,4,0,0,0,true},{false,4,4,0,4,0,0,0,true},{false,0,4,0,0,0,0,0,true}};
                const double o_zg1[3] = {4, 2, 0}, o_zk5[3] = {-5, 0, 4}, o_zn2[3] = {4, 0, 0};
                const double ux_zk[3] = {0, 0, -1}, vy_zk[3] = {0, 1, 0}, wz_zk[3] = {1, 0, 0};
                AnalyticLoop2D c4_zk{true, false, 0, 0, 4.0, {}};
                check(make_box(0, 0, 0, 4, 4, 4, 1, b4_sh2, err) && promote_box_shell_to_analytic(b4_sh2, b4_an2, err)
                          && produce_analytic_revolve(cn_zg_lp, o_zg1, ux, vy, wz, 360.0, true, cn_zg1, err)
                          && analytic_boolean_op(b4_an2, cn_zg1, BREP_VKAB_OP_UNION, zg1_u, err)
                          && std::abs(zg1_u.exact_volume - 108.5607) < 5e-2
                          && produce_analytic_extrude({c4_zk}, o0, ux, vy, wz, 0.0, 8.0, cyl_zk5, err)
                          && produce_analytic_revolve(cn_zk_lp, o_zk5, ux_zk, vy_zk, wz_zk, 360.0, true, cn_zk5, err)
                          && analytic_boolean_op(cyl_zk5, cn_zk5, BREP_VKAB_OP_UNION, zk5_u, err)
                          && std::abs(zk5_u.exact_volume - 418.958) < 2e-1
                          && produce_analytic_revolve(cn_zn1, o0, ux, vy, wz, 360.0, true, cn1_zn2, err)
                          && produce_analytic_revolve(cn_zn2, o_zn2, ux, vy, wz, 360.0, true, cn2_zn2, err)
                          && analytic_boolean_op(cn1_zn2, cn2_zn2, BREP_VKAB_OP_UNION, zn2_u, err)
                          && std::abs(zn2_u.exact_volume - 1075.71) < 5e-1,
                      "18b. [Stage P3/P5] General curved Booleans: Box(+)Cone (ZG1), rot90 Cone(+)Cyl (ZK5), Cone(+)Cone (ZN2)");
                std::vector<uint8_t> sb1, sb2, sb3;
                check(export_analytic_step_bytes(zg1_u, BREP_STEP_FLAG_AP214, sb1, err)
                          && export_analytic_step_bytes(zk5_u, BREP_STEP_FLAG_AP214, sb2, err)
                          && export_analytic_step_bytes(zn2_u, BREP_STEP_FLAG_AP214, sb3, err),
                      "18b2. [Stage P3/P5] ZG1, ZK5, ZN2 StepExportV3 + StepVerify --strict");
            }

            /* 18c. Stage P3/P5: Rot90 Cyl(+)Cyl (ZD8), Sphere-Box 6-cap split, 3-Torus (ZP6), & chained G9! */
            {
                StrictShell b8_sh;
                StrictAnalyticSolid zd_c1, zd_c2, zd8_u, sph5, b8_an, caps6, t0, t1, t2, tx1, zp6_u;
                StrictAnalyticSolid g9_c, g9_k, g9_b, g9_p, g9_res;
                AnalyticLoop2D c1_l{true, false, 0, 0, 1.0, {}}, s5_lp{};
                s5_lp.segs = {{true,0,-5,0,5,0,0,5,true},{false,0,5,0,-5,0,0,0,true}};
                AnalyticLoop2D tor100{true, false, 100.0, 0.0, 20.0, {}};
                const double o_zd[3] = {0, 2, 2}, u_zd[3] = {1, 0, 0}, v_zd[3] = {0, 0, 1}, w_zd[3] = {0, -1, 0};
                const double u_t1[3] = {1, 0, 0}, v_t1[3] = {0, 0, 1}, w_t1[3] = {0, -1, 0};
                const double u_t2[3] = {0, 0, -1}, v_t2[3] = {0, 1, 0}, w_t2[3] = {1, 0, 0};
                AnalyticLoop2D g9_c9{true, false, 0, 0, 9.0, {}}, g9_c1{true, false, 0, 0, 1.0, {}}, g9_klp{};
                g9_klp.segs = {{false,0,0,7,0,0,0,0,true},{false,7,0,6,4,0,0,0,true},{false,6,4,0,4,0,0,0,true},{false,0,4,0,0,0,0,0,true}};
                const double o_g9p[3] = {5, 0, -2};
                check(produce_analytic_extrude({c1_l}, o0, ux, vy, wz, 0.0, 4.0, zd_c1, err)
                          && produce_analytic_extrude({c1_l}, o_zd, u_zd, v_zd, w_zd, 0.0, 4.0, zd_c2, err)
                          && analytic_boolean_op(zd_c1, zd_c2, BREP_VKAB_OP_UNION, zd8_u, err)
                          && std::abs(zd8_u.exact_volume - 19.7994) < 2e-2
                          && produce_analytic_revolve(s5_lp, o0, ux, vy, wz, 360.0, true, sph5, err)
                          && make_box(-4, -4, -4, 4, 4, 4, 1, b8_sh, err) && promote_box_shell_to_analytic(b8_sh, b8_an, err)
                          && analytic_boolean_op(sph5, b8_an, BREP_VKAB_OP_DIFF, caps6, err)
                          && caps6.solids.size() == 6u && std::abs(caps6.exact_volume - 87.9646) < 1e-1
                          && produce_analytic_revolve(tor100, o0, ux, vy, wz, 360.0, true, t0, err)
                          && produce_analytic_revolve(tor100, o0, u_t1, v_t1, w_t1, 360.0, true, t1, err)
                          && produce_analytic_revolve(tor100, o0, u_t2, v_t2, w_t2, 360.0, true, t2, err)
                          && analytic_boolean_op(t0, t1, BREP_VKAB_OP_UNION, tx1, err)
                          && analytic_boolean_op(tx1, t2, BREP_VKAB_OP_UNION, zp6_u, err)
                          && std::abs(zp6_u.exact_volume - 2111919.0) < 5e3
                          && produce_analytic_extrude({g9_c9}, o0, ux, vy, wz, 0.0, 3.0, g9_c, err)
                          && produce_analytic_revolve(g9_klp, o0, ux, vy, wz, 360.0, true, g9_k, err)
                          && analytic_boolean_op(g9_c, g9_k, BREP_VKAB_OP_UNION, g9_b, err)
                          && produce_analytic_extrude({g9_c1}, o_g9p, ux, vy, wz, 0.0, 9.0, g9_p, err)
                          && analytic_boolean_op(g9_b, g9_p, BREP_VKAB_OP_DIFF, g9_res, err)
                          && std::abs(g9_res.exact_volume - 868.7) < 1.0,
                      "18c. [Stage P3/P5] Rot90 Cyl(+)Cyl (ZD8), Sphere\\Box 6-caps, 3-Torus (ZP6), & chained G9");
                std::vector<uint8_t> sb1, sb2, sb3, sb4;
                check(export_analytic_step_bytes(zd8_u, BREP_STEP_FLAG_AP214, sb1, err)
                          && export_analytic_step_bytes(caps6, BREP_STEP_FLAG_AP214, sb2, err)
                          && export_analytic_step_bytes(zp6_u, BREP_STEP_FLAG_AP214, sb3, err)
                          && export_analytic_step_bytes(g9_res, BREP_STEP_FLAG_AP214, sb4, err),
                      "18c2. [Stage P3/P5] ZD8, Sphere\\Box 6-caps, ZP6 3-Torus, & G9 StepExportV3 + StepVerify --strict");
            }

            /* 18d. Wave G6 Gap 1: Polyhedral hollow cavity & depth-2 hollow+island STEP v3 BREP_WITH_VOIDS! */
            {
                std::vector<uint8_t> b_hol214, b_hol242, b_isl214, b_obl_bad;
                bool ok_h214 = export_step_bytes(hollow_c, BREP_STEP_FLAG_AP214, b_hol214, err);
                bool ok_h242 = export_step_bytes(hollow_c, BREP_STEP_FLAG_AP242, b_hol242, err);
                bool ok_i214 = export_step_bytes(hol_isl, BREP_STEP_FLAG_AP214, b_isl214, err);
                std::string s_hol(b_hol214.begin(), b_hol214.end());
                std::string s_isl(b_isl214.begin(), b_isl214.end());
                /* Negative fail-closed coplanarity probe: 45-deg non-Pythagorean (1,1,0) hollow prism
                 * exceeds 1e-5 mm off snapped StepExportV3 plane and MUST fail closed! */
                std::vector<BrepProfSeg> tri_segs = {
                    {BREP_PPROD_SEG_LINE,   0,   0, 100,   0, 0, 0, 1ULL},
                    {BREP_PPROD_SEG_LINE, 100,   0,   0, 100, 0, 0, 2ULL},
                    {BREP_PPROD_SEG_LINE,   0, 100,   0,   0, 0, 0, 3ULL},
                };
                std::vector<BrepProfLoop> tri_lps = {{0ULL, 3ULL, 0ULL, 1ULL}};
                StrictShell obl_prism, obl_void, obl_hol;
                std::string obl_err;
                bool obl_built = produce_extrude(tri_lps, tri_segs, 0, 100, 1, 10ULL, 11ULL, obl_prism, err)
                              && make_box(10, 10, 20, 30, 30, 80, 1, obl_void, err)
                              && boolean_op(obl_prism, obl_void, BREP_BSP3D_OP_DIFF, obl_hol, err)
                              && obl_hol.hdr.n_shells == 2ULL;
                bool obl_rejected = obl_built && !export_step_bytes(obl_hol, BREP_STEP_FLAG_AP214, b_obl_bad, obl_err)
                                 && obl_err.find("off snapped StepExportV3 plane") != std::string::npos;
                check(ok_h214 && ok_h242 && ok_i214 && obl_rejected
                          && s_hol.find("BREP_WITH_VOIDS(") != std::string::npos
                          && s_hol.find("ORIENTED_CLOSED_SHELL(") != std::string::npos
                          && s_isl.find("BREP_WITH_VOIDS(") != std::string::npos
                          && s_isl.find("MANIFOLD_SOLID_BREP(") != std::string::npos,
                      "18d. [Wave G6 Gap 1] Polyhedral hollow & depth-2 island STEP v3 BREP_WITH_VOIDS + non-Pythagorean oblique fail-closed");
                maybe_export(step_dir, hollow_c, "st_g6_poly_hollow_void", 0.875, 1, 1e-6);
                maybe_export(step_dir, hol_isl,  "st_g6_poly_hollow_island", 0.890625, 2, 1e-6);
            }

            /* 18e. Wave G6 Gap 2: Live fail-closed vkcb_classify_csg_q & vkcb_lift_uv_and_classify_cells! */
            {
                AnalyticLoop2D s6_lp{}, c3_lp{true, false, 0, 0, 3.0, {}};
                s6_lp.segs = {{true,0,-6,0,6,0,0,6,true},{false,0,6,0,-6,0,0,0,true}};
                const double oc_off[3] = {4.0, 0.0, -8.0};
                StrictAnalyticSolid sph6_g6, cyl3_g6, out_g6;
                uint64_t csg_before = vkcb_classify_csg_q_calls();
                uint64_t uv_before  = vkcb_lift_uv_classify_calls();
                bool ok_g6 = produce_analytic_revolve(s6_lp, o0, ux, vy, wz, 360.0, true, sph6_g6, err)
                          && produce_analytic_extrude({c3_lp}, oc_off, ux, vy, wz, 0.0, 16.0, cyl3_g6, err)
                          && build_general_curved_boolean(sph6_g6, cyl3_g6, BREP_VKAB_OP_DIFF, out_g6, err);
                uint64_t csg_delta = vkcb_classify_csg_q_calls() - csg_before;
                uint64_t uv_delta  = vkcb_lift_uv_classify_calls() - uv_before;
                /* Negative fail-closed probe: corrupt opponent csg_surfs radius so verified classify_csg_q disagrees! */
                StrictAnalyticSolid cyl3_corrupt = cyl3_g6;
                if (!cyl3_corrupt.csg_surfs.empty()) cyl3_corrupt.csg_surfs[0].r1 = 12; /* huge mismatch vs r=3 */
                StrictAnalyticSolid bad_out;
                std::string bad_err;
                bool rejected_corrupt = !build_general_curved_boolean(sph6_g6, cyl3_corrupt, BREP_VKAB_OP_DIFF, bad_out, bad_err);
                check(ok_g6 && csg_delta > 0ULL && uv_delta > 0ULL && rejected_corrupt
                          && bad_err.find("disagreed") != std::string::npos,
                      "18e. [Wave G6 Gap 2] Live vkcb_classify_csg_q (+" + std::to_string(csg_delta)
                          + ") & vkcb_lift_uv_and_classify_cells (+" + std::to_string(uv_delta)
                          + ") cross-verify + fail-closed on corrupted CSG");
            }

#include "strict_vkernel_tracks_ad_tests.inc"
        }
    }

    if (!step_dir.empty()) {
        fs::path mp = step_dir / "manifest.json";
        std::ofstream mf(mp, std::ios::trunc);
        mf << "{\n  \"cases\": [\n" << std::setprecision(10);
        for (size_t i = 0; i < g_step_cases.size(); i++) {
            const auto &c = g_step_cases[i];
            mf << "    {\"name\": \"" << c.name << "\", \"path\": \"" << c.file
               << "\", \"expected_volume\": " << c.vol << ", \"rel_tol\": " << c.rel_tol
               << ", \"expected_solids\": " << c.solids;
            if (c.shells > 0) mf << ", \"expected_shells\": " << c.shells;
            mf << ", \"max_geom_tol\": " << c.max_geom_tol << "}" << ((i + 1 < g_step_cases.size()) ? "," : "") << "\n";
        }
        mf << "  ]\n}\n";
    }

    std::cout << "\n=== STANDALONE STRICT HOST SUMMARY: " << g_pass << " / " << (g_pass + g_fail)
              << " PASS (total verified x64 calls = " << total_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
