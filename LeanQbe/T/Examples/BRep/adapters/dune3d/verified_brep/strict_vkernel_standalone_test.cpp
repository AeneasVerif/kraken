/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Standalone Stage V1b/V5c Strict Verified-Only Host Test Suite (`make strict_test`):
 * Tests `vkernel_strict_host.hpp` + `vkernel_strict_v5c_host.hpp` directly under
 * `-Wall -Wextra -Werror` and ASan+UBSan+LSan linked EXCLUSIVELY against the 12
 * verified B-Rep SysV x86-64 `.o` images (ZERO OpenCASCADE, ZERO `brep_exact_core.c`,
 * ZERO `brep_hlr.c`, ZERO `brep_minkowski.c`, ZERO `brep_freeform.c`, ZERO GTK4/Dune 3D!).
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

struct StepCase { std::string name, file; double vol; int solids; double max_geom_tol = 1e-7; };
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
    g_step_cases.push_back({name, p.filename().string(), vol, solids, max_geom_tol});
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
            g_step_cases.push_back({"st_v5c_fillet1", pf1.filename().string(), 1669.699111843, 1, 1e-7});
            g_step_cases.push_back({"st_v5c_fillet8edge", pf4.filename().string(), 1599.516202011, 1, 1e-7});
            g_step_cases.push_back({"st_v5c_fillet12_inward", pfr.filename().string(), 1567.103216383, 1, 1e-7});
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

    if (!step_dir.empty()) {
        fs::path mp = step_dir / "manifest.json";
        std::ofstream mf(mp, std::ios::trunc);
        mf << "{\n  \"cases\": [\n" << std::setprecision(10);
        for (size_t i = 0; i < g_step_cases.size(); i++) {
            const auto &c = g_step_cases[i];
            mf << "    {\"name\": \"" << c.name << "\", \"path\": \"" << c.file
               << "\", \"expected_volume\": " << c.vol << ", \"rel_tol\": 1e-5, \"expected_solids\": "
               << c.solids << ", \"max_geom_tol\": " << c.max_geom_tol << "}" << ((i + 1 < g_step_cases.size()) ? "," : "") << "\n";
        }
        mf << "  ]\n}\n";
    }

    std::cout << "\n=== STANDALONE STRICT HOST SUMMARY: " << g_pass << " / " << (g_pass + g_fail)
              << " PASS (total verified x64 calls = " << total_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
