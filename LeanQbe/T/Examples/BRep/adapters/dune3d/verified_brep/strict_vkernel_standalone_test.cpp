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
#include <iostream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace dune3d::vkstrict;

namespace {
int g_pass = 0, g_fail = 0;

void check(bool cond, const std::string &msg)
{
    if (cond) {
        g_pass++;
        std::cout << "  [PASS] " << msg << "\n";
    } else {
        g_fail++;
        std::cerr << "  [FAIL] " << msg << "\n";
    }
}

bool make_box(int64_t x0, int64_t y0, int64_t z0, int64_t x1, int64_t y1, int64_t z1,
              int64_t sd, StrictShell &out, std::string &err)
{
    std::vector<BrepProfSeg> segs = {
        {BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL},
        {BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL},
        {BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL},
        {BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL},
    };
    std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}};
    return produce_extrude(lps, segs, z0, z1, sd, 10ULL, 11ULL, out, err);
}
} // namespace

int main(int argc, char **argv)
{
    fs::path step_dir = (argc > 2 && std::string(argv[1]) == "--step-dir") ? fs::path(argv[2]) : fs::path();
    if (!step_dir.empty())
        fs::create_directories(step_dir);

    reset_x64_calls();
    std::string err;

    /* 1. NativeBRepDcel2D + Earclip2D */
    check(validate_loop_dcel2d(4ULL) && validate_loop_dcel2d(8ULL) && !validate_loop_dcel2d(2ULL),
          "1. NativeBRepDcel2D loop validation (positive + fail-closed n=2)");

    /* 2. Multi-loop holed prism extrude + STEP AP214 & AP242 */
    StrictShell holed;
    {
        std::vector<BrepProfSeg> segs = {
            {BREP_PPROD_SEG_LINE, 0, 0, 10, 0, 0, 0, 1ULL},
            {BREP_PPROD_SEG_LINE, 10, 0, 10, 10, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, 10, 10, 0, 10, 0, 0, 3ULL},
            {BREP_PPROD_SEG_LINE, 0, 10, 0, 0, 0, 0, 4ULL},
            {BREP_PPROD_SEG_LINE, 3, 3, 3, 7, 0, 0, 5ULL},
            {BREP_PPROD_SEG_LINE, 3, 7, 7, 7, 0, 0, 6ULL},
            {BREP_PPROD_SEG_LINE, 7, 7, 7, 3, 0, 0, 7ULL},
            {BREP_PPROD_SEG_LINE, 7, 3, 3, 3, 0, 0, 8ULL},
        };
        std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}, {4ULL, 4ULL, 1ULL, 2ULL}};
        bool ok = produce_extrude(lps, segs, 0, 10, 1, 100ULL, 101ULL, holed, err);
        check(ok && std::abs(shell_signed_volume(holed) - 840.0) < 1e-9,
              "2. Multi-loop holed prism extrude exact vol=840");
        std::vector<uint8_t> ap214, ap242;
        check(export_step_bytes(holed, BREP_STEP_FLAG_AP214, ap214, err)
                  && export_step_bytes(holed, BREP_STEP_FLAG_AP242, ap242, err),
              "2b. Holed prism STEP AP214 + AP242 verified by NativeBRepStepVerify --strict");
        if (!step_dir.empty())
            check(export_step_file(holed, step_dir / "st_holed.step", BREP_STEP_FLAG_AP214, err),
                  "2c. Holed prism atomic STEP file written");
    }

    /* 3. Polygonal Revolve (360-deg washer & 90-deg wedge) */
    {
        std::vector<BrepProfSeg> wash = {
            {BREP_PPROD_SEG_LINE, 10, 0, 20, 0, 0, 0, 1ULL},
            {BREP_PPROD_SEG_LINE, 20, 0, 20, 5, 0, 0, 2ULL},
            {BREP_PPROD_SEG_LINE, 20, 5, 10, 5, 0, 0, 3ULL},
            {BREP_PPROD_SEG_LINE, 10, 5, 10, 0, 0, 0, 4ULL},
        };
        std::vector<BrepProfLoop> lp = {{0ULL, 4ULL, 0ULL, 1ULL}};
        BrepProfRevolveParams r360{1ULL, 0ULL, 0LL, 1LL, 50ULL, 51ULL, 0ULL, 0ULL};
        StrictShell wsh;
        bool ok = produce_revolve_planar(lp, wash, r360, 1, wsh, err);
        /* 4-station inscribed ring prism: area = 2*(20^2 - 10^2) = 600, height 5 -> vol = 3000 exact! */
        check(ok && std::abs(shell_signed_volume(wsh) - 3000.0) < 1e-6,
              "3a. 360-deg ProfileProd revolve planar shell exact vol=3000");
        std::vector<uint8_t> sb;
        check(export_step_bytes(wsh, BREP_STEP_FLAG_AP214, sb, err),
              "3b. 360-deg revolve STEP verified --strict");

        BrepProfRevolveParams r90{0ULL, 1ULL, 0LL, 1LL, 60ULL, 61ULL, 0ULL, 0ULL};
        StrictShell w90;
        bool ok90 = produce_revolve_planar(lp, wash, r90, 1, w90, err);
        check(ok90 && std::abs(shell_signed_volume(w90) - 750.0) < 1e-6,
              "3c. 90-deg partial ProfileProd revolve exact vol=750");
        check(export_step_bytes(w90, BREP_STEP_FLAG_AP214, sb, err),
              "3d. 90-deg partial revolve STEP verified --strict");
    }

    /* 4. Mirror (det=-1) + Linear Array (3x) + Polar Array (4x) */
    {
        StrictShell base, mir, larr, parr;
        check(make_box(0, 0, 0, 10, 5, 8, 1, base, err), "4a. Base box 10x5x8 (vol=400)");
        BrepXformMat3 mm{};
        check(leanqbe_brep_xform_make_mirror_plane(1, -1, 0, 0, &mm) == BREP_OK
                  && apply_xform_mat(base, mm, mir, err)
                  && std::abs(shell_signed_volume(mir) - 400.0) < 1e-9,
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
    }

    /* 5. Minkowski 4-edge chamfer + L_inf erosion */
    {
        StrictShell cube, ch, er;
        check(make_box(0, 0, 0, 20, 20, 20, 1, cube, err), "5a. Cube [0,20]^3 (vol=8000)");
        /* Top cap is face 1 (+Z), walls are faces 2,3,4,5 */
        std::vector<ChamferEdgeSpec> specs = {
            {1, 2, 1, 1, 3}, {1, 3, 1, 1, 3}, {1, 4, 1, 1, 3}, {1, 5, 1, 1, 3},
        };
        check(produce_chamfer_convex(cube, specs, ch, err)
                  && std::abs(shell_signed_volume(ch) - 7676.0) < 1e-9,
              "5b. 4-edge chamfer via MinkowskiProd -> materialize_hspaces exact vol=7676");
        check(produce_erode_convex(cube, 2, BREP_MINKP_METRIC_LINF, 0ULL, er, err)
                  && std::abs(shell_signed_volume(er) - 4096.0) < 1e-9,
              "5c. L_inf erosion radius=2 exact vol=4096");
    }

    /* 6. Total Polyhedral Booleans (UNION/INTER/DIFF + holed-plate DIFF + empty fail-closed) */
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
        /* Boolean DIFF on holed prism (exercises verified earclip on multi-loop face inside Boolean!) */
        check(make_box(0, 0, 5, 10, 10, 10, 1, hcut, err)
                  && boolean_op(holed, hcut, BREP_BSP3D_OP_DIFF, hd, err)
                  && std::abs(shell_signed_volume(hd) - 420.0) < 1e-9,
              "6f. PolyBoolTotal DIFF on multi-loop holed plate exact vol=420");
    }

    std::cout << "\n=== STANDALONE STRICT HOST SUMMARY: " << g_pass << " / " << (g_pass + g_fail)
              << " PASS (total verified x64 calls = " << total_x64_calls() << ") ===\n";
    return (g_fail == 0) ? 0 : 1;
}
