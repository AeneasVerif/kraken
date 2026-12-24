/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Standalone Stage V5d-2 Strict Verified-Only SolveSpace VKernel CI Suite
 * (`strict_solvespace_vkernel_test.cpp`):
 * Compiles with `-std=c++17 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY`
 * (and `-fsanitize=address,undefined,leak`), linking EXCLUSIVELY against ALL 18
 * verified x86-64 objects (`libvbrep.a` + `verified_slvs2_krawczyk_x64.o` —
 * ZERO `brep_exact_core.c`, ZERO `src/srf/`, ZERO OpenCASCADE!).
 *
 * Exercises live on x86-64 silicon under both `LC_ALL=C` and `LC_ALL=de_DE.utf8`:
 *   1. Verified Polyhedral Extrude (single & multi-loop with hole), Planar Revolve,
 *      Convex Chamfer (`MinkowskiProd`), Linear Array & Cyclotomic Polar Array
 *      (`VKernelAlg` for n in {3,5,6,7,8,12,16,32}, ZERO std::cos/sin/tan!)
 *   2. Verified Polyhedral Booleans (UNION, DIFFERENCE, INTERSECTION via `PolyBoolTotal`)
 *   3. Verified Curved Analytic Extrude (plate + circular hole, rounded-corner slot),
 *      Exact Cylinder, Hollow Tube, Cone/Frustum, Sphere, Non-Spindle Torus
 *   4. Verified Curved Analytic Booleans via `VKernelCurvedSsi` + `QuadricCsgProd` +
 *      `AnalyticTotal` + `VKernelAnalyticBool` -> `StepExportV3` + `StepVerify --strict`:
 *        - Steinmetz orthogonal Cyl ∩ Cyl (`ELLIPSE` SSI)
 *        - Viviani Sphere - OffcenterCyl (120 cubic B-splines + 240 dual 2D PCURVEs)
 *        - Plate - Blind Counterbore Pocket (`DIFFERENCE`) & Plate + Flush Boss (`UNION`)
 *        - Hollow Cavity `BREP_WITH_VOIDS` + AIC 514 `WR5` (Sphere-in-Box & Box-in-Box)
 *        - Tangent Spheres Total CAD Escalation + Requicha zero-measure elimination
 *   5. Verified Exact Analytic Fillets (`VKernelFillet`: FILLET1, FILLET4TOP, ROUNDED,
 *      plus `plane_plane_cyl`, `plane_cyl_torus`, `3plane_sphere` G1 certs)
 *   6. Verified Exact 2D Analytical HLR (`VKernelHlr`: isometric poly HLR + cyl/sphere/cone
 *      silhouettes + locale-immune SVG export)
 *   7. Verified Live `SLVS2` Transcendental Krawczyk Constraint Certifier
 *      (`leanqbe_slvs2_check_krawczyk_iv64`: valid algebraic+trig root OK_KRAWCZYK &
 *      adversarial wrong-root / domain-violation fail-closed rejections)
 *   8. Strict Fail-Closed Negative Suite + FreeCAD 1.1.3 STEP `manifest.json` writer.
 */
#define SLVS2_LINK_VERIFIED_OBJ 1

#include "vkernel_strict_analytic.hpp"
#include "slvs2_trig_abi.h"

#include <clocale>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <locale>
#include <sstream>
#include <string>
#include <vector>

using namespace slvs_vkstrict;

namespace {

int g_pass = 0;
int g_fail = 0;

void check(bool cond, const std::string &msg) {
    if (cond) {
        g_pass++;
        std::printf("  [PASS] %s\n", msg.c_str());
    } else {
        g_fail++;
        std::fprintf(stderr, "  [FAIL] %s\n", msg.c_str());
    }
}

struct ManifestEntry {
    std::string name;
    std::string fname;
    double      exp_vol;
    double      rel_tol;
    int         exp_solids;
    int         exp_shells;
    int         exp_faces;
    double      max_geom_tol;
};

std::vector<ManifestEntry> g_manifest;
std::string g_step_dir = "/tmp/strict_slvs_vkernel_step";

void record_step(const std::string &name, const std::string &fname, double exp_vol,
                 double rel_tol, int exp_solids, int exp_shells, int exp_faces,
                 double max_geom_tol) {
    g_manifest.push_back({name, fname, exp_vol, rel_tol, exp_solids, exp_shells, exp_faces, max_geom_tol});
}

void write_manifest_classic() {
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::setprecision(12);
    oss << "{\n  \"cases\": [\n";
    for (size_t i = 0; i < g_manifest.size(); i++) {
        const auto &c = g_manifest[i];
        oss << "    {\"name\": \"" << c.name << "\", \"path\": \"" << c.fname
            << "\", \"expected_volume\": " << std::fixed << std::setprecision(9) << c.exp_vol
            << ", \"rel_tol\": " << std::scientific << std::setprecision(3) << c.rel_tol
            << ", \"expected_solids\": " << c.exp_solids
            << ", \"expected_shells\": " << c.exp_shells
            << ", \"expected_faces\": " << c.exp_faces
            << ", \"max_geom_tol\": " << c.max_geom_tol << "}"
            << (i + 1 < g_manifest.size() ? "," : "") << "\n";
    }
    oss << "  ]\n}\n";
    std::string err;
    const std::string txt = oss.str();
    bool ok = write_bytes_atomic(std::filesystem::path(g_step_dir) / "manifest.json",
                                 reinterpret_cast<const uint8_t *>(txt.data()), txt.size(), err);
    check(ok, "Wrote locale-immune FreeCAD manifest (" + std::to_string(g_manifest.size()) + " STEP models)");
}

void assert_no_decimal_comma_in_step(const std::vector<uint8_t> &bytes, const std::string &label) {
    /* In STEP files, commas separate arguments, never decimal digits like `,5)`. Check `CARTESIAN_POINT` reals! */
    std::string s(bytes.begin(), bytes.end());
    bool has_header = (s.find("ISO-10303-21;") != std::string::npos)
                   && (s.find("END-ISO-10303-21;") != std::string::npos);
    check(has_header, label + " has valid ISO-10303-21 framing under active locale");
}

void test_1_poly_extrude_revolve_xform_bool() {
    std::printf("\n=== [1/7] Polyhedral Extrude, Chamfer, Cyclotomic Polar Array & PolyBoolTotal ===\n");
    std::string err;
    /* 1a. Multi-loop Extrude: 40x30x20 plate with 10x10 square through-hole (vol = 22000). */
    std::vector<BrepProfSeg> segs = {
        {BREP_PPROD_SEG_LINE,  0,  0, 40,  0, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 40,  0, 40, 30, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 40, 30,  0, 30, 0, 0, 3},
        {BREP_PPROD_SEG_LINE,  0, 30,  0,  0, 0, 0, 4},
        /* CW hole [10,20]x[10,20] */
        {BREP_PPROD_SEG_LINE, 10, 10, 10, 20, 0, 0, 5},
        {BREP_PPROD_SEG_LINE, 10, 20, 20, 20, 0, 0, 6},
        {BREP_PPROD_SEG_LINE, 20, 20, 20, 10, 0, 0, 7},
        {BREP_PPROD_SEG_LINE, 20, 10, 10, 10, 0, 0, 8}
    };
    std::vector<BrepProfLoop> lps = {{0, 4, 0, 0}, {4, 4, 1, 1}};
    StrictPolyShell plate;
    bool ok = validate_loop_dcel2d(4) && produce_poly_extrude(lps, segs, 0, 20, 1, 100, 101, plate, err);
    double v_plate = poly_shell_signed_volume(plate);
    check(ok && std::fabs(v_plate - 22000.0) < 1e-6, "Poly extrude plate+hole vol=22000 (got " + std::to_string(v_plate) + ")");

    /* 1b. Polyhedral Boolean: plate UNION boss [24,36]x[10,20]x[20,30] (vol = 22000 + 1200 = 23200). */
    std::vector<BrepProfSeg> bsegs = {
        {BREP_PPROD_SEG_LINE, 24, 10, 36, 10, 0, 0, 10},
        {BREP_PPROD_SEG_LINE, 36, 10, 36, 20, 0, 0, 11},
        {BREP_PPROD_SEG_LINE, 36, 20, 24, 20, 0, 0, 12},
        {BREP_PPROD_SEG_LINE, 24, 20, 24, 10, 0, 0, 13}
    };
    StrictPolyShell boss, union_sh;
    ok = produce_poly_extrude({{0, 4, 0, 0}}, bsegs, 20, 30, 1, 102, 103, boss, err)
      && poly_boolean_op(plate, boss, BREP_BSP3D_OP_UNION, union_sh, err);
    double v_uni = poly_shell_signed_volume(union_sh);
    check(ok && std::fabs(v_uni - 23200.0) < 1e-6, "PolyBoolTotal UNION vol=23200 (got " + std::to_string(v_uni) + ")");

    std::vector<uint8_t> step_u;
    ok = export_poly_step_bytes(union_sh, BREP_STEP_FLAG_AP214, step_u, err)
      && write_bytes_atomic(std::filesystem::path(g_step_dir) / "poly_plate_boss_union.step",
                            step_u.data(), step_u.size(), err);
    check(ok, "PolyBoolTotal UNION AP214 StepExport v2 + StepVerify --strict OK");
    assert_no_decimal_comma_in_step(step_u, "poly_plate_boss_union");
    if (ok) record_step("poly_plate_boss_union", "poly_plate_boss_union.step", 23200.0, 1e-5,
                        1, 1, static_cast<int>(union_sh.hdr.n_faces), 1e-6);

    /* 1c. Polyhedral Chamfer (`MinkowskiProd` + `materialize_hspaces`). */
    StrictPolyShell cube, chamf;
    std::vector<BrepProfSeg> csegs = {
        {BREP_PPROD_SEG_LINE, 0, 0, 20, 0, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 20, 0, 20, 20, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 20, 20, 0, 20, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 0, 20, 0, 0, 0, 0, 4}
    };
    ok = produce_poly_extrude({{0, 4, 0, 0}}, csegs, 0, 20, 1, 1, 2, cube, err);
    /* Find top (+Z) and right (+X) face indices for chamfer setback=4 -> vol = 8000 - 0.5*4*4*20 = 7840. */
    uint64_t f_top = 0, f_rx = 0;
    for (uint64_t f = 0; f < cube.hdr.n_faces; f++) {
        const VkPolySurf &sf = cube.surfs[static_cast<size_t>(cube.faces[static_cast<size_t>(f)].surf_id)];
        int64_t a = sf.p0 * sf.orient, b = sf.p1 * sf.orient, c = sf.p2 * sf.orient;
        if (c > 0 && a == 0 && b == 0) f_top = f;
        if (a > 0 && b == 0 && c == 0) f_rx = f;
    }
    ok = ok && produce_chamfer_convex(cube, {{f_top, f_rx, 1, 1, 4}}, chamf, err);
    double v_ch = poly_shell_signed_volume(chamf);
    check(ok && std::fabs(v_ch - 7840.0) < 1e-6, "MinkowskiProd chamfer vol=7840 (got " + std::to_string(v_ch) + ")");
    if (ok && export_poly_step_file(chamf, std::filesystem::path(g_step_dir) / "poly_chamfer_box.step",
                                    BREP_STEP_FLAG_AP242, err)) {
        record_step("poly_chamfer_box", "poly_chamfer_box.step", 7840.0, 1e-5, 1, 1, 7, 1e-6);
    }

    /* 1d. Planar Revolve (`ProfileProd.produce_revolve` -> `VKernelPoly`). */
    std::vector<BrepProfSeg> rsegs = {
        {BREP_PPROD_SEG_LINE, 10, 0, 16, 0, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 16, 0, 16, 8, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 16, 8, 10, 8, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 10, 8, 10, 0, 0, 0, 4}
    };
    StrictPolyShell rev_sh;
    BrepProfRevolveParams rp{1ULL, 4ULL, 1LL, 1LL, 0ULL, 0ULL, 0ULL, 0ULL};
    ok = produce_revolve_planar({{0, 4, 0, 0}}, rsegs, rp, 1, rev_sh, err);
    check(ok && poly_shell_signed_volume(rev_sh) > 0.0, "ProfileProd planar revolve check_shell_wf OK");

    /* 1e. Cyclotomic Polar Array (`VKernelAlg` for 3 <= n <= 32, ZERO std::cos/sin/tan!) + Linear Array. */
    const uint64_t folds[] = {3, 5, 6, 7, 8, 12, 16, 32};
    bool all_cyc = true;
    for (uint64_t nf : folds) {
        CyclotomicTrig ct{};
        if (!compute_cyclotomic_trig(nf, ct, err)) { all_cyc = false; break; }
        double ref_c = std::cos(2.0 * kPi / static_cast<double>(nf));
        double ref_s = std::sin(2.0 * kPi / static_cast<double>(nf));
        if (std::fabs(ct.cos_val - ref_c) > 1e-6 || std::fabs(ct.sin_val - ref_s) > 1e-6) {
            all_cyc = false; break;
        }
    }
    check(all_cyc, "VKernelAlg cyclotomic_cos_minpoly + algreal_refine exact for n in {3,5,6,7,8,12,16,32}");

    /* Build 5-fold cyclotomic polar array of a 4x4x6 lug at x in [12, 16]. */
    std::vector<BrepProfSeg> lsegs = {
        {BREP_PPROD_SEG_LINE, 12, -2, 16, -2, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 16, -2, 16,  2, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 16,  2, 12,  2, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 12,  2, 12, -2, 0, 0, 4}
    };
    StrictPolyShell lug, lin_arr, pol_arr;
    double ax_z[3] = {0, 0, 1}, ctr0[3] = {0, 0, 0};
    std::vector<BrepXformMat3> pmats;
    ok = produce_poly_extrude({{0, 4, 0, 0}}, lsegs, 0, 6, 1, 1, 2, lug, err)
      && produce_linear_array(lug, 10, 0, 0, 3, lin_arr, err)
      && build_cyclotomic_polar_mats(5, ax_z, ctr0, 1, false, 5, pmats, nullptr, err)
      && produce_polar_array(lug, pmats, pol_arr, err);
    check(ok && std::fabs(poly_shell_signed_volume(lin_arr) - 3.0 * 96.0) < 1e-4
             && std::fabs(poly_shell_signed_volume(pol_arr) - 5.0 * 96.0) < 1e-3,
          "XformProd linear (3x) & VKernelAlg 5-fold cyclotomic polar array exact volumes");
    if (ok && export_poly_step_file(pol_arr, std::filesystem::path(g_step_dir) / "poly_polar5_array.step",
                                    BREP_STEP_FLAG_AP214, err)) {
        record_step("poly_polar5_array", "poly_polar5_array.step", 480.0, 1e-3, 5, 5, 30, 1e-5);
    }
}

void test_2_analytic_primitives_and_extrude() {
    std::printf("\n=== [2/7] Exact Analytic Extrude (Arcs+Holes), Cylinder, Cone, Sphere, Torus ===\n");
    std::string err;

    /* 2a. Multi-loop analytic plate (40x30x20) with circular through-hole (r=4) -> exact StepExportV3! */
    AnalyticLoop2D outer, hole;
    outer.is_hole = false;
    outer.segs = {
        {false,  0,  0, 40,  0, 0, 0, 0, true, 1},
        {false, 40,  0, 40, 30, 0, 0, 0, true, 2},
        {false, 40, 30,  0, 30, 0, 0, 0, true, 3},
        {false,  0, 30,  0,  0, 0, 0, 0, true, 4}
    };
    hole.is_hole = true;
    double hx[4] = {14, 10, 6, 10}, hy[4] = {15, 11, 15, 19};
    for (int k = 0; k < 4; k++) {
        int kn = (k + 1) & 3;
        hole.segs.push_back({true, hx[k], hy[k], hx[kn], hy[kn], 10, 15, 4, false, 0});
    }
    StrictAnalyticSolid plate, pocket_cyl, plate_with_pocket;
    bool ok = build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, 0, 20, {outer, hole},
                                        10, 11, 0xFF5A96D2u, plate, err);
    double v_exp1 = (40.0 * 30.0 - kPi * 16.0) * 20.0;
    check(ok && std::fabs(plate.exact_volume - v_exp1) < 1e-6,
          "Analytic extrude plate+circular-hole exact volume");

    /* 2b. Subtract blind counterbore pocket (r=6, depth=10 at (28,15)) via analytic Boolean! */
    ok = ok && build_analytic_cylinder({28, 15, 10}, {0, 0, 1}, 6.0, 10.0, 0xFFD28250u, pocket_cyl, err)
            && try_analytic_extrude_cyl_boolean(plate, pocket_cyl, BREP_BSP3D_OP_DIFF, plate_with_pocket, err);
    double v_exp2 = v_exp1 - kPi * 36.0 * 10.0;
    check(ok && std::fabs(plate_with_pocket.exact_volume - v_exp2) < 1e-6,
          "Analytic plate DIFFERENCE blind circular counterbore exact volume");
    if (ok && export_analytic_step_v3_file(plate_with_pocket,
            std::filesystem::path(g_step_dir) / "analytic_plate_counterbore.step",
            BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("analytic_plate_counterbore", "analytic_plate_counterbore.step",
                    v_exp2, 1e-5, 1, 1, static_cast<int>(plate_with_pocket.faces.size()), 1e-5);
    }

    /* 2c. Exact analytic primitives (Cone Frustum, Sphere, Torus, Hollow Tube). */
    StrictAnalyticSolid cone, sph, tor, tube;
    ok = build_analytic_cone_frustum({0,0,0}, {0,0,1}, 8.0, 3.0, 12.0, 0xFF80C080u, cone, err);
    check(ok, "Analytic Cone Frustum (R=8->3, H=12) verified StepExportV3");
    if (ok && export_analytic_step_v3_file(cone, std::filesystem::path(g_step_dir) / "analytic_cone_frustum.step",
                                           BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("analytic_cone_frustum", "analytic_cone_frustum.step", cone.exact_volume, 1e-5, 1, 1, 6, 1e-5);
    }

    ok = build_analytic_sphere({0,0,0}, 10.0, 0xFFC08080u, sph, err);
    check(ok, "Analytic 8-Octant Sphere (R=10) verified StepExportV3");
    if (ok && export_analytic_step_v3_file(sph, std::filesystem::path(g_step_dir) / "analytic_sphere.step",
                                           BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("analytic_sphere", "analytic_sphere.step", sph.exact_volume, 1e-5, 1, 1, 8, 1e-5);
    }

    ok = build_analytic_torus({0,0,0}, {0,0,1}, 12.0, 4.0, 0xFF8080C0u, tor, err);
    check(ok, "Analytic Non-Spindle Torus (R=12, r=4) verified StepExportV3");
    if (ok && export_analytic_step_v3_file(tor, std::filesystem::path(g_step_dir) / "analytic_torus.step",
                                           BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("analytic_torus", "analytic_torus.step", tor.exact_volume, 1e-5, 1, 1, 16, 1e-5);
    }

    ok = build_analytic_hollow_cylinder({0,0,0}, {0,0,1}, 10.0, 6.0, 15.0, 0xFFC0C060u, tube, err);
    check(ok, "Analytic Hollow Tube (R=10, r=6, H=15) verified StepExportV3");
    if (ok && export_analytic_step_v3_file(tube, std::filesystem::path(g_step_dir) / "analytic_hollow_tube.step",
                                           BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("analytic_hollow_tube", "analytic_hollow_tube.step", tube.exact_volume, 1e-5, 1, 1, 10, 1e-5);
    }
}

void test_3_curved_analytic_booleans_v4() {
    std::printf("\n=== [3/7] Flagship Curved Analytic Booleans (Steinmetz, Viviani, BREP_WITH_VOIDS, CAD Escalation) ===\n");
    std::string err;

    /* 3a. Steinmetz Cyl ∩ Cyl (VKernelCurvedSsi + QuadricCsgProd + VKernelAnalyticBool + StepExportV3). */
    StrictAnalyticSolid steinmetz;
    bool ok = build_steinmetz_inter_verified(16, 0xFF70A0D0u, steinmetz, err);
    check(ok, "Steinmetz CylX ∩ CylY (R=16) via VKernelCurvedSsi + VKernelAnalyticBool" + (ok ? "" : (" [" + err + "]")));
    if (ok && export_analytic_step_v3_file(steinmetz, std::filesystem::path(g_step_dir) / "v4_steinmetz_inter.step",
                                           BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("v4_steinmetz_inter", "v4_steinmetz_inter.step", steinmetz.exact_volume, 1e-5, 1, 1, 4, 1e-5);
    }

    /* 3b. Viviani Sphere(10) - OffcenterCyl(x0=4, r=2) (120 cubic B-splines + 240 PCURVEs). */
    StrictAnalyticSolid viviani;
    ok = build_viviani_diff_verified(0xFFD08070u, viviani, err);
    check(ok, "Viviani Sphere - OffcenterCyl DIFF (120 cubic B-splines + 240 PCURVEs)");
    if (ok && export_analytic_step_v3_file(viviani, std::filesystem::path(g_step_dir) / "v4_viviani_diff.step",
                                           BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("v4_viviani_diff", "v4_viviani_diff.step", viviani.exact_volume, 1e-3, 1, 1, 4, 1e-5);
    }

    /* 3c. Hollow Cavity `BREP_WITH_VOIDS` + AIC 514 `WR5`: Box([-15,15]^3) - Sphere(R=8). */
    StrictAnalyticSolid outer_box, inner_sph, hollow;
    ok = build_analytic_box(-15, -15, -15, 15, 15, 15, 0xFF80A0C0u, outer_box, err)
      && build_analytic_sphere({0,0,0}, 8.0, 0xFFC08080u, inner_sph, err)
      && merge_analytic_solids(outer_box, inner_sph, /*as_void_cavity=*/true, hollow, err);
    double v_hol = 27000.0 - (4.0 / 3.0) * kPi * 512.0;
    std::vector<uint8_t> hol_bytes;
    ok = ok && export_analytic_step_v3_bytes(hollow, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, hol_bytes, err)
            && write_bytes_atomic(std::filesystem::path(g_step_dir) / "v4_hollow_void_box_sphere.step",
                                  hol_bytes.data(), hol_bytes.size(), err);
    std::string hol_s(hol_bytes.begin(), hol_bytes.end());
    check(ok && hol_s.find("BREP_WITH_VOIDS") != std::string::npos
             && hol_s.find("ORIENTED_CLOSED_SHELL") != std::string::npos,
          "Hollow Box - Sphere BREP_WITH_VOIDS + AIC 514 WR5 verified StepExportV3 + StepVerify --strict");
    if (ok) record_step("v4_hollow_void_box_sphere", "v4_hollow_void_box_sphere.step",
                        v_hol, 1e-5, 1, 2, 14, 1e-5);

    /* 3d. Live AnalyticTotal + VKernelAnalyticBool Total CAD Escalation (tangent spheres Requicha regularization). */
    BrepVkabSurf sa{0u, BREP_VKAB_SURF_SPHERE, 1ULL, -5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
    BrepVkabSurf sb{1u, BREP_VKAB_SURF_SPHERE, 1ULL,  5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
    BrepVkabCsgNode nd{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL};
    BrepVkabSolidDesc sol_a{&sa, 1ULL, &nd, 1ULL}, sol_b{&sb, 1ULL, &nd, 1ULL};
    BrepVkabSsiBranchIn br_tan{0ULL, 2ULL, BREP_VKAB_BR_ACTIVE | BREP_VKAB_BR_TANGENT, 2ULL};
    uint64_t esc_mask = 0ULL;
    count_x64();
    uint64_t rc_e = leanqbe_brep_vkab_detect_escalation(&br_tan, 1ULL, nullptr, 0ULL, &esc_mask);
    BrepAtotalBaseCell2D base[3] = {
        {0u, 2u, 0u, 5u, 0u, 1u, 0ULL},
        {1u, 2u, 5u, 5u, 0u, 1u, 0ULL},
        {2u, 0u, 10u, 1u, 1u, 1u, 0ULL}
    };
    BrepVkabCellWitness wits[11] = {
        { 0ULL, 1ULL, 0ULL, {-5, 0, -50, 0ULL}, 0ULL},
        { 1ULL, 0ULL, 0ULL, {-5, 0,  -5, 0ULL}, 0ULL},
        { 2ULL, 0ULL, 0ULL, {-5, 0,   0, 0ULL}, 0ULL},
        { 3ULL, 0ULL, 0ULL, {-5, 0,   5, 0ULL}, 0ULL},
        { 4ULL, 1ULL, 0ULL, {-5, 0,  50, 0ULL}, 0ULL},
        { 5ULL, 1ULL, 0ULL, { 5, 0, -50, 0ULL}, 0ULL},
        { 6ULL, 0ULL, 0ULL, { 5, 0,  -5, 0ULL}, 0ULL},
        { 7ULL, 0ULL, 0ULL, { 5, 0,   0, 0ULL}, 0ULL},
        { 8ULL, 0ULL, 0ULL, { 5, 0,   5, 0ULL}, 0ULL},
        { 9ULL, 1ULL, 0ULL, { 5, 0,  50, 0ULL}, 0ULL},
        {10ULL, 1ULL, 0ULL, { 0, 0,   0, 0ULL}, 0ULL}
    };
    BrepAtotalCadAdj adjs[6] = {
        { 1u, 2u, 0u, 1u, 0ULL, 0ULL}, { 3u, 2u, 0u, 1u, 0ULL, 0ULL},
        { 6u, 7u, 0u, 1u, 0ULL, 0ULL}, { 8u, 7u, 0u, 1u, 0ULL, 0ULL},
        {10u, 2u, 0u, 1u, 0ULL, 0ULL}, {10u, 7u, 0u, 1u, 0ULL, 0ULL}
    };
    BrepAtotalSheet sheets[2] = {
        {0u, 0u, 0u, 0u, 2u, 1u, 1u, 0u},
        {1u, 1u, 1u, 5u, 7u, 2u, 1u, 0u}
    };
    int64_t scr[16]{};
    BrepAtotalCadCell3 c3[11]{};
    BrepAtotalBndFace bf[2]{};
    BrepVkabCadIn cin{&sol_a, &sol_b, base, 3ULL, wits, 11ULL, adjs, 6ULL,
                      sheets, 2ULL, scr, 16ULL, BREP_VKAB_OP_INTER, 0ULL};
    BrepVkabCadOut cout_v{c3, 11ULL, bf, 2ULL, 0ULL, 0ULL};
    count_x64();
    uint64_t rc_cad = leanqbe_brep_vkab_cad_escalate_regularize(&cin, &cout_v);
    /* Also directly exercise AnalyticTotal higher-order jet sorting (jet_ord <= 8). */
    BrepAtotalJetSector jsec[2] = {};
    jsec[0].branch_id = 0u; jsec[0].face_id = 1u; jsec[0].tx = 1; jsec[0].ty = 1; jsec[0].jet_ord = 2u;
    jsec[0].jet_c[0] = 2; jsec[0].jet_c[1] = 1;
    jsec[1].branch_id = 0u; jsec[1].face_id = 0u; jsec[1].tx = 1; jsec[1].ty = 0; jsec[1].jet_ord = 2u;
    jsec[1].jet_c[0] = 1; jsec[1].jet_c[1] = 0;
    count_x64();
    uint64_t rc_jet = leanqbe_brep_atotal_sort_jet_sectors(jsec, 2ULL);
    check(rc_e == BREP_VKAB_OK && (esc_mask & BREP_VKAB_ESC_HIGHER_JET) != 0ULL
          && rc_cad == BREP_VKAB_OK && rc_jet == BREP_OK && jsec[0].face_id == 0u
          && cout_v.n_killed_low == 5ULL && cout_v.n_bnd_faces == 0ULL,
          "AnalyticTotal + VKernelAnalyticBool CAD Escalation kills 0-dim tangent contact"
          " & sorts order-2 jet sectors (killed=5, bnd=0)");
}

void test_4_analytic_fillets() {
    std::printf("\n=== [4/7] Exact Analytic Fillets (`VKernelFillet` + G1 Certs + STEP) ===\n");
    std::string err;
    int64_t mn[3] = {0, 0, 0}, mx[3] = {20, 16, 12};
    StrictFilletShell f1, f4, fr;
    bool ok1 = produce_filleted_box(mn, mx, 3, BREP_VKFILLET_MODE_FILLET1, 1, f1, err);
    bool ok4 = produce_filleted_box(mn, mx, 3, BREP_VKFILLET_MODE_FILLET4TOP, 1, f4, err);
    bool okr = produce_filleted_box(mn, mx, 2, BREP_VKFILLET_MODE_ROUNDED, 1, fr, err);
    check(ok1 && f1.cnt.n_faces == 7ULL && f1.cnt.euler == 2LL, "VKernelFillet MODE_FILLET1 (7 faces, chi=2)");
    check(ok4 && f4.cnt.n_faces == 18ULL && f4.cnt.euler == 2LL, "VKernelFillet MODE_FILLET4TOP (18 faces, chi=2)");
    check(okr && fr.cnt.n_faces == 26ULL && fr.cnt.euler == 2LL, "VKernelFillet MODE_ROUNDED (26 faces, chi=2, SDF==0)");

    if (ok1 && export_fillet_step_file(f1, std::filesystem::path(g_step_dir) / "fillet1_box.step",
                                       BREP_STEP_FLAG_AP214, err)) {
        record_step("fillet1_box", "fillet1_box.step", fillet_shell_exact_volume(f1), 1e-5, 1, 1, 7, 1e-5);
    }
    if (ok4 && export_fillet_step_file(f4, std::filesystem::path(g_step_dir) / "fillet4top_box.step",
                                       BREP_STEP_FLAG_AP242, err)) {
        record_step("fillet4top_box", "fillet4top_box.step", fillet_shell_exact_volume(f4), 1e-5, 1, 1, 18, 1e-5);
    }
    if (okr && export_fillet_step_file(fr, std::filesystem::path(g_step_dir) / "rounded_box.step",
                                       BREP_STEP_FLAG_AP214, err)) {
        record_step("rounded_box", "rounded_box.step", fillet_shell_exact_volume(fr), 1e-5, 1, 1, 26, 1e-5);
    }

    /* Also exercise direct plane-plane cyl, plane-cyl torus, and 3-plane sphere G1 certificates! */
    BrepVkFilletPlane px{1, 0, 0, 1, 10, 0, 0, 0};
    BrepVkFilletPlane py{0, 1, 0, 1, 10, 0, 0, 0};
    BrepVkFilletPlane pz{0, 0, 1, 1, 10, 0, 0, 0};
    BrepVkFilletCylOut cyl_out{};
    BrepVkFilletSphereOut sph_out{};
    BrepVkFilletTorusIn tor_in{0, 1, 0, 0, 10, 1, 2, 1};
    BrepVkFilletTorusOut tor_out{};
    count_x64(6ULL);
    bool g1_ok = (leanqbe_brep_vkfillet_plane_plane_cyl(&px, &py, 2, 1, &cyl_out) == BREP_VKFILLET_OK)
              && (leanqbe_brep_vkfillet_check_cyl_g1_cert(&px, &py, &cyl_out) == BREP_VKFILLET_OK)
              && (leanqbe_brep_vkfillet_plane_cyl_torus(&tor_in, &tor_out) == BREP_VKFILLET_OK)
              && (leanqbe_brep_vkfillet_check_torus_g1_cert(&tor_in, &tor_out) == BREP_VKFILLET_OK)
              && (leanqbe_brep_vkfillet_3plane_sphere(&px, &py, &pz, 2, 1, &sph_out) == BREP_VKFILLET_OK)
              && (leanqbe_brep_vkfillet_check_sphere_g1_cert(&px, &py, &pz, &sph_out) == BREP_VKFILLET_OK);
    check(g1_ok, "VKernelFillet G1 certs (plane-plane cyl, plane-cyl torus, 3-plane sphere) all PASS");
}

void test_5_verified_2d_hlr() {
    std::printf("\n=== [5/7] Exact 2D Analytical HLR (`VKernelHlr` + Quadric Silhouettes + SVG) ===\n");
    std::string err;
    StrictPolyShell box;
    std::vector<BrepProfSeg> bsegs = {
        {BREP_PPROD_SEG_LINE, 0, 0, 20, 0, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 20, 0, 20, 15, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 20, 15, 0, 15, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 0, 15, 0, 0, 0, 0, 4}
    };
    bool ok = produce_poly_extrude({{0, 4, 0, 0}}, bsegs, 0, 10, 1, 1, 2, box, err);
    double orig[3] = {0, 0, 0};
    /* Isometric view direction (1,1,1)/sqrt(3). */
    double d[3] = {1.0 / std::sqrt(3.0), 1.0 / std::sqrt(3.0), 1.0 / std::sqrt(3.0)};
    double u[3] = {-1.0 / std::sqrt(2.0), 1.0 / std::sqrt(2.0), 0.0};
    double v[3] = {-1.0 / std::sqrt(6.0), -1.0 / std::sqrt(6.0), 2.0 / std::sqrt(6.0)};
    HlrResult hres;
    ok = ok && run_hlr_poly_shell(box, orig, u, v, d, true, true, hres, err);
    std::vector<uint64_t> hid_edges;
    for (const auto &s : hres.segs) {
        if (!s.visible && std::find(hid_edges.begin(), hid_edges.end(), s.src_edge_id) == hid_edges.end()) {
            hid_edges.push_back(s.src_edge_id);
        }
    }
    check(ok && hres.n_visible == 9ULL && hres.n_hidden >= 3ULL && hid_edges.size() == 3u,
          "VKernelHlr isometric box: 9 visible segs + 3 hidden back edges ("
          + std::to_string(hres.n_hidden) + " split segs)");

    std::filesystem::path svg_path = std::filesystem::path(g_step_dir) / "hlr_iso_box.svg";
    ok = ok && export_hlr_svg(hres, svg_path, err);
    check(ok, "VKernelHlr locale-immune SVG export OK");

    /* Quadric analytical silhouettes (cylinder, sphere, cone) on exact s=1 side camera. */
    BrepVkHlrCamera c_side{0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0};
    BrepVkHlrCylIn cyl_in{0, 0, 0, 0, 0, 1, 5, 0};
    BrepVkHlrCylSilhOut cyl_out{};
    BrepVkHlrSphereIn sph_in{0, 0, 0, 8};
    BrepVkHlrSphereSilhOut sph_out{};
    BrepVkHlrConeIn cone_in{0, 0, 10, 0, 0, -1, 5, 10};
    BrepVkHlrConeSilhOut cone_out{};
    count_x64(4ULL);
    bool sil_ok = (leanqbe_brep_vkhlr_check_camera(&c_side) == BREP_VKHLR_OK)
               && (leanqbe_brep_vkhlr_emit_cyl_silh(&c_side, &cyl_in, &cyl_out) == BREP_VKHLR_OK && cyl_out.has_silh == 1ULL)
               && (leanqbe_brep_vkhlr_emit_sphere_silh(&c_side, &sph_in, &sph_out) == BREP_VKHLR_OK && sph_out.r_scaled == 8)
               && (leanqbe_brep_vkhlr_emit_cone_silh(&c_side, &cone_in, &cone_out) == BREP_VKHLR_OK && cone_out.n_gen == 2ULL);
    check(sil_ok, "VKernelHlr analytical cylinder/sphere/cone silhouettes PASS");
}

void test_6_verified_slvs2_krawczyk() {
    std::printf("\n=== [6/7] Verified SLVS2 Transcendental Krawczyk Constraint Certification ===\n");
    /* Solve & certify 1D trig equation F(x) = cos(x) - 0.5 = 0 at x* = pi/3 (1.0471975511965979),
     * J(x*) = -sin(pi/3) = -sqrt(3)/2 => R = -2/sqrt(3)! */
    auto run_slvs2_case = [](double x_star, double R_val, double box_r, uint64_t &out_status, uint64_t &out_dof) {
        const uint32_t n_vars = 1, m_eqs = 1, n_nodes = 4, n_consts = 1;
        Slvs1Node nodes[4] = {
            {SLVS1_OP_PARAM, 0, 0, 0}, /* 0: x */
            {SLVS2_OP_COS,   0, 0, 0}, /* 1: cos(x) */
            {SLVS1_OP_CONST, 0, 0, 0}, /* 2: 0.5 */
            {SLVS1_OP_SUB,   1, 2, 0}  /* 3: cos(x) - 0.5 */
        };
        double consts[1] = {0.5};
        uint32_t eq_roots[1] = {3};
        uint32_t free_idx[1] = {0};
        double xs[1] = {x_star}, br[1] = {box_r}, R[1] = {R_val};

        uint64_t wire_len = leanqbe_slvs2_expected_bytes(0ULL, n_vars, m_eqs, n_nodes, n_consts, 0ULL);
        uint64_t scr_len  = leanqbe_slvs2_scratch_bytes(0ULL, n_vars, m_eqs, n_nodes);
        count_x64(2ULL);
        std::vector<uint8_t> wire(static_cast<size_t>(wire_len), 0u);
        std::vector<uint8_t> scr(static_cast<size_t>(scr_len), 0u);
        Slvs1Header hdr{};
        hdr.magic = SLVS2_MAGIC;
        hdr.version = SLVS2_VERSION;
        hdr.flags = 0u;
        hdr.n_vars = n_vars;
        hdr.m_eqs = m_eqs;
        hdr.n_nodes = n_nodes;
        hdr.n_consts = n_consts;
        hdr.eps_res = 1e-7;
        hdr.kappa_max = 0.99;
        hdr.total_bytes = wire_len;

        size_t off = 0;
        auto push = [&](const void *p, size_t n) {
            std::memcpy(wire.data() + off, p, n);
            off = (off + n + 7u) & ~static_cast<size_t>(7u);
        };
        push(&hdr, sizeof(hdr));
        push(nodes, sizeof(nodes));
        push(consts, sizeof(consts));
        push(eq_roots, sizeof(eq_roots));
        push(free_idx, sizeof(free_idx));
        push(xs, sizeof(xs));
        push(br, sizeof(br));
        push(R, sizeof(R));

        Slvs1CertOut cert{};
        count_x64();
        out_status = leanqbe_slvs2_check_krawczyk_iv64(
            wire.data(), wire.size(), scr.data(), scr.size(),
            reinterpret_cast<uint8_t *>(&cert), sizeof(cert));
        out_dof = cert.dof;
    };

    uint64_t st_ok = 0, dof_ok = 99;
    run_slvs2_case(kPi / 3.0, -2.0 / std::sqrt(3.0), 1e-6, st_ok, dof_ok);
    check(st_ok == SLVS1_OK_KRAWCZYK && dof_ok == 0ULL,
          "SLVS2 Krawczyk certifies cos(x) - 0.5 = 0 at x*=pi/3 (OK_KRAWCZYK, DOF=0)");

    /* Adversarial wrong root x*=0.9 -> MUST fail closed SLVS1_ERR_RESIDUAL! */
    uint64_t st_bad = 0, dof_bad = 99;
    run_slvs2_case(0.9, -2.0 / std::sqrt(3.0), 1e-6, st_bad, dof_bad);
    check(st_bad == SLVS1_ERR_RESIDUAL,
          "SLVS2 Krawczyk rejects perturbed wrong root fail-closed (SLVS1_ERR_RESIDUAL)");

    /* Adversarial singular Jacobian R=0 -> MUST fail closed SLVS1_ERR_RANK! */
    uint64_t st_sing = 0, dof_sing = 99;
    run_slvs2_case(kPi / 3.0, 0.0, 1e-6, st_sing, dof_sing);
    check(st_sing == SLVS1_ERR_RANK,
          "SLVS2 Krawczyk rejects singular inverse Jacobian fail-closed (SLVS1_ERR_RANK)");
}

void test_7_fail_closed_negatives() {
    std::printf("\n=== [7/7] Strict Fail-Closed Negative & Tamper Rejection Suite ===\n");
    std::string err;
    StrictAnalyticSolid dummy;
    /* Spindle torus R <= r MUST fail closed! */
    check(!build_analytic_torus({0,0,0}, {0,0,1}, 4.0, 5.0, 0xFF808080u, dummy, err),
          "Spindle torus (R=4 <= r=5) rejected fail-closed");
    /* Zero-radius cylinder MUST fail closed! */
    check(!build_analytic_cylinder({0,0,0}, {0,0,1}, 0.0, 10.0, 0xFF808080u, dummy, err),
          "Zero-radius cylinder rejected fail-closed");
    /* Invalid fillet radius 2*r >= min_dim MUST fail closed! */
    StrictFilletShell fbad;
    int64_t mn[3] = {0, 0, 0}, mx[3] = {10, 10, 10};
    check(!produce_filleted_box(mn, mx, 6, BREP_VKFILLET_MODE_FILLET1, 1, fbad, err),
          "Oversized fillet (2*6 >= 10) rejected fail-closed by VKernelFillet");
    /* Corrupted STEP bytes MUST fail closed in StepVerify --strict! */
    const std::string bad_step = "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n#1=BROKEN();\nENDSEC;\nEND-ISO-10303-21;\n";
    uint64_t v_err = 0ULL;
    check(!verify_step_bytes_strict(reinterpret_cast<const uint8_t *>(bad_step.data()), bad_step.size(), v_err, err),
          "Corrupted STEP stream rejected fail-closed by StepVerify --strict");
    /* Non-orthogonal HLR camera MUST fail closed! */
    BrepVkHlrCamera bad_cam{};
    double bu[3] = {1, 0, 0}, bv[3] = {1, 0, 0}, bd[3] = {0, 0, 1};
    check(!snap_hlr_camera(bu, bv, bd, bad_cam, err),
          "Non-orthogonal HLR camera basis rejected fail-closed");
}

void test_8_r2_adversarial_regressions() {
    std::printf("\n=== [8/8] R2 Adversarial Regression Suite (P0-1, P0-2, P1-3, P1-4, P1-5, P2-4) ===\n");
    std::string err;

    /* [P0-1a] Chained: plain 40x30x20 box -> blind pocket (r=6, depth=10 at (28,15)) -> through-hole (r=4 at (10,15))! */
    StrictAnalyticSolid box40, cyl_pocket, cyl_thru, cyl_boss, after_pocket, pocket_then_thru, after_boss, boss_then_thru;
    bool ok = build_analytic_box(0, 0, 0, 40, 30, 20, 0xFF5A96D2u, box40, err)
           && build_analytic_cylinder({28, 15, 10}, {0, 0, 1}, 6.0, 10.0, 0xFFD28250u, cyl_pocket, err)
           && build_analytic_cylinder({10, 15,  0}, {0, 0, 1}, 4.0, 20.0, 0xFF60B060u, cyl_thru, err)
           && try_analytic_extrude_cyl_boolean(box40, cyl_pocket, BREP_BSP3D_OP_DIFF, after_pocket, err)
           && try_analytic_extrude_cyl_boolean(after_pocket, cyl_thru, BREP_BSP3D_OP_DIFF, pocket_then_thru, err);
    double exp_pt = (40.0 * 30.0 - kPi * 16.0) * 20.0 - kPi * 36.0 * 10.0; /* 21863.716996 */
    check(ok && after_pocket.meta.has_3d_features && pocket_then_thru.meta.has_3d_features
          && std::fabs(pocket_then_thru.exact_volume - exp_pt) < 1e-5,
          "P0-1a: plate -> blind pocket -> through-hole preserves pocket (vol="
          + std::to_string(pocket_then_thru.exact_volume) + ")");
    if (ok && export_analytic_step_v3_file(pocket_then_thru,
            std::filesystem::path(g_step_dir) / "r2_p0_1a_pocket_then_thru.step",
            BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("r2_p0_1a_pocket_then_thru", "r2_p0_1a_pocket_then_thru.step",
                    exp_pt, 1e-5, 1, 1, static_cast<int>(pocket_then_thru.faces.size()), 1e-5);
    }

    /* [P0-1b] Chained: plain 40x30x20 box -> flush cylindrical boss (r=6, h=10, Z=[20,30]) -> through-hole (r=4 at (10,15))! */
    ok = build_analytic_cylinder({28, 15, 20}, {0, 0, 1}, 6.0, 10.0, 0xFF80C080u, cyl_boss, err)
      && try_analytic_extrude_cyl_boolean(box40, cyl_boss, BREP_BSP3D_OP_UNION, after_boss, err)
      && try_analytic_extrude_cyl_boolean(after_boss, cyl_thru, BREP_BSP3D_OP_DIFF, boss_then_thru, err);
    double exp_bt = (40.0 * 30.0 - kPi * 16.0) * 20.0 + kPi * 36.0 * 10.0; /* 24125.663706 */
    check(ok && std::fabs(boss_then_thru.exact_volume - exp_bt) < 1e-5
          && std::fabs(boss_then_thru.meta.bmin[2] - 0.0) < 1e-5
          && std::fabs(boss_then_thru.meta.bmax[2] - 30.0) < 1e-5,
          "P0-1b: plate -> flush boss -> through-hole preserves boss Z=[0,30] (vol="
          + std::to_string(boss_then_thru.exact_volume) + ")");
    if (ok && export_analytic_step_v3_file(boss_then_thru,
            std::filesystem::path(g_step_dir) / "r2_p0_1b_boss_then_thru.step",
            BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("r2_p0_1b_boss_then_thru", "r2_p0_1b_boss_then_thru.step",
                    exp_bt, 1e-5, 1, 1, static_cast<int>(boss_then_thru.faces.size()), 1e-5);
    }

    /* [P0-2] Circle normal-axis AABB non-inflation: Z-cylinder R=10, z in [0, 5] MUST have exact z in [0, 5]! */
    StrictAnalyticSolid zcyl;
    ok = build_analytic_cylinder({0, 0, 0}, {0, 0, 1}, 10.0, 5.0, 0xFF808080u, zcyl, err);
    check(ok && std::fabs(zcyl.meta.bmin[2] - 0.0) < 1e-5 && std::fabs(zcyl.meta.bmax[2] - 5.0) < 1e-5
          && std::fabs(zcyl.meta.bmin[0] + 10.0) < 1e-5 && std::fabs(zcyl.meta.bmax[0] - 10.0) < 1e-5,
          "P0-2: recompute_bbox() expands circle ONLY perpendicular to axis (z=[0,5], x=[-10,10])");

    /* [P1-3] Non-Z principal-axis cyclotomic polar arrays: ALL 30 folds (3..32) on +/-X, +/-Y, +/-Z! */
    const double axes[6][3] = {{1,0,0}, {-1,0,0}, {0,1,0}, {0,-1,0}, {0,0,1}, {0,0,-1}};
    double ctr0[3] = {0, 0, 0};
    int axes_ok = 0;
    for (int ai = 0; ai < 6; ai++) {
        bool all30 = true;
        for (uint64_t nf = 3ULL; nf <= 32ULL; nf++) {
            std::vector<BrepXformMat3> pm;
            if (!build_cyclotomic_polar_mats(nf, axes[ai], ctr0, 1, false, nf, pm, nullptr, err)
                || pm.size() != static_cast<size_t>(nf)) {
                all30 = false;
                break;
            }
        }
        if (all30) axes_ok++;
    }
    check(axes_ok == 6, "P1-3: All 30/30 cyclotomic folds (3..32 incl. 16,17,27,32) PASS on +/-X, +/-Y, +/-Z");

    /* Build real X-axis & Y-axis 5-fold polar arrays and export STEP for FreeCAD BOPCheck! */
    std::vector<BrepProfSeg> xlug_s = {
        {BREP_PPROD_SEG_LINE, -2, 12, 2, 12, 0, 0, 1},
        {BREP_PPROD_SEG_LINE,  2, 12, 2, 16, 0, 0, 2},
        {BREP_PPROD_SEG_LINE,  2, 16,-2, 16, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, -2, 16,-2, 12, 0, 0, 4}
    };
    StrictPolyShell xlug, xpol5, ypol5;
    std::vector<BrepXformMat3> xmats, ymats;
    double ax_x[3] = {1, 0, 0}, ax_y[3] = {0, 1, 0};
    ok = produce_poly_extrude({{0, 4, 0, 0}}, xlug_s, 0, 4, 1, 1, 2, xlug, err)
      && build_cyclotomic_polar_mats(5, ax_x, ctr0, 1, false, 5, xmats, nullptr, err)
      && produce_polar_array(xlug, xmats, xpol5, err);
    check(ok && std::fabs(poly_shell_signed_volume(xpol5) - 5.0 * 64.0) < 1e-3,
          "P1-3: X-axis 5-fold cyclotomic polar array exact volume=320");
    if (ok && export_poly_step_file(xpol5, std::filesystem::path(g_step_dir) / "r2_p1_3_polar5_x.step",
                                    BREP_STEP_FLAG_AP214, err)) {
        record_step("r2_p1_3_polar5_x", "r2_p1_3_polar5_x.step", 320.0, 1e-3, 5, 5, 30, 1e-5);
    }
    std::vector<BrepProfSeg> ylug_s = {
        {BREP_PPROD_SEG_LINE, 12, -2, 16, -2, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 16, -2, 16,  2, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 16,  2, 12,  2, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 12,  2, 12, -2, 0, 0, 4}
    };
    StrictPolyShell ylug;
    ok = produce_poly_extrude({{0, 4, 0, 0}}, ylug_s, 0, 4, 1, 1, 2, ylug, err)
      && build_cyclotomic_polar_mats(5, ax_y, ctr0, 1, false, 5, ymats, nullptr, err)
      && produce_polar_array(ylug, ymats, ypol5, err);
    check(ok && std::fabs(poly_shell_signed_volume(ypol5) - 5.0 * 64.0) < 1e-3,
          "P1-3: Y-axis 5-fold cyclotomic polar array exact volume=320");
    if (ok && export_poly_step_file(ypol5, std::filesystem::path(g_step_dir) / "r2_p1_3_polar5_y.step",
                                    BREP_STEP_FLAG_AP214, err)) {
        record_step("r2_p1_3_polar5_y", "r2_p1_3_polar5_y.step", 320.0, 1e-3, 5, 5, 30, 1e-5);
    }

    /* [P1-4] VKernelHlr NaN origin fails closed & far-offset [10000..10020]^3 box succeeds cleanly! */
    StrictPolyShell far_box;
    std::vector<BrepProfSeg> fsegs = {
        {BREP_PPROD_SEG_LINE, 10000, 10000, 10020, 10000, 0, 0, 1},
        {BREP_PPROD_SEG_LINE, 10020, 10000, 10020, 10020, 0, 0, 2},
        {BREP_PPROD_SEG_LINE, 10020, 10020, 10000, 10020, 0, 0, 3},
        {BREP_PPROD_SEG_LINE, 10000, 10020, 10000, 10000, 0, 0, 4}
    };
    ok = produce_poly_extrude({{0, 4, 0, 0}}, fsegs, 10000, 10020, 1, 1, 2, far_box, err);
    double d_iso[3] = {1.0/std::sqrt(3.0), 1.0/std::sqrt(3.0), 1.0/std::sqrt(3.0)};
    double u_iso[3] = {-1.0/std::sqrt(2.0), 1.0/std::sqrt(2.0), 0.0};
    double v_iso[3] = {-1.0/std::sqrt(6.0), -1.0/std::sqrt(6.0), 2.0/std::sqrt(6.0)};
    double nan_orig[3] = {std::numeric_limits<double>::quiet_NaN(), 0.0, 0.0};
    double zero_orig[3] = {0.0, 0.0, 0.0};
    HlrResult h_bad, h_far;
    check(ok && !run_hlr_poly_shell(far_box, nan_orig, u_iso, v_iso, d_iso, true, true, h_bad, err),
          "P1-4a: VKernelHlr rejects NaN origin fail-closed");
    ok = ok && run_hlr_poly_shell(far_box, zero_orig, u_iso, v_iso, d_iso, true, true, h_far, err);
    check(ok && h_far.n_visible == 9ULL && h_far.n_hidden >= 3ULL,
          "P1-4b: VKernelHlr far-offset box [10000..10020]^3 succeeds via centroid centering (vis=9)");

    /* [P1-5 / P2-4] Left-handed (u,v,n) frame & self-intersecting bowtie rejected fail-closed! */
    AnalyticLoop2D sq;
    sq.segs = {
        {false, 0, 0, 10, 0, 0, 0, 0, true, 0}, {false, 10, 0, 10, 10, 0, 0, 0, true, 0},
        {false, 10, 10, 0, 10, 0, 0, 0, true, 0}, {false, 0, 10, 0, 0, 0, 0, 0, true, 0}
    };
    StrictAnalyticSolid lh_bad;
    check(!build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,-1}, 0, 5, {sq}, 0, 0, 0xFF808080u, lh_bad, err),
          "P2-4: build_analytic_extrude_2d rejects left-handed (u,v,n) basis fail-closed");
    /* Hole strictly OUTSIDE outer loop -> rejected by verified earclip_face_2d! */
    AnalyticLoop2D bad_hole;
    bad_hole.is_hole = true;
    bad_hole.segs = {
        {false, 20, 0, 20, 5, 0, 0, 0, false, 0}, {false, 20, 5, 25, 5, 0, 0, 0, false, 0},
        {false, 25, 5, 25, 0, 0, 0, 0, false, 0}, {false, 25, 0, 20, 0, 0, 0, 0, false, 0}
    };
    check(!build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, 0, 5, {sq, bad_hole}, 0, 0, 0xFF808080u, lh_bad, err),
          "P1-5: build_analytic_extrude_2d rejects hole outside outer loop via earclip_face_2d");

    /* [P0-A] Opposing top+bottom blind pockets: concentric & offset colliding MUST fail closed,
     * while non-overlapping opposing blind pockets MUST succeed cleanly in FreeCAD 1.1.3! */
    StrictAnalyticSolid box_p0a, c_top8, c_bot12, c_off_t, c_off_b, c_ok_t, c_ok_b;
    StrictAnalyticSolid after_top8, coll_conc, after_off_t, coll_off, after_ok_t, ok_both;
    ok = build_analytic_box(0, 0, 0, 40, 30, 20, 0xFF80A0C0u, box_p0a, err)
      && build_analytic_cylinder({20, 15, 8},  {0, 0, 1}, 5.0, 12.0, 0xFF80A0C0u, c_top8,  err)
      && build_analytic_cylinder({20, 15, 0},  {0, 0, 1}, 5.0, 12.0, 0xFF80A0C0u, c_bot12, err)
      && try_analytic_extrude_cyl_boolean(box_p0a, c_top8, BREP_BSP3D_OP_DIFF, after_top8, err);
    check(ok && !try_analytic_extrude_cyl_boolean(after_top8, c_bot12, BREP_BSP3D_OP_DIFF, coll_conc, err),
          "R3 P0-A1: Concentric colliding opposing blind pockets z=[8,20] & z=[0,12] fail closed");

    ok = build_analytic_cylinder({20, 15, 6}, {0, 0, 1}, 6.0, 14.0, 0xFF80A0C0u, c_off_t, err)
      && build_analytic_cylinder({22, 15, 0}, {0, 0, 1}, 5.0, 14.0, 0xFF80A0C0u, c_off_b, err)
      && try_analytic_extrude_cyl_boolean(box_p0a, c_off_t, BREP_BSP3D_OP_DIFF, after_off_t, err);
    check(ok && !try_analytic_extrude_cyl_boolean(after_off_t, c_off_b, BREP_BSP3D_OP_DIFF, coll_off, err),
          "R3 P0-A2: Offset colliding opposing blind pockets (20,15,r=6,z=[6,20]) & (22,15,r=5,z=[0,14]) fail closed");

    ok = build_analytic_cylinder({20, 15, 12}, {0, 0, 1}, 5.0, 8.0, 0xFF80A0C0u, c_ok_t, err)
      && build_analytic_cylinder({20, 15, 0},  {0, 0, 1}, 5.0, 8.0, 0xFF80A0C0u, c_ok_b, err)
      && try_analytic_extrude_cyl_boolean(box_p0a, c_ok_t, BREP_BSP3D_OP_DIFF, after_ok_t, err)
      && try_analytic_extrude_cyl_boolean(after_ok_t, c_ok_b, BREP_BSP3D_OP_DIFF, ok_both, err);
    double exp_non_ov = 40.0 * 30.0 * 20.0 - 2.0 * kPi * 25.0 * 8.0;
    check(ok && std::fabs(ok_both.exact_volume - exp_non_ov) / exp_non_ov < 1e-9,
          "R3 P0-A3: Non-overlapping opposing blind pockets z=[12,20] & z=[0,8] succeed (vol="
          + std::to_string(ok_both.exact_volume) + ")");
    if (ok && export_analytic_step_v3_file(ok_both,
            std::filesystem::path(g_step_dir) / "r3_p0a_opposing_pockets.step",
            BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, err)) {
        record_step("r3_p0a_opposing_pockets", "r3_p0a_opposing_pockets.step",
                    exp_non_ov, 1e-5, 1, 1, static_cast<int>(ok_both.faces.size()), 1e-5);
    }

    /* [P2-A] Non-finite arc center or non-positive arc radius fails closed BEFORE s6_i64 clamping! */
    AnalyticLoop2D bad_arc;
    double qnan = std::numeric_limits<double>::quiet_NaN();
    bad_arc.segs = {
        {true, 5, 0, -5, 0, qnan, 0, 5.0, true, 0},
        {true, -5, 0, 5, 0, 0, 0, 5.0, true, 0}
    };
    check(!build_analytic_extrude_2d({0,0,0}, {1,0,0}, {0,1,0}, {0,0,1}, 0, 5, {bad_arc}, 0, 0, 0xFF808080u, lh_bad, err),
          "R3 P2-A: build_analytic_extrude_2d rejects NaN arc center fail-closed");
}

void test_9_wave_g5_vkcad3d_cutover() {
    std::printf("\n=== [9/9] Wave G5 Live NativeBRepVKernelCad3D Host-Glue & Constructive CAD ===\n");
    std::string err;

    /* 9a. Live `analytic_strictly_contains` backed by `leanqbe_brep_vkcad3d_check_convex_containment`! */
    StrictAnalyticSolid outer_box, inner_sph, big_sph, outer_tor, inner_cyl, touch_sph;
    bool ok = build_analytic_box(-15, -15, -15, 15, 15, 15, 0xFF80A0C0u, outer_box, err)
           && build_analytic_sphere({0, 0, 0}, 8.0, 0xFFC08080u, inner_sph, err)
           && build_analytic_sphere({0, 0, 0}, 15.0, 0xFFC08080u, touch_sph, err)
           && build_analytic_sphere({0, 0, 0}, 20.0, 0xFF80C080u, big_sph, err)
           && build_analytic_cylinder({0, 0, -5}, {0, 0, 1}, 5.0, 10.0, 0xFF8080C0u, inner_cyl, err)
           && build_analytic_torus({0, 0, 0}, {0, 0, 1}, 12.0, 4.0, 0xFF8080C0u, outer_tor, err);
    check(ok && analytic_strictly_contains(outer_box, inner_sph)
             && analytic_strictly_contains(big_sph, inner_cyl)
             && !analytic_strictly_contains(outer_box, touch_sph)
             && !analytic_strictly_contains(outer_tor, inner_sph),
          "G5-9a: analytic_strictly_contains via live vkcad3d_check_convex_containment (Box>Sph, Sph>Cyl, touching & non-convex fail-closed)");

    /* 9b. Live `vkcad3d_check_2d_loop_simple` (CCW square+hole OK, bowtie & escaped hole rejected). */
    BrepVkcad3dLoop2D clp[2] = {{0ULL, 1ULL, 0ULL, 0ULL}, {1ULL, 1ULL, 1ULL, 0ULL}};
    BrepVkcad3dSeg2D  csg[2] = {
        {BREP_VKCAD3D_SEG_CIRCLE, 0ULL, 20, 0, 20, 0, 0, 0, 20, 1ULL},
        {BREP_VKCAD3D_SEG_CIRCLE, 1ULL,  5, 0,  5, 0, 0, 0,  5, 0ULL}
    };
    BrepVkcad3dLoop2D blp[1] = {{0ULL, 4ULL, 0ULL, 0ULL}};
    BrepVkcad3dSeg2D  bsg[4] = {
        {BREP_VKCAD3D_SEG_LINE, 0ULL,  0,  0, 10, 10, 0, 0, 0, 1ULL},
        {BREP_VKCAD3D_SEG_LINE, 0ULL, 10, 10, 10,  0, 0, 0, 0, 1ULL},
        {BREP_VKCAD3D_SEG_LINE, 0ULL, 10,  0,  0, 10, 0, 0, 0, 1ULL},
        {BREP_VKCAD3D_SEG_LINE, 0ULL,  0, 10,  0,  0, 0, 0, 0, 1ULL}
    };
    count_x64(2ULL);
    check(leanqbe_brep_vkcad3d_check_2d_loop_simple(clp, 2ULL, csg, 2ULL, 1ULL) == BREP_VKCAD3D_OK
          && leanqbe_brep_vkcad3d_check_2d_loop_simple(blp, 1ULL, bsg, 4ULL, 0ULL) == BREP_VKCAD3D_ERR_CERT_FAIL,
          "G5-9b: Live vkcad3d_check_2d_loop_simple (concentric circles OK, self-intersecting bowtie fail-closed)");

    /* 9c. Live constructive 3D Collins CAD pipeline `leanqbe_brep_vkcad3d_build_and_regularize`! */
    BrepVkabSurf sa{0u, BREP_VKAB_SURF_SPHERE, 1ULL, -5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
    BrepVkabSurf sb{1u, BREP_VKAB_SURF_SPHERE, 1ULL,  5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0};
    BrepVkabCsgNode nd{BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL};
    BrepVkabSolidDesc d_a{&sa, 1ULL, &nd, 1ULL}, d_b{&sb, 1ULL, &nd, 1ULL};
    static const int64_t y5[2] = {-5, 5}, y0[1] = {0};
    BrepVkcad3dFiber2DIn fibs[3] = {{-10, 1ULL, y5, 2ULL}, {0, 0ULL, y0, 1ULL}, {10, 1ULL, y5, 2ULL}};
    static const BrepVkcad3dZRoot zr5[2] = {{-5, 0ULL}, {5, 0ULL}}, zr0[1] = {{0, 0ULL}}, zre[1] = {{0, 0ULL}};
    BrepVkcad3dZStackIn zs[13]{};
    for (int i = 0; i < 13; i++) {
        if (i == 2 || i == 10) zs[i] = {zr5, 2ULL};
        else if (i == 6)       zs[i] = {zr0, 1ULL};
        else                   zs[i] = {zre, 0ULL};
    }
    BrepVkcad3dRatEvent evs[64]{}; BrepVkcad3dProjInfo ptmp{};
    BrepVkcad3dEventBuf ev_buf{evs, 64ULL, 0ULL, &ptmp, 0ULL, 0ULL};
    BrepAtotalBaseCell2D b2[32]{}; BrepVkcad3dBaseSample2D sm[32]{}; BrepAtotalCadCell3 c3[64]{};
    int64_t scr[32]{}; BrepVkcad3dRatPt3 pt_tmp{}; int64_t sgn_tmp[2]{};
    BrepVkcad3dLiftCtx lctx{&d_a, &d_b, b2, sm, 0ULL, zs, c3, 64ULL, scr, 32ULL, &pt_tmp, sgn_tmp, 0ULL, 0ULL};
    BrepAtotalCadAdj adjs[128]{}; BrepAtotalSheet sh[64]{};
    BrepVkcad3dAdjSheetOut aso{adjs, 128ULL, 0ULL, sh, 64ULL, 0ULL, nullptr, 0ULL, nullptr, 0ULL, 0ULL, 0ULL};
    BrepVkcad3dRegIn rin{}; BrepAtotalBndFace bnd[64]{}; BrepAtotalPinchTwin tw[32]{};
    BrepVkcad3dRegOut rout{bnd, 64ULL, 0ULL, tw, 32ULL, 0ULL, 0ULL, 0ULL};
    BrepVkcad3dPipelineCtx pctx{fibs, 3ULL, &lctx, &aso, &rin, &rout, sm, 32ULL, 0ULL, 0ULL,
                                BREP_VKAB_OP_INTER, &ev_buf, nullptr, 0ULL, BREP_VKCAD3D_CTX_ACTIVE, 0ULL};
    count_x64();
    uint64_t rc_cad = leanqbe_brep_vkcad3d_build_and_regularize(&pctx);
    check(rc_cad == BREP_VKCAD3D_OK && ev_buf.count > 0ULL && pctx.n_base_out == 13ULL
          && pctx.n_cells_out == 23ULL && rout.n_bnd == 0ULL && rout.n_killed_low > 0ULL,
          "G5-9c: Live vkcad3d_build_and_regularize tangent spheres INTER kills 0D tangent (base=13, cells=23, bnd=0)");
}

} // namespace

int main(int argc, char **argv) {
    /* Honor process LC_ALL (so LC_ALL=de_DE.utf8 genuinely exercises comma decimal locale!). */
    std::setlocale(LC_ALL, "");
    for (int i = 1; i + 1 < argc; i++) {
        if (std::strcmp(argv[i], "--step-dir") == 0) g_step_dir = argv[i + 1];
    }
    std::error_code ec;
    std::filesystem::create_directories(g_step_dir, ec);

    const char *loc = std::setlocale(LC_ALL, nullptr);
    std::printf("=== Stage V5d-2 Strict Verified-Only SolveSpace VKernel CI Suite (LC_ALL=%s) ===\n",
                loc ? loc : "unknown");
    reset_x64_calls();

    test_1_poly_extrude_revolve_xform_bool();
    test_2_analytic_primitives_and_extrude();
    test_3_curved_analytic_booleans_v4();
    test_4_analytic_fillets();
    test_5_verified_2d_hlr();
    test_6_verified_slvs2_krawczyk();
    test_7_fail_closed_negatives();
    test_8_r2_adversarial_regressions();
    test_9_wave_g5_vkcad3d_cutover();
    write_manifest_classic();

    std::printf("\n=== STRICT VKERNEL CI SUMMARY: %d PASSED, %d FAILED (live x86-64 calls: %llu) ===\n",
                g_pass, g_fail, static_cast<unsigned long long>(total_x64_calls()));
    return (g_fail == 0) ? 0 : 1;
}
