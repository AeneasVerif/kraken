// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Standalone Torture Verification Suite for R06 (SS-315), R07 (SS-1152), and R08:
//   - R06a: Cubic-Bezier Lathe DIFFERENCE Off-Axis Box
//   - R06b: Cubic-Bezier Lathe DIFFERENCE Off-Axis Cylinder
//   - R07:  Exact 2D Arrangement + Winding Regularizer (bow-tie, X NONZERO/EVEN_ODD,
//           TrueType '8' with collinear overlaps + 2 holes, TrueType 'A' with counter-hole)
//           + Native brep_make_extrude_general_rat + 5-part brep_cert_check embossing
//   - R08a: Coincident Cubic-Bezier Extrude Union (R08a-1 same-normal stack merge &
//           R08a-2 opposite-normal wall cancellation + coplanar cap merge)
//   - R08b: Hourglass Lathe with r=0 Pinch Point (R08b-1 2-sheet cone BrepShell +
//           Boolean DIFF 5-part cert_check, R08b-2 2-sheet curved cubic-Bezier RatBrep)
//   - Exports 7 STEP AP214 files for external OCCT/FreeCAD BRepCheck=OK verification.

#include "cag_sketch_r06_r08.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>

using namespace CagRat;
using namespace CagR06R08;

namespace {

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, fmt, ...)                                                   \
    do {                                                                        \
        if (!(cond)) {                                                          \
            std::fprintf(stderr, "  [FAIL] " fmt "\n", ##__VA_ARGS__);          \
            g_fail++;                                                           \
        } else {                                                                \
            std::printf("  [PASS] " fmt "\n", ##__VA_ARGS__);                   \
            g_pass++;                                                           \
        }                                                                       \
    } while (0)

static bool rel_close(double got, double expected, double rel_tol = 0.005) {
    double denom = std::max(1.0, std::fabs(expected));
    return std::fabs(got - expected) / denom <= rel_tol;
}

static bool verify_shell_sheets_live(BrepCtx *ctx, const BrepShell *sh) {
    if (!sh || sh->n_sheets == 0u) return false;
    for (u32 s = 0; s < sh->n_sheets; s++) {
        if (sh->sheets[s].euler_chi > 2 || ((sh->sheets[s].euler_chi & 1) != 0)) return false;
#ifdef BREP_LINK_VERIFIED_X64
        std::vector<BrepX64HalfEdge> hes;
        std::map<u32, u32> tv_map, te_map, fa_map, he_map;
        for (u32 h = 0; h < sh->n_hes; h++) {
            const BrepHalfEdge &bh = sh->hes[h];
            if (sh->faces[bh.face_id].sheet_id != s) continue;
            he_map[h] = (u32)hes.size();
            if (fa_map.find(bh.face_id) == fa_map.end()) fa_map[bh.face_id] = (u32)fa_map.size();
            if (tv_map.find(bh.src_topo_vert) == tv_map.end()) tv_map[bh.src_topo_vert] = (u32)tv_map.size();
            if (tv_map.find(bh.dst_topo_vert) == tv_map.end()) tv_map[bh.dst_topo_vert] = (u32)tv_map.size();
            if (!bh.is_pole && bh.topo_edge_id != UINT32_MAX && te_map.find(bh.topo_edge_id) == te_map.end()) {
                te_map[bh.topo_edge_id] = (u32)te_map.size();
            }
            hes.push_back(BrepX64HalfEdge{});
        }
        auto find_or_fail = [](const std::map<u32, u32> &mp, u32 key, u32 *out_v) -> bool {
            auto it = mp.find(key);
            if (it == mp.end()) return false;
            *out_v = it->second;
            return true;
        };
        for (const auto &kv : he_map) {
            const BrepHalfEdge &bh = sh->hes[kv.first];
            BrepX64HalfEdge &xh = hes[kv.second];
            if (!find_or_fail(tv_map, bh.src_topo_vert, &xh.src_tv) ||
                !find_or_fail(tv_map, bh.dst_topo_vert, &xh.dst_tv) ||
                !find_or_fail(fa_map, bh.face_id, &xh.face_idx) ||
                !find_or_fail(he_map, bh.next_he, &xh.next) ||
                !find_or_fail(he_map, bh.prev_he, &xh.prev)) {
                return false;
            }
            xh.src_gv = bh.src_geom_vert;
            xh.dst_gv = bh.dst_geom_vert;
            xh.topo_edge = UINT32_MAX;
            if (!bh.is_pole && bh.topo_edge_id != UINT32_MAX && !find_or_fail(te_map, bh.topo_edge_id, &xh.topo_edge)) {
                return false;
            }
            xh.geom_curve = bh.geom_curve_id;
            xh.twin = UINT32_MAX;
            if (!bh.is_pole && bh.twin_he != UINT32_MAX && !find_or_fail(he_map, bh.twin_he, &xh.twin)) {
                return false;
            }
            xh.is_pole = bh.is_pole ? 1u : 0u;
        }
        u64 rc = leanqbe_brep_check_sheet_topo(hes.data(), (u64)hes.size(),
                                               (u64)tv_map.size(), (u64)te_map.size(),
                                               (u64)fa_map.size(), (u64)sh->sheets[s].n_hole_rings);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (rc != BREP_OK) return false;
#else
        (void)ctx;
#endif
    }
    return true;
}

static bool certify_boolean_5part(BrepCtx *ctx, const BrepShell *shA, const BrepShell *shB,
                                  u64 op, BrepShell *out_sh, BrepCertReport *rep_out,
                                  double *vol_out, bool *wt_out) {
    if (out_sh) std::memset(out_sh, 0, sizeof(*out_sh));
    BrepBoolWitness wit{};
    brep_witness_init(&wit);
    u64 brc = brep_boolean_exec(ctx, out_sh, &wit, shA, shB, op);
    if (brc != BREP_OK) {
        brep_witness_free(&wit);
        if (out_sh) {
            brep_shell_free(out_sh);
            std::memset(out_sh, 0, sizeof(*out_sh));
        }
        return false;
    }
    BrepCertReport rep{};
    u64 crc = brep_cert_check(ctx, &rep, &wit, out_sh, shA, shB);
    brep_witness_free(&wit);
    if (rep_out) *rep_out = rep;

    bool wt = false;
    double vol = 0.0;
    BrepMeshOut m;
    brep_mesh_init(&m);
    if (brep_export_mesh(ctx, &m, out_sh, 32u, 0ULL) == BREP_OK) {
        vol = brep_mesh_signed_volume(&m);
        wt = (brep_x64_verify_mesh_out_watertight(ctx, &m) == BREP_OK);
    }
    brep_mesh_free(&m);
    if (vol_out) *vol_out = vol;
    if (wt_out) *wt_out = wt;

    return (crc == BREP_OK && rep.status == BREP_OK &&
            rep.cond1_uv_partition_ok && rep.cond2_cross_disjoint_ok &&
            rep.cond3_selection_bijection_ok && rep.cond4_manifold_embedded_ok &&
            rep.cond5_infinity_orient_ok && wt);
}

static void run_r06_tests(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== R06 (SS-315): Cubic-Bezier Lathe Booleans ===\n");
    CubicMeridianProfile vase = MakeDefaultVaseProfile();
    double full_vol = vase.exactFullLatheVolume();

    // Pure lathe sanity check
    RatBrep lathe;
    CagDiagnostic diag;
    CHECK(BuildCubicLathe(vase, &lathe, &diag), "R06 pure cubic lathe builds cleanly");
    RatTopoReport rep;
    CHECK(lathe.verifyLiveX64(ctx, &rep),
          "R06 pure lathe verifyLiveX64 OK (sheets=%u chi=%d tris=%u vol=%.3f exact=%.3f)",
          rep.n_sheets, rep.total_euler_chi, rep.n_tris, rep.signed_volume, full_vol);
    CHECK(rel_close(rep.signed_volume, full_vol), "R06 pure lathe volume within 0.5%%");

    // R06a: Cubic-Bezier Lathe - Off-Axis Box [4,16] x [-3,3] x [-1,13]
    BoxSpec box = { Rat(4), Rat(-3), Rat(-1), Rat(16), Rat(3), Rat(13) };
    RatBrep r06a;
    double vol_a_exact = 0.0;
    CHECK(BuildCubicLatheMinusBox(vase, box, &r06a, &vol_a_exact, &diag),
          "R06a (Lathe - Off-Axis Box) builds cleanly (nf_deg=%u)", r06a.nf.deg);
    RatTopoReport rep_a;
    CHECK(r06a.verifyLiveX64(ctx, &rep_a),
          "R06a verifyLiveX64 OK (F=%u E=%u V=%u chi=%d tris=%u vol=%.3f exact=%.3f)",
          rep_a.n_faces, rep_a.n_topo_edges, rep_a.n_topo_verts, rep_a.total_euler_chi,
          rep_a.n_tris, rep_a.signed_volume, vol_a_exact);
    CHECK(rep_a.x64_sheet_topo_ok && rep_a.x64_mesh_watertight_ok && rep_a.x64_uv_jacobian_ok &&
          rep_a.n_sheets == 1u && rep_a.total_euler_chi == 2,
          "R06a strict 1-sheet genus-0 closed 2-manifold + watertight + UV Jacobian");
    CHECK(rel_close(rep_a.signed_volume, vol_a_exact),
          "R06a volume matches analytical quadrature (got=%.4f expected=%.4f err=%.4f%%)",
          rep_a.signed_volume, vol_a_exact,
          100.0 * std::fabs(rep_a.signed_volume - vol_a_exact) / vol_a_exact);
    std::string step_a = out_dir + "/r06a_lathe_minus_box.step";
    CHECK(r06a.exportStepAP214(step_a.c_str()), "R06a STEP AP214 exported -> %s", step_a.c_str());

    // R06b: Cubic-Bezier Lathe - Off-Axis Cylinder center=(9,0) R=4 z in [-1,13]
    OffAxisCylSpec cyl = { Rat(9), Rat(0), Rat(4), Rat(-1), Rat(13) };
    RatBrep r06b;
    double vol_b_exact = 0.0;
    CHECK(BuildCubicLatheMinusCylinder(vase, cyl, &r06b, &vol_b_exact, &diag),
          "R06b (Lathe - Off-Axis Cylinder) builds cleanly (nf_deg=%u)", r06b.nf.deg);
    RatTopoReport rep_b;
    CHECK(r06b.verifyLiveX64(ctx, &rep_b),
          "R06b verifyLiveX64 OK (F=%u E=%u V=%u chi=%d tris=%u vol=%.3f exact=%.3f)",
          rep_b.n_faces, rep_b.n_topo_edges, rep_b.n_topo_verts, rep_b.total_euler_chi,
          rep_b.n_tris, rep_b.signed_volume, vol_b_exact);
    CHECK(rep_b.x64_sheet_topo_ok && rep_b.x64_mesh_watertight_ok && rep_b.x64_uv_jacobian_ok &&
          rep_b.n_sheets == 1u && rep_b.total_euler_chi == 2,
          "R06b strict 1-sheet genus-0 closed 2-manifold + watertight + UV Jacobian");
    CHECK(rel_close(rep_b.signed_volume, vol_b_exact),
          "R06b volume matches analytical quadrature (got=%.4f expected=%.4f err=%.4f%%)",
          rep_b.signed_volume, vol_b_exact,
          100.0 * std::fabs(rep_b.signed_volume - vol_b_exact) / vol_b_exact);
    std::string step_b = out_dir + "/r06b_lathe_minus_cyl.step";
    CHECK(r06b.exportStepAP214(step_b.c_str()), "R06b STEP AP214 exported -> %s", step_b.c_str());
}

static void run_r07_tests(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== R07 (SS-1152): Exact 2D TrueType Arrangement + Winding Regularizer + Extrude ===\n");
    CagDiagnostic diag;

    // 1. Bow-tie figure-8 self-intersecting single contour
    {
        RatContour2D bowtie;
        bowtie.pts = { RatPt2(0, 0), RatPt2(10, 10), RatPt2(10, 0), RatPt2(0, 10) };
        Regularize2DResult reg;
        CHECK(Regularize2DContoursExact(ctx, { bowtie }, WindingRule::NONZERO, &reg),
              "R07 bow-tie NONZERO regularized (regions=%zu inters=%u area=%.2f twins=%d nest=%d)",
              reg.regions.size(), reg.n_intersections, reg.total_area,
              (int)reg.x64_dcel_twins_ok, (int)reg.x64_nesting_ok);
        CHECK(reg.regions.size() == 2u && rel_close(reg.total_area, 50.0, 1e-9),
              "R07 bow-tie splits into 2 clean simple CCW lobes with exact area 50.0");

        BrepShell sh_bow{};
        CHECK(ExtrudeRegularized2DToShell(ctx, reg, Rat(0), Rat(5), &sh_bow, &diag),
              "R07 bow-tie extruded to native BrepShell (sheets=%u faces=%u)",
              sh_bow.n_sheets, sh_bow.n_faces);
        CHECK(verify_shell_sheets_live(ctx, &sh_bow), "R07 bow-tie live x64 sheet topology OK");
        BrepMeshOut m; brep_mesh_init(&m);
        bool wt = (brep_export_mesh(ctx, &m, &sh_bow, 16u, 0ULL) == BREP_OK) &&
                  (brep_x64_verify_mesh_out_watertight(ctx, &m) == BREP_OK);
        double vol = brep_mesh_signed_volume(&m);
        brep_mesh_free(&m);
        CHECK(wt && rel_close(vol, 250.0, 1e-6), "R07 bow-tie watertight mesh exact volume=%.2f (expected 250.0)", vol);

        // Self-union 5-part brep_cert_check on bow-tie
        BrepShell sh_self{};
        BrepCertReport crep{};
        double svol = 0.0;
        bool swt = false;
        bool cert_ok = certify_boolean_5part(ctx, &sh_bow, &sh_bow, BREP_OP_UNION,
                                             &sh_self, &crep, &svol, &swt);
        CHECK(cert_ok && rel_close(svol, 250.0, 1e-4),
              "R07 bow-tie 5-part brep_cert_check self-UNION OK (vol=%.2f, reason=%s)",
              svol, crep.fail_reason);
        brep_shell_free(&sh_self);
        brep_shell_free(&sh_bow);
    }

    // 2. Overlapping 'X' glyph (tests BOTH NONZERO union -> 12-vert simple loop AND EVEN_ODD -> hole!)
    {
        RatContour2D s1, s2;
        s1.pts = { RatPt2(0, 2), RatPt2(2, 0), RatPt2(12, 10), RatPt2(10, 12) };
        s2.pts = { RatPt2(0, 10), RatPt2(10, 0), RatPt2(12, 2), RatPt2(2, 12) };

        Regularize2DResult reg_nz, reg_eo;
        CHECK(Regularize2DContoursExact(ctx, { s1, s2 }, WindingRule::NONZERO, &reg_nz),
              "R07 'X' NONZERO regularized (regions=%zu outer_verts=%zu holes=%zu area=%.2f)",
              reg_nz.regions.size(),
              reg_nz.regions.empty() ? 0u : reg_nz.regions[0].outer_ccw.size(),
              reg_nz.regions.empty() ? 0u : reg_nz.regions[0].holes_cw.size(),
              reg_nz.total_area);
        CHECK(reg_nz.regions.size() == 1u && reg_nz.regions[0].outer_ccw.size() == 12u &&
              reg_nz.regions[0].holes_cw.empty() && rel_close(reg_nz.total_area, 72.0, 1e-9),
              "R07 'X' NONZERO dissolves interior overlap -> 12-vert simple loop, area 72.0");

        CHECK(Regularize2DContoursExact(ctx, { s1, s2 }, WindingRule::EVEN_ODD, &reg_eo),
              "R07 'X' EVEN_ODD regularized (regions=%zu holes=%zu area=%.2f)",
              reg_eo.regions.size(),
              reg_eo.regions.empty() ? 0u : reg_eo.regions[0].holes_cw.size(),
              reg_eo.total_area);
        CHECK(reg_eo.regions.size() == 4u && rel_close(reg_eo.total_area, 64.0, 1e-9),
              "R07 'X' EVEN_ODD drops center diamond (winding +2) -> 4 arm regions, area 64.0");

        // Concentric same-winding nested squares: NONZERO fills center (area 100), EVEN_ODD punches CW hole (area 64)!
        RatContour2D sq_out, sq_in;
        sq_out.pts = { RatPt2(0, 0), RatPt2(10, 0), RatPt2(10, 10), RatPt2(0, 10) };
        sq_in.pts  = { RatPt2(2, 2), RatPt2(8, 2), RatPt2(8, 8), RatPt2(2, 8) };
        Regularize2DResult reg_sq_nz, reg_sq_eo;
        CHECK(Regularize2DContoursExact(ctx, { sq_out, sq_in }, WindingRule::NONZERO, &reg_sq_nz) &&
              reg_sq_nz.regions.size() == 1u && reg_sq_nz.regions[0].holes_cw.empty() &&
              rel_close(reg_sq_nz.total_area, 100.0, 1e-9),
              "R07 nested CCW squares NONZERO fills center (0 holes, area 100.0)");
        CHECK(Regularize2DContoursExact(ctx, { sq_out, sq_in }, WindingRule::EVEN_ODD, &reg_sq_eo) &&
              reg_sq_eo.regions.size() == 1u && reg_sq_eo.regions[0].holes_cw.size() == 1u &&
              rel_close(reg_sq_eo.total_area, 64.0, 1e-9),
              "R07 nested CCW squares EVEN_ODD extracts CW hole (1 hole, area 64.0)");

        // Extrude X (NONZERO) & emboss via Boolean UNION onto base plate [-2,14]x[-2,14]x[-4,0] + 5-part cert_check!
        BrepShell sh_x{}, sh_plate{}, sh_emb{};
        CHECK(ExtrudeRegularized2DToShell(ctx, reg_nz, Rat(0), Rat(4), &sh_x, &diag),
              "R07 'X' NONZERO extruded to native BrepShell (faces=%u)", sh_x.n_faces);
        CHECK(verify_shell_sheets_live(ctx, &sh_x), "R07 'X' live x64 sheet topology OK");
        brep_make_box_i64(&sh_plate, -2, -2, -4, 14, 14, 0);
        BrepCertReport crep{};
        double svol = 0.0; bool swt = false;
        double exp_emb = 16.0 * 16.0 * 4.0 + 72.0 * 4.0; // 1024 + 288 = 1312
        CHECK(certify_boolean_5part(ctx, &sh_plate, &sh_x, BREP_OP_UNION, &sh_emb, &crep, &svol, &swt) &&
              rel_close(svol, exp_emb, 1e-4),
              "R07 'X' embossed on base plate 5-part brep_cert_check OK (vol=%.2f expected=%.2f)",
              svol, exp_emb);
        brep_shell_free(&sh_emb);
        brep_shell_free(&sh_plate);
        brep_shell_free(&sh_x);
    }

    // 3. Overlapping TrueType '8' (collinear overlapping left spine + stepped waist + 2 counter-holes)
    {
        RatContour2D bot_o, bot_h, top_o, top_h;
        bot_o.pts = { RatPt2(0, 0), RatPt2(10, 0), RatPt2(10, 10), RatPt2(0, 10) };
        bot_h.pts = { RatPt2(3, 3), RatPt2(3, 7), RatPt2(7, 7), RatPt2(7, 3) };     // lower CW hole (area 16)
        top_o.pts = { RatPt2(0, 8), RatPt2(9, 8), RatPt2(9, 18), RatPt2(0, 18) };   // collinear x=0 overlap + waist
        top_h.pts = { RatPt2(3, 11), RatPt2(3, 15), RatPt2(6, 15), RatPt2(6, 11) }; // upper CW hole (area 12)

        Regularize2DResult reg8;
        CHECK(Regularize2DContoursExact(ctx, { bot_o, bot_h, top_o, top_h }, WindingRule::NONZERO, &reg8),
              "R07 TrueType '8' regularized (outer_verts=%zu holes=%zu merged_collinear=%u area=%.2f)",
              reg8.regions.empty() ? 0u : reg8.regions[0].outer_ccw.size(),
              reg8.regions.empty() ? 0u : reg8.regions[0].holes_cw.size(),
              reg8.n_merged_collinear, reg8.total_area);
        // Outer: 10*10 + 9*10 - 9*2 = 172; holes: 16 + 12 = 28; net area = 144.0
        CHECK(reg8.regions.size() == 1u && reg8.regions[0].outer_ccw.size() == 6u &&
              reg8.regions[0].holes_cw.size() == 2u && reg8.n_merged_collinear >= 2u &&
              rel_close(reg8.total_area, 144.0, 1e-9),
              "R07 TrueType '8' merges collinear spine -> 6-vert outer + 2 CW holes, area 144.0");

        BrepShell sh8{}, sh_plate{}, sh_emb8{};
        CHECK(ExtrudeRegularized2DToShell(ctx, reg8, Rat(0), Rat(3), &sh8, &diag),
              "R07 TrueType '8' extruded to native BrepShell (faces=%u chi=%d exact_vol=%.2f)",
              sh8.n_faces, sh8.n_sheets ? sh8.sheets[0].euler_chi : 99, brep_shell_exact_volume(&sh8));
        CHECK(verify_shell_sheets_live(ctx, &sh8), "R07 TrueType '8' live x64 sheet topology OK (genus 2, chi=-2)");
        brep_make_box_i64(&sh_plate, -2, -2, -3, 12, 20, 0);
        BrepCertReport crep{};
        double svol = 0.0; bool swt = false;
        double exp8 = 14.0 * 22.0 * 3.0 + 144.0 * 3.0; // 924 + 432 = 1356
        bool c8_ok = certify_boolean_5part(ctx, &sh_plate, &sh8, BREP_OP_UNION, &sh_emb8, &crep, &svol, &swt);
        double exact_emb8 = brep_shell_exact_volume(&sh_emb8);
        CHECK(c8_ok && rel_close(svol, exp8, 1e-4) && rel_close(exact_emb8, exp8, 1e-4),
              "R07 TrueType '8' embossed on plate 5-part brep_cert_check OK (mesh=%.2f exact=%.2f expected=%.2f wt=%d)",
              svol, exact_emb8, exp8, (int)swt);
        brep_shell_free(&sh_emb8);
        brep_shell_free(&sh_plate);
        brep_shell_free(&sh8);
    }

    // 4. Overlapping TrueType 'A' glyph (3 overlapping strokes + triangular counter-hole) + STEP export!
    {
        RatContour2D leg_l, leg_r, bar;
        leg_l.pts = { RatPt2(0, 0), RatPt2(3, 0), RatPt2(9, 15), RatPt2(6, 15) };
        leg_r.pts = { RatPt2(12, 0), RatPt2(15, 0), RatPt2(9, 15), RatPt2(6, 15) };
        bar.pts   = { RatPt2(3, 4), RatPt2(12, 4), RatPt2(12, 7), RatPt2(3, 7) };

        Regularize2DResult regA;
        CHECK(Regularize2DContoursExact(ctx, { leg_l, leg_r, bar }, WindingRule::NONZERO, &regA),
              "R07 TrueType 'A' regularized (regions=%zu outer_verts=%zu holes=%zu area=%.4f)",
              regA.regions.size(),
              regA.regions.empty() ? 0u : regA.regions[0].outer_ccw.size(),
              regA.regions.empty() ? 0u : regA.regions[0].holes_cw.size(),
              regA.total_area);
        // Exact analytical area of 'A':
        // Left leg = 45, Right leg = 45, overlap top triangle (base 3 at y=15..y=11.25 -> height 3.75) = 5.625,
        // Crossbar part strictly between inner edges (y=4..7): trapezoid width (12-2*4/5 - (3+2*4/5)) = 5.8 at y=4,
        // width 3.4 at y=7, height 3 -> 0.5*(5.8+3.4)*3 = 13.8!
        // Total = 45 + 45 - 5.625 + 13.8 = 98.175!
        double exp_area_a = 98.175;
        CHECK(regA.regions.size() == 1u && regA.regions[0].holes_cw.size() == 1u &&
              regA.regions[0].holes_cw[0].size() == 3u && rel_close(regA.total_area, exp_area_a, 1e-9),
              "R07 TrueType 'A' produces 1 outer CCW loop + 1 triangular CW hole, exact area=%.3f", exp_area_a);

        BrepShell shA{}, sh_plate{}, sh_embA{};
        CHECK(ExtrudeRegularized2DToShell(ctx, regA, Rat(0), Rat(4), &shA, &diag),
              "R07 TrueType 'A' extruded to native BrepShell (faces=%u)", shA.n_faces);
        CHECK(verify_shell_sheets_live(ctx, &shA), "R07 TrueType 'A' live x64 sheet topology OK");

        // Emboss TrueType 'A' onto base plate [-2, 17] x [-2, 17] x [-3, 0] + 5-part cert_check!
        brep_make_box_i64(&sh_plate, -2, -2, -3, 17, 17, 0);
        BrepCertReport crep{};
        double svol = 0.0; bool swt = false;
        double exp_emb_a = 19.0 * 19.0 * 3.0 + exp_area_a * 4.0;
        CHECK(certify_boolean_5part(ctx, &sh_plate, &shA, BREP_OP_UNION, &sh_embA, &crep, &svol, &swt) &&
              rel_close(svol, exp_emb_a, 1e-4),
              "R07 TrueType 'A' embossed on plate 5-part brep_cert_check OK (vol=%.3f expected=%.3f)",
              svol, exp_emb_a);

        // Native brep_export_step + brep_verify_step_watertight + OCCT/FreeCAD AP214 STEP!
        std::string step_ttf_core = out_dir + "/r07_ttf_glyph_core.step";
        std::string step_ttf      = out_dir + "/r07_ttf_glyph.step";
        BrepStepVerifyReport srep{}, srep2{};
        CHECK(brep_export_step(&sh_embA, step_ttf_core.c_str()) == BREP_OK &&
              brep_verify_step_watertight(step_ttf_core.c_str(), &sh_embA, &srep) == BREP_OK && srep.ok,
              "R07 native brep_export_step + brep_verify_step_watertight OK (faces=%u edges=%u naked=%u broken=%u)",
              srep.n_advanced_faces, srep.n_edge_curves, srep.n_naked_edges, srep.n_broken_loops);
        CHECK(ExportBrepShellToStepAP214(&sh_embA, step_ttf.c_str()) &&
              brep_verify_step_watertight(step_ttf.c_str(), &sh_embA, &srep2) == BREP_OK && srep2.ok,
              "R07 AP214 STEP exported & brep_verify_step_watertight OK -> %s", step_ttf.c_str());

        brep_shell_free(&sh_embA);
        brep_shell_free(&sh_plate);
        brep_shell_free(&shA);
    }
}

static void run_r08_tests(BrepCtx *ctx, const std::string &out_dir) {
    std::printf("\n=== R08a: Coincident Cubic-Bezier Extrude Union ===\n");
    CubicCurve2D scurve = { { RatPt2(0, 0), RatPt2(3, 4), RatPt2(7, -2), RatPt2(10, 2) } };

    // R08a-1: Overlapping/stacked same-normal coincident cubic wall merge (z in [0,10] U [5,15])
    {
        CubicExtrudeSpec extA, extB;
        extA.curve = scurve;
        extA.curve_reversed_in_loop = true; // CCW: (10,2)->(0,0) along C_rev, then (0,-5)->(10,-5)
        extA.poly_chain = { RatPt2(0, -5), RatPt2(10, -5) };
        extA.z0 = Rat(0); extA.z1 = Rat(10);

        extB = extA;
        extB.z0 = Rat(5); extB.z1 = Rat(15);

        RatBrep merged;
        CoincidentCubicUnionReport urep;
        CHECK(UnionCoincidentCubicExtrudes(ctx, extA, extB, &merged, &urep),
              "R08a-1 (Same-normal cubic wall merge) succeeded (ndot=%d cubic_faces=%u total_faces=%u)",
              urep.normal_dot, urep.n_cubic_faces_out, urep.n_total_faces_out);
        CHECK(urep.coincident_detected && urep.normal_dot == 1 && urep.x64_coplanar_mergeable_ok &&
              urep.n_cubic_faces_out == 1u && urep.n_total_faces_out == 6u,
              "R08a-1 merged into 1 seamless deg-(3,1) cubic wall + 5 planar faces (0 seams)");

        RatTopoReport trep;
        CHECK(merged.verifyLiveX64(ctx, &trep) && trep.n_sheets == 1u && trep.total_euler_chi == 2,
              "R08a-1 verifyLiveX64 OK (F=%u E=%u V=%u chi=%d vol=%.3f expected=%.3f)",
              trep.n_faces, trep.n_topo_edges, trep.n_topo_verts, trep.total_euler_chi,
              trep.signed_volume, urep.expected_volume);
        CHECK(rel_close(trep.signed_volume, urep.expected_volume),
              "R08a-1 volume matches exact Green's theorem integral");
        std::string step1 = out_dir + "/r08a1_coinc_cubic_stack.step";
        CHECK(merged.exportStepAP214(step1.c_str()), "R08a-1 STEP AP214 exported -> %s", step1.c_str());
    }

    // R08a-2: Side-by-side opposite-normal coincident cubic wall cancellation + coplanar cap merge
    {
        CubicExtrudeSpec extA, extB;
        extA.curve = scurve;
        extA.curve_reversed_in_loop = true; // Below C(u): CCW C(1)->C(0)->(0,-5)->(10,-5)
        extA.poly_chain = { RatPt2(0, -5), RatPt2(10, -5) };
        extA.z0 = Rat(0); extA.z1 = Rat(10);

        extB.curve = scurve;
        extB.curve_reversed_in_loop = false; // Above C(u): CCW C(0)->C(1)->(10,6)->(0,8)
        extB.poly_chain = { RatPt2(10, 6), RatPt2(0, 8) };
        extB.z0 = Rat(0); extB.z1 = Rat(10);

        RatBrep merged;
        CoincidentCubicUnionReport urep;
        CHECK(UnionCoincidentCubicExtrudes(ctx, extA, extB, &merged, &urep),
              "R08a-2 (Opposite-normal cubic cancellation) succeeded (ndot=%d cubic_faces=%u total_faces=%u)",
              urep.normal_dot, urep.n_cubic_faces_out, urep.n_total_faces_out);
        CHECK(urep.coincident_detected && urep.normal_dot == -1 && urep.x64_coplanar_mergeable_ok &&
              urep.n_cubic_faces_out == 0u && urep.n_total_faces_out == 6u,
              "R08a-2 cancelled BOTH internal cubic walls & merged coplanar caps + collinear side walls");

        RatTopoReport trep;
        CHECK(merged.verifyLiveX64(ctx, &trep) && trep.n_sheets == 1u && trep.total_euler_chi == 2,
              "R08a-2 verifyLiveX64 OK (F=%u E=%u V=%u chi=%d vol=%.3f expected=%.3f)",
              trep.n_faces, trep.n_topo_edges, trep.n_topo_verts, trep.total_euler_chi,
              trep.signed_volume, urep.expected_volume);
        CHECK(rel_close(trep.signed_volume, 1200.0, 1e-6) && rel_close(urep.expected_volume, 1200.0, 1e-6),
              "R08a-2 exact volume == 1200.0 (trapezoid 10*(13+11)/2 * 10)");
        std::string step2 = out_dir + "/r08a2_coinc_cubic_side.step";
        CHECK(merged.exportStepAP214(step2.c_str()), "R08a-2 STEP AP214 exported -> %s", step2.c_str());
    }

    std::printf("\n=== R08b: Hourglass Lathe with r = 0 Pinch Point ===\n");
    // R08b-1: Native two-layer BrepShell conical hourglass + Boolean DIFF 5-part cert_check
    {
        BrepShell sh_hg{};
        HourglassConeReport hrep;
        CHECK(BuildHourglassConeShell(ctx, Rat(6), Rat(-10), Rat(0), Rat(6), Rat(10), &sh_hg, &hrep),
              "R08b-1 conical hourglass native BrepShell built (pinch=%d sheets=%u exact=%.4f mesh=%.3f analytical=%.4f)",
              (int)hrep.pinch_detected, hrep.n_sheets, hrep.exact_shell_volume,
              hrep.mesh_volume, hrep.analytical_volume);
        CHECK(hrep.n_sheets == 2u && hrep.x64_sheets_ok && hrep.x64_watertight_ok &&
              rel_close(hrep.exact_shell_volume, hrep.analytical_volume, 0.001) &&
              rel_close(hrep.mesh_volume, hrep.analytical_volume, 0.01),
              "R08b-1 2-sheet conical hourglass passes x64 sheet_topo + watertight + exact volume < 0.1%%");

        std::string step_cone_core = out_dir + "/r08b_hourglass_cone_core.step";
        std::string step_cone      = out_dir + "/r08b_hourglass_cone.step";
        BrepStepVerifyReport srep{}, srep2{};
        CHECK(brep_export_step(&sh_hg, step_cone_core.c_str()) == BREP_OK &&
              brep_verify_step_watertight(step_cone_core.c_str(), &sh_hg, &srep) == BREP_OK && srep.ok,
              "R08b-1 native brep_export_step + brep_verify_step_watertight OK (shells=%u faces=%u naked=%u broken=%u)",
              srep.n_closed_shells, srep.n_advanced_faces, srep.n_naked_edges, srep.n_broken_loops);
        CHECK(ExportBrepShellToStepAP214(&sh_hg, step_cone.c_str()) &&
              brep_verify_step_watertight(step_cone.c_str(), &sh_hg, &srep2) == BREP_OK && srep2.ok,
              "R08b-1 AP214 STEP exported & brep_verify_step_watertight OK -> %s", step_cone.c_str());

        // Certify Boolean DIFFERENCE of 2-sheet hourglass cone against a cutting box z in [5, 12]
        // (truncates upper cone into a frustum while keeping lower cone intact -> exact vol = 11/8 * 120*pi!)
        BrepShell sh_cut{}, sh_diff{};
        brep_make_box_i64(&sh_cut, -8, -8, 5, 8, 8, 12);
        BrepCertReport crep{};
        double dvol = 0.0; bool dwt = false;
        // Lower cone vol = 1/3*pi*36*10 = 120*pi; upper cone kept part (z in [0, 5]) is scaled 1/2 -> 1/8 of 120*pi = 15*pi!
        // Total kept = 135*pi ~= 424.115!
        double exp_diff_vol = (120.0 + 15.0) * 3.14159265358979323846;
        bool diff_ok = certify_boolean_5part(ctx, &sh_hg, &sh_cut, BREP_OP_DIFFERENCE,
                                             &sh_diff, &crep, &dvol, &dwt);
        double exact_diff_vol = brep_shell_exact_volume(&sh_diff);
        CHECK(diff_ok && rel_close(exact_diff_vol, exp_diff_vol, 0.005) &&
              rel_close(dvol, exp_diff_vol, 0.01),
              "R08b-1 conical hourglass DIFFERENCE box 5-part brep_cert_check OK (exact=%.3f mesh=%.3f expected=%.3f)",
              exact_diff_vol, dvol, exp_diff_vol);

        brep_shell_free(&sh_diff);
        brep_shell_free(&sh_cut);
        brep_shell_free(&sh_hg);
    }

    // R08b-2: Curved cubic-Bezier hourglass (RatBrep with 2 closed sheets sharing pole at (0,0,0))
    {
        CubicMeridianProfile lo_prof, hi_prof;
        lo_prof.r[0] = Rat(6); lo_prof.z[0] = Rat(-10);
        lo_prof.r[1] = Rat(5); lo_prof.z[1] = Rat(-6);
        lo_prof.r[2] = Rat(2); lo_prof.z[2] = Rat(-2);
        lo_prof.r[3] = Rat(0); lo_prof.z[3] = Rat(0);

        hi_prof.r[0] = Rat(0); hi_prof.z[0] = Rat(0);
        hi_prof.r[1] = Rat(2); hi_prof.z[1] = Rat(2);
        hi_prof.r[2] = Rat(5); hi_prof.z[2] = Rat(6);
        hi_prof.r[3] = Rat(6); hi_prof.z[3] = Rat(10);

        RatBrep hg_cubic;
        bool pinch = false;
        double exact_vol = 0.0;
        CagDiagnostic diag;
        CHECK(BuildHourglassCubicRatBrep(lo_prof, hi_prof, &hg_cubic, &pinch, &exact_vol, &diag),
              "R08b-2 curved cubic-Bezier hourglass built (pinch=%d exact_vol=%.3f)",
              (int)pinch, exact_vol);
        RatTopoReport trep;
        CHECK(hg_cubic.verifyLiveX64(ctx, &trep) && trep.n_sheets == 2u && trep.total_euler_chi == 4,
              "R08b-2 verifyLiveX64 OK (sheets=%u F=%u E=%u V=%u chi=%d vol=%.3f exact=%.3f)",
              trep.n_sheets, trep.n_faces, trep.n_topo_edges, trep.n_topo_verts,
              trep.total_euler_chi, trep.signed_volume, exact_vol);
        CHECK(trep.x64_sheet_topo_ok && trep.x64_mesh_watertight_ok && trep.x64_uv_jacobian_ok &&
              rel_close(trep.signed_volume, exact_vol),
              "R08b-2 2-sheet curved hourglass watertight + volume within 0.5%% (err=%.4f%%)",
              100.0 * std::fabs(trep.signed_volume - exact_vol) / exact_vol);
        std::string step_cubic = out_dir + "/r08b_hourglass_cubic.step";
        CHECK(hg_cubic.exportStepAP214(step_cubic.c_str()),
              "R08b-2 STEP AP214 exported -> %s", step_cubic.c_str());
    }
}

} // namespace

int main(int argc, char **argv) {
    std::string out_dir = "/tmp/leanqbe_r06_r08_out";
    if (argc > 1 && argv[1] && argv[1][0] != '\0') {
        out_dir = argv[1];
    } else if (const char *env = std::getenv("R06_R08_OUT_DIR")) {
        if (env[0] != '\0') out_dir = env;
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    run_r06_tests(&ctx, out_dir);
    run_r07_tests(&ctx, out_dir);
    run_r08_tests(&ctx, out_dir);

    char stat_buf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, stat_buf, sizeof(stat_buf));
    std::printf("\n============================================================\n");
    std::printf("R06-R08 TORTURE SUMMARY: PASS=%d FAIL=%d\n", g_pass, g_fail);
    std::printf("x64 Telemetry: %s\n", stat_buf);
    std::printf("============================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
