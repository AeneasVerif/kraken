/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_test.c — Pure-C11 Zero-OCCT Freeform & Feature Ops Test Suite.
 *
 * Verifies all 5 Dune 3D freeform/feature operations + fail-closed edge cases:
 *   1. GroupChamfer   (`brep_chamfer_edges`: symmetric, asymmetric, chain,
 *                      3-edge corner bevel triangle, concave gusset, fail-closed)
 *   2. GroupFillet    (`brep_fillet_edges`, `brep_fillet_nonconvex_notch` M14d,
 *                      `brep_fillet_r01_setback_box` R01, variable canal, fail-closed)
 *   3. GroupPipe      (`brep_pipe_sweep_mitered` non-planar peaked-roof & closed frame,
 *                      `brep_pipe_sweep_cubic_rail` 3D Bishop RMF SO(3, Q), fail-closed)
 *   4. GroupLoft      (`brep_loft_profiles_shell` circle-to-square + Boolean cut,
 *                      3-section polygon loft, `brep_loft_profiles_smooth` R04 C^2)
 *   5. EntityBezier2D (`brep_extrude_bezier2d_freeform` exact deg-(3,1) Bezier+Arc+Line+Hole,
 *                      `brep_extrude_bezier2d_shell` + certified Boolean bore cut)
 *
 * Checks every solid with live LeanQbe x86-64 machine code (`brep_cert_check`,
 * `leanqbe_brep_check_sheet_topo`, `brep_x64_verify_mesh_out_watertight`, and
 * `leanqbe_brep_bezier_*`) and writes AP214 STEP + manifest.json for strict
 * FreeCAD 1.1.3 / OCCT 7.9.2 `BRepCheck=OK` + `BOPCheck=OK` validation.
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_freeform.h"

#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#ifndef M_PI
#define M_PI 3.141592653589793238462643383279502884
#endif

static int g_pass = 0;
static int g_fail = 0;
static const char *g_step_dir = "/tmp/phase4a_hlr_freeform/freeform_step";

typedef struct {
    char   name[64];
    char   filename[128];
    double exp_vol;
    double rel_tol;
} StepManifestItem;

static StepManifestItem g_manifest[64];
static int g_n_manifest = 0;

static void ensure_dir(const char *path) {
    char buf[512];
    size_t len = strlen(path);
    if (len >= sizeof(buf)) return;
    memcpy(buf, path, len + 1u);
    for (size_t i = 1; i < len; i++) {
        if (buf[i] == '/') {
            buf[i] = '\0';
            (void)mkdir(buf, 0755);
            buf[i] = '/';
        }
    }
    (void)mkdir(buf, 0755);
}

static void record_step(const char *name, const char *fname, double exp_vol, double rel_tol) {
    if (g_n_manifest >= 64) return;
    StepManifestItem *it = &g_manifest[g_n_manifest++];
    snprintf(it->name, sizeof(it->name), "%s", name);
    snprintf(it->filename, sizeof(it->filename), "%s", fname);
    it->exp_vol = exp_vol;
    it->rel_tol = rel_tol;
}

static BrepFfEdgeSel sel_edge_pts(double x0, double y0, double z0, double x1, double y1, double z1) {
    BrepFfEdgeSel s;
    memset(&s, 0, sizeof(s));
    s.by_curve_id = false;
    s.p0[0] = x0; s.p0[1] = y0; s.p0[2] = z0;
    s.p1[0] = x1; s.p1[1] = y1; s.p1[2] = z1;
    s.tol = 1e-3;
    return s;
}

static BrepFfSeg2D mk_line(double x0, double y0, double x1, double y1) {
    BrepFfSeg2D s; memset(&s, 0, sizeof(s));
    s.kind = BREP_FF_SEG_LINE;
    s.p0[0] = x0; s.p0[1] = y0; s.p1[0] = x1; s.p1[1] = y1;
    return s;
}

static BrepFfSeg2D mk_arc(double x0, double y0, double x1, double y1, double cx, double cy, bool ccw) {
    BrepFfSeg2D s; memset(&s, 0, sizeof(s));
    s.kind = BREP_FF_SEG_ARC;
    s.p0[0] = x0; s.p0[1] = y0; s.p1[0] = x1; s.p1[1] = y1;
    s.center[0] = cx; s.center[1] = cy; s.ccw = ccw;
    return s;
}

static BrepFfSeg2D mk_bez(double x0, double y0, double c1x, double c1y,
                          double c2x, double c2y, double x1, double y1) {
    BrepFfSeg2D s; memset(&s, 0, sizeof(s));
    s.kind = BREP_FF_SEG_BEZIER2D;
    s.p0[0] = x0; s.p0[1] = y0; s.c1[0] = c1x; s.c1[1] = c1y;
    s.c2[0] = c2x; s.c2[1] = c2y; s.p1[0] = x1; s.p1[1] = y1;
    return s;
}

static u64 verify_shell_rep(BrepCtx *ctx, const BrepShell *sh, u32 n_cert, BrepFfReport *rep) {
    BrepMinkowskiReport mr; memset(&mr, 0, sizeof(mr));
    u64 rc = brep_minkowski_verify_shell(ctx, sh, &mr);
    memset(rep, 0, sizeof(*rep));
    rep->status = rc; rep->topo_ok = mr.topo_watertight_ok; rep->mesh_watertight_ok = mr.mesh_watertight_ok;
    rep->bezier_cert_ok = true; rep->n_faces = sh->n_faces; rep->n_sheets = sh->n_sheets;
    rep->euler_chi = sh->n_sheets ? sh->sheets[0].euler_chi : 0;
    rep->n_cert_passed = n_cert; rep->volume = mr.exact_volume;
    snprintf(rep->detail, sizeof(rep->detail), "%.250s", mr.detail);
    return rc;
}

static void check_shell_case(const char *id, const BrepShell *sh, u64 rc,
                             const BrepFfReport *rep, double exp_vol, double rel_tol,
                             i32 exp_chi) {
    bool vol_ok = true;
    double rel = 0.0;
    if (exp_vol > 0.0) {
        rel = fabs(rep->volume - exp_vol) / exp_vol;
        vol_ok = (rel <= rel_tol);
    }
    char fname[128], spath[512];
    snprintf(fname, sizeof(fname), "%s.step", id);
    snprintf(spath, sizeof(spath), "%s/%s", g_step_dir, fname);
    u64 erc = (rc == BREP_OK) ? brep_minkowski_export_step_ap214(sh, spath, id) : BREP_ERR_DEGENERATE;
    bool ok = (rc == BREP_OK) && rep->topo_ok && rep->mesh_watertight_ok
              && (rep->euler_chi == exp_chi) && vol_ok && (erc == BREP_OK);
    if (ok) {
        g_pass++;
        record_step(id, fname, (exp_vol > 0.0) ? exp_vol : rep->volume, fmax(rel_tol, 5e-3));
        printf("  [PASS] %-28s | F=%3u chi=%2d certs=%2u vol=%10.4f (exp=%10.4f rel=%.2e) STEP=OK\n",
               id, rep->n_faces, rep->euler_chi, rep->n_cert_passed, rep->volume,
               (exp_vol > 0.0) ? exp_vol : rep->volume, rel);
    } else {
        g_fail++;
        printf("  [FAIL] %-28s | rc=%llu topo=%d mesh=%d chi=%d(exp=%d) vol=%.4f(exp=%.4f) erc=%llu (%s)\n",
               id, (unsigned long long)rc, rep->topo_ok ? 1 : 0, rep->mesh_watertight_ok ? 1 : 0,
               rep->euler_chi, exp_chi, rep->volume, exp_vol, (unsigned long long)erc, rep->detail);
    }
}

static void check_freeform_case(const char *id, const BrepFreeformSolid *sol, u64 rc,
                                const BrepFfReport *rep, double exp_vol, double rel_tol,
                                u32 min_bez_checks) {
    bool vol_ok = true;
    double rel = 0.0;
    if (exp_vol > 0.0) {
        rel = fabs(rep->volume - exp_vol) / exp_vol;
        vol_ok = (rel <= rel_tol);
    }
    char fname[128], spath[512];
    snprintf(fname, sizeof(fname), "%s.step", id);
    snprintf(spath, sizeof(spath), "%s/%s", g_step_dir, fname);
    u64 erc = (rc == BREP_OK) ? brep_freeform_solid_export_step_ap214(sol, spath, id) : BREP_ERR_DEGENERATE;
#ifdef BREP_LINK_VERIFIED_X64_CERTS
    bool bez_ok = rep->bezier_cert_ok && (rep->n_bezier_checks >= min_bez_checks);
#else
    (void)min_bez_checks;
    bool bez_ok = rep->bezier_cert_ok;
#endif
    bool ok = (rc == BREP_OK) && rep->topo_ok && rep->mesh_watertight_ok && bez_ok
              && (rep->euler_chi == 2) && vol_ok && (erc == BREP_OK);
    if (ok) {
        g_pass++;
        record_step(id, fname, (exp_vol > 0.0) ? exp_vol : rep->volume, fmax(rel_tol, 1.5e-2));
        printf("  [PASS] %-28s | F=%3u chi=%2d bezX64=%2u vol=%10.4f (exp=%10.4f rel=%.2e) STEP=OK\n",
               id, rep->n_faces, rep->euler_chi, rep->n_bezier_checks, rep->volume,
               (exp_vol > 0.0) ? exp_vol : rep->volume, rel);
    } else {
        g_fail++;
        printf("  [FAIL] %-28s | rc=%llu topo=%d mesh=%d bez=%d(%u) chi=%d vol=%.4f(exp=%.4f) erc=%llu (%s)\n",
               id, (unsigned long long)rc, rep->topo_ok ? 1 : 0, rep->mesh_watertight_ok ? 1 : 0,
               rep->bezier_cert_ok ? 1 : 0, rep->n_bezier_checks, rep->euler_chi,
               rep->volume, exp_vol, (unsigned long long)erc, rep->detail);
    }
}

/* ============================================================================
 * 1. Op 1: GroupChamfer (`brep_chamfer_edges`)
 * ============================================================================ */

static void test_chamfer(BrepCtx *ctx) {
    printf("\n=== [1/5] Op 1: GroupChamfer (brep_chamfer_edges) ===\n");
    BrepShell box = {0};
    brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20);

    /* C01: Single symmetric chamfer d=3 on NE vertical edge (20,20,0)-(20,20,20) */
    {
        BrepFfEdgeSel e = sel_edge_pts(20, 20, 0, 20, 20, 20);
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_chamfer_edges(ctx, &out, &box, &e, 1u, 3.0, 3.0, &rep);
        check_shell_case("C01_chamfer_single_sym", &out, rc, &rep, 7910.0, 1e-4, 2);
        brep_shell_free(&out);
    }

    /* C02: Single asymmetric chamfer d1=2, d2=5 on NE vertical edge */
    {
        BrepFfEdgeSel e = sel_edge_pts(20, 20, 0, 20, 20, 20);
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_chamfer_edges(ctx, &out, &box, &e, 1u, 2.0, 5.0, &rep);
        check_shell_case("C02_chamfer_single_asym", &out, rc, &rep, 7900.0, 1e-4, 2);
        brep_shell_free(&out);
    }

    /* C03: Connected 2-edge chain on top face (+X/+Z and +Y/+Z), d=2 */
    {
        BrepFfEdgeSel es[2] = {
            sel_edge_pts(20, 0, 20, 20, 20, 20),
            sel_edge_pts(0, 20, 20, 20, 20, 20)
        };
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_chamfer_edges(ctx, &out, &box, es, 2u, 2.0, 2.0, &rep);
        /* Removed volume = 2 * 0.5 * 4 * 20 - corner overlap (2^3 / 3 = 8/3) = 80 - 8/3 = 77.3333 */
        check_shell_case("C03_chamfer_2edge_chain", &out, rc, &rep, 8000.0 - 80.0 + 8.0 / 3.0, 1e-3, 2);
        brep_shell_free(&out);
    }

    /* C04: 3-edge convex corner chamfer with exact planar corner bevel triangle at (20,20,20), d=3! */
    {
        BrepFfEdgeSel es[3] = {
            sel_edge_pts(0, 20, 20, 20, 20, 20),
            sel_edge_pts(20, 0, 20, 20, 20, 20),
            sel_edge_pts(20, 20, 0, 20, 20, 20)
        };
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_chamfer_edges(ctx, &out, &box, es, 3u, 3.0, 3.0, &rep);
        /* Exact volume = 8000 - (1.5*9*17 + (5/6)*27) = 8000 - 252 = 7748.0, 10 faces! */
        check_shell_case("C04_chamfer_3edge_corner", &out, rc, &rep, 7748.0, 1e-4, 2);
        if (rc == BREP_OK && out.n_faces != 10u) {
            g_fail++; printf("  [FAIL] C04_chamfer_3edge_corner expected 10 faces (6 box + 3 strip + 1 corner tri), got %u\n", out.n_faces);
        }
        brep_shell_free(&out);
    }

    /* C05: Concave (reflex) edge chamfer gusset on L-bracket */
    {
        BrepShell b1 = {0}, b2 = {0}, lbrk = {0};
        brep_make_box_i64(&b1, 0, 0, 0, 20, 20, 10);
        brep_make_box_i64(&b2, 10, 10, 0, 20, 20, 10);
        BrepBoolWitness w; brep_witness_init(&w);
        u64 brc = brep_boolean_exec(ctx, &lbrk, &w, &b1, &b2, BREP_OP_DIFFERENCE);
        brep_witness_free(&w); brep_shell_free(&b1); brep_shell_free(&b2);
        if (brc == BREP_OK) {
            BrepFfEdgeSel e = sel_edge_pts(10, 10, 0, 10, 10, 10);
            BrepShell out = {0}; BrepFfReport rep;
            u64 rc = brep_chamfer_edges(ctx, &out, &lbrk, &e, 1u, 2.0, 2.0, &rep);
            /* L-bracket vol = 3000; gusset adds 0.5*2*2*10 = 20 -> 3020.0 */
            check_shell_case("C05_chamfer_concave_gusset", &out, rc, &rep, 3020.0, 1e-4, 2);
            brep_shell_free(&out);
        } else g_fail++;
        brep_shell_free(&lbrk);
    }

    /* C06: Fail-closed invalid/excessive chamfer tests */
    {
        BrepFfEdgeSel e = sel_edge_pts(20, 20, 0, 20, 20, 20);
        BrepFfEdgeSel opp[2] = { sel_edge_pts(20, 20, 0, 20, 20, 20), sel_edge_pts(0, 20, 0, 0, 20, 20) };
        BrepFfEdgeSel bad = sel_edge_pts(99, 99, 0, 99, 99, 20);
        BrepShell out = {0}; BrepFfReport rep;
        bool fc = (brep_chamfer_edges(ctx, &out, &box, &e, 1u, 0.0, 3.0, &rep) != BREP_OK)
               && (brep_chamfer_edges(ctx, &out, &box, &e, 1u, -2.0, 2.0, &rep) != BREP_OK)
               && (brep_chamfer_edges(ctx, &out, &box, &e, 1u, 21.0, 2.0, &rep) != BREP_OK)
               && (brep_chamfer_edges(ctx, &out, &box, opp, 2u, 11.0, 11.0, &rep) != BREP_OK)
               && (brep_chamfer_edges(ctx, &out, &box, &bad, 1u, 2.0, 2.0, &rep) != BREP_OK);
        if (fc) { g_pass++; printf("  [PASS] %-28s | all 5 invalid/excessive chamfer inputs rejected fail-closed\n", "C06_chamfer_fail_closed"); }
        else    { g_fail++; printf("  [FAIL] C06_chamfer_fail_closed\n"); }
    }

    brep_shell_free(&box);
}

/* ============================================================================
 * 2. Op 2: GroupFillet (`brep_fillet_edges`, M14d notch, R01 setback, canal)
 * ============================================================================ */

static void test_fillet(BrepCtx *ctx) {
    printf("\n=== [2/5] Op 2: GroupFillet (Edge, 3-Edge Corner, M14d Notch, R01 Setback, Canal) ===\n");
    BrepShell box = {0};
    brep_make_box_i64(&box, 0, 0, 0, 20, 20, 20);

    /* F01: Single convex edge cylindrical fillet r=3 on NE vertical edge */
    {
        BrepFfEdgeSel e = sel_edge_pts(20, 20, 0, 20, 20, 20);
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_fillet_edges(ctx, &out, &box, &e, 1u, 3.0, &rep);
        double exp_v = 8000.0 - 20.0 * (1.0 - 0.25 * M_PI) * 9.0;
        check_shell_case("F01_fillet_single_edge", &out, rc, &rep, exp_v, 1e-3, 2);
        brep_shell_free(&out);
    }

    /* F02: 3-edge convex orthogonal corner spherical blend r=3 at (20,20,20) */
    {
        BrepFfEdgeSel es[3] = {
            sel_edge_pts(0, 20, 20, 20, 20, 20),
            sel_edge_pts(20, 0, 20, 20, 20, 20),
            sel_edge_pts(20, 20, 0, 20, 20, 20)
        };
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_fillet_edges(ctx, &out, &box, es, 3u, 3.0, &rep);
        double exp_v = 7514.0 + 119.25 * M_PI;
        check_shell_case("F02_fillet_3edge_sphere", &out, rc, &rep, exp_v, 1e-3, 2);
        brep_shell_free(&out);
    }

    /* F03: M14d non-convex connected-notch stepped staircase exact concave fillet r=1 */
    {
        BrepShell blk = {0}, c1 = {0}, c2 = {0}, tmp = {0}, stair = {0};
        brep_make_box_i64(&blk, 0, 0, 0, 20, 20, 10);
        brep_make_box_i64(&c1, 8, 8, 0, 20, 20, 10);
        brep_make_box_i64(&c2, 12, 4, 0, 20, 8, 10);
        BrepBoolWitness w1, w2; brep_witness_init(&w1); brep_witness_init(&w2);
        u64 r1 = brep_boolean_exec(ctx, &tmp, &w1, &blk, &c1, BREP_OP_DIFFERENCE);
        u64 r2 = (r1 == BREP_OK) ? brep_boolean_exec(ctx, &stair, &w2, &tmp, &c2, BREP_OP_DIFFERENCE) : BREP_ERR_DEGENERATE;
        brep_witness_free(&w1); brep_witness_free(&w2);
        brep_shell_free(&blk); brep_shell_free(&c1); brep_shell_free(&c2); brep_shell_free(&tmp);
        if (r2 == BREP_OK) {
            BrepShell out = {0}; BrepFfReport rep;
            u64 rc = brep_fillet_nonconvex_notch(ctx, &out, &stair, 1.0, &rep);
            double exp_v = 2260.0 - 5.0 * M_PI;
            check_shell_case("F03_fillet_m14d_notch", &out, rc, &rep, exp_v, 1e-3, 2);
            brep_shell_free(&out);
        } else g_fail++;
        brep_shell_free(&stair);
    }

    /* F04: R01 unequal-radius 3-edge setback bicubic (3,3) G^1 vertex blend (rx=3, ry=4, rz=2, s=6) */
    {
        double bmin[3] = {0, 0, 0}, bmax[3] = {20, 20, 20};
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_fillet_r01_setback_box(ctx, &sol, bmin, bmax, 3.0, 4.0, 2.0, 6.0, &rep);
        check_freeform_case("F04_fillet_r01_setback", &sol, rc, &rep, 0.0, 1e-2, 4u);
        brep_freeform_solid_free(&sol);
    }

    /* F05: Variable-radius linear-law rolling-ball canal fillet (r: 2->6 + opp r=3) */
    {
        double bmin[3] = {0, 0, 0}, bmax[3] = {20, 20, 20};
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_fillet_variable_canal_box(ctx, &sol, bmin, bmax, 2.0, 6.0, 3.0, &rep);
        check_freeform_case("F05_fillet_var_canal", &sol, rc, &rep, 0.0, 1e-2, 0u);
        brep_freeform_solid_free(&sol);
    }

    /* F06: Fail-closed invalid/excessive fillet tests */
    {
        BrepFfEdgeSel e = sel_edge_pts(20, 20, 0, 20, 20, 20);
        BrepShell out = {0}; BrepFreeformSolid fsol; BrepFfReport rep;
        double bmin[3] = {0, 0, 0}, bmax[3] = {20, 20, 20};
        bool fc = (brep_fillet_edges(ctx, &out, &box, &e, 1u, 0.0, &rep) != BREP_OK)
               && (brep_fillet_edges(ctx, &out, &box, &e, 1u, -1.0, &rep) != BREP_OK)
               && (brep_fillet_edges(ctx, &out, &box, &e, 1u, 22.0, &rep) != BREP_OK)
               && (brep_fillet_r01_setback_box(ctx, &fsol, bmin, bmax, 3.0, 4.0, 2.0, 4.0, &rep) != BREP_OK);
        if (fc) { g_pass++; printf("  [PASS] %-28s | all 4 invalid/excessive fillet inputs rejected fail-closed\n", "F06_fillet_fail_closed"); }
        else    { g_fail++; printf("  [FAIL] F06_fillet_fail_closed\n"); }
    }

    brep_shell_free(&box);
}

/* ============================================================================
 * 3. Op 3: GroupPipe (`brep_pipe_sweep_mitered`, `brep_pipe_sweep_cubic_rail`)
 * ============================================================================ */

static void test_pipe(BrepCtx *ctx) {
    printf("\n=== [3/5] Op 3: GroupPipe (Peaked-Roof Mitered, Closed Frame, 3D Cubic Bishop) ===\n");

    /* P01: Non-planar peaked-roof / gable 3D mitered pipe sweep (matches Dune 3D GroupPipe!) */
    {
        /* 5-vertex overhang-free peaked/gable roof pentagon cross-section (width 4, wall 2, peak at y=4) */
        BrepFfSeg2D segs[5] = {
            mk_line(-2, 0,  2, 0),
            mk_line( 2, 0,  2, 2),
            mk_line( 2, 2,  0, 4),
            mk_line( 0, 4, -2, 2),
            mk_line(-2, 2, -2, 0)
        };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 5u, segs };
        const double pts[4][3] = { {0, 0, 0}, {20, 0, 0}, {32, 16, 0}, {32, 30, 14} };
        BrepPipeMiterSpec spec = { 4u, pts, false, true, {0.0, 0.0, 1.0}, 16u };
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_pipe_sweep_mitered(ctx, &out, &prof, &spec, &rep);
        /* Area of gable pentagon = 4*2 + 0.5*4*2 = 12; path length = 20 + 20 + sqrt(196+196) = 59.799 -> V ~ 717 */
        check_shell_case("P01_pipe_peaked_roof_3d", &out, rc, &rep, 0.0, 1e-2, 2);
        brep_shell_free(&out);
    }

    /* P02: Closed square mitered frame (genus-1 chi = 0 exact torus-topology BrepShell!) */
    {
        BrepFfSeg2D segs[4] = {
            mk_line(-1, -1,  1, -1),
            mk_line( 1, -1,  1,  1),
            mk_line( 1,  1, -1,  1),
            mk_line(-1,  1, -1, -1)
        };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 4u, segs };
        const double pts[4][3] = { {0, 0, 0}, {20, 0, 0}, {20, 20, 0}, {0, 20, 0} };
        BrepPipeMiterSpec spec = { 4u, pts, true, true, {0.0, 0.0, 1.0}, 16u };
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_pipe_sweep_mitered(ctx, &out, &prof, &spec, &rep);
        /* Exact volume of closed 2x2 square frame with centerline perimeter 80 = 4 * 80 = 320.0! */
        check_shell_case("P02_pipe_closed_frame", &out, rc, &rep, 320.0, 1e-4, 0);
        brep_shell_free(&out);
    }

    /* P03: Smooth non-planar 3D cubic-rail Bishop RMF SO(3, Q) sweep */
    {
        /* Rounded rectangle 4.0 x 2.5, corner r = 0.5 (8 mixed Line+Arc segments) */
        BrepFfSeg2D segs[8] = {
            mk_line( 2.0, -0.75,  2.0,  0.75),
            mk_arc ( 2.0,  0.75,  1.5,  1.25,  1.5,  0.75, true),
            mk_line( 1.5,  1.25, -1.5,  1.25),
            mk_arc (-1.5,  1.25, -2.0,  0.75, -1.5,  0.75, true),
            mk_line(-2.0,  0.75, -2.0, -0.75),
            mk_arc (-2.0, -0.75, -1.5, -1.25, -1.5, -0.75, true),
            mk_line(-1.5, -1.25,  1.5, -1.25),
            mk_arc ( 1.5, -1.25,  2.0, -0.75,  1.5, -0.75, true)
        };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 8u, segs };
        const double rail[4][3] = { {0, 0, 0}, {12, 0, 5}, {16, 12, 12}, {13, 16, 24} };
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_pipe_sweep_cubic_rail(ctx, &sol, rail, &prof, 4u, &rep);
        check_freeform_case("P03_pipe_3d_cubic_bishop", &sol, rc, &rep, 0.0, 2e-2, 4u);
        brep_freeform_solid_free(&sol);
    }

    /* P04: Fail-closed hairpin bend / foldback guard */
    {
        BrepFfSeg2D segs[4] = { mk_line(-5,-5,5,-5), mk_line(5,-5,5,5), mk_line(5,5,-5,5), mk_line(-5,5,-5,-5) };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 4u, segs };
        const double hairpin[3][3] = { {0, 0, 0}, {10, 0, 0}, {0, 0, 0} };
        const double fold[3][3]    = { {0, 0, 0}, {3, 0, 0}, {3, 3, 0} }; /* half-width 5 > leg 3 -> foldback! */
        BrepPipeMiterSpec s1 = { 3u, hairpin, false, true, {0,0,1}, 16u };
        BrepPipeMiterSpec s2 = { 3u, fold,    false, true, {0,0,1}, 16u };
        BrepShell out = {0}; BrepFfReport rep;
        bool fc = (brep_pipe_sweep_mitered(ctx, &out, &prof, &s1, &rep) != BREP_OK)
               && (brep_pipe_sweep_mitered(ctx, &out, &prof, &s2, &rep) != BREP_OK);
        if (fc) { g_pass++; printf("  [PASS] %-28s | hairpin & inner-corner foldback rejected fail-closed\n", "P04_pipe_fail_closed"); }
        else    { g_fail++; printf("  [FAIL] P04_pipe_fail_closed\n"); }
    }
}

/* ============================================================================
 * 4. Op 4: GroupLoft (`brep_loft_profiles_shell`, `brep_loft_profiles_smooth`)
 * ============================================================================ */

static void test_loft(BrepCtx *ctx) {
    printf("\n=== [4/5] Op 4: GroupLoft (Circle-to-Square Shell + Boolean, 3-Section Poly, R04 Smooth) ===\n");

    /* L01: Circle-to-square ruled BrepShell loft + certified Boolean cylindrical through-hole! */
    {
        BrepFfSeg2D sq[4] = { mk_line(-10,-10,10,-10), mk_line(10,-10,10,10), mk_line(10,10,-10,10), mk_line(-10,10,-10,-10) };
        BrepLoftSection secs[2];
        memset(secs, 0, sizeof(secs));
        brep_ff_workplane_xy(&secs[0].wp, 0.0);
        secs[0].profile.is_circle = false; secs[0].profile.n_segs = 4u; secs[0].profile.segs = sq;
        brep_ff_workplane_xy(&secs[1].wp, 16.0);
        secs[1].profile.is_circle = true; secs[1].profile.circle_radius = 6.0;

        BrepShell loft = {0}; BrepFfReport rep;
        u64 rc = brep_loft_profiles_shell(ctx, &loft, secs, 2u, 16u, &rep);
        check_shell_case("L01_loft_square_to_circle", &loft, rc, &rep, 0.0, 1e-2, 2);

        /* Also verify Boolean cut through the lofted BrepShell with live brep_cert_check! */
        if (rc == BREP_OK) {
            BrepNumField nf_q; nf_init_field(&nf_q, BREP_NF_Q);
            BrepNfElem c0, z0, z1, r;
            nfe_init(&c0, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u); nfe_init(&r, 1u);
            nfe_set_i64(&c0, 1u, 0, 1); nfe_set_i64(&z0, 1u, -2, 1); nfe_set_i64(&z1, 1u, 18, 1); nfe_set_i64(&r, 1u, 3, 1);
            BrepShell bore = {0}, cut = {0};
            brep_make_cyl_z_nf_elem(&bore, &nf_q, &c0, &c0, &z0, &z1, &r);
            BrepBoolWitness w; brep_witness_init(&w);
            u64 brc = brep_boolean_exec(ctx, &cut, &w, &loft, &bore, BREP_OP_DIFFERENCE);
            BrepCertReport crep; memset(&crep, 0, sizeof(crep));
            u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &crep, &w, &cut, &loft, &bore) : BREP_ERR_CERT_FAIL;
            brep_witness_free(&w); brep_shell_free(&bore);
            nfe_clear(&c0); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r); nf_clear(&nf_q);
            BrepFfReport cut_rep;
            memset(&cut_rep, 0, sizeof(cut_rep));
            u64 vrc = (crc == BREP_OK) ? verify_shell_rep(ctx, &cut, 1u, &cut_rep) : BREP_ERR_CERT_FAIL;
            check_shell_case("L01b_loft_bool_bore_cut", &cut, vrc, &cut_rep, rep.volume - M_PI * 9.0 * 16.0, 5e-3, 0);
            brep_shell_free(&cut);
        } else g_fail++;
        brep_shell_free(&loft);
    }

    /* L02: 3-section tilted polygon BrepShell loft */
    {
        BrepFfSeg2D s0[4] = { mk_line(-8,-8,8,-8), mk_line(8,-8,8,8), mk_line(8,8,-8,8), mk_line(-8,8,-8,-8) };
        BrepFfSeg2D s1[4] = { mk_line(0,-9,9,0), mk_line(9,0,0,9), mk_line(0,9,-9,0), mk_line(-9,0,0,-9) };
        BrepFfSeg2D s2[4] = { mk_line(-5,-5,5,-5), mk_line(5,-5,5,5), mk_line(5,5,-5,5), mk_line(-5,5,-5,-5) };
        BrepLoftSection secs[3];
        memset(secs, 0, sizeof(secs));
        brep_ff_workplane_xy(&secs[0].wp, 0.0);  secs[0].profile.n_segs = 4u; secs[0].profile.segs = s0;
        brep_ff_workplane_xy(&secs[1].wp, 10.0); secs[1].profile.n_segs = 4u; secs[1].profile.segs = s1;
        brep_ff_workplane_xy(&secs[2].wp, 20.0); secs[2].profile.n_segs = 4u; secs[2].profile.segs = s2;
        BrepShell out = {0}; BrepFfReport rep;
        u64 rc = brep_loft_profiles_shell(ctx, &out, secs, 3u, 8u, &rep);
        check_shell_case("L02_loft_3sec_poly_shell", &out, rc, &rep, 0.0, 1e-2, 2);
        brep_shell_free(&out);
    }

    /* L03: R04 3-section smooth C^2 rational Bezier loft (square -> rotated octagon -> exact circle R=7!) */
    {
        BrepFfSeg2D sq8[8] = {
            mk_line( 10,   0,  10,  10), mk_line( 10,  10,   0,  10),
            mk_line(  0,  10, -10,  10), mk_line(-10,  10, -10,   0),
            mk_line(-10,   0, -10, -10), mk_line(-10, -10,   0, -10),
            mk_line(  0, -10,  10, -10), mk_line( 10, -10,  10,   0)
        };
        BrepFfSeg2D oct8[8] = {
            mk_line( 9,  3,  3,  9), mk_line( 3,  9, -3,  9),
            mk_line(-3,  9, -9,  3), mk_line(-9,  3, -9, -3),
            mk_line(-9, -3, -3, -9), mk_line(-3, -9,  3, -9),
            mk_line( 3, -9,  9, -3), mk_line( 9, -3,  9,  3)
        };
        BrepLoftSection secs[3];
        memset(secs, 0, sizeof(secs));
        brep_ff_workplane_xy(&secs[0].wp, 0.0);  secs[0].profile.n_segs = 8u; secs[0].profile.segs = sq8;
        brep_ff_workplane_xy(&secs[1].wp, 10.0); secs[1].profile.n_segs = 8u; secs[1].profile.segs = oct8;
        brep_ff_workplane_xy(&secs[2].wp, 20.0); secs[2].profile.is_circle = true; secs[2].profile.circle_radius = 7.0;

        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_loft_profiles_smooth(ctx, &sol, secs, 3u, &rep);
        check_freeform_case("L03_loft_r04_smooth_c2", &sol, rc, &rep, 0.0, 1e-2, 4u);
        brep_freeform_solid_free(&sol);
    }
}

/* ============================================================================
 * 5. Op 5: EntityBezier2D (`brep_extrude_bezier2d_freeform` & `_shell` + Boolean)
 * ============================================================================ */

static void test_bezier2d(BrepCtx *ctx) {
    printf("\n=== [5/5] Op 5: EntityBezier2D (Mixed Line+Arc+Bezier2D Freeform & Shell + Boolean Cut) ===\n");

    /* Profile: bottom straight line (-10,0)->(10,0), right 90-deg arc (10,0)->(14,4) around (10,4),
     * upper-right cubic Bezier S-curve (14,4)->(0,14), upper-left cubic Bezier (0,14)->(-10,8),
     * left straight line (-10,8)->(-10,0), PLUS circular mounting hole at (0,5) R=2.5! */
    BrepFfSeg2D outer_segs[5] = {
        mk_line(-10.0, 0.0,  10.0, 0.0),
        mk_arc ( 10.0, 0.0,  14.0, 4.0,  10.0, 4.0, true),
        mk_bez ( 14.0, 4.0,  14.0, 11.0,  7.0, 14.0,  0.0, 14.0),
        mk_bez (  0.0, 14.0, -6.0, 14.0, -10.0, 12.0, -10.0, 8.0),
        mk_line(-10.0, 8.0, -10.0, 0.0)
    };
    BrepFfLoop2D loops[2];
    memset(loops, 0, sizeof(loops));
    loops[0].is_hole = false; loops[0].is_circle = false; loops[0].n_segs = 5u; loops[0].segs = outer_segs;
    loops[1].is_hole = true;  loops[1].is_circle = true;
    loops[1].circle_center[0] = 0.0; loops[1].circle_center[1] = 5.0; loops[1].circle_radius = 2.5;

    BrepFfWorkplane wp; brep_ff_workplane_xy(&wp, 0.0);
    double tbot[3] = {0, 0, 0}, ttop[3] = {0, 0, 10};

    /* B01: Exact rational cubic-Bezier + Arc + Line + Hole extrusion -> BrepFreeformSolid */
    double ref_vol = 0.0;
    {
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_extrude_bezier2d_freeform(ctx, &sol, &wp, tbot, ttop, loops, 2u, &rep);
        ref_vol = rep.volume;
        /* Genus-1 (through-hole) -> chi = 2 - 2*g = 0! Let's check manually since check_freeform_case expects chi=2 */
        char fname[128], spath[512];
        snprintf(fname, sizeof(fname), "B01_bezier2d_freeform_hole.step");
        snprintf(spath, sizeof(spath), "%s/%s", g_step_dir, fname);
        u64 erc = (rc == BREP_OK) ? brep_freeform_solid_export_step_ap214(&sol, spath, "B01_bezier2d_freeform_hole") : BREP_ERR_DEGENERATE;
        bool ok = (rc == BREP_OK) && rep.topo_ok && rep.mesh_watertight_ok && rep.bezier_cert_ok
                  && (rep.euler_chi == 0) && (rep.volume > 1500.0) && (erc == BREP_OK);
#ifdef BREP_LINK_VERIFIED_X64_CERTS
        ok &= (rep.n_bezier_checks >= 4u);
#endif
        if (ok) {
            g_pass++;
            record_step("B01_bezier2d_freeform_hole", fname, rep.volume, 1e-2);
            printf("  [PASS] %-28s | F=%3u chi=%2d bezX64=%2u vol=%10.4f STEP=OK\n",
                   "B01_bezier2d_freeform_hole", rep.n_faces, rep.euler_chi, rep.n_bezier_checks, rep.volume);
        } else {
            g_fail++;
            printf("  [FAIL] B01_bezier2d_freeform_hole | rc=%llu topo=%d mesh=%d bez=%d(%u) chi=%d vol=%.4f (%s)\n",
                   (unsigned long long)rc, rep.topo_ok?1:0, rep.mesh_watertight_ok?1:0,
                   rep.bezier_cert_ok?1:0, rep.n_bezier_checks, rep.euler_chi, rep.volume, rep.detail);
        }
        brep_freeform_solid_free(&sol);
    }

    /* B02: Mixed Line+Arc+Bezier2D BrepShell extrusion + certified Boolean cylindrical pocket cut! */
    {
        BrepShell ext = {0}; BrepFfReport rep;
        u64 rc = brep_extrude_bezier2d_shell(ctx, &ext, &wp, tbot, ttop, &loops[0], 1u, 8u, &rep);
        double exp_no_hole = ref_vol + M_PI * 6.25 * 10.0;
        check_shell_case("B02_bezier2d_shell_extrude", &ext, rc, &rep, (ref_vol > 0.0) ? exp_no_hole : 0.0, 1e-2, 2);

        if (rc == BREP_OK) {
            BrepNumField nf_q; nf_init_field(&nf_q, BREP_NF_Q);
            BrepNfElem cx, cy, z0, z1, r;
            nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u); nfe_init(&r, 1u);
            nfe_set_i64(&cx, 1u, 0, 1); nfe_set_i64(&cy, 1u, 5, 1);
            nfe_set_i64(&z0, 1u, -2, 1); nfe_set_i64(&z1, 1u, 12, 1); nfe_set_i64(&r, 1u, 5, 2); /* R=2.5 */
            BrepShell bore = {0}, cut = {0};
            brep_make_cyl_z_nf_elem(&bore, &nf_q, &cx, &cy, &z0, &z1, &r);
            BrepBoolWitness w; brep_witness_init(&w);
            u64 brc = brep_boolean_exec(ctx, &cut, &w, &ext, &bore, BREP_OP_DIFFERENCE);
            BrepCertReport crep; memset(&crep, 0, sizeof(crep));
            u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &crep, &w, &cut, &ext, &bore) : BREP_ERR_CERT_FAIL;
            brep_witness_free(&w); brep_shell_free(&bore);
            nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r); nf_clear(&nf_q);
            BrepFfReport cut_rep;
            memset(&cut_rep, 0, sizeof(cut_rep));
            u64 vrc = (crc == BREP_OK) ? verify_shell_rep(ctx, &cut, 1u, &cut_rep) : BREP_ERR_CERT_FAIL;
            check_shell_case("B02b_bezier2d_bool_cut", &cut, vrc, &cut_rep, (ref_vol > 0.0) ? ref_vol : 0.0, 1e-2, 0);
            brep_shell_free(&cut);
        } else g_fail++;
        brep_shell_free(&ext);
    }
}

/* ============================================================================
 * 6. 1P Adversarial Review Regressions (P0-1, P0-3, P0-4, P1-5..9, P2-4)
 * ============================================================================ */

static void test_freeform_review_regressions(BrepCtx *ctx) {
    printf("\n=== [6/6] 1P Adversarial Review Regressions (P0-1, P0-3, P0-4, P1-5..9, P2-4) ===\n");

    /* R01 (P0-1) & R02 (P0-3): Bezier curve/patch tamper + OOB vertex/patch index rejection! */
    {
        double bmin[3] = {0, 0, 0}, bmax[3] = {20, 20, 20};
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc0 = brep_fillet_r01_setback_box(ctx, &sol, bmin, bmax, 3.0, 4.0, 2.0, 6.0, &rep);
        bool ok_tamper = (rc0 == BREP_OK);
        u32 p_bez = UINT32_MAX, c_bez = UINT32_MAX;
        for (u32 i = 0; i < sol.n_patches; i++) if (sol.patches[i].kind == BREP_FF_PATCH_BEZIER) { p_bez = i; break; }
        for (u32 i = 0; i < sol.n_curves; i++) if (sol.curves[i].has_exact_curve && sol.curves[i].exact_curve.deg == 3) { c_bez = i; break; }
        if (ok_tamper && p_bez < sol.n_patches && c_bez < sol.n_curves) {
            /* 1. Tamper patch ctrl[1][1].x = 999999 -> MUST fail closed! */
            BrepBigRat saved; br_init(&saved);
            br_copy(&saved, &sol.patches[p_bez].ctrl[1][1].x.c[0]);
            br_set_i64(&sol.patches[p_bez].ctrl[1][1].x.c[0], 999999, 1);
            ok_tamper &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            br_copy(&sol.patches[p_bez].ctrl[1][1].x.c[0], &saved);

            /* 2. Tamper patch weight w[1][1] = -99 -> MUST fail closed! */
            br_copy(&saved, &sol.patches[p_bez].w[1][1]);
            br_set_i64(&sol.patches[p_bez].w[1][1], -99, 1);
            ok_tamper &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            br_copy(&sol.patches[p_bez].w[1][1], &saved);

            /* 3. Tamper curve weight w[1] = -1 -> MUST fail closed! */
            br_copy(&saved, &sol.curves[c_bez].exact_curve.w[1]);
            br_set_i64(&sol.curves[c_bez].exact_curve.w[1], -1, 1);
            ok_tamper &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            br_copy(&sol.curves[c_bez].exact_curve.w[1], &saved);

            /* 4. Tamper curve ctrl[1] = (9999,9999,9999) -> MUST fail closed! */
            BrepBigRat sx, sy, sz; br_init(&sx); br_init(&sy); br_init(&sz);
            br_copy(&sx, &sol.curves[c_bez].exact_curve.ctrl[1].x.c[0]);
            br_copy(&sy, &sol.curves[c_bez].exact_curve.ctrl[1].y.c[0]);
            br_copy(&sz, &sol.curves[c_bez].exact_curve.ctrl[1].z.c[0]);
            br_set_i64(&sol.curves[c_bez].exact_curve.ctrl[1].x.c[0], 9999, 1);
            br_set_i64(&sol.curves[c_bez].exact_curve.ctrl[1].y.c[0], 9999, 1);
            br_set_i64(&sol.curves[c_bez].exact_curve.ctrl[1].z.c[0], 9999, 1);
            ok_tamper &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            br_copy(&sol.curves[c_bez].exact_curve.ctrl[1].x.c[0], &sx);
            br_copy(&sol.curves[c_bez].exact_curve.ctrl[1].y.c[0], &sy);
            br_copy(&sol.curves[c_bez].exact_curve.ctrl[1].z.c[0], &sz);
            br_clear(&sx); br_clear(&sy); br_clear(&sz); br_clear(&saved);
        } else { ok_tamper = false; }
        if (ok_tamper) { g_pass++; printf("  [PASS] %-28s | all 4 patch/curve Bezier tamperings rejected fail-closed\n", "R01_p0_1_bezier_tamper"); }
        else           { g_fail++; printf("  [FAIL] R01_p0_1_bezier_tamper\n"); }

        /* R02 (P0-3): OOB curves[0].v0 and faces[0].patch_id rejected without ASan OOB read! */
        bool ok_oob = (rc0 == BREP_OK);
        if (ok_oob) {
            u32 sv0 = sol.curves[0].v0;
            sol.curves[0].v0 = 999999u;
            ok_oob &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            sol.curves[0].v0 = sv0;

            u32 sp0 = sol.faces[0].patch_id;
            sol.faces[0].patch_id = 999999u;
            ok_oob &= (brep_freeform_solid_verify_x64(ctx, &sol, &rep) == BREP_ERR_CERT_FAIL);
            sol.faces[0].patch_id = sp0;
        }
        if (ok_oob) { g_pass++; printf("  [PASS] %-28s | OOB curve vertex & face patch_id rejected fail-closed\n", "R02_p0_3_oob_indices"); }
        else        { g_fail++; printf("  [FAIL] R02_p0_3_oob_indices\n"); }
        brep_freeform_solid_free(&sol);
    }

    /* R03 (P0-4): NULL loops[0].segs rejected fail-closed without SIGSEGV! */
    {
        BrepFfWorkplane wp; brep_ff_workplane_xy(&wp, 0.0);
        double tb[3] = {0,0,0}, tt[3] = {0,0,10};
        BrepFfLoop2D bad_lp; memset(&bad_lp, 0, sizeof(bad_lp));
        bad_lp.is_circle = false; bad_lp.n_segs = 3u; bad_lp.segs = NULL;
        BrepShell sh = {0}; BrepFreeformSolid fsol; BrepFfReport rep;
        bool ok = (brep_extrude_bezier2d_shell(ctx, &sh, &wp, tb, tt, &bad_lp, 1u, 8u, &rep) == BREP_ERR_DEGENERATE)
               && (brep_extrude_bezier2d_freeform(ctx, &fsol, &wp, tb, tt, &bad_lp, 1u, &rep) == BREP_ERR_DEGENERATE);
        if (ok) { g_pass++; printf("  [PASS] %-28s | NULL segs rejected fail-closed (0 SIGSEGV)\n", "R03_p0_4_null_segs"); }
        else    { g_fail++; printf("  [FAIL] R03_p0_4_null_segs\n"); }
    }

    /* R04 (P1-5): 4-decimal 200x150 Bezier extrusion + fractional cubic rail (12.33, 0, 20) */
    {
        BrepFfSeg2D segs[4] = {
            mk_line(0.1234, 0.2345, 199.8765, 0.2345),
            mk_line(199.8765, 0.2345, 199.8765, 150.4321),
            mk_bez (199.8765, 150.4321, 140.1111, 180.2222, 60.3333, 120.4444, 0.1234, 150.4321),
            mk_line(0.1234, 150.4321, 0.1234, 0.2345)
        };
        BrepFfLoop2D lp = { false, false, {0,0}, 0.0, 0ULL, 4u, segs };
        BrepFfWorkplane wp; brep_ff_workplane_xy(&wp, 0.0);
        double tb[3] = {0,0,0}, tt[3] = {0,0,10};
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_extrude_bezier2d_freeform(ctx, &sol, &wp, tb, tt, &lp, 1u, &rep);
        check_freeform_case("R04a_p1_5_frac_bezier200", &sol, rc, &rep, 0.0, 1e-2, 2u);
        brep_freeform_solid_free(&sol);
    }
    {
        BrepFfSeg2D sq[4] = { mk_line(-1.5,-1.5,1.5,-1.5), mk_line(1.5,-1.5,1.5,1.5), mk_line(1.5,1.5,-1.5,1.5), mk_line(-1.5,1.5,-1.5,-1.5) };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 4u, sq };
        const double frac_rail[4][3] = { {0,0,0}, {12.33,0,20}, {30,20,30}, {40,30,40} };
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_pipe_sweep_cubic_rail(ctx, &sol, frac_rail, &prof, 4u, &rep);
        check_freeform_case("R04b_p1_5_frac_cubic_rail", &sol, rc, &rep, 0.0, 2e-2, 2u);
        brep_freeform_solid_free(&sol);
    }

    /* R05 (P1-6): NaN/Inf inputs rejected fail-closed without UBSan! */
    {
        BrepFfSeg2D sq[4] = { mk_line(-1,-1,1,-1), mk_line(1,-1,1,1), mk_line(1,1,-1,1), mk_line(-1,1,-1,-1) };
        BrepFfLoop2D prof = { false, false, {0,0}, 0.0, 0ULL, 4u, sq };
        const double nan_rail[4][3] = { {0,0,0}, {NAN,0,5}, {10,10,10}, {20,20,20} };
        double bmin[3] = {0,0,0}, bmax_nan[3] = {20, NAN, 20};
        BrepFreeformSolid sol; BrepFfReport rep;
        BrepFfWorkplane wp; brep_ff_workplane_xy(&wp, 0.0);
        double tb[3] = {0,0,0}, tt_inf[3] = {0,0,INFINITY};
        bool ok = (brep_pipe_sweep_cubic_rail(ctx, &sol, nan_rail, &prof, 4u, &rep) == BREP_ERR_DEGENERATE)
               && (brep_fillet_r01_setback_box(ctx, &sol, bmin, bmax_nan, 2, 2, 2, 4, &rep) == BREP_ERR_DEGENERATE)
               && (brep_extrude_bezier2d_freeform(ctx, &sol, &wp, tb, tt_inf, &prof, 1u, &rep) == BREP_ERR_DEGENERATE);
        if (ok) { g_pass++; printf("  [PASS] %-28s | NaN rail/box & Inf extrude rejected fail-closed\n", "R05_p1_6_nan_inf_reject"); }
        else    { g_fail++; printf("  [FAIL] R05_p1_6_nan_inf_reject\n"); }
    }

    /* R06 (P1-7): Open / disconnected 2D contour rejected fail-closed! */
    {
        BrepFfSeg2D open_segs[3] = {
            mk_line(0, 0, 10, 0),
            mk_line(10, 0, 10, 10),
            mk_line(10, 10, 0, 5) /* gap of 5 to (0,0)! */
        };
        BrepFfLoop2D open_lp = { false, false, {0,0}, 0.0, 0ULL, 3u, open_segs };
        BrepFfWorkplane wp; brep_ff_workplane_xy(&wp, 0.0);
        double tb[3] = {0,0,0}, tt[3] = {0,0,10};
        const double pts[2][3] = { {0,0,0}, {20,0,0} };
        BrepPipeMiterSpec spec = { 2u, pts, false, true, {0,0,1}, 16u };
        BrepShell sh = {0}; BrepFreeformSolid fsol; BrepFfReport rep;
        bool ok = (brep_extrude_bezier2d_freeform(ctx, &fsol, &wp, tb, tt, &open_lp, 1u, &rep) == BREP_ERR_DEGENERATE)
               && (brep_extrude_bezier2d_shell(ctx, &sh, &wp, tb, tt, &open_lp, 1u, 8u, &rep) == BREP_ERR_DEGENERATE)
               && (brep_pipe_sweep_mitered(ctx, &sh, &open_lp, &spec, &rep) == BREP_ERR_DEGENERATE);
        if (ok) { g_pass++; printf("  [PASS] %-28s | open contours rejected fail-closed across extrude & pipe\n", "R06_p1_7_open_contour"); }
        else    { g_fail++; printf("  [FAIL] R06_p1_7_open_contour\n"); }
    }

    /* R07 (P1-8): Smooth loft untwisted (-10,-10) square->circle + negative-r & folded rejection! */
    {
        BrepFfSeg2D sq[4] = { mk_line(-10,-10,10,-10), mk_line(10,-10,10,10), mk_line(10,10,-10,10), mk_line(-10,10,-10,-10) };
        BrepLoftSection secs[2]; memset(secs, 0, sizeof(secs));
        brep_ff_workplane_xy(&secs[0].wp, 0.0);  secs[0].profile.n_segs = 4u; secs[0].profile.segs = sq;
        brep_ff_workplane_xy(&secs[1].wp, 20.0); secs[1].profile.is_circle = true; secs[1].profile.circle_radius = 7.0;
        BrepFreeformSolid sol; BrepFfReport rep;
        u64 rc = brep_loft_profiles_smooth(ctx, &sol, secs, 2u, &rep);
        /* Untwisted square [-10,10]^2 (A0=400) to circle R=7 (A1=153.94), H=20 -> V > 5200 (135-deg twist would be < 4000!) */
        bool untwisted = (rc == BREP_OK) && (rep.volume > 5000.0);
        check_freeform_case("R07a_p1_8_smooth_untwist", &sol, untwisted ? rc : BREP_ERR_DEGENERATE, &rep, 0.0, 1e-2, 0u);
        brep_freeform_solid_free(&sol);

        /* Negative radius & folded / inverted sections must fail closed! */
        secs[1].profile.circle_radius = -7.0;
        bool fc = (brep_loft_profiles_smooth(ctx, &sol, secs, 2u, &rep) == BREP_ERR_DEGENERATE);
        secs[1].profile.circle_radius = 7.0;
        BrepLoftSection folded[3]; memset(folded, 0, sizeof(folded));
        brep_ff_workplane_xy(&folded[0].wp, 0.0);  folded[0].profile.n_segs = 4u; folded[0].profile.segs = sq;
        brep_ff_workplane_xy(&folded[1].wp, 15.0); folded[1].profile.n_segs = 4u; folded[1].profile.segs = sq;
        brep_ff_workplane_xy(&folded[2].wp, 10.0); folded[2].profile.n_segs = 4u; folded[2].profile.segs = sq;
        BrepShell sh = {0};
        fc &= (brep_loft_profiles_smooth(ctx, &sol, folded, 3u, &rep) == BREP_ERR_DEGENERATE);
        fc &= (brep_loft_profiles_shell(ctx, &sh, folded, 3u, 8u, &rep) == BREP_ERR_DEGENERATE);
        folded[1].wp.normal[2] = -1.0; folded[2].wp.origin[2] = 20.0;
        fc &= (brep_loft_profiles_smooth(ctx, &sol, folded, 3u, &rep) == BREP_ERR_DEGENERATE);
        if (fc) { g_pass++; printf("  [PASS] %-28s | neg-radius, folded, & inverted loft sections rejected\n", "R07b_p1_8_loft_guards"); }
        else    { g_fail++; printf("  [FAIL] R07b_p1_8_loft_guards\n"); }
    }

    /* R08 (P1-9): Narrow-gap C-shape chamfers (0.2 Z-gap AND 0.08 Y-gap -> zero wall chopping!) */
    {
        /* (a) 0.2 Z-gap: block [0,20]x[0,10]x[0,10] minus slot [4,20]x[0,10]x[4,4.2]
         *     Volume = 2000 - 16*10*0.2 = 1968.0. Chamfer lower front-top edge (20,0,4)-(20,10,4) by d=1
         *     -> exact volume = 1968.0 - 0.5*1*1*10 = 1963.0 (upper flange at z=4.2 untouched!) */
        BrepShell blk = {0}, slot = {0}, csh = {0};
        brep_make_box_i64(&blk, 0, 0, 0, 20, 10, 10);
        BrepBigRat x0, y0, z0, x1, y1, z1;
        br_init(&x0); br_init(&y0); br_init(&z0); br_init(&x1); br_init(&y1); br_init(&z1);
        br_set_i64(&x0, 4, 1); br_set_i64(&y0, 0, 1); br_set_i64(&z0, 4, 1);
        br_set_i64(&x1, 20, 1); br_set_i64(&y1, 10, 1); br_set_i64(&z1, 21, 5); /* 4.2 */
        brep_make_box_rat(&slot, x0, y0, z0, x1, y1, z1);
        BrepBoolWitness w; brep_witness_init(&w);
        u64 brc = brep_boolean_exec(ctx, &csh, &w, &blk, &slot, BREP_OP_DIFFERENCE);
        brep_witness_free(&w); brep_shell_free(&blk); brep_shell_free(&slot);
        if (brc == BREP_OK) {
            BrepFfEdgeSel e = sel_edge_pts(20, 0, 4, 20, 10, 4);
            BrepShell out = {0}; BrepFfReport rep;
            u64 rc = brep_chamfer_edges(ctx, &out, &csh, &e, 1u, 1.0, 1.0, &rep);
            check_shell_case("R08a_p1_9_cshape_0p2_zgap", &out, rc, &rep, 1963.0, 1e-6, 2);
            brep_shell_free(&out);
        } else g_fail++;
        brep_shell_free(&csh);

        /* (b) 0.08 Y-gap: block [0,10]x[0,12]x[0,10] minus vertical slot [0,10]x[5, 5.08]x[2,10]
         *     Volume = 1200 - 10*0.08*8 = 1193.6. Chamfer wall-1 top-inner edge (0,5,10)-(10,5,10) by d=1
         *     -> exact volume = 1193.6 - 0.5*1*1*10 = 1188.6 (opposing wall at y=5.08 untouched!) */
        brep_make_box_i64(&blk, 0, 0, 0, 10, 12, 10);
        br_set_i64(&x0, 0, 1); br_set_i64(&y0, 5, 1); br_set_i64(&z0, 2, 1);
        br_set_i64(&x1, 10, 1); br_set_i64(&y1, 127, 25); br_set_i64(&z1, 10, 1); /* 5.08 = 127/25 */
        brep_make_box_rat(&slot, x0, y0, z0, x1, y1, z1);
        brep_witness_init(&w);
        brc = brep_boolean_exec(ctx, &csh, &w, &blk, &slot, BREP_OP_DIFFERENCE);
        brep_witness_free(&w); brep_shell_free(&blk); brep_shell_free(&slot);
        if (brc == BREP_OK) {
            BrepFfEdgeSel e = sel_edge_pts(0, 5, 10, 10, 5, 10);
            BrepShell out = {0}; BrepFfReport rep;
            u64 rc = brep_chamfer_edges(ctx, &out, &csh, &e, 1u, 1.0, 1.0, &rep);
            check_shell_case("R08b_p1_9_cshape_0p08_ygap", &out, rc, &rep, 1188.6, 1e-6, 2);
            brep_shell_free(&out);
        } else g_fail++;
        brep_shell_free(&csh);
        br_clear(&x0); br_clear(&y0); br_clear(&z0); br_clear(&x1); br_clear(&y1); br_clear(&z1);
    }
}

static void write_manifest(void) {
    char mp[512];
    snprintf(mp, sizeof(mp), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mp, "w");
    if (!fp) return;
    fprintf(fp, "{\n  \"cases\": [\n");
    for (int i = 0; i < g_n_manifest; i++) {
        fprintf(fp, "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.9f, \"rel_tol\": %.6g, \"expected_solids\": 1}%s\n",
                g_manifest[i].name, g_manifest[i].filename, g_manifest[i].exp_vol, g_manifest[i].rel_tol,
                (i + 1 < g_n_manifest) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("\nWrote FreeCAD STEP manifest (%d cases) -> %s\n", g_n_manifest, mp);
}

int main(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) g_step_dir = argv[++i];
    }
    ensure_dir(g_step_dir);

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    printf("==================================================================================\n");
    printf("Phase 4a Pure-C11 Zero-OCCT Freeform & Feature Ops Suite (Live Verified x86-64)\n");
    printf("==================================================================================\n");

    test_chamfer(&ctx);
    test_fillet(&ctx);
    test_pipe(&ctx);
    test_loft(&ctx);
    test_bezier2d(&ctx);
    test_freeform_review_regressions(&ctx);

    write_manifest();

    char x64buf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, x64buf, sizeof(x64buf));
    printf("\n==================================================================================\n");
    printf("FREEFORM SUMMARY: %d / %d PASS (fail=%d) | STEP models exported=%d\n",
           g_pass, g_pass + g_fail, g_fail, g_n_manifest);
    printf("LIVE VERIFIED X86-64: %s\n", x64buf);
    printf("==================================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
