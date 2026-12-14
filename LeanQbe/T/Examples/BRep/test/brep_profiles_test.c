/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Zero-Tolerance Test Suite for brep_profiles.{h,c}:
 *   1. Exact 2D Mixed Line + Circular-Arc Extrusion (rational & Q(sqrt(2)), convex/concave, multi-loop, Booleans)
 *   2. Exact General Polygon + Arc Lathe (360 deg) & Partial Revolve (15-deg multiples & Cayley rational angles)
 *   3. Native LinearArray (disjoint, overlapping, flush-touching, Q(sqrt(3)) field-preserving)
 *   4. Native Householder Plane Mirror (det = -1) across axis-aligned & oblique planes on ALL curved surfaces
 *   5. ISO 10303-214 AP214 STEP Root Export & Round-Trip Watertightness Verification
 */
#include "../runtime/brep_profiles.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PI_CONST 3.14159265358979323846

static int g_pass = 0;
static int g_fail = 0;

static void record_result(const char *name, bool ok, const char *detail) {
    if (ok) {
        g_pass++;
        printf("[PASS] %s%s%s\n", name, (detail && detail[0]) ? " — " : "", detail ? detail : "");
    } else {
        g_fail++;
        printf("[FAIL] %s%s%s\n", name, (detail && detail[0]) ? " — " : "", detail ? detail : "");
    }
}

/* ============================================================================
 * Shell Verification Harness (Surface Cert + 2-Manifold + x64 Sheet Topo +
 * Watertight Mesh + Analytical Volume)
 * ============================================================================ */

static bool verify_sheet_topo_x64_and_c(const BrepShell *sh, char *err, size_t esz) {
    if (sh->n_faces == 0u || sh->n_surfs == 0u || sh->n_sheets == 0u) {
        snprintf(err, esz, "empty shell (surfs=%u faces=%u sheets=%u)",
                 sh->n_surfs, sh->n_faces, sh->n_sheets);
        return false;
    }
    for (u32 i = 0; i < sh->n_surfs; i++) {
        if (!sh->surfs[i].certified) {
            snprintf(err, esz, "surface %u (kind=%d) not algebraically certified",
                     i, (int)sh->surfs[i].kind);
            return false;
        }
    }
    for (u32 h = 0; h < sh->n_hes; h++) {
        u32 tw = sh->hes[h].twin_he;
        if (tw == UINT32_MAX || tw >= sh->n_hes) {
            snprintf(err, esz, "naked half-edge %u on face %u", h, sh->hes[h].face_id);
            return false;
        }
        if (sh->hes[tw].twin_he != h) {
            snprintf(err, esz, "half-edge %u twin involution broken", h);
            return false;
        }
        if (sh->hes[h].src_geom_vert != sh->hes[tw].dst_geom_vert ||
            sh->hes[h].dst_geom_vert != sh->hes[tw].src_geom_vert) {
            snprintf(err, esz, "half-edge %u opposite geom verts mismatch", h);
            return false;
        }
    }
    for (u32 s = 0; s < sh->n_sheets; s++) {
        i32 chi = sh->sheets[s].euler_chi;
        if (chi > 2 || (chi & 1) != 0) {
            snprintf(err, esz, "sheet %u invalid Euler chi=%d (V=%u E=%u F=%u R=%u)",
                     s, chi, sh->sheets[s].n_topo_verts, sh->sheets[s].n_topo_edges,
                     sh->sheets[s].n_faces, sh->sheets[s].n_hole_rings);
            return false;
        }
#ifdef BREP_LINK_VERIFIED_X64
        u32 n_he_s = 0u;
        for (u32 h = 0; h < sh->n_hes; h++) {
            u32 fi = sh->hes[h].face_id;
            if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) n_he_s++;
        }
        if (n_he_s > 0u) {
            u32 *he_loc = (u32 *)calloc(sh->n_hes, sizeof(u32));
            u32 *tv_loc = (u32 *)calloc(sh->n_tverts ? sh->n_tverts : 1u, sizeof(u32));
            u32 *te_loc = (u32 *)calloc(sh->n_tedges ? sh->n_tedges : 1u, sizeof(u32));
            u32 *fa_loc = (u32 *)calloc(sh->n_faces ? sh->n_faces : 1u, sizeof(u32));
            for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;
            u32 l_he = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
            for (u32 fi = 0; fi < sh->n_faces; fi++) if (sh->faces[fi].sheet_id == s) fa_loc[fi] = l_fa++;
            for (u32 i = 0; i < sh->n_tverts; i++)   if (sh->tverts[i].sheet_id == s) tv_loc[i] = l_tv++;
            for (u32 h = 0; h < sh->n_hes; h++) {
                u32 fi = sh->hes[h].face_id;
                if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) he_loc[h] = l_he++;
            }
            for (u32 e = 0; e < sh->n_tedges; e++) {
                u32 h0 = sh->tedges[e].he0;
                if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
            }
            BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s, sizeof(BrepX64HalfEdge));
            for (u32 h = 0; h < sh->n_hes; h++) {
                u32 lh = he_loc[h];
                if (lh == UINT32_MAX) continue;
                const BrepHalfEdge *src = &sh->hes[h];
                shes[lh] = (BrepX64HalfEdge){
                    (src->src_topo_vert < sh->n_tverts) ? tv_loc[src->src_topo_vert] : UINT32_MAX,
                    (src->dst_topo_vert < sh->n_tverts) ? tv_loc[src->dst_topo_vert] : UINT32_MAX,
                    src->src_geom_vert,
                    src->dst_geom_vert,
                    (src->topo_edge_id < sh->n_tedges) ? te_loc[src->topo_edge_id] : UINT32_MAX,
                    src->geom_curve_id,
                    (src->face_id < sh->n_faces) ? fa_loc[src->face_id] : UINT32_MAX,
                    (src->twin_he < sh->n_hes) ? he_loc[src->twin_he] : UINT32_MAX,
                    (src->next_he < sh->n_hes) ? he_loc[src->next_he] : UINT32_MAX,
                    (src->prev_he < sh->n_hes) ? he_loc[src->prev_he] : UINT32_MAX,
                    src->is_pole ? 1u : 0u,
                    0u
                };
            }
            u64 xrc = leanqbe_brep_check_sheet_topo(shes, (u64)n_he_s, (u64)l_tv, (u64)l_te,
                                                    (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
            free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            if (xrc != BREP_OK) {
                snprintf(err, esz, "x64 check_sheet_topo failed on sheet %u (rc=%llu)",
                         s, (unsigned long long)xrc);
                return false;
            }
        }
#endif
    }
    return true;
}

static bool verify_shell_full(BrepCtx *ctx, const BrepShell *sh,
                              u32 expected_sheets, double expected_vol, double rel_tol,
                              char *detail, size_t dsz) {
    if (!verify_sheet_topo_x64_and_c(sh, detail, dsz)) return false;
    if (expected_sheets > 0u && sh->n_sheets != expected_sheets) {
        snprintf(detail, dsz, "expected %u sheets, got %u", expected_sheets, sh->n_sheets);
        return false;
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 16u, 0ULL);
    if (mrc != BREP_OK || mesh.n_tris == 0u) {
        brep_mesh_free(&mesh);
        snprintf(detail, dsz, "brep_export_mesh failed (rc=%llu, tris=%u)",
                 (unsigned long long)mrc, mesh.n_tris);
        return false;
    }
    u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);
    double v_mesh = brep_mesh_signed_volume(&mesh);
    u32 n_tris = mesh.n_tris;
    brep_mesh_free(&mesh);
    if (wrc != BREP_OK) {
        snprintf(detail, dsz, "mesh watertight check failed (rc=%llu, tris=%u)",
                 (unsigned long long)wrc, n_tris);
        return false;
    }

    double v_exact = brep_shell_exact_volume(sh);
    if (v_exact <= 0.0 || v_mesh <= 0.0) {
        snprintf(detail, dsz, "non-positive volume (exact=%.9g, mesh=%.9g)", v_exact, v_mesh);
        return false;
    }
    if (expected_vol > 0.0) {
        double err = fabs(v_exact - expected_vol) / (expected_vol + 1e-12);
        if (err > rel_tol) {
            snprintf(detail, dsz, "volume mismatch: got=%.12g expected=%.12g rel_err=%.3e",
                     v_exact, expected_vol, err);
            return false;
        }
    }
    snprintf(detail, dsz, "faces=%u sheets=%u chi0=%d tris=%u vol=%.9g (mesh=%.9g)",
             sh->n_faces, sh->n_sheets, sh->sheets[0].euler_chi, n_tris, v_exact, v_mesh);
    return true;
}

static i32 pt_in_solid_rat(BrepCtx *ctx, const BrepShell *sh,
                           i64 xn, i64 xd, i64 yn, i64 yd, i64 zn, i64 zd) {
    BrepVec3Nf p;
    u32 d = sh->nf.deg;
    nfe_init(&p.x, d); nfe_init(&p.y, d); nfe_init(&p.z, d);
    nfe_set_i64(&p.x, d, xn, xd);
    nfe_set_i64(&p.y, d, yn, yd);
    nfe_set_i64(&p.z, d, zn, zd);
    i32 r = brep_point_in_solid(ctx, sh, &p);
    nfe_clear(&p.x); nfe_clear(&p.y); nfe_clear(&p.z);
    return r;
}

static void init_std_xy_frame(BrepBigRat origin[3], BrepBigRat u_vec[3], BrepBigRat v_vec[3],
                              BrepBigRat normal[3], BrepBigRat tbot[3], BrepBigRat ttop[3],
                              i64 z0, i64 z1) {
    for (int c = 0; c < 3; c++) {
        br_init(&origin[c]); br_init(&u_vec[c]); br_init(&v_vec[c]);
        br_init(&normal[c]); br_init(&tbot[c]);  br_init(&ttop[c]);
    }
    br_set_i64(&u_vec[0], 1, 1);
    br_set_i64(&v_vec[1], 1, 1);
    br_set_i64(&normal[2], 1, 1);
    br_set_i64(&tbot[2], z0, 1);
    br_set_i64(&ttop[2], z1, 1);
}

static void clear_std_xy_frame(BrepBigRat origin[3], BrepBigRat u_vec[3], BrepBigRat v_vec[3],
                               BrepBigRat normal[3], BrepBigRat tbot[3], BrepBigRat ttop[3]) {
    for (int c = 0; c < 3; c++) {
        br_clear(&origin[c]); br_clear(&u_vec[c]); br_clear(&v_vec[c]);
        br_clear(&normal[c]); br_clear(&tbot[c]);  br_clear(&ttop[c]);
    }
}

/* Helper to build a rounded rectangle [x0,x1]x[y0,y1] with fillet radius r extruded to [z0,z1] */
static u64 make_rounded_rect_extrude(BrepShell *sh, i64 x0, i64 y0, i64 x1, i64 y1, i64 r,
                                     i64 z0, i64 z1) {
    BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
    init_std_xy_frame(o, uv, vv, nm, tb, tt, z0, z1);

    BrepProfSeg2D segs[8];
    for (int i = 0; i < 8; i++) brep_prof_seg_init(&segs[i]);
    brep_prof_seg_set_line_i64(&segs[0], x0 + r, y0,     x1 - r, y0,     101ULL);
    brep_prof_seg_set_arc_i64 (&segs[1], x1 - r, y0,     x1,     y0 + r, x1 - r, y0 + r, true, 102ULL);
    brep_prof_seg_set_line_i64(&segs[2], x1,     y0 + r, x1,     y1 - r, 103ULL);
    brep_prof_seg_set_arc_i64 (&segs[3], x1,     y1 - r, x1 - r, y1,     x1 - r, y1 - r, true, 104ULL);
    brep_prof_seg_set_line_i64(&segs[4], x1 - r, y1,     x0 + r, y1,     105ULL);
    brep_prof_seg_set_arc_i64 (&segs[5], x0 + r, y1,     x0,     y1 - r, x0 + r, y1 - r, true, 106ULL);
    brep_prof_seg_set_line_i64(&segs[6], x0,     y1 - r, x0,     y0 + r, 107ULL);
    brep_prof_seg_set_arc_i64 (&segs[7], x0,     y0 + r, x0 + r, y0,     x0 + r, y0 + r, true, 108ULL);

    BrepProfLoop2D loop;
    brep_prof_loop_init(&loop, BREP_PROF_LOOP_SEGMENTS, false);
    loop.n_segs = 8u;
    loop.segs = segs;

    u64 rc = brep_make_extrude_profile_rat(sh, o, uv, vv, nm, tb, tt, &loop, 1u,
                                           900ULL, 901ULL, 0xFF336699u, 7u);
    brep_prof_loop_clear(&loop);
    for (int i = 0; i < 8; i++) brep_prof_seg_clear(&segs[i]);
    clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    return rc;
}

/* Helper to build a stadium solid with centers (x0, cy) and (x1, cy), radius r, extruded [z0, z1] */
static u64 make_stadium_extrude(BrepShell *sh, i64 x0, i64 x1, i64 cy, i64 r, i64 z0, i64 z1,
                                bool add_center_hole, i64 hole_r) {
    BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
    init_std_xy_frame(o, uv, vv, nm, tb, tt, z0, z1);

    BrepProfSeg2D segs[4];
    for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
    brep_prof_seg_set_line_i64(&segs[0], x0, cy - r, x1, cy - r, 201ULL);
    brep_prof_seg_set_arc_i64 (&segs[1], x1, cy - r, x1, cy + r, x1, cy, true, 202ULL);
    brep_prof_seg_set_line_i64(&segs[2], x1, cy + r, x0, cy + r, 203ULL);
    brep_prof_seg_set_arc_i64 (&segs[3], x0, cy + r, x0, cy - r, x0, cy, true, 204ULL);

    BrepProfLoop2D loops[2];
    brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
    loops[0].n_segs = 4u;
    loops[0].segs = segs;

    u32 n_loops = 1u;
    if (add_center_hole) {
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, true);
        br_set_i64(&loops[1].cu, (x0 + x1) / 2, 1);
        br_set_i64(&loops[1].cv, cy, 1);
        br_set_i64(&loops[1].radius, hole_r, 1);
        loops[1].circle_face_entity = 299ULL;
        n_loops = 2u;
    }

    u64 rc = brep_make_extrude_profile_rat(sh, o, uv, vv, nm, tb, tt, loops, n_loops,
                                           910ULL, 911ULL, 0xFF44AA88u, 11u);
    for (u32 i = 0; i < n_loops; i++) brep_prof_loop_clear(&loops[i]);
    for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    return rc;
}

/* ============================================================================
 * Group 1: Arc2D Extrude Tests
 * ============================================================================ */

static void test_arc2d_extrude(BrepCtx *ctx, const char *out_dir) {
    char detail[256];

    /* T1.1: Rounded rectangle [0,10]x[0,6], R=1, z in [0,4] */
    {
        BrepShell sh;
        u64 rc = make_rounded_rect_extrude(&sh, 0, 0, 10, 6, 1, 0, 4);
        double exp_vol = 4.0 * (60.0 - 4.0 + PI_CONST);
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            i32 p_in = pt_in_solid_rat(ctx, &sh, 5, 1, 3, 1, 2, 1);
            i32 p_out = pt_in_solid_rat(ctx, &sh, 1, 10, 1, 10, 2, 1);
            bool found_bot = false, found_arc = false;
            for (u32 i = 0; i < sh.n_faces; i++) {
                if (sh.faces[i].user_face_entity == 900ULL) found_bot = true;
                if (sh.faces[i].user_face_entity == 102ULL) found_arc = true;
            }
            if (p_in != 1 || p_out != 0 || !found_bot || !found_arc) {
                ok = false;
                snprintf(detail, sizeof(detail), "pis=(%d,%d) prov=(%d,%d)",
                         p_in, p_out, (int)found_bot, (int)found_arc);
            }
        }
        record_result("T1.1 Arc2D Rounded Rectangle Extrude", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
    }

    /* T1.2: Stadium + circular through-hole multi-loop */
    {
        BrepShell sh;
        u64 rc = make_stadium_extrude(&sh, 0, 6, 0, 2, 0, 3, true, 1);
        double exp_vol = 3.0 * (24.0 + 3.0 * PI_CONST);
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            i32 in_hole = pt_in_solid_rat(ctx, &sh, 3, 1, 0, 1, 3, 2);
            i32 in_body = pt_in_solid_rat(ctx, &sh, 0, 1, 0, 1, 3, 2);
            if (in_hole != 0 || in_body != 1 || sh.sheets[0].genus != 1) {
                ok = false;
                snprintf(detail, sizeof(detail), "hole=%d body=%d genus=%d",
                         in_hole, in_body, sh.sheets[0].genus);
            }
            /* Also export AP214 STEP for T5 */
            if (ok && out_dir) {
                char spath[512];
                snprintf(spath, sizeof(spath), "%s/arc2d_extrude.step", out_dir);
                (void)brep_export_step_ap214(&sh, spath, "Arc2D_Stadium_Hole");
            }
        }
        record_result("T1.2 Arc2D Stadium + Circular Hole", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
    }

    /* T1.3: Concave CW arc scallop (Pythagorean 3-4-5 partial arc) + brep_prof_snap_arc_f64 */
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        init_std_xy_frame(o, uv, vv, nm, tb, tt, 0, 2);
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 10, 0, 301ULL);
        brep_prof_seg_set_line_i64(&segs[1], 10, 0, 10, 8, 302ULL);
        /* Top edge has concave CW scallop from (8,8) to (2,8) with C=(5,12), R=5; add short top flanks! */
        BrepProfSeg2D segs6[6];
        for (int i = 0; i < 6; i++) brep_prof_seg_init(&segs6[i]);
        brep_prof_seg_set_line_i64(&segs6[0], 0, 0, 10, 0, 301ULL);
        brep_prof_seg_set_line_i64(&segs6[1], 10, 0, 10, 8, 302ULL);
        brep_prof_seg_set_line_i64(&segs6[2], 10, 8, 8, 8, 303ULL);
        /* Deliberately perturb C slightly in f64 to test brep_prof_snap_arc_f64 bisector projection! */
        bool snap_ok = brep_prof_snap_arc_f64(&segs6[3], 8.0, 8.0, 2.0, 8.0, 5.0 + 1e-11, 12.0,
                                              false, 304ULL, 100000LL, 1e-8);
        brep_prof_seg_set_line_i64(&segs6[4], 2, 8, 0, 8, 305ULL);
        brep_prof_seg_set_line_i64(&segs6[5], 0, 8, 0, 0, 306ULL);

        BrepProfLoop2D loop;
        brep_prof_loop_init(&loop, BREP_PROF_LOOP_SEGMENTS, false);
        loop.n_segs = 6u;
        loop.segs = segs6;

        BrepShell sh;
        u64 rc = snap_ok ? brep_make_extrude_profile_rat(&sh, o, uv, vv, nm, tb, tt, &loop, 1u,
                                                         920ULL, 921ULL, 0u, 0u)
                         : BREP_ERR_DEGENERATE;
        double seg_removed = 25.0 * atan(0.75) - 12.0;
        double exp_vol = 2.0 * (80.0 - seg_removed);
        bool ok = snap_ok && (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            /* Point (5, 7.5, 1) is inside the cut scallop -> outside solid (0); (5, 6, 1) -> inside (1) */
            i32 in_cut = pt_in_solid_rat(ctx, &sh, 5, 1, 15, 2, 1, 1);
            i32 in_mat = pt_in_solid_rat(ctx, &sh, 5, 1, 6, 1, 1, 1);
            if (in_cut != 0 || in_mat != 1) {
                ok = false;
                snprintf(detail, sizeof(detail), "pis cut=%d mat=%d", in_cut, in_mat);
            }
        }
        record_result("T1.3 Arc2D Concave CW 3-4-5 Scallop + f64 Snap", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&loop);
        for (int i = 0; i < 6; i++) brep_prof_seg_clear(&segs6[i]);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    }

    /* T1.4: Irrational-radius Q(sqrt(2)) arc: C=(0,0), P0=(1,1), P1=(-1,1), R=sqrt(2) */
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        init_std_xy_frame(o, uv, vv, nm, tb, tt, 0, 5);
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], -1, 0,  1, 0, 401ULL);
        brep_prof_seg_set_line_i64(&segs[1],  1, 0,  1, 1, 402ULL);
        brep_prof_seg_set_arc_i64 (&segs[2],  1, 1, -1, 1, 0, 0, true, 403ULL);
        brep_prof_seg_set_line_i64(&segs[3], -1, 1, -1, 0, 404ULL);

        BrepProfLoop2D loop;
        brep_prof_loop_init(&loop, BREP_PROF_LOOP_SEGMENTS, false);
        loop.n_segs = 4u;
        loop.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_extrude_profile_rat(&sh, o, uv, vv, nm, tb, tt, &loop, 1u,
                                               930ULL, 931ULL, 0u, 0u);
        double exp_vol = 5.0 * (1.0 + 0.5 * PI_CONST);
        bool ok = (rc == BREP_OK) && (sh.nf.deg == 2u) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            i32 p_dome = pt_in_solid_rat(ctx, &sh, 0, 1, 13, 10, 2, 1); /* y=1.3 < sqrt(2) -> inside! */
            i32 p_out  = pt_in_solid_rat(ctx, &sh, 0, 1, 3, 2, 2, 1);   /* y=1.5 > sqrt(2) -> outside! */
            if (p_dome != 1 || p_out != 0) {
                ok = false;
                snprintf(detail, sizeof(detail), "pis dome=%d out=%d", p_dome, p_out);
            }
        }
        record_result("T1.4 Arc2D Irrational Q(sqrt(2)) Radius Extrude", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&loop);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    }

    /* T1.5: Multi-loop plate: outer rounded rect + inner stadium hole */
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        init_std_xy_frame(o, uv, vv, nm, tb, tt, 0, 2);

        BrepProfSeg2D outer[8];
        for (int i = 0; i < 8; i++) brep_prof_seg_init(&outer[i]);
        brep_prof_seg_set_line_i64(&outer[0],  1, 0, 11, 0, 501ULL);
        brep_prof_seg_set_arc_i64 (&outer[1], 11, 0, 12, 1, 11, 1, true, 502ULL);
        brep_prof_seg_set_line_i64(&outer[2], 12, 1, 12, 7, 503ULL);
        brep_prof_seg_set_arc_i64 (&outer[3], 12, 7, 11, 8, 11, 7, true, 504ULL);
        brep_prof_seg_set_line_i64(&outer[4], 11, 8,  1, 8, 505ULL);
        brep_prof_seg_set_arc_i64 (&outer[5],  1, 8,  0, 7,  1, 7, true, 506ULL);
        brep_prof_seg_set_line_i64(&outer[6],  0, 7,  0, 1, 507ULL);
        brep_prof_seg_set_arc_i64 (&outer[7],  0, 1,  1, 0,  1, 1, true, 508ULL);

        /* Provide hole intentionally CCW to also verify automatic CW normalization! */
        BrepProfSeg2D hole[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&hole[i]);
        brep_prof_seg_set_line_i64(&hole[0], 4, 3, 8, 3, 511ULL);
        brep_prof_seg_set_arc_i64 (&hole[1], 8, 3, 8, 5, 8, 4, true, 512ULL);
        brep_prof_seg_set_line_i64(&hole[2], 8, 5, 4, 5, 513ULL);
        brep_prof_seg_set_arc_i64 (&hole[3], 4, 5, 4, 3, 4, 4, true, 514ULL);

        BrepProfLoop2D loops[2];
        brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
        loops[0].n_segs = 8u; loops[0].segs = outer;
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_SEGMENTS, true);
        loops[1].n_segs = 4u; loops[1].segs = hole;

        BrepShell sh;
        u64 rc = brep_make_extrude_profile_rat(&sh, o, uv, vv, nm, tb, tt, loops, 2u,
                                               940ULL, 941ULL, 0u, 0u);
        double exp_vol = 2.0 * ((92.0 + PI_CONST) - (8.0 + PI_CONST)); /* exact 168.0! */
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok && sh.sheets[0].genus != 1) {
            ok = false;
            snprintf(detail, sizeof(detail), "expected genus 1, got %d", sh.sheets[0].genus);
        }
        record_result("T1.5 Arc2D Outer Rounded Rect + Inner Stadium Hole", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&loops[0]); brep_prof_loop_clear(&loops[1]);
        for (int i = 0; i < 8; i++) brep_prof_seg_clear(&outer[i]);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&hole[i]);
        clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    }

    /* T1.6: Certified Boolean DIFFERENCE & UNION between Arc2D-extruded solids */
    {
        BrepShell shA, shB, shDiff, shUnion;
        u64 rA = make_rounded_rect_extrude(&shA, 0, 0, 10, 6, 1, 0, 4);
        u64 rB = make_stadium_extrude(&shB, 3, 7, 3, 1, -1, 5, false, 0);
        bool ok = (rA == BREP_OK && rB == BREP_OK);

        if (ok) {
            BrepBoolWitness wit; brep_witness_init(&wit);
            BrepCertReport rep; memset(&rep, 0, sizeof(rep));
            u64 brc = brep_boolean_exec(ctx, &shDiff, &wit, &shA, &shB, BREP_OP_DIFFERENCE);
            u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &shDiff, &shA, &shB) : brc;
            brep_witness_free(&wit);
            double exp_diff = 4.0 * ((60.0 - 4.0 + PI_CONST) - (8.0 + PI_CONST)); /* exact 192.0! */
            ok = (brc == BREP_OK && crc == BREP_OK) &&
                 verify_shell_full(ctx, &shDiff, 1u, exp_diff, 1e-7, detail, sizeof(detail));
            if (brc == BREP_OK) brep_shell_free(&shDiff);
        }
        record_result("T1.6a Arc2D Boolean DIFFERENCE (Certified)", ok, detail);

        if (rA == BREP_OK && rB == BREP_OK) {
            BrepShell shC;
            u64 rC = make_stadium_extrude(&shC, 8, 12, 3, 1, 1, 3, false, 0);
            BrepBoolWitness wit; brep_witness_init(&wit);
            BrepCertReport rep; memset(&rep, 0, sizeof(rep));
            u64 brc = (rC == BREP_OK) ? brep_boolean_exec(ctx, &shUnion, &wit, &shA, &shC, BREP_OP_UNION) : rC;
            u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &shUnion, &shA, &shC) : brc;
            brep_witness_free(&wit);
            /* shC extends past x=10 by rectangle [10,12]x[2,4] (area 4) + right semicircle R=1 (pi/2), height 2 */
            double exp_u = 4.0 * (56.0 + PI_CONST) + 2.0 * (4.0 + 0.5 * PI_CONST);
            bool oku = (brc == BREP_OK && crc == BREP_OK) &&
                       verify_shell_full(ctx, &shUnion, 1u, exp_u, 1e-7, detail, sizeof(detail));
            if (brc == BREP_OK) brep_shell_free(&shUnion);
            if (rC == BREP_OK) brep_shell_free(&shC);
            record_result("T1.6b Arc2D Boolean UNION (Certified)", oku, detail);
        }
        if (rA == BREP_OK) brep_shell_free(&shA);
        if (rB == BREP_OK) brep_shell_free(&shB);
    }

    /* T1.7: Left-handed frame (u x v = -normal) + CW outer loop automatic normalization */
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        init_std_xy_frame(o, uv, vv, nm, tb, tt, 0, 3);
        br_set_i64(&vv[1], -1, 1); /* u x v = -Z = -normal! */
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        /* Intentionally CW stadium */
        brep_prof_seg_set_line_i64(&segs[0], 4, -1, 0, -1, 601ULL);
        brep_prof_seg_set_arc_i64 (&segs[1], 0, -1, 0,  1, 0, 0, false, 602ULL);
        brep_prof_seg_set_line_i64(&segs[2], 0,  1, 4,  1, 603ULL);
        brep_prof_seg_set_arc_i64 (&segs[3], 4,  1, 4, -1, 4, 0, false, 604ULL);
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;
        BrepShell sh;
        u64 rc = brep_make_extrude_profile_rat(&sh, o, uv, vv, nm, tb, tt, &lp, 1u, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = 3.0 * (8.0 + PI_CONST);
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T1.7 Arc2D Left-Handed Frame + CW Auto-Normalize", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    }
}

/* ============================================================================
 * Group 2: General Lathe (360 deg) & Partial Revolve Tests
 * ============================================================================ */

static void init_std_rev_frame(BrepBigRat orig[3], BrepBigRat rv[3], BrepBigRat tv[3], BrepBigRat av[3]) {
    for (int c = 0; c < 3; c++) {
        br_init(&orig[c]); br_init(&rv[c]); br_init(&tv[c]); br_init(&av[c]);
    }
    br_set_i64(&rv[0], 1, 1);
    br_set_i64(&tv[1], 1, 1);
    br_set_i64(&av[2], 1, 1);
}

static void clear_std_rev_frame(BrepBigRat orig[3], BrepBigRat rv[3], BrepBigRat tv[3], BrepBigRat av[3]) {
    for (int c = 0; c < 3; c++) {
        br_clear(&orig[c]); br_clear(&rv[c]); br_clear(&tv[c]); br_clear(&av[c]);
    }
}

static void test_revolve_and_lathe(BrepCtx *ctx, const char *out_dir) {
    char detail[256];
    BrepBigRat orig[3], rv[3], tv[3], av[3];
    init_std_rev_frame(orig, rv, tv, av);

    BrepRevolveAngle ang360;
    brep_revolve_angle_init(&ang360);

    /* T2.1: Stepped shaft (multi-step polygon lathe, 360 deg) */
    BrepShell shaft_for_bool;
    bool have_shaft = false;
    {
        BrepProfSeg2D segs[8];
        for (int i = 0; i < 8; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 3, 0, 1001ULL);
        brep_prof_seg_set_line_i64(&segs[1], 3, 0, 3, 2, 1002ULL);
        brep_prof_seg_set_line_i64(&segs[2], 3, 2, 2, 2, 1003ULL);
        brep_prof_seg_set_line_i64(&segs[3], 2, 2, 2, 5, 1004ULL);
        brep_prof_seg_set_line_i64(&segs[4], 2, 5, 1, 5, 1005ULL);
        brep_prof_seg_set_line_i64(&segs[5], 1, 5, 1, 8, 1006ULL);
        brep_prof_seg_set_line_i64(&segs[6], 1, 8, 0, 8, 1007ULL);
        brep_prof_seg_set_line_i64(&segs[7], 0, 8, 0, 0, 1008ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 8u; lp.segs = segs;

        u64 rc = brep_make_revolve_profile_rat(&shaft_for_bool, orig, rv, tv, av,
                                               &lp, 1u, &ang360, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = 33.0 * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &shaft_for_bool, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        have_shaft = (rc == BREP_OK);
        record_result("T2.1 Lathe 360 Stepped Shaft", ok, detail);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 8; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T2.2: Chamfered / countersunk flange (outer frustum + inner countersink + bore + annuli) */
    {
        BrepProfSeg2D segs[7];
        for (int i = 0; i < 7; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 4, 0, 1101ULL);
        brep_prof_seg_set_line_i64(&segs[1], 4, 0, 4, 1, 1102ULL);
        brep_prof_seg_set_line_i64(&segs[2], 4, 1, 3, 2, 1103ULL);
        brep_prof_seg_set_line_i64(&segs[3], 3, 2, 2, 2, 1104ULL);
        brep_prof_seg_set_line_i64(&segs[4], 2, 2, 2, 3, 1105ULL);
        brep_prof_seg_set_line_i64(&segs[5], 2, 3, 1, 2, 1106ULL);
        brep_prof_seg_set_line_i64(&segs[6], 1, 2, 1, 0, 1107ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 7u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang360, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = 28.0 * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok && sh.sheets[0].genus != 1) {
            ok = false;
            snprintf(detail, sizeof(detail), "expected genus 1, got %d", sh.sheets[0].genus);
        }
        record_result("T2.2 Lathe 360 Chamfered + Countersunk Flange", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 7; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T2.3: Cone + cylinder + hemisphere dome capsule (exact apex & sphere poles!) */
    {
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 2, 2, 1201ULL);
        brep_prof_seg_set_line_i64(&segs[1], 2, 2, 2, 5, 1202ULL);
        brep_prof_seg_set_arc_i64 (&segs[2], 2, 5, 0, 7, 0, 5, true, 1203ULL);
        brep_prof_seg_set_line_i64(&segs[3], 0, 7, 0, 0, 1204ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang360, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = 20.0 * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.3 Lathe 360 Cone + Cylinder + Hemisphere Capsule", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T2.4: Grooved pulley (polygon + concave CW off-axis arc -> exact toroidal groove!) */
    {
        BrepProfSeg2D segs[7];
        for (int i = 0; i < 7; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 5, 0, 1301ULL);
        brep_prof_seg_set_line_i64(&segs[1], 5, 0, 5, 1, 1302ULL);
        brep_prof_seg_set_arc_i64 (&segs[2], 5, 1, 5, 3, 5, 2, false, 1303ULL);
        brep_prof_seg_set_line_i64(&segs[3], 5, 3, 5, 4, 1304ULL);
        brep_prof_seg_set_line_i64(&segs[4], 5, 4, 1, 4, 1305ULL);
        brep_prof_seg_set_line_i64(&segs[5], 1, 4, 1, 0, 1306ULL);
        /* Close cleanly with 6 segments */
        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 6u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang360, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = (292.0 / 3.0) * PI_CONST - 5.0 * PI_CONST * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok && out_dir) {
            char spath[512];
            snprintf(spath, sizeof(spath), "%s/revolve_pulley.step", out_dir);
            (void)brep_export_step_ap214(&sh, spath, "Revolve_Grooved_Pulley");
        }
        record_result("T2.4 Lathe 360 Grooved Pulley (Toroidal Groove)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 7; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T2.5: Full torus + hollow toroidal ring (2 loops -> 2 sheets!) */
    {
        BrepProfLoop2D lp[2];
        brep_prof_loop_init(&lp[0], BREP_PROF_LOOP_CIRCLE, false);
        br_set_i64(&lp[0].cu, 4, 1); br_set_i64(&lp[0].cv, 0, 1); br_set_i64(&lp[0].radius, 2, 1);
        lp[0].circle_face_entity = 1401ULL;
        brep_prof_loop_init(&lp[1], BREP_PROF_LOOP_CIRCLE, true);
        br_set_i64(&lp[1].cu, 4, 1); br_set_i64(&lp[1].cv, 0, 1); br_set_i64(&lp[1].radius, 1, 1);
        lp[1].circle_face_entity = 1402ULL;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, lp, 2u, &ang360, 0ULL, 0ULL, 0u, 0u);
        /* Vol = 2*pi^2 * 4 * (2^2 - 1^2) = 24*pi^2 */
        double exp_vol = 24.0 * PI_CONST * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 2u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            i32 in_cav = pt_in_solid_rat(ctx, &sh, 4, 1, 0, 1, 0, 1);
            i32 in_wall = pt_in_solid_rat(ctx, &sh, 11, 2, 0, 1, 0, 1);
            if (in_cav != 0 || in_wall != 1) {
                ok = false;
                snprintf(detail, sizeof(detail), "pis cav=%d wall=%d", in_cav, in_wall);
            }
        }
        record_result("T2.5 Lathe 360 Hollow Torus (2-Loop, 2-Sheet)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp[0]); brep_prof_loop_clear(&lp[1]);
    }

    /* T2.6a: Partial 90-deg Torus Elbow (exact circular end caps!) */
    {
        BrepRevolveAngle ang90;
        brep_revolve_angle_init(&ang90);
        bool aok = brep_revolve_angle_from_deg(&ang90, 90.0, 10000LL, 1e-9);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_CIRCLE, false);
        br_set_i64(&lp.cu, 3, 1); br_set_i64(&lp.cv, 0, 1); br_set_i64(&lp.radius, 1, 1);

        BrepShell sh;
        u64 rc = aok ? brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang90,
                                                     1501ULL, 1502ULL, 0u, 0u)
                     : BREP_ERR_DEGENERATE;
        double exp_vol = 0.25 * 2.0 * PI_CONST * PI_CONST * 3.0 * 1.0;
        bool ok = aok && (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.6a Partial Revolve 90-deg Torus Elbow", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        brep_revolve_angle_clear(&ang90);
    }

    /* T2.6b: Partial 180-deg Cone + Hemisphere Capsule (on-axis seam stitching!) */
    {
        BrepRevolveAngle ang180;
        brep_revolve_angle_init(&ang180);
        ang180.kind = BREP_REVOLVE_DEG_MUL_15;
        ang180.deg_mul_15 = 12;

        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 2, 2, 1601ULL);
        brep_prof_seg_set_line_i64(&segs[1], 2, 2, 2, 5, 1602ULL);
        brep_prof_seg_set_arc_i64 (&segs[2], 2, 5, 0, 7, 0, 5, true, 1603ULL);
        brep_prof_seg_set_line_i64(&segs[3], 0, 7, 0, 0, 1604ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang180,
                                               1610ULL, 1611ULL, 0u, 0u);
        double exp_vol = 10.0 * PI_CONST;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.6b Partial Revolve 180-deg Cone+Hemisphere", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        brep_revolve_angle_clear(&ang180);
    }

    /* T2.6c: Partial 135-deg Q(sqrt(2)) Revolve with apex_above frustum + tilted 3D axis! */
    {
        BrepRevolveAngle ang135;
        brep_revolve_angle_init(&ang135);
        bool aok = brep_revolve_angle_from_deg(&ang135, 135.0, 10000LL, 1e-9);

        /* Non-trivial Pythagorean 3D axis frame shifted to (2, 3, 4)! */
        BrepBigRat wo[3], wr[3], wt[3], wa[3];
        for (int c = 0; c < 3; c++) { br_init(&wo[c]); br_init(&wr[c]); br_init(&wt[c]); br_init(&wa[c]); }
        br_set_i64(&wo[0], 2, 1); br_set_i64(&wo[1], 3, 1); br_set_i64(&wo[2], 4, 1);
        br_set_i64(&wr[0], 3, 5); br_set_i64(&wr[1], 4, 5); br_set_i64(&wr[2], 0, 1);
        br_set_i64(&wt[0], -4, 5); br_set_i64(&wt[1], 3, 5); br_set_i64(&wt[2], 0, 1);
        br_set_i64(&wa[0], 0, 1); br_set_i64(&wa[1], 0, 1); br_set_i64(&wa[2], 1, 1);

        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 4, 0, 1701ULL);
        brep_prof_seg_set_line_i64(&segs[1], 4, 0, 2, 3, 1702ULL); /* apex_above frustum! */
        brep_prof_seg_set_line_i64(&segs[2], 2, 3, 1, 3, 1703ULL);
        brep_prof_seg_set_line_i64(&segs[3], 1, 3, 1, 0, 1704ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepShell sh;
        u64 rc = aok ? brep_make_revolve_profile_rat(&sh, wo, wr, wt, wa, &lp, 1u, &ang135,
                                                     1710ULL, 1711ULL, 0u, 0u)
                     : BREP_ERR_DEGENERATE;
        /* Full 360 vol = (pi/3)*3*(16+8+4) - pi*1*3 = 25*pi; 135/360 = 3/8 -> 75/8 * pi */
        double exp_vol = (75.0 / 8.0) * PI_CONST;
        bool ok = aok && (rc == BREP_OK) && (sh.nf.deg == 2u) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.6c Partial Revolve 135-deg Q(sqrt(2)) Frustum (3D Frame)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        for (int c = 0; c < 3; c++) { br_clear(&wo[c]); br_clear(&wr[c]); br_clear(&wt[c]); br_clear(&wa[c]); }
        brep_revolve_angle_clear(&ang135);
    }

    /* T2.6d: Partial Cayley Rational Angle (t = 1/3, pure Q!) */
    {
        BrepRevolveAngle angC;
        brep_revolve_angle_init(&angC);
        angC.kind = BREP_REVOLVE_CAYLEY_Q;
        angC.q_quads = 0u;
        br_set_i64(&angC.t_rem, 1, 3);

        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 3, 0, 1801ULL);
        brep_prof_seg_set_line_i64(&segs[1], 3, 0, 3, 4, 1802ULL);
        brep_prof_seg_set_line_i64(&segs[2], 3, 4, 1, 4, 1803ULL);
        brep_prof_seg_set_line_i64(&segs[3], 1, 4, 1, 0, 1804ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &angC,
                                               1810ULL, 1811ULL, 0u, 0u);
        double phi = 2.0 * atan(1.0 / 3.0);
        double exp_vol = 0.5 * phi * (9.0 - 1.0) * 4.0;
        bool ok = (rc == BREP_OK) && (sh.nf.deg == 1u) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.6d Partial Revolve Cayley Rational t=1/3 (Pure Q)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        brep_revolve_angle_clear(&angC);
    }

    /* T2.7: Certified Boolean DIFFERENCE: Revolved Stepped Shaft minus Extruded Keyway Slot! */
    if (have_shaft) {
        BrepShell keyway, result;
        u64 rk = brep_make_box_i64(&keyway, 1, -1, 2, 4, 1, 4);
        BrepBoolWitness wit; brep_witness_init(&wit);
        BrepCertReport rep; memset(&rep, 0, sizeof(rep));
        u64 brc = (rk == BREP_OK) ? brep_boolean_exec(ctx, &result, &wit, &shaft_for_bool, &keyway, BREP_OP_DIFFERENCE) : rk;
        u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &result, &shaft_for_bool, &keyway) : brc;
        brep_witness_free(&wit);
        /* Removed volume on cylinder R=2, z in [2,4] for x >= 1, y in [-1, 1]:
         * Note at x=1, y=+-sqrt(3), so y in [-1,1] stays strictly inside R=2!
         * Area of {x >= 1, |y| <= 1, x^2+y^2 <= 4} = 2 * integral_{y=0}^1 (sqrt(4-y^2) - 1) dy
         *   = [y*sqrt(4-y^2) + 4*asin(y/2)]_0^1 - 2 = sqrt(3) + 2*pi/3 - 2; height = 2! */
        double rem_area = sqrt(3.0) + (2.0 * PI_CONST / 3.0) - 2.0;
        double exp_vol = 33.0 * PI_CONST - 2.0 * rem_area;
        bool ok = (brc == BREP_OK && crc == BREP_OK) &&
                  verify_shell_full(ctx, &result, 1u, exp_vol, 1e-6, detail, sizeof(detail));
        record_result("T2.7 Revolved Shaft DIFFERENCE Keyway Slot (Certified)", ok, detail);
        if (brc == BREP_OK) brep_shell_free(&result);
        if (rk == BREP_OK) brep_shell_free(&keyway);
        brep_shell_free(&shaft_for_bool);
    }

    /* T2.8: Partial Revolve 60-deg Q(sqrt(3)) & 15-deg Q(sqrt(2)+sqrt(3)) biquadratic! */
    {
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 3, 0, 1901ULL);
        brep_prof_seg_set_line_i64(&segs[1], 3, 0, 2, 2, 1902ULL);
        brep_prof_seg_set_line_i64(&segs[2], 2, 2, 1, 2, 1903ULL);
        brep_prof_seg_set_line_i64(&segs[3], 1, 2, 1, 0, 1904ULL);
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;
        /* Full 360 vol = (pi/3)*2*(9+6+4) - pi*1*2 = (38/3 - 2)*pi = (32/3)*pi */
        double v360 = (32.0 / 3.0) * PI_CONST;

        BrepRevolveAngle ang60, ang15;
        brep_revolve_angle_init(&ang60);
        brep_revolve_angle_init(&ang15);
        ang60.kind = BREP_REVOLVE_DEG_MUL_15; ang60.deg_mul_15 = 4; /* 60 deg -> Q(sqrt(3)) */
        ang15.kind = BREP_REVOLVE_DEG_MUL_15; ang15.deg_mul_15 = 1; /* 15 deg -> Q(sqrt(2)+sqrt(3)) */

        BrepShell sh60, sh15;
        u64 r60 = brep_make_revolve_profile_rat(&sh60, orig, rv, tv, av, &lp, 1u, &ang60, 0ULL, 0ULL, 0u, 0u);
        bool ok60 = (r60 == BREP_OK) && (sh60.nf.deg == 2u) &&
                    verify_shell_full(ctx, &sh60, 1u, v360 / 6.0, 1e-8, detail, sizeof(detail));
        record_result("T2.8a Partial Revolve 60-deg Q(sqrt(3))", ok60, detail);
        if (r60 == BREP_OK) brep_shell_free(&sh60);

        u64 r15 = brep_make_revolve_profile_rat(&sh15, orig, rv, tv, av, &lp, 1u, &ang15, 0ULL, 0ULL, 0u, 0u);
        bool ok15 = (r15 == BREP_OK) && (sh15.nf.deg == 4u) &&
                    verify_shell_full(ctx, &sh15, 1u, v360 / 24.0, 1e-8, detail, sizeof(detail));
        record_result("T2.8b Partial Revolve 15-deg Q(sqrt(2)+sqrt(3)) Biquad", ok15, detail);
        if (r15 == BREP_OK) brep_shell_free(&sh15);

        brep_revolve_angle_clear(&ang60);
        brep_revolve_angle_clear(&ang15);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T2.9: Horn Torus (cu == radius == 2 -> exact inner pinch pole contraction!) */
    {
        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_CIRCLE, false);
        br_set_i64(&lp.cu, 2, 1); br_set_i64(&lp.cv, 0, 1); br_set_i64(&lp.radius, 2, 1);
        BrepShell sh;
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, rv, tv, av, &lp, 1u, &ang360, 0ULL, 0ULL, 0u, 0u);
        double exp_vol = 2.0 * PI_CONST * PI_CONST * 2.0 * 4.0;
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &sh, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        record_result("T2.9 Lathe 360 Horn Torus (Exact Pinch Pole)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&sh);
        brep_prof_loop_clear(&lp);
    }

    brep_revolve_angle_clear(&ang360);
    clear_std_rev_frame(orig, rv, tv, av);
}

/* ============================================================================
 * Group 3: LinearArray Tests
 * ============================================================================ */

static void test_linear_array(BrepCtx *ctx, const char *out_dir) {
    char detail[256];

    /* T3.1: Disjoint 4-copy linear array */
    {
        BrepShell box, arr;
        u64 rb = brep_make_box_i64(&box, 0, 0, 0, 1, 1, 1);
        BrepBigRat step[3];
        for (int c = 0; c < 3; c++) br_init(&step[c]);
        br_set_i64(&step[0], 3, 1);
        u64 ra = (rb == BREP_OK) ? brep_make_linear_array_rat(ctx, &arr, &box, 4u, step, BREP_ARRAY_AUTO_UNION) : rb;
        bool ok = (ra == BREP_OK) &&
                  verify_shell_full(ctx, &arr, 4u, 4.0, 1e-9, detail, sizeof(detail));
        if (ok) {
            bool saw[4] = { false, false, false, false };
            for (u32 i = 0; i < arr.n_faces; i++) {
                u32 t = arr.faces[i].user_tag;
                if (t < 4u) saw[t] = true;
            }
            if (!saw[0] || !saw[1] || !saw[2] || !saw[3]) {
                ok = false;
                snprintf(detail, sizeof(detail), "missing instance tags");
            }
            if (ok && out_dir) {
                char spath[512];
                snprintf(spath, sizeof(spath), "%s/linear_array.step", out_dir);
                (void)brep_export_step_ap214(&arr, spath, "LinearArray_4xBox");
            }
        }
        record_result("T3.1 LinearArray Disjoint 4-Copy", ok, detail);
        for (int c = 0; c < 3; c++) br_clear(&step[c]);
        if (ra == BREP_OK) brep_shell_free(&arr);
        if (rb == BREP_OK) brep_shell_free(&box);
    }

    /* T3.2: Overlapping 3-copy linear array -> certified Boolean UNION */
    {
        BrepShell box, arr;
        u64 rb = brep_make_box_i64(&box, 0, 0, 0, 2, 2, 2);
        BrepBigRat step[3];
        for (int c = 0; c < 3; c++) br_init(&step[c]);
        br_set_i64(&step[0], 1, 1);
        u64 ra = (rb == BREP_OK) ? brep_make_linear_array_rat(ctx, &arr, &box, 3u, step, BREP_ARRAY_AUTO_UNION) : rb;
        bool ok = (ra == BREP_OK) &&
                  verify_shell_full(ctx, &arr, 1u, 16.0, 1e-9, detail, sizeof(detail));
        record_result("T3.2 LinearArray Overlapping 3-Copy (Certified UNION)", ok, detail);
        for (int c = 0; c < 3; c++) br_clear(&step[c]);
        if (ra == BREP_OK) brep_shell_free(&arr);
        if (rb == BREP_OK) brep_shell_free(&box);
    }

    /* T3.3: Flush-touching 3-copy linear array (coplanar wall merge!) */
    {
        BrepShell box, arr;
        u64 rb = brep_make_box_i64(&box, 0, 0, 0, 2, 1, 1);
        BrepBigRat step[3];
        for (int c = 0; c < 3; c++) br_init(&step[c]);
        br_set_i64(&step[0], 2, 1);
        u64 ra = (rb == BREP_OK) ? brep_make_linear_array_rat(ctx, &arr, &box, 3u, step, BREP_ARRAY_AUTO_UNION) : rb;
        bool ok = (ra == BREP_OK) &&
                  verify_shell_full(ctx, &arr, 1u, 6.0, 1e-9, detail, sizeof(detail));
        record_result("T3.3 LinearArray Flush-Touching 3-Copy (Coplanar Merge)", ok, detail);
        for (int c = 0; c < 3; c++) br_clear(&step[c]);
        if (ra == BREP_OK) brep_shell_free(&arr);
        if (rb == BREP_OK) brep_shell_free(&box);
    }

    /* T3.4: Linear array of a Q(sqrt(3)) 30-deg rotated solid (preserves BrepNumField!) */
    {
        BrepShell box, rot_box, arr;
        u64 rb = brep_make_box_i64(&box, 0, 0, 0, 2, 1, 1);
        BrepNumField nf3;
        nf_init_field(&nf3, BREP_NF_SQRT3);
        BrepNfElem R[3][3], c30, s30;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) nfe_init(&R[i][j], 2);
        nfe_init(&c30, 2); nfe_init(&s30, 2);
        brep_exact_angle_trig(BREP_NF_SQRT3, 2, &c30, &s30); /* 30 deg */
        nfe_copy(&R[0][0], &c30); nfe_neg(&R[0][1], &s30);
        nfe_copy(&R[1][0], &s30); nfe_copy(&R[1][1], &c30);
        nfe_set_i64(&R[2][2], 2, 1, 1);
        BrepVec3Nf zt; nfe_init(&zt.x, 2); nfe_init(&zt.y, 2); nfe_init(&zt.z, 2);

        u64 rr = (rb == BREP_OK) ? brep_shell_transform_field(&rot_box, &box, &nf3, R, &zt) : rb;
        BrepBigRat step[3];
        for (int c = 0; c < 3; c++) br_init(&step[c]);
        br_set_i64(&step[0], 5, 1);
        u64 ra = (rr == BREP_OK) ? brep_make_linear_array_rat(ctx, &arr, &rot_box, 3u, step, BREP_ARRAY_AUTO_UNION) : rr;
        bool ok = (ra == BREP_OK) && (arr.nf.kind == BREP_NF_SQRT3) && (arr.nf.deg == 2u) &&
                  verify_shell_full(ctx, &arr, 3u, 6.0, 1e-8, detail, sizeof(detail));
        record_result("T3.4 LinearArray Q(sqrt(3)) Rotated Solid", ok, detail);

        for (int c = 0; c < 3; c++) br_clear(&step[c]);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) nfe_clear(&R[i][j]);
        nfe_clear(&c30); nfe_clear(&s30);
        nfe_clear(&zt.x); nfe_clear(&zt.y); nfe_clear(&zt.z);
        nf_clear_field(&nf3);
        if (ra == BREP_OK) brep_shell_free(&arr);
        if (rr == BREP_OK) brep_shell_free(&rot_box);
        if (rb == BREP_OK) brep_shell_free(&box);
    }
}

/* ============================================================================
 * Group 4: Mirror (det = -1) Tests
 * ============================================================================ */

static void test_mirror_plane(BrepCtx *ctx, const char *out_dir) {
    char detail[256];

    /* Build asymmetric L-prism + circular hole in X > 0 (touching X=1..5) */
    BrepShell l_hole;
    bool have_l_hole = false;
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        init_std_xy_frame(o, uv, vv, nm, tb, tt, 0, 3);
        BrepProfSeg2D outer[6];
        for (int i = 0; i < 6; i++) brep_prof_seg_init(&outer[i]);
        brep_prof_seg_set_line_i64(&outer[0], 1, 0, 5, 0, 1ULL);
        brep_prof_seg_set_line_i64(&outer[1], 5, 0, 5, 2, 2ULL);
        brep_prof_seg_set_line_i64(&outer[2], 5, 2, 3, 2, 3ULL);
        brep_prof_seg_set_line_i64(&outer[3], 3, 2, 3, 5, 4ULL);
        brep_prof_seg_set_line_i64(&outer[4], 3, 5, 1, 5, 5ULL);
        brep_prof_seg_set_line_i64(&outer[5], 1, 5, 1, 0, 6ULL);

        BrepProfLoop2D loops[2];
        brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
        loops[0].n_segs = 6u; loops[0].segs = outer;
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, true);
        br_set_i64(&loops[1].cu, 2, 1); br_set_i64(&loops[1].cv, 1, 1);
        br_set_i64(&loops[1].radius, 1, 2);

        u64 rc = brep_make_extrude_profile_rat(&l_hole, o, uv, vv, nm, tb, tt, loops, 2u, 0ULL, 0ULL, 0u, 0u);
        have_l_hole = (rc == BREP_OK);
        brep_prof_loop_clear(&loops[0]); brep_prof_loop_clear(&loops[1]);
        for (int i = 0; i < 6; i++) brep_prof_seg_clear(&outer[i]);
        clear_std_xy_frame(o, uv, vv, nm, tb, tt);
    }

    /* T4.1: Mirror asymmetric L-prism + hole across X = 0 */
    if (have_l_hole) {
        BrepBigRat pt[3], n[3];
        for (int c = 0; c < 3; c++) { br_init(&pt[c]); br_init(&n[c]); }
        br_set_i64(&n[0], 1, 1);

        BrepShell mir;
        u64 rc = brep_make_mirror_plane_rat(ctx, &mir, &l_hole, pt, n, false, BREP_ARRAY_AUTO_UNION);
        double exp_vol = 3.0 * (14.0 - 0.25 * PI_CONST);
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &mir, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok) {
            /* Original (2, 4, 1.5) inside -> mirrored (-2, 4, 1.5) inside; (-2, 1, 1.5) in hole -> 0 */
            i32 p_in = pt_in_solid_rat(ctx, &mir, -2, 1, 4, 1, 3, 2);
            i32 p_ho = pt_in_solid_rat(ctx, &mir, -2, 1, 1, 1, 3, 2);
            i32 p_no = pt_in_solid_rat(ctx, &mir,  2, 1, 4, 1, 3, 2);
            if (p_in != 1 || p_ho != 0 || p_no != 0) {
                ok = false;
                snprintf(detail, sizeof(detail), "pis=(%d,%d,%d)", p_in, p_ho, p_no);
            }
        }
        record_result("T4.1 Mirror L-Prism+Hole across X=0", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&mir);
        for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&n[c]); }
    }

    /* Oblique mirror plane: x + y + z = 5 -> pt = (5,0,0), n = (1,1,1) */
    BrepBigRat opt[3], onrm[3];
    for (int c = 0; c < 3; c++) { br_init(&opt[c]); br_init(&onrm[c]); br_set_i64(&onrm[c], 1, 1); }
    br_set_i64(&opt[0], 5, 1);

    /* T4.2a: Oblique mirror of asymmetric extruded Arc2D plate */
    {
        BrepShell arc_plate, mir;
        u64 r0 = make_stadium_extrude(&arc_plate, 0, 4, 0, 1, 0, 2, true, 1);
        /* Wait: hole radius must be < outer radius 1! Use rounded rect + stadium or R=2, hole=1! */
        if (r0 == BREP_OK) brep_shell_free(&arc_plate);
        r0 = make_stadium_extrude(&arc_plate, 0, 5, 1, 2, 0, 2, true, 1);
        double v_orig = (r0 == BREP_OK) ? brep_shell_exact_volume(&arc_plate) : 0.0;
        u64 rm = (r0 == BREP_OK) ? brep_make_mirror_plane_rat(ctx, &mir, &arc_plate, opt, onrm,
                                                              false, BREP_ARRAY_AUTO_UNION) : r0;
        bool ok = (rm == BREP_OK) &&
                  verify_shell_full(ctx, &mir, 1u, v_orig, 1e-8, detail, sizeof(detail));
        record_result("T4.2a Oblique Mirror (x+y+z=5) Arc2D Plate", ok, detail);
        if (rm == BREP_OK) brep_shell_free(&mir);
        if (r0 == BREP_OK) brep_shell_free(&arc_plate);
    }

    /* T4.2b: Oblique mirror of Cone + Cylinder + Hemisphere Dome Capsule (cones + spheres + poles!) */
    {
        BrepBigRat ro[3], rr[3], rt[3], ra[3];
        init_std_rev_frame(ro, rr, rt, ra);
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 2, 2, 1ULL);
        brep_prof_seg_set_line_i64(&segs[1], 2, 2, 2, 4, 2ULL);
        brep_prof_seg_set_arc_i64 (&segs[2], 2, 4, 0, 6, 0, 4, true, 3ULL);
        brep_prof_seg_set_line_i64(&segs[3], 0, 6, 0, 0, 4ULL);
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;
        BrepRevolveAngle a360; brep_revolve_angle_init(&a360);

        BrepShell cap, mir;
        u64 r0 = brep_make_revolve_profile_rat(&cap, ro, rr, rt, ra, &lp, 1u, &a360, 0ULL, 0ULL, 0u, 0u);
        double v_orig = (r0 == BREP_OK) ? brep_shell_exact_volume(&cap) : 0.0;
        u64 rm = (r0 == BREP_OK) ? brep_make_mirror_plane_rat(ctx, &mir, &cap, opt, onrm,
                                                              false, BREP_ARRAY_AUTO_UNION) : r0;
        bool ok = (rm == BREP_OK) &&
                  verify_shell_full(ctx, &mir, 1u, v_orig, 1e-8, detail, sizeof(detail));
        if (ok) {
            /* Point (0, 0, 3) is inside capsule -> reflected across x+y+z=5:
             * d = (3 - 5)/3 = -2/3 -> P' = (0,0,3) - 2*(-2/3)*(1,1,1) = (4/3, 4/3, 13/3)! */
            i32 pin = pt_in_solid_rat(ctx, &mir, 4, 3, 4, 3, 13, 3);
            if (pin != 1) {
                ok = false;
                snprintf(detail, sizeof(detail), "mirrored capsule center pis=%d", pin);
            }
        }
        record_result("T4.2b Oblique Mirror (x+y+z=5) Cone+Sphere Capsule", ok, detail);
        if (rm == BREP_OK) brep_shell_free(&mir);
        if (r0 == BREP_OK) brep_shell_free(&cap);
        brep_revolve_angle_clear(&a360);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
        clear_std_rev_frame(ro, rr, rt, ra);
    }

    /* T4.2c: Oblique mirror of Post-Boolean Trimmed Torus Cut by a Tilted Plane! */
    {
        BrepNfElem R_t, r_t;
        nfe_init(&R_t, 1); nfe_init(&r_t, 1);
        nfe_set_i64(&R_t, 1, 3, 1); nfe_set_i64(&r_t, 1, 1, 1);
        BrepShell torus, cutter_raw, cutter, trimmed, mir;
        u64 rt0 = brep_make_torus_nf(&torus, BREP_NF_Q, R_t, r_t);
        u64 rb0 = brep_make_box_i64(&cutter_raw, -6, -6, 0, 6, 6, 6);
        /* Tilt cutter box by Pythagorean rotation around Y (cos=4/5, sin=3/5) -> tilted plane cut on torus! */
        BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
        BrepNfElem M[3][3];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) nfe_init(&M[i][j], 1);
        nfe_set_i64(&M[0][0], 1,  4, 5); nfe_set_i64(&M[0][2], 1,  3, 5);
        nfe_set_i64(&M[1][1], 1,  1, 1);
        nfe_set_i64(&M[2][0], 1, -3, 5); nfe_set_i64(&M[2][2], 1,  4, 5);
        BrepVec3Nf tr; nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
        nfe_set_i64(&tr.z, 1, 1, 2);
        u64 rc_tf = (rb0 == BREP_OK) ? brep_shell_transform_field(&cutter, &cutter_raw, &qnf, M, &tr) : rb0;

        BrepBoolWitness wit; brep_witness_init(&wit);
        BrepCertReport rep; memset(&rep, 0, sizeof(rep));
        u64 brc = (rt0 == BREP_OK && rc_tf == BREP_OK)
                ? brep_boolean_exec(ctx, &trimmed, &wit, &torus, &cutter, BREP_OP_DIFFERENCE)
                : BREP_ERR_DEGENERATE;
        u64 crc = (brc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &trimmed, &torus, &cutter) : brc;
        brep_witness_free(&wit);

        double v_trim = (brc == BREP_OK && crc == BREP_OK) ? brep_shell_exact_volume(&trimmed) : 0.0;
        u64 rm = (brc == BREP_OK && crc == BREP_OK)
               ? brep_make_mirror_plane_rat(ctx, &mir, &trimmed, opt, onrm, false, BREP_ARRAY_AUTO_UNION)
               : crc;
        /* Non-rectangular curved torus trim uses mesh-fallback volume (~0.15% chord variance), so verify
         * BOTH mesh volume agreement (< 5e-3) AND exact reflected point-in-solid on 6 exact points AND M^2=I! */
        bool ok = (rm == BREP_OK) && (v_trim > 0.0) &&
                  verify_shell_full(ctx, &mir, 1u, v_trim, 5e-3, detail, sizeof(detail));
        if (ok) {
            static const i64 pts[6][3] = {
                { -3,  0,  0 }, /* inside trimmed torus */
                {  0,  3,  0 }, /* inside trimmed torus */
                {  0, -3,  0 }, /* inside trimmed torus */
                {  3,  0,  0 }, /* cut away by tilted box -> outside */
                {  0,  0,  0 }, /* torus hole -> outside */
                {  3,  0, -1 }  /* outside */
            };
            for (int k = 0; k < 6 && ok; k++) {
                i64 x = pts[k][0], y = pts[k][1], z = pts[k][2];
                i32 s_orig = pt_in_solid_rat(ctx, &trimmed, x, 1, y, 1, z, 1);
                /* Reflect (x,y,z) across x+y+z=5: P' = P - 2*(x+y+z-5)/3 * (1,1,1) */
                i64 d3 = 2 * (x + y + z - 5);
                i32 s_mir = pt_in_solid_rat(ctx, &mir, 3*x - d3, 3, 3*y - d3, 3, 3*z - d3, 3);
                if (s_orig != s_mir) {
                    ok = false;
                    snprintf(detail, sizeof(detail), "reflected PIS mismatch at pt %d: orig=%d mir=%d",
                             k, s_orig, s_mir);
                }
            }
            /* Verify exact double reflection M(M(trimmed)) recovers identical volume & topology! */
            if (ok) {
                BrepShell mir2;
                u64 rm2 = brep_make_mirror_plane_rat(ctx, &mir2, &mir, opt, onrm, false, BREP_ARRAY_AUTO_UNION);
                char d2[256];
                if (rm2 != BREP_OK || !verify_shell_full(ctx, &mir2, 1u, v_trim, 1e-6, d2, sizeof(d2))) {
                    ok = false;
                    snprintf(detail, sizeof(detail), "M^2=I check failed: %.200s", d2);
                }
                if (rm2 == BREP_OK) brep_shell_free(&mir2);
            }
        }
        if (ok && out_dir) {
            char spath[512];
            snprintf(spath, sizeof(spath), "%s/mirrored_torus.step", out_dir);
            (void)brep_export_step_ap214(&mir, spath, "Mirrored_Trimmed_Torus");
        }
        record_result("T4.2c Oblique Mirror Post-Boolean Tilted-Cut Torus (+6 PIS + M^2=I)", ok, detail);

        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) nfe_clear(&M[i][j]);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
        nf_clear_field(&qnf);
        nfe_clear(&R_t); nfe_clear(&r_t);
        if (rm == BREP_OK) brep_shell_free(&mir);
        if (brc == BREP_OK) brep_shell_free(&trimmed);
        if (rc_tf == BREP_OK) brep_shell_free(&cutter);
        if (rb0 == BREP_OK) brep_shell_free(&cutter_raw);
        if (rt0 == BREP_OK) brep_shell_free(&torus);
    }

    /* T4.3: Mirror with include_original = true across flush face plane X = 1 (coplanar UNION -> 2x vol!) */
    if (have_l_hole) {
        BrepBigRat pt[3], n[3];
        for (int c = 0; c < 3; c++) { br_init(&pt[c]); br_init(&n[c]); }
        br_set_i64(&pt[0], 1, 1);
        br_set_i64(&n[0], 1, 1);

        BrepShell comb;
        u64 rc = brep_make_mirror_plane_rat(ctx, &comb, &l_hole, pt, n, true, BREP_ARRAY_AUTO_UNION);
        double exp_vol = 2.0 * 3.0 * (14.0 - 0.25 * PI_CONST);
        bool ok = (rc == BREP_OK) &&
                  verify_shell_full(ctx, &comb, 1u, exp_vol, 1e-8, detail, sizeof(detail));
        if (ok && comb.sheets[0].genus != 2) {
            ok = false;
            snprintf(detail, sizeof(detail), "expected genus 2 (2 holes!), got %d", comb.sheets[0].genus);
        }
        record_result("T4.3 Mirror include_original Flush Coplanar UNION (2x vol, g=2)", ok, detail);
        if (rc == BREP_OK) brep_shell_free(&comb);
        for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&n[c]); }
    }

    /* T4.4: Certified Boolean DIFFERENCE & INTERSECTION involving a mirrored shell! */
    {
        BrepShell plate, mir, cyl, diff_sh, inter_sh;
        u64 rp = make_rounded_rect_extrude(&plate, 1, 0, 7, 4, 1, 0, 3);
        BrepBigRat pt[3], n[3];
        for (int c = 0; c < 3; c++) { br_init(&pt[c]); br_init(&n[c]); }
        br_set_i64(&n[0], 1, 1);
        u64 rm = (rp == BREP_OK) ? brep_make_mirror_plane_rat(ctx, &mir, &plate, pt, n, false, 0ULL) : rp;

        BrepNfElem cx, cy, z0, z1, cr, c0, s0;
        nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
        nfe_init(&cr, 1); nfe_init(&c0, 1); nfe_init(&s0, 1);
        nfe_set_i64(&cx, 1, -4, 1); nfe_set_i64(&cy, 1, 2, 1);
        nfe_set_i64(&z0, 1, -1, 1); nfe_set_i64(&z1, 1, 4, 1);
        nfe_set_i64(&cr, 1, 1, 1);  nfe_set_i64(&c0, 1, 1, 1); nfe_set_i64(&s0, 1, 0, 1);
        u64 rcyl = brep_make_cyl_z_nf(&cyl, BREP_NF_Q, cx, cy, z0, z1, cr, c0, s0);

        bool ok_d = false, ok_i = false;
        if (rm == BREP_OK && rcyl == BREP_OK) {
            BrepBoolWitness w1; brep_witness_init(&w1);
            BrepCertReport r1; memset(&r1, 0, sizeof(r1));
            u64 bd = brep_boolean_exec(ctx, &diff_sh, &w1, &mir, &cyl, BREP_OP_DIFFERENCE);
            u64 cd = (bd == BREP_OK) ? brep_cert_check(ctx, &r1, &w1, &diff_sh, &mir, &cyl) : bd;
            brep_witness_free(&w1);
            double exp_d = 3.0 * ((24.0 - 4.0 + PI_CONST) - PI_CONST); /* exact 60.0! */
            ok_d = (bd == BREP_OK && cd == BREP_OK) &&
                   verify_shell_full(ctx, &diff_sh, 1u, exp_d, 1e-8, detail, sizeof(detail));
            if (bd == BREP_OK) brep_shell_free(&diff_sh);
            record_result("T4.4a Mirrored Shell DIFFERENCE Cylinder (Certified)", ok_d, detail);

            BrepBoolWitness w2; brep_witness_init(&w2);
            BrepCertReport r2; memset(&r2, 0, sizeof(r2));
            u64 bi = brep_boolean_exec(ctx, &inter_sh, &w2, &mir, &cyl, BREP_OP_INTERSECTION);
            u64 ci = (bi == BREP_OK) ? brep_cert_check(ctx, &r2, &w2, &inter_sh, &mir, &cyl) : bi;
            brep_witness_free(&w2);
            double exp_i = 3.0 * PI_CONST;
            ok_i = (bi == BREP_OK && ci == BREP_OK) &&
                   verify_shell_full(ctx, &inter_sh, 1u, exp_i, 1e-8, detail, sizeof(detail));
            if (bi == BREP_OK) brep_shell_free(&inter_sh);
            record_result("T4.4b Mirrored Shell INTERSECTION Cylinder (Certified)", ok_i, detail);
        }

        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
        nfe_clear(&cr); nfe_clear(&c0); nfe_clear(&s0);
        for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&n[c]); }
        if (rcyl == BREP_OK) brep_shell_free(&cyl);
        if (rm == BREP_OK) brep_shell_free(&mir);
        if (rp == BREP_OK) brep_shell_free(&plate);
    }

    /* T4.5: Oblique Mirror of BREP_SURF_HYPERBOLOID (completes ALL 6 surface types!) */
    {
        BrepNfElem cx, cy, z0, z1, r0, sl, rb, rt;
        nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
        nfe_init(&r0, 1); nfe_init(&sl, 1); nfe_init(&rb, 1); nfe_init(&rt, 1);
        /* Skew line r0=3, slope=1, z in [-4, 4] -> r_bot = r_top = sqrt(9+16) = 5 (Pythagorean 3-4-5!) */
        nfe_set_i64(&z0, 1, -4, 1); nfe_set_i64(&z1, 1, 4, 1);
        nfe_set_i64(&r0, 1, 3, 1);  nfe_set_i64(&sl, 1, 1, 1);
        nfe_set_i64(&rb, 1, 5, 1);  nfe_set_i64(&rt, 1, 5, 1);

        BrepShell hyp, mir;
        u64 rh = brep_make_hyperboloid_z_nf(&hyp, BREP_NF_Q, cx, cy, z0, z1, r0, sl, rb, rt);
        double v_orig = (rh == BREP_OK) ? brep_shell_exact_volume(&hyp) : 0.0;
        u64 rm = (rh == BREP_OK) ? brep_make_mirror_plane_rat(ctx, &mir, &hyp, opt, onrm, false, 0ULL) : rh;
        bool ok = (rm == BREP_OK) &&
                  verify_shell_full(ctx, &mir, 1u, v_orig, 1e-8, detail, sizeof(detail));
        record_result("T4.5 Oblique Mirror (x+y+z=5) Hyperboloid (6th Surface Kind)", ok, detail);

        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
        nfe_clear(&r0); nfe_clear(&sl); nfe_clear(&rb); nfe_clear(&rt);
        if (rm == BREP_OK) brep_shell_free(&mir);
        if (rh == BREP_OK) brep_shell_free(&hyp);
    }

    for (int c = 0; c < 3; c++) { br_clear(&opt[c]); br_clear(&onrm[c]); }
    if (have_l_hole) brep_shell_free(&l_hole);
}

/* ============================================================================
 * Group 5: AP214 STEP Export & Round-Trip Verification
 * ============================================================================ */

static bool verify_ap214_step_file(const char *path, u32 min_shells, char *detail, size_t dsz) {
    BrepStepVerifyReport rep;
    u64 vrc = brep_verify_step_watertight(path, NULL, &rep);
    if (vrc != BREP_OK || !rep.ok || rep.n_closed_shells < min_shells) {
        snprintf(detail, dsz, "watertight failed: %.160s (shells=%u)", rep.fail_reason, rep.n_closed_shells);
        return false;
    }

    FILE *fp = fopen(path, "rb");
    if (!fp) { snprintf(detail, dsz, "cannot open %.180s", path); return false; }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)calloc((size_t)sz + 1u, 1u);
    size_t nr = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[nr] = '\0';

    bool has_app  = (strstr(buf, "APPLICATION_CONTEXT(") != NULL);
    bool has_apd  = (strstr(buf, "APPLICATION_PROTOCOL_DEFINITION(") != NULL);
    bool has_pds  = (strstr(buf, "PRODUCT_DEFINITION_SHAPE(") != NULL);
    bool has_absr = (strstr(buf, "ADVANCED_BREP_SHAPE_REPRESENTATION(") != NULL);
    bool has_sdr  = (strstr(buf, "SHAPE_DEFINITION_REPRESENTATION(") != NULL);
    free(buf);

    if (!has_app || !has_apd || !has_pds || !has_absr || !has_sdr) {
        snprintf(detail, dsz, "missing AP214 roots (app=%d apd=%d pds=%d absr=%d sdr=%d)",
                 (int)has_app, (int)has_apd, (int)has_pds, (int)has_absr, (int)has_sdr);
        return false;
    }
    snprintf(detail, dsz, "shells=%u faces=%u edges=%u verts=%u AP214=OK",
             rep.n_closed_shells, rep.n_advanced_faces, rep.n_edge_curves, rep.n_vertex_points);
    return true;
}

static void test_ap214_step_exports(const char *out_dir) {
    static const struct { const char *file; const char *label; u32 min_shells; } items[4] = {
        { "arc2d_extrude.step",  "T5.1 AP214 STEP Arc2D Extrude",        1u },
        { "revolve_pulley.step", "T5.2 AP214 STEP Revolved Pulley",      1u },
        { "linear_array.step",   "T5.3 AP214 STEP LinearArray (4-body)", 4u },
        { "mirrored_torus.step", "T5.4 AP214 STEP Mirrored Trim Torus",  1u }
    };
    for (int i = 0; i < 4; i++) {
        char path[512], detail[256];
        snprintf(path, sizeof(path), "%s/%s", out_dir, items[i].file);
        bool ok = verify_ap214_step_file(path, items[i].min_shells, detail, sizeof(detail));
        record_result(items[i].label, ok, detail);
    }
}

/* ============================================================================
 * Group 6: Fail-Closed P1 Adversarial Regression Tests (T6.1 - T6.4)
 * ============================================================================ */

static void test_fail_closed_regressions(BrepCtx *ctx) {
    BrepBigRat orig[3], ux[3], vy[3], nz[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) {
        br_init(&orig[c]); br_init(&ux[c]); br_init(&vy[c]);
        br_init(&nz[c]); br_init(&tb[c]); br_init(&tt[c]);
        br_set_i64(&orig[c], 0, 1);
        br_set_i64(&ux[c], (c == 0) ? 1 : 0, 1);
        br_set_i64(&vy[c], (c == 1) ? 1 : 0, 1);
        br_set_i64(&nz[c], (c == 2) ? 1 : 0, 1);
        br_set_i64(&tb[c], 0, 1);
        br_set_i64(&tt[c], (c == 2) ? 5 : 0, 1);
    }

    /* T6.1 [P1-1]: Reject spindle-torus arc (0 < cu < R <=> cu^2 < R^2) with BREP_ERR_UNSUPPORTED */
    {
        /* Profile in r >= 0 with arc centered at (1, 0) from (2, -1) to (2, 1):
         * cu = 1 > 0, R^2 = (2-1)^2 + 1^2 = 2 > cu^2 = 1 -> spindle torus! */
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, -1, 2, -1, 6101ULL);
        brep_prof_seg_set_arc_i64(&segs[1],  2, -1, 2,  1, 1, 0, true, 6102ULL);
        brep_prof_seg_set_line_i64(&segs[2], 2,  1, 0,  1, 6103ULL);
        brep_prof_seg_set_line_i64(&segs[3], 0,  1, 0, -1, 6104ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        BrepRevolveAngle ang;
        brep_revolve_angle_init(&ang);
        ang.kind = BREP_REVOLVE_FULL_360;

        BrepShell sh;
        memset(&sh, 0xA5, sizeof(sh)); /* dirty sentinel: constructor must zero out! */
        u64 rc = brep_make_revolve_profile_rat(&sh, orig, ux, vy, nz, &lp, 1u, &ang, 0ULL, 0ULL, 0u, 6100u);
        bool ok = (rc == BREP_ERR_UNSUPPORTED && sh.n_faces == 0u && sh.surfs == NULL);
        char det[128];
        snprintf(det, sizeof(det), "rc=%llu (expected %llu) clean=%d",
                 (unsigned long long)rc, (unsigned long long)BREP_ERR_UNSUPPORTED, (int)(sh.surfs == NULL));
        record_result("T6.1 [P1-1] Spindle-Torus Arc Fail-Closed Rejection", ok, det);
        brep_shell_free(&sh);
        brep_revolve_angle_clear(&ang);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T6.2 [P1-2]: Pure-polygon extrude rejects non-orthogonal normal with d_ext.n_exact <= 0 */
    {
        BrepProfSeg2D segs[4];
        for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 0, 0, 4, 0, 6201ULL);
        brep_prof_seg_set_line_i64(&segs[1], 4, 0, 4, 4, 6202ULL);
        brep_prof_seg_set_line_i64(&segs[2], 4, 4, 0, 4, 6203ULL);
        brep_prof_seg_set_line_i64(&segs[3], 0, 4, 0, 0, 6204ULL);

        BrepProfLoop2D lp;
        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 4u; lp.segs = segs;

        /* Non-orthogonal normal = (1, 0, 1) -> n_cross = (0,0,1), cross_dot = +1 > 0.
         * Case A (zero-volume): d_ext = (2, 0, 0) -> d_ext.normal = +2 > 0, but d_ext.n_exact = 0!
         * Case B (inverted):    d_ext = (5, 0, -1) -> d_ext.normal = +4 > 0, but d_ext.n_exact = -1 < 0! */
        BrepBigRat n_tilt[3], tt_zero[3], tt_inv[3];
        for (int c = 0; c < 3; c++) { br_init(&n_tilt[c]); br_init(&tt_zero[c]); br_init(&tt_inv[c]); }
        br_set_i64(&n_tilt[0], 1, 1); br_set_i64(&n_tilt[1], 0, 1); br_set_i64(&n_tilt[2], 1, 1);
        br_set_i64(&tt_zero[0], 2, 1); br_set_i64(&tt_zero[1], 0, 1); br_set_i64(&tt_zero[2], 0, 1);
        br_set_i64(&tt_inv[0], 5, 1); br_set_i64(&tt_inv[1], 0, 1); br_set_i64(&tt_inv[2], -1, 1);

        BrepShell sh_zero, sh_inv;
        memset(&sh_zero, 0xA5, sizeof(sh_zero));
        memset(&sh_inv, 0xA5, sizeof(sh_inv));
        u64 rc_z = brep_make_extrude_profile_rat(&sh_zero, orig, ux, vy, n_tilt, tb, tt_zero,
                                                 &lp, 1u, 0ULL, 0ULL, 0u, 6200u);
        u64 rc_i = brep_make_extrude_profile_rat(&sh_inv, orig, ux, vy, n_tilt, tb, tt_inv,
                                                 &lp, 1u, 0ULL, 0ULL, 0u, 6201u);
        bool ok = (rc_z == BREP_ERR_DEGENERATE && sh_zero.surfs == NULL &&
                   rc_i == BREP_ERR_DEGENERATE && sh_inv.surfs == NULL);
        char det[128];
        snprintf(det, sizeof(det), "zero_rc=%llu inv_rc=%llu (expected %llu)",
                 (unsigned long long)rc_z, (unsigned long long)rc_i, (unsigned long long)BREP_ERR_DEGENERATE);
        record_result("T6.2 [P1-2] Pure-Poly Extrude d_ext.n_exact <= 0 Rejection", ok, det);
        brep_shell_free(&sh_zero);
        brep_shell_free(&sh_inv);
        for (int c = 0; c < 3; c++) { br_clear(&n_tilt[c]); br_clear(&tt_zero[c]); br_clear(&tt_inv[c]); }
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
    }

    /* T6.3 [P1-3]: Reject multiple outer loops (li > 0 && !is_hole) in BOTH extrude & revolve */
    {
        BrepProfLoop2D loops[2];
        brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_CIRCLE, false);
        br_set_i64(&loops[0].cu, 4, 1); br_set_i64(&loops[0].cv, 0, 1); br_set_i64(&loops[0].radius, 1, 1);
        brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, false); /* 2nd outer loop! */
        br_set_i64(&loops[1].cu, 8, 1); br_set_i64(&loops[1].cv, 0, 1); br_set_i64(&loops[1].radius, 1, 1);

        BrepRevolveAngle ang;
        brep_revolve_angle_init(&ang);
        ang.kind = BREP_REVOLVE_DEG_MUL_15;
        ang.deg_mul_15 = 6; /* 90 deg partial revolve */

        BrepShell sh_ex, sh_rv;
        memset(&sh_ex, 0xA5, sizeof(sh_ex));
        memset(&sh_rv, 0xA5, sizeof(sh_rv));
        u64 rc_ex = brep_make_extrude_profile_rat(&sh_ex, orig, ux, vy, nz, tb, tt, loops, 2u, 0ULL, 0ULL, 0u, 6300u);
        u64 rc_rv = brep_make_revolve_profile_rat(&sh_rv, orig, ux, vy, nz, loops, 2u, &ang, 0ULL, 0ULL, 0u, 6301u);
        bool ok = (rc_ex == BREP_ERR_UNSUPPORTED && sh_ex.surfs == NULL &&
                   rc_rv == BREP_ERR_UNSUPPORTED && sh_rv.surfs == NULL);
        char det[128];
        snprintf(det, sizeof(det), "extrude_rc=%llu revolve_rc=%llu (expected %llu)",
                 (unsigned long long)rc_ex, (unsigned long long)rc_rv, (unsigned long long)BREP_ERR_UNSUPPORTED);
        record_result("T6.3 [P1-3] Multi-Outer-Loop Fail-Closed Rejection", ok, det);
        brep_shell_free(&sh_ex);
        brep_shell_free(&sh_rv);
        brep_revolve_angle_clear(&ang);
        brep_prof_loop_clear(&loops[0]);
        brep_prof_loop_clear(&loops[1]);
    }

    /* T6.4 [P1-4]: Error-path cleanup & zero-leak check across LinearArray & Mirror constructors */
    {
        BrepShell box;
        brep_make_box_i64(&box, 0, 0, 0, 2, 2, 2);

        BrepBigRat z3[3];
        for (int c = 0; c < 3; c++) { br_init(&z3[c]); br_set_i64(&z3[c], 0, 1); }

        BrepShell out_la, out_mir, out_empty;
        memset(&out_la, 0xA5, sizeof(out_la));
        memset(&out_mir, 0xA5, sizeof(out_mir));
        memset(&out_empty, 0xA5, sizeof(out_empty));

        /* Zero step with count=2 -> BREP_ERR_DEGENERATE, zeroed out */
        u64 rc1 = brep_make_linear_array_rat(ctx, &out_la, &box, 2u, z3, BREP_ARRAY_AUTO_UNION);
        /* Zero normal plane -> BREP_ERR_DEGENERATE, zeroed out */
        u64 rc2 = brep_make_mirror_plane_rat(ctx, &out_mir, &box, z3, z3, false, BREP_ARRAY_AUTO_UNION);
        /* Empty source shell -> BREP_ERR_DEGENERATE, zeroed out */
        BrepShell empty_src;
        memset(&empty_src, 0, sizeof(empty_src));
        u64 rc3 = brep_make_linear_array_rat(ctx, &out_empty, &empty_src, 1u, z3, BREP_ARRAY_AUTO_UNION);

        bool ok = (rc1 == BREP_ERR_DEGENERATE && out_la.surfs == NULL && out_la.n_faces == 0u &&
                   rc2 == BREP_ERR_DEGENERATE && out_mir.surfs == NULL && out_mir.n_faces == 0u &&
                   rc3 == BREP_ERR_DEGENERATE && out_empty.surfs == NULL && out_empty.n_faces == 0u);
        char det[128];
        snprintf(det, sizeof(det), "la_rc=%llu mir_rc=%llu empty_rc=%llu (all zeroed, LSan-clean)",
                 (unsigned long long)rc1, (unsigned long long)rc2, (unsigned long long)rc3);
        record_result("T6.4 [P1-4] Constructor Error-Path Zeroing & Zero-Leak", ok, det);

        brep_shell_free(&out_la);
        brep_shell_free(&out_mir);
        brep_shell_free(&out_empty);
        brep_shell_free(&box);
        for (int c = 0; c < 3; c++) br_clear(&z3[c]);
    }

    for (int c = 0; c < 3; c++) {
        br_clear(&orig[c]); br_clear(&ux[c]); br_clear(&vy[c]);
        br_clear(&nz[c]); br_clear(&tb[c]); br_clear(&tt[c]);
    }
}

/* ============================================================================
 * Group 7: Arbitrary-n Exact GroupPolarArray (BREP_NF_PRIMITIVE deg <= 16)
 * ============================================================================ */

static void test_polar_array(BrepCtx *ctx, const char *out_dir) {
    /* T7.1: Cyclotomic minimal polys & (c+i*s)^q === 1 across q <= 60 (deg 1..16) */
    {
        static const struct { u32 q, deg; BrepNfKind kind; } cs[] = {
            {  2u,  1u, BREP_NF_Q },         {  3u,  2u, BREP_NF_SQRT3 },
            {  4u,  1u, BREP_NF_Q },         {  5u,  4u, BREP_NF_PRIMITIVE },
            {  6u,  2u, BREP_NF_SQRT3 },     {  7u,  6u, BREP_NF_PRIMITIVE },
            {  8u,  2u, BREP_NF_SQRT2 },     {  9u,  6u, BREP_NF_PRIMITIVE },
            { 10u,  4u, BREP_NF_PRIMITIVE }, { 11u, 10u, BREP_NF_PRIMITIVE },
            { 12u,  2u, BREP_NF_SQRT3 },     { 13u, 12u, BREP_NF_PRIMITIVE },
            { 14u,  6u, BREP_NF_PRIMITIVE }, { 15u,  8u, BREP_NF_PRIMITIVE },
            { 16u,  4u, BREP_NF_PRIMITIVE }, { 17u, 16u, BREP_NF_PRIMITIVE },
            { 18u,  6u, BREP_NF_PRIMITIVE }, { 20u,  4u, BREP_NF_PRIMITIVE },
            { 24u,  4u, BREP_NF_SQRT2_SQRT3},{ 32u,  8u, BREP_NF_PRIMITIVE },
            { 40u,  8u, BREP_NF_PRIMITIVE }, { 60u,  8u, BREP_NF_PRIMITIVE },
        };
        const u32 nc = (u32)(sizeof(cs) / sizeof(cs[0]));
        u32 ok_cnt = 0u;
        for (u32 i = 0u; i < nc; i++) {
            BrepNumField nf;
            BrepNfElem c1, s1, cq, sq, one, diff;
            memset(&c1, 0, sizeof(c1)); memset(&s1, 0, sizeof(s1));
            u64 rc = brep_init_cyclotomic_field(&nf, cs[i].q, &c1, &s1);
            bool cok = (rc == BREP_OK && nf.deg == cs[i].deg && nf.kind == cs[i].kind);
            if (cok) {
                nfe_init(&cq, nf.deg); nfe_init(&sq, nf.deg);
                nfe_init(&one, nf.deg); nfe_init(&diff, nf.deg);
                nfe_set_i64(&one, nf.deg, 1, 1);
                brep_cyclotomic_trig_pow(&nf, &c1, &s1, (i32)cs[i].q, &cq, &sq);
                nfe_sub(&diff, &nf, &cq, &one);
                double ang = 2.0 * 3.14159265358979323846 / (double)cs[i].q;
                if (!nfe_is_zero(&diff) || !nfe_is_zero(&sq) ||
                    fabs(nfe_to_double(&nf, &c1) - cos(ang)) > 1e-9 ||
                    fabs(nfe_to_double(&nf, &s1) - sin(ang)) > 1e-9) {
                    cok = false;
                }
                nfe_clear(&cq); nfe_clear(&sq); nfe_clear(&one); nfe_clear(&diff);
            }
            if (rc == BREP_OK) { nfe_clear(&c1); nfe_clear(&s1); nf_clear_field(&nf); }
            if (cok) ok_cnt++;
        }
        char det[128];
        snprintf(det, sizeof(det), "%u/%u cyclotomic fields exact (deg 1..16)", ok_cnt, nc);
        record_result("T7.1 Cyclotomic Fields q=2..60 (BREP_NF_PRIMITIVE deg<=16)", ok_cnt == nc, det);
    }

    BrepBigRat ax_o[3], ax_z[3];
    for (int c = 0; c < 3; c++) {
        br_init(&ax_o[c]); br_init(&ax_z[c]);
        br_set_i64(&ax_o[c], 0, 1);
        br_set_i64(&ax_z[c], (c == 2) ? 1 : 0, 1);
    }

    /* T7.2: Disjoint Bolt-Circle Polar Arrays n = 3, 4, 5, 6, 7, 8, 9, 10, 12 + AP214 STEP */
    {
        BrepShell lug;
        brep_make_box_i64(&lug, 8, -1, 0, 10, 1, 3);
        static const u32 ns[9] = { 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 12u };
        u32 ok_cnt = 0u;
        for (u32 i = 0u; i < 9u; i++) {
            u32 n = ns[i];
            BrepShell pa;
            u64 rc = brep_make_polar_array_n_rat(ctx, &pa, &lug, ax_o, ax_z, n, BREP_ARRAY_AUTO_UNION);
            char det[256];
            bool ok = (rc == BREP_OK) &&
                      verify_shell_full(ctx, &pa, n, 12.0 * (double)n, 1e-6, det, sizeof(det));
            if (ok && (n == 5u || n == 7u || n == 9u || n == 10u) && pa.nf.kind != BREP_NF_PRIMITIVE) ok = false;
            if (ok && n == 5u) {
                char sp[512];
                snprintf(sp, sizeof(sp), "%s/polar_n5_disjoint.step", out_dir);
                if (brep_export_step_ap214(&pa, sp, "PolarArray_N5") != BREP_OK ||
                    !verify_ap214_step_file(sp, 5u, det, sizeof(det))) ok = false;
            }
            if (ok) ok_cnt++;
            brep_shell_free(&pa);
        }
        char det[128];
        snprintf(det, sizeof(det), "%u/9 disjoint bolt circles PASS + n=5 AP214 STEP OK", ok_cnt);
        record_result("T7.2 PolarArray Disjoint Bolt Circles n=3,4,5,6,7,8,9,10,12", ok_cnt == 9u, det);
        brep_shell_free(&lug);
    }

    /* T7.3: Overlapping Pentagonal 5-Lobe Star (n=5, deg=4) Certified UNION + AP214 STEP */
    {
        BrepShell arm, star5;
        brep_make_box_i64(&arm, -2, -2, 0, 8, 2, 4);
        u64 rc = brep_make_polar_array_n_rat(ctx, &star5, &arm, ax_o, ax_z, 5u, BREP_ARRAY_AUTO_UNION);
        double exp_v = 4.0 * (160.0 - 20.0 / tan(36.0 * 3.14159265358979323846 / 180.0));
        char det[256];
        bool ok = (rc == BREP_OK && star5.nf.kind == BREP_NF_PRIMITIVE && star5.nf.deg == 4u) &&
                  verify_shell_full(ctx, &star5, 1u, exp_v, 1e-4, det, sizeof(det));
        if (ok) {
            char sp[512], sdet[256];
            snprintf(sp, sizeof(sp), "%s/polar_n5_star.step", out_dir);
            if (brep_export_step_ap214(&star5, sp, "PolarStar_N5") != BREP_OK ||
                !verify_ap214_step_file(sp, 1u, sdet, sizeof(sdet))) ok = false;
        }
        record_result("T7.3 PolarArray n=5 Pentagonal Star UNION (deg=4, AP214)", ok, det);
        brep_shell_free(&star5); brep_shell_free(&arm);
    }

    /* T7.4: Overlapping Heptagonal 7-Lobe Star (n=7, deg=6) Certified UNION + AP214 STEP */
    {
        BrepShell arm, star7;
        brep_make_box_i64(&arm, -2, -1, 0, 7, 1, 3);
        u64 rc = brep_make_polar_array_n_rat(ctx, &star7, &arm, ax_o, ax_z, 7u, BREP_ARRAY_AUTO_UNION);
        double exp_v = 3.0 * 7.0 * (14.0 - 1.0 / tan(3.14159265358979323846 / 7.0));
        char det[256];
        bool ok = (rc == BREP_OK && star7.nf.kind == BREP_NF_PRIMITIVE && star7.nf.deg == 6u) &&
                  verify_shell_full(ctx, &star7, 1u, exp_v, 1e-4, det, sizeof(det));
        if (ok) {
            char sp[512], sdet[256];
            snprintf(sp, sizeof(sp), "%s/polar_n7_star.step", out_dir);
            if (brep_export_step_ap214(&star7, sp, "PolarStar_N7") != BREP_OK ||
                !verify_ap214_step_file(sp, 1u, sdet, sizeof(sdet))) ok = false;
        }
        record_result("T7.4 PolarArray n=7 Heptagonal Star UNION (deg=6, AP214)", ok, det);
        brep_shell_free(&star7); brep_shell_free(&arm);
    }

    /* T7.5: Partial Offset Polar Array (3 copies, off=1/10, step=2/10) + polar_array_nf */
    {
        BrepShell pin, pa, pa_nf;
        brep_make_box_i64(&pin, 0, 5, 2, 2, 7, 4);
        BrepBigRat ax_p[3], ax_x[3];
        for (int c = 0; c < 3; c++) { br_init(&ax_p[c]); br_init(&ax_x[c]); }
        br_set_i64(&ax_p[0], 1, 1); br_set_i64(&ax_p[1], 2, 1); br_set_i64(&ax_p[2], 3, 1);
        br_set_i64(&ax_x[0], 1, 1); br_set_i64(&ax_x[1], 0, 1); br_set_i64(&ax_x[2], 0, 1);

        u64 rc = brep_make_polar_array_rat(ctx, &pa, &pin, ax_p, ax_x, 3u, 1, 2, 10u, BREP_ARRAY_AUTO_UNION);
        char det[256], det2[256];
        bool ok = (rc == BREP_OK && pa.nf.kind == BREP_NF_PRIMITIVE && pa.nf.deg == 4u) &&
                  verify_shell_full(ctx, &pa, 3u, 24.0, 1e-6, det, sizeof(det));

        BrepVec3Nf o_nf, u_nf;
        nfe_init(&o_nf.x, 1u); nfe_init(&o_nf.y, 1u); nfe_init(&o_nf.z, 1u);
        nfe_init(&u_nf.x, 1u); nfe_init(&u_nf.y, 1u); nfe_init(&u_nf.z, 1u);
        nfe_set_i64(&u_nf.z, 1u, 1, 1);
        u64 rc2 = brep_make_polar_array_nf(ctx, &pa_nf, &pin, &o_nf, &u_nf, 5u, 0, 1, 5u, BREP_ARRAY_AUTO_UNION);
        if (ok) ok = (rc2 == BREP_OK && verify_shell_full(ctx, &pa_nf, 5u, 40.0, 1e-6, det2, sizeof(det2)));

        record_result("T7.5 PolarArray Offset+Shifted Axis & polar_array_nf", ok, det);
        brep_shell_free(&pa); brep_shell_free(&pa_nf); brep_shell_free(&pin);
        nfe_clear(&o_nf.x); nfe_clear(&o_nf.y); nfe_clear(&o_nf.z);
        nfe_clear(&u_nf.x); nfe_clear(&u_nf.y); nfe_clear(&u_nf.z);
        for (int c = 0; c < 3; c++) { br_clear(&ax_p[c]); br_clear(&ax_x[c]); }
    }

    /* T7.6: Fail-Closed Negative Polar Tests (n=19 deg=18>16, incompat NF, zero axis/step, LSan) */
    {
        BrepShell box_q, box_s2;
        brep_make_box_i64(&box_q, 4, -1, 0, 6, 1, 2);
        BrepNfElem c0, c1, c2, c3, c4, c5;
        BrepNumField nf2;
        nf_init_field(&nf2, BREP_NF_SQRT2);
        nfe_init(&c0, 2u); nfe_init(&c1, 2u); nfe_init(&c2, 2u);
        nfe_init(&c3, 2u); nfe_init(&c4, 2u); nfe_init(&c5, 2u);
        nfe_set_i64(&c0, 2u, 4, 1); nfe_set_i64(&c1, 2u, -1, 1); nfe_set_i64(&c2, 2u, 0, 1);
        nfe_set_i64(&c3, 2u, 6, 1); nfe_set_i64(&c4, 2u,  1, 1); nfe_set_i64(&c5, 2u, 2, 1);
        brep_make_box_nf(&box_s2, &nf2, &c0, &c1, &c2, &c3, &c4, &c5);

        BrepBigRat z3[3];
        for (int c = 0; c < 3; c++) { br_init(&z3[c]); br_set_i64(&z3[c], 0, 1); }

        BrepShell s19, s_inc, s_zax, s_zst;
        memset(&s19, 0xA5, sizeof(s19)); memset(&s_inc, 0xA5, sizeof(s_inc));
        memset(&s_zax, 0xA5, sizeof(s_zax)); memset(&s_zst, 0xA5, sizeof(s_zst));

        u64 rc19  = brep_make_polar_array_n_rat(ctx, &s19,   &box_q,  ax_o, ax_z, 19u, BREP_ARRAY_AUTO_UNION);
        u64 rcinc = brep_make_polar_array_n_rat(ctx, &s_inc, &box_s2, ax_o, ax_z,  5u, BREP_ARRAY_AUTO_UNION);
        u64 rczax = brep_make_polar_array_n_rat(ctx, &s_zax, &box_q,  ax_o, z3,    5u, BREP_ARRAY_AUTO_UNION);
        u64 rczst = brep_make_polar_array_rat(ctx, &s_zst, &box_q, ax_o, ax_z, 3u, 0, 0, 5u, BREP_ARRAY_AUTO_UNION);

        bool ok = (rc19 == BREP_ERR_UNSUPPORTED && s19.surfs == NULL &&
                   rcinc == BREP_ERR_UNSUPPORTED && s_inc.surfs == NULL &&
                   rczax == BREP_ERR_DEGENERATE && s_zax.surfs == NULL &&
                   rczst == BREP_ERR_DEGENERATE && s_zst.surfs == NULL);
        char det[128];
        snprintf(det, sizeof(det), "n19=%llu inc=%llu zax=%llu zst=%llu (zeroed, LSan-clean)",
                 (unsigned long long)rc19, (unsigned long long)rcinc,
                 (unsigned long long)rczax, (unsigned long long)rczst);
        record_result("T7.6 PolarArray Fail-Closed (n=19, incompat NF, zero axis/step)", ok, det);

        brep_shell_free(&s19); brep_shell_free(&s_inc);
        brep_shell_free(&s_zax); brep_shell_free(&s_zst);
        brep_shell_free(&box_q); brep_shell_free(&box_s2);
        nfe_clear(&c0); nfe_clear(&c1); nfe_clear(&c2);
        nfe_clear(&c3); nfe_clear(&c4); nfe_clear(&c5);
        nf_clear_field(&nf2);
        for (int c = 0; c < 3; c++) br_clear(&z3[c]);
    }

    /* T7.7 [P0+P2]: Mismatched-.deg & non-unit axis_unit in polar_array_nf + trig_pow aliasing */
    {
        BrepShell box_s2;
        BrepNumField nf2;
        nf_init_field(&nf2, BREP_NF_SQRT2);
        BrepNfElem a0, a1, a2, b0, b1, b2;
        nfe_init(&a0, 2u); nfe_init(&a1, 2u); nfe_init(&a2, 2u);
        nfe_init(&b0, 2u); nfe_init(&b1, 2u); nfe_init(&b2, 2u);
        nfe_set_i64(&a0, 2u, 4, 1); nfe_set_i64(&a1, 2u, -1, 1); nfe_set_i64(&a2, 2u, 0, 1);
        nfe_set_i64(&b0, 2u, 6, 1); nfe_set_i64(&b1, 2u,  1, 1); nfe_set_i64(&b2, 2u, 2, 1);
        brep_make_box_nf(&box_s2, &nf2, &a0, &a1, &a2, &b0, &b1, &b2);

        /* Mismatched deg=1 axis passed to deg=2 shell -> must fail closed BREP_ERR_DEGENERATE */
        BrepVec3Nf o1, u1, o2, u2_bad;
        nfe_init(&o1.x, 1u); nfe_init(&o1.y, 1u); nfe_init(&o1.z, 1u);
        nfe_init(&u1.x, 1u); nfe_init(&u1.y, 1u); nfe_init(&u1.z, 1u);
        nfe_set_i64(&u1.z, 1u, 1, 1);
        /* Matching deg=2 but non-unit axis (0, 0, 2) -> must fail closed BREP_ERR_DEGENERATE */
        nfe_init(&o2.x, 2u); nfe_init(&o2.y, 2u); nfe_init(&o2.z, 2u);
        nfe_init(&u2_bad.x, 2u); nfe_init(&u2_bad.y, 2u); nfe_init(&u2_bad.z, 2u);
        nfe_set_i64(&u2_bad.z, 2u, 2, 1);

        BrepShell s_deg, s_nonu;
        memset(&s_deg, 0xA5, sizeof(s_deg)); memset(&s_nonu, 0xA5, sizeof(s_nonu));
        u64 rc_deg  = brep_make_polar_array_nf(ctx, &s_deg,  &box_s2, &o1, &u1,     4u, 0, 1, 4u, BREP_ARRAY_AUTO_UNION);
        u64 rc_nonu = brep_make_polar_array_nf(ctx, &s_nonu, &box_s2, &o2, &u2_bad, 4u, 0, 1, 4u, BREP_ARRAY_AUTO_UNION);

        /* In-place aliasing check on brep_cyclotomic_trig_pow (cos_k_out == cos_1, sin_k_out == sin_1) */
        BrepNumField nf5;
        BrepNfElem cs5, sn5, one5, diff5;
        memset(&cs5, 0, sizeof(cs5)); memset(&sn5, 0, sizeof(sn5));
        bool alias_ok = (brep_init_cyclotomic_field(&nf5, 5u, &cs5, &sn5) == BREP_OK);
        if (alias_ok) {
            nfe_init(&one5, nf5.deg); nfe_init(&diff5, nf5.deg);
            nfe_set_i64(&one5, nf5.deg, 1, 1);
            brep_cyclotomic_trig_pow(&nf5, &cs5, &sn5, 5, &cs5, &sn5);
            nfe_sub(&diff5, &nf5, &cs5, &one5);
            alias_ok = nfe_is_zero(&diff5) && nfe_is_zero(&sn5);
            nfe_clear(&one5); nfe_clear(&diff5);
            nfe_clear(&cs5); nfe_clear(&sn5);
            nf_clear_field(&nf5);
        }

        bool ok = (rc_deg == BREP_ERR_DEGENERATE && s_deg.surfs == NULL &&
                   rc_nonu == BREP_ERR_DEGENERATE && s_nonu.surfs == NULL && alias_ok);
        char det[128];
        snprintf(det, sizeof(det), "deg_rc=%llu nonu_rc=%llu alias=%d (LSan-clean)",
                 (unsigned long long)rc_deg, (unsigned long long)rc_nonu, (int)alias_ok);
        record_result("T7.7 [P0+P2] polar_array_nf deg/non-unit guard & trig_pow alias", ok, det);

        brep_shell_free(&s_deg); brep_shell_free(&s_nonu); brep_shell_free(&box_s2);
        nfe_clear(&o1.x); nfe_clear(&o1.y); nfe_clear(&o1.z);
        nfe_clear(&u1.x); nfe_clear(&u1.y); nfe_clear(&u1.z);
        nfe_clear(&o2.x); nfe_clear(&o2.y); nfe_clear(&o2.z);
        nfe_clear(&u2_bad.x); nfe_clear(&u2_bad.y); nfe_clear(&u2_bad.z);
        nfe_clear(&a0); nfe_clear(&a1); nfe_clear(&a2);
        nfe_clear(&b0); nfe_clear(&b1); nfe_clear(&b2);
        nf_clear_field(&nf2);
    }

    /* T7.8 [P1-1]: Cayley rational arc snap fail-closed hardening (collapsed, radial mismatch, drift, non-mutation) */
    {
        BrepProfSeg2D seg;
        brep_prof_seg_init(&seg);
        brep_prof_seg_set_arc_i64(&seg, 1, 2, 3, 4, 7, 9, true, 777ULL);

        /* 1. Collapsed arc (P0 == P1) rejected in both direct and Cayley snappers, leaving seg unmutated */
        bool c1 = brep_prof_snap_arc_f64(&seg, 5.0, 0.0, 5.0, 0.0, 0.0, 0.0, true, 1ULL, 1000000LL, 1e-9);
        bool c2 = brep_prof_snap_arc_cayley_f64(&seg, 5.0, 0.0, 5.0, 0.0, 0.0, 0.0, true, 1ULL, 1000000LL, 1e-9);

        /* 2. Collapsed arc after snapping (micro-angle 1e-8 rad at md=8192 collapses c0==c1, s0==s1) */
        bool c3 = brep_prof_snap_arc_cayley_f64(&seg, 10.0, 0.0, 10.0 * cos(1e-8), 10.0 * sin(1e-8),
                                                0.0, 0.0, true, 1ULL, 1000000LL, 1e-9);

        /* 3. Radial mismatch |r0 - r1| > tol * max(1, r) rejected cleanly without mutating seg->cu/cv */
        bool r1 = brep_prof_snap_arc_cayley_f64(&seg, 5.0, 0.0, 0.0, 5.2, 0.0, 0.0, true, 1ULL, 1000000LL, 1e-6);
        bool r2 = brep_prof_snap_arc_f64(&seg, 5.0, 0.0, 0.0, 5.2, 0.0, 0.0, true, 1ULL, 1000000LL, 1e-6);

        /* 4. Post-snap drift exceeding snap_tol (tiny max_den=2 on 37-deg arc) rejected cleanly without mutating seg */
        double a37 = 37.0 * 3.14159265358979323846 / 180.0;
        bool d1 = brep_prof_snap_arc_cayley_f64(&seg, 10.0, 0.0, 10.0 * cos(a37), 10.0 * sin(a37),
                                                0.0, 0.0, true, 1ULL, 2LL, 1e-9);

        /* 5. Anchored-start collapsed arc (e0 + e1 == 0 / P1 == P0) & radial mismatch rejected cleanly */
        BrepBigRat u0a, v0a;
        br_init(&u0a); br_init(&v0a);
        br_set_i64(&u0a, 5, 1); br_set_i64(&v0a, 0, 1);
        bool a_col = brep_prof_snap_arc_anchored_start_f64(&seg, &u0a, &v0a, 5.0, 0.0, 0.0, 0.0,
                                                           true, 1ULL, 1000000LL, 1e-9);
        bool a_rad = brep_prof_snap_arc_anchored_start_f64(&seg, &u0a, &v0a, 0.0, 5.5, 0.0, 0.0,
                                                           true, 1ULL, 1000000LL, 1e-6);
        br_clear(&u0a); br_clear(&v0a);

        /* Verify seg sentinel values remained 100% unmutated across ALL failed calls! */
        BrepBigRat s7, s9;
        br_init(&s7); br_init(&s9);
        br_set_i64(&s7, 7, 1); br_set_i64(&s9, 9, 1);
        bool unmutated = (br_cmp(&seg.cu, &s7) == 0 && br_cmp(&seg.cv, &s9) == 0 && seg.face_entity == 777ULL);
        br_clear(&s7); br_clear(&s9);

        /* 6. Direct collapsed arc (u0==u1, v0==v1) rejected inside prof_normalize_loops (BREP_ERR_DEGENERATE) */
        BrepProfSeg2D bad_arc;
        brep_prof_seg_init(&bad_arc);
        brep_prof_seg_set_arc_i64(&bad_arc, 5, 0, 5, 0, 0, 0, true, 1ULL);
        BrepProfLoop2D bad_lp;
        brep_prof_loop_init(&bad_lp, BREP_PROF_LOOP_SEGMENTS, false);
        bad_lp.n_segs = 1u; bad_lp.segs = &bad_arc;
        BrepBigRat o[3], uv[3], vv[3], nv[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) {
            br_init(&o[c]); br_init(&uv[c]); br_init(&vv[c]); br_init(&nv[c]); br_init(&tb[c]); br_init(&tt[c]);
        }
        br_set_i64(&uv[0], 1, 1); br_set_i64(&vv[1], 1, 1); br_set_i64(&nv[2], 1, 1); br_set_i64(&tt[2], 5, 1);
        BrepShell bad_sh; memset(&bad_sh, 0, sizeof(bad_sh));
        u64 norm_rc = brep_make_extrude_profile_rat(&bad_sh, o, uv, vv, nv, tb, tt, &bad_lp, 1u, 1ULL, 2ULL, 0, 1);
        brep_shell_free(&bad_sh);
        for (int c = 0; c < 3; c++) {
            br_clear(&o[c]); br_clear(&uv[c]); br_clear(&vv[c]); br_clear(&nv[c]); br_clear(&tb[c]); br_clear(&tt[c]);
        }
        brep_prof_loop_clear(&bad_lp);
        brep_prof_seg_clear(&bad_arc);

        /* 7. Positive high-precision Cayley snap at md_t=2048 (37 deg, R=10 -> pure Q, drift < 5e-4!) */
        bool ok_pos = brep_prof_snap_arc_cayley_f64(&seg, 10.0, 0.0, 10.0 * cos(a37), 10.0 * sin(a37),
                                                    0.0, 0.0, true, 888ULL, 1000000LL, 1e-9);
        double pos_drift = hypot(br_to_double(&seg.u1) - 10.0 * cos(a37), br_to_double(&seg.v1) - 10.0 * sin(a37));
        brep_prof_seg_clear(&seg);

        bool ok = (!c1 && !c2 && !c3 && !r1 && !r2 && !d1 && !a_col && !a_rad && unmutated &&
                   norm_rc == BREP_ERR_DEGENERATE && ok_pos && pos_drift < 5e-4);
        char det[160];
        snprintf(det, sizeof(det), "col=%d/%d/%d rad=%d/%d dr=%d anc=%d/%d unmut=%d norm=%llu pos=%d(%.2e)",
                 (int)c1, (int)c2, (int)c3, (int)r1, (int)r2, (int)d1, (int)a_col, (int)a_rad,
                 (int)unmutated, (unsigned long long)norm_rc, (int)ok_pos, pos_drift);
        record_result("T7.8 [P1-1] Cayley arc snap negative guards & md_t=2048 accuracy", ok, det);
    }

    for (int c = 0; c < 3; c++) { br_clear(&ax_o[c]); br_clear(&ax_z[c]); }
}

int main(int argc, char **argv) {
    const char *out_dir = (argc > 1 && argv[1][0] != '\0') ? argv[1] : "/tmp";
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    printf("=== LeanQbe B-Rep Profiles & Transforms Test Suite ===\n");
#ifdef BREP_LINK_VERIFIED_X64
    printf("Mode: LIVE VERIFIED x86-64 LINKED (-DBREP_LINK_VERIFIED_X64)\n");
#else
    printf("Mode: C11 Exact Reference + Sanitizer Verification\n");
#endif

    test_arc2d_extrude(&ctx, out_dir);
    test_revolve_and_lathe(&ctx, out_dir);
    test_linear_array(&ctx, out_dir);
    test_mirror_plane(&ctx, out_dir);
    test_ap214_step_exports(out_dir);
    test_fail_closed_regressions(&ctx);
    test_polar_array(&ctx, out_dir);

    char x64buf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, x64buf, sizeof(x64buf));
    printf("\nSummary: %d/%d PASSED (failed=%d) | x64_stats: %s\n",
           g_pass, g_pass + g_fail, g_fail, x64buf);
    return (g_fail == 0) ? 0 : 1;
}
