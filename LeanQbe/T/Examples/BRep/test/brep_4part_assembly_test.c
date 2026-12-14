/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Complete 4-Part 3D-Printed Assembly Benchmark (`brep_4part_assembly_test.c`):
 *   Part 1 — Shower holder (15 steps): cone, back block, bore, tube hole, slot, extension,
 *            30° Cayley extension trim, straight + 62° Cayley bent tie-channel runs with
 *            overhang-free peaked/gable roof, 37° Cayley arc tie relief, left/right legs,
 *            rounded-corner extruded rear boss (R=2), & 45° back-block chamfers
 *   Part 2 — BasePlate (8 steps): 17°-tilted disc, coaxial plug, level-bottom cut on z=0,
 *            coplanar annular rubber recess, screw hole + countersink,
 *            bed chamfer, ledge support, print raft
 *   Part 3 — Collet (9 steps): cylinder, 8-fold pyramid bore, 4-fold top slits, 45° bottom slits,
 *            coaxial bottom cone (r_cone == r_cyl), outer & inner chamfers,
 *            37° non-90° Cayley arc flex zones, print raft
 *   Part 4 — Wedge (8 steps): tapered diamond pyramid, exact Q(sqrt(2)) generator-tangent
 *            inscribed cone (shared apex INTER + UNION), top truncation, corner-rounding cone,
 *            twin 48° non-90° Cayley arc flex-zone relief cuts, 3-lobe 60° Cayley arc crush-rib bore
 *
 * Verifies EVERY feature step (40/40) with live LeanQbe x86-64 machine code:
 *   - brep_cert_check (5-part Boolean certification)
 *   - leanqbe_brep_check_sheet_topo (2-manifold + Euler-Poincare chi)
 *   - brep_x64_verify_mesh_out_watertight (bit-exact watertight triangulation)
 * Optionally exports exact AP214 STEP solids + manifest.json when `--step-dir DIR` is passed!
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_profiles.h"
#include "brep_minkowski.h"

#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>

#define PI_C 3.14159265358979323846

static int g_feat_pass = 0;
static int g_feat_fail = 0;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

/* ============================================================================
 * Live Verified x86-64 Certification Harness
 * ============================================================================ */

static bool verify_sheet_topo_x64(BrepCtx *ctx, const BrepShell *sh, char *err, size_t esz) {
    if (!sh || sh->n_faces == 0u || sh->n_sheets == 0u) {
        snprintf(err, esz, "empty shell");
        return false;
    }
    for (u32 i = 0; i < sh->n_surfs; i++) {
        if (!sh->surfs[i].certified) {
            snprintf(err, esz, "surf %u not certified", i);
            return false;
        }
    }
    for (u32 h = 0; h < sh->n_hes; h++) {
        u32 tw = sh->hes[h].twin_he;
        if (tw == UINT32_MAX || tw >= sh->n_hes || sh->hes[tw].twin_he != h) {
            snprintf(err, esz, "naked/broken half-edge %u on face %u", h, sh->hes[h].face_id);
            return false;
        }
    }
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0; s < sh->n_sheets; s++) {
        u32 n_he_s = 0u;
        for (u32 h = 0; h < sh->n_hes; h++) {
            if (sh->faces[sh->hes[h].face_id].sheet_id == s) n_he_s++;
        }
        if (n_he_s == 0u) continue;
        u32 *he_loc = (u32 *)calloc(sh->n_hes, sizeof(u32));
        u32 *tv_loc = (u32 *)calloc(sh->n_tverts ? sh->n_tverts : 1u, sizeof(u32));
        u32 *te_loc = (u32 *)calloc(sh->n_tedges ? sh->n_tedges : 1u, sizeof(u32));
        u32 *fa_loc = (u32 *)calloc(sh->n_faces ? sh->n_faces : 1u, sizeof(u32));
        for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;
        u32 l_he = 0, l_tv = 0, l_te = 0, l_fa = 0;
        for (u32 fi = 0; fi < sh->n_faces; fi++) if (sh->faces[fi].sheet_id == s) fa_loc[fi] = l_fa++;
        for (u32 i = 0; i < sh->n_tverts; i++) if (sh->tverts[i].sheet_id == s) tv_loc[i] = l_tv++;
        for (u32 h = 0; h < sh->n_hes; h++) if (sh->faces[sh->hes[h].face_id].sheet_id == s) he_loc[h] = l_he++;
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
                src->src_geom_vert, src->dst_geom_vert,
                (src->topo_edge_id < sh->n_tedges) ? te_loc[src->topo_edge_id] : UINT32_MAX,
                src->geom_curve_id,
                (src->face_id < sh->n_faces) ? fa_loc[src->face_id] : UINT32_MAX,
                (src->twin_he < sh->n_hes) ? he_loc[src->twin_he] : UINT32_MAX,
                (src->next_he < sh->n_hes) ? he_loc[src->next_he] : UINT32_MAX,
                (src->prev_he < sh->n_hes) ? he_loc[src->prev_he] : UINT32_MAX,
                src->is_pole ? 1u : 0u, 0u
            };
        }
        u64 xrc = leanqbe_brep_check_sheet_topo(shes, (u64)n_he_s, (u64)l_tv, (u64)l_te,
                                                (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
        brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
        if (xrc != BREP_OK) {
            snprintf(err, esz, "x64 check_sheet_topo failed on sheet %u (rc=%llu)", s, (unsigned long long)xrc);
            return false;
        }
    }
#else
    (void)ctx;
#endif
    return true;
}

static bool verify_prim_step(BrepCtx *ctx, const char *part, const char *feat, const BrepShell *sh) {
    char err[256] = {0};
    bool topo_ok = verify_sheet_topo_x64(ctx, sh, err, sizeof(err));
    BrepMeshOut mesh; brep_mesh_init(&mesh);
    u64 mrc = topo_ok ? brep_export_mesh(ctx, &mesh, sh, 16u, 0ULL) : BREP_ERR_CERT_FAIL;
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0) ? brep_x64_verify_mesh_out_watertight(ctx, &mesh) : BREP_ERR_CERT_FAIL;
    u32 nt = mesh.n_tris;
    brep_mesh_free(&mesh);
    double vol = topo_ok ? brep_shell_exact_volume(sh) : 0.0;
    bool ok = topo_ok && (wrc == BREP_OK) && (vol > 0.0);
    if (ok) g_feat_pass++; else g_feat_fail++;
    printf("  [%s] %-13s | %-38s | deg=%u F=%3u S=%u chi=%2d tris=%5u vol=%9.2f %s\n",
           ok ? "PASS" : "FAIL", part, feat, sh->nf.deg, sh->n_faces, sh->n_sheets,
           sh->n_sheets ? sh->sheets[0].euler_chi : -99, nt, vol, ok ? "" : err);
    return ok;
}

static bool apply_bool_step(BrepCtx *ctx, const char *part, const char *feat,
                            BrepShell *acc, const BrepShell *tool, u64 op) {
    double t0 = now_ms();
    BrepShell nxt; memset(&nxt, 0, sizeof(nxt));
    BrepBoolWitness wit; brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, &nxt, &wit, acc, tool, op);
    BrepCertReport rep; memset(&rep, 0, sizeof(rep));
    u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &nxt, acc, tool) : BREP_ERR_CERT_FAIL;
    brep_witness_free(&wit);

    char err[256] = {0};
    bool topo_ok = (rc == BREP_OK && crc == BREP_OK) && verify_sheet_topo_x64(ctx, &nxt, err, sizeof(err));
    BrepMeshOut mesh; brep_mesh_init(&mesh);
    u64 mrc = topo_ok ? brep_export_mesh(ctx, &mesh, &nxt, 16u, 0ULL) : BREP_ERR_CERT_FAIL;
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0) ? brep_x64_verify_mesh_out_watertight(ctx, &mesh) : BREP_ERR_CERT_FAIL;
    u32 nt = mesh.n_tris;
    brep_mesh_free(&mesh);
    double vol = (rc == BREP_OK && nxt.n_faces > 0) ? brep_shell_exact_volume(&nxt) : 0.0;
    double dt = now_ms() - t0;

    bool ok = (rc == BREP_OK && crc == BREP_OK && topo_ok && wrc == BREP_OK && vol > 0.0);
    if (ok) g_feat_pass++; else g_feat_fail++;
    printf("  [%s] %-13s | %-38s | deg=%u F=%3u S=%u chi=%2d tris=%5u vol=%9.2f (%6.1f ms)%s%s\n",
           ok ? "PASS" : "FAIL", part, feat, nxt.nf.deg, nxt.n_faces, nxt.n_sheets,
           nxt.n_sheets ? nxt.sheets[0].euler_chi : -99, nt, vol, dt,
           ok ? "" : " FAIL: ",
           ok ? "" : (rep.fail_reason[0] ? rep.fail_reason : (err[0] ? err : "watertight/bool failed")));
    if (rc == BREP_OK && nxt.n_faces > 0) {
        brep_shell_free(acc);
        *acc = nxt;
    } else {
        brep_shell_free(&nxt);
    }
    return ok;
}

/* ============================================================================
 * Geometry Construction Helpers
 * ============================================================================ */

static u64 make_box_f(BrepShell *out, double x0, double y0, double z0, double x1, double y1, double z1) {
    BrepBigRat rx0, ry0, rz0, rx1, ry1, rz1;
    br_init(&rx0); br_init(&ry0); br_init(&rz0); br_init(&rx1); br_init(&ry1); br_init(&rz1);
    br_snap_from_double(&rx0, x0, 10000LL, 1e-8); br_snap_from_double(&ry0, y0, 10000LL, 1e-8); br_snap_from_double(&rz0, z0, 10000LL, 1e-8);
    br_snap_from_double(&rx1, x1, 10000LL, 1e-8); br_snap_from_double(&ry1, y1, 10000LL, 1e-8); br_snap_from_double(&rz1, z1, 10000LL, 1e-8);
    u64 rc = brep_make_box_rat(out, rx0, ry0, rz0, rx1, ry1, rz1);
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0); br_clear(&rx1); br_clear(&ry1); br_clear(&rz1);
    return rc;
}

static u64 make_cyl_f(BrepShell *out, double cx, double cy, double r, double z0, double z1) {
    BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]); }
    br_set_i64(&u[0], 1, 1); br_set_i64(&v[1], 1, 1); br_set_i64(&n[2], 1, 1);
    br_snap_from_double(&tb[2], z0, 10000LL, 1e-8); br_snap_from_double(&tt[2], z1, 10000LL, 1e-8);
    BrepExtrudeLoop2D lp; memset(&lp, 0, sizeof(lp));
    lp.kind = BREP_EXTRUDE_LOOP_CIRCLE; lp.is_hole = false;
    br_init(&lp.cu); br_init(&lp.cv); br_init(&lp.radius);
    br_snap_from_double(&lp.cu, cx, 10000LL, 1e-8); br_snap_from_double(&lp.cv, cy, 10000LL, 1e-8); br_snap_from_double(&lp.radius, r, 10000LL, 1e-8);
    u64 rc = brep_make_extrude_general_rat(out, o, u, v, n, tb, tt, &lp, 1u, 1ULL, 2ULL, 0, 1);
    br_clear(&lp.cu); br_clear(&lp.cv); br_clear(&lp.radius);
    for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]); }
    return rc;
}

static u64 make_annulus_f(BrepShell *out, double cx, double cy, double r_out, double r_in, double z0, double z1) {
    BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]); }
    br_set_i64(&u[0], 1, 1); br_set_i64(&v[1], 1, 1); br_set_i64(&n[2], 1, 1);
    br_snap_from_double(&tb[2], z0, 10000LL, 1e-8); br_snap_from_double(&tt[2], z1, 10000LL, 1e-8);
    BrepExtrudeLoop2D lps[2]; memset(lps, 0, sizeof(lps));
    for (int i = 0; i < 2; i++) {
        lps[i].kind = BREP_EXTRUDE_LOOP_CIRCLE; lps[i].is_hole = (i == 1);
        br_init(&lps[i].cu); br_init(&lps[i].cv); br_init(&lps[i].radius);
        br_snap_from_double(&lps[i].cu, cx, 10000LL, 1e-8); br_snap_from_double(&lps[i].cv, cy, 10000LL, 1e-8);
        br_snap_from_double(&lps[i].radius, (i == 0) ? r_out : r_in, 10000LL, 1e-8);
    }
    u64 rc = brep_make_extrude_general_rat(out, o, u, v, n, tb, tt, lps, 2u, 1ULL, 2ULL, 0, 1);
    for (int i = 0; i < 2; i++) { br_clear(&lps[i].cu); br_clear(&lps[i].cv); br_clear(&lps[i].radius); }
    for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]); }
    return rc;
}

static u64 make_lathe_poly_360(BrepShell *out, const double (*rz)[2], u32 n_pts) {
    BrepBigRat ao[3], rv[3], tv[3], av[3];
    for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&rv[c]); br_init(&tv[c]); br_init(&av[c]); }
    br_set_i64(&rv[0], 1, 1); br_set_i64(&tv[1], 1, 1); br_set_i64(&av[2], 1, 1);
    BrepProfSeg2D *segs = (BrepProfSeg2D *)calloc(n_pts, sizeof(*segs));
    for (u32 i = 0; i < n_pts; i++) {
        brep_prof_seg_init(&segs[i]);
        BrepBigRat u0, v0, u1, v1; br_init(&u0); br_init(&v0); br_init(&u1); br_init(&v1);
        br_snap_from_double(&u0, rz[i][0], 10000LL, 1e-8); br_snap_from_double(&v0, rz[i][1], 10000LL, 1e-8);
        br_snap_from_double(&u1, rz[(i + 1) % n_pts][0], 10000LL, 1e-8); br_snap_from_double(&v1, rz[(i + 1) % n_pts][1], 10000LL, 1e-8);
        brep_prof_seg_set_line_rat(&segs[i], &u0, &v0, &u1, &v1, 100ULL + i);
        br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
    }
    BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
    lp.n_segs = n_pts; lp.segs = segs;
    BrepRevolveAngle ang; brep_revolve_angle_init(&ang); ang.kind = BREP_REVOLVE_FULL_360;
    u64 rc = brep_make_revolve_profile_rat(out, ao, rv, tv, av, &lp, 1u, &ang, 1ULL, 2ULL, 0, 1);
    brep_revolve_angle_clear(&ang); brep_prof_loop_clear(&lp);
    for (u32 i = 0; i < n_pts; i++) brep_prof_seg_clear(&segs[i]);
    free(segs);
    for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&rv[c]); br_clear(&tv[c]); br_clear(&av[c]); }
    return rc;
}

/* Rotate a shell by exact pure-Q Cayley angle `deg` around axis `ax` (0=X,1=Y,2=Z) and translate */
static u64 xform_cayley_q(BrepShell *out, const BrepShell *in, int ax, double deg, double tx, double ty, double tz) {
    BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
    BrepBigRat t_ang; br_init(&t_ang);
    br_snap_from_double(&t_ang, tan(0.5 * deg * PI_C / 180.0), 4096LL, 1e-8);
    BrepNfElem ca, sa; nfe_init(&ca, 1); nfe_init(&sa, 1);
    brep_cayley_angle_trig(BREP_NF_Q, &t_ang, &ca, &sa);
    br_clear(&t_ang);
    BrepNfElem rot[3][3];
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], 1);
            nfe_set_i64(&rot[r][c], 1, (r == c) ? 1 : 0, 1);
        }
    if (ax == 0) {
        nfe_copy(&rot[1][1], &ca); nfe_neg(&rot[1][2], &sa);
        nfe_copy(&rot[2][1], &sa); nfe_copy(&rot[2][2], &ca);
    } else if (ax == 1) {
        nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][2], &sa);
        nfe_neg(&rot[2][0], &sa);  nfe_copy(&rot[2][2], &ca);
    } else {
        nfe_copy(&rot[0][0], &ca); nfe_neg(&rot[0][1], &sa);
        nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);
    }
    BrepBigRat rtx, rty, rtz;
    br_init(&rtx); br_init(&rty); br_init(&rtz);
    br_snap_from_double(&rtx, tx, 10000LL, 1e-8);
    br_snap_from_double(&rty, ty, 10000LL, 1e-8);
    br_snap_from_double(&rtz, tz, 10000LL, 1e-8);
    BrepVec3Nf tr; nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    nfe_set_rat(&tr.x, 1, &rtx);
    nfe_set_rat(&tr.y, 1, &rty);
    nfe_set_rat(&tr.z, 1, &rtz);
    br_clear(&rtx); br_clear(&rty); br_clear(&rtz);
    u64 rc = brep_shell_transform_field(out, in, &qnf, rot, &tr);
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    nfe_clear(&ca); nfe_clear(&sa); nf_clear_field(&qnf);
    return rc;
}

/* Build a non-90 deg annular arc cutout in pure Q via Fix #1 Cayley snapping! */
static u64 make_cayley_arc_slot_z(BrepShell *out, double cx, double cy,
                                  double rin, double rout, double a0_deg, double a1_deg,
                                  double z0, double z1) {
    double a0 = a0_deg * PI_C / 180.0, a1 = a1_deg * PI_C / 180.0;
    BrepProfSeg2D segs[4];
    for (int k = 0; k < 4; k++) brep_prof_seg_init(&segs[k]);
    bool ok0 = brep_prof_snap_arc_f64(&segs[0],
        cx + rout*cos(a0), cy + rout*sin(a0),
        cx + rout*cos(a1), cy + rout*sin(a1), cx, cy, true, 501ULL, 1000000LL, 1e-9);
    brep_prof_seg_set_line_i64(&segs[1], 0, 0, 1, 0, 502ULL);
    bool ok2 = brep_prof_snap_arc_f64(&segs[2],
        cx + rin*cos(a1), cy + rin*sin(a1),
        cx + rin*cos(a0), cy + rin*sin(a0), cx, cy, false, 503ULL, 1000000LL, 1e-9);
    brep_prof_seg_set_line_i64(&segs[3], 1, 0, 0, 0, 504ULL);
    bool sew = ok0 && ok2 && brep_prof_sew_loop_segments(segs, 4u);

    BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
    lp.n_segs = 4u; lp.segs = segs;
    BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]); }
    br_set_i64(&u[0], 1, 1); br_set_i64(&v[1], 1, 1); br_set_i64(&n[2], 1, 1);
    br_snap_from_double(&tb[2], z0, 10000LL, 1e-8); br_snap_from_double(&tt[2], z1, 10000LL, 1e-8);
    u64 rc = sew ? brep_make_extrude_profile_rat(out, o, u, v, n, tb, tt, &lp, 1u, 1ULL, 2ULL, 0, 1) : BREP_ERR_DEGENERATE;
    brep_prof_loop_clear(&lp);
    for (int k = 0; k < 4; k++) brep_prof_seg_clear(&segs[k]);
    for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]); }
    return rc;
}

/* ============================================================================
 * PART 1 — SHOWER HOLDER (15 Verified Steps, All Pure Q + Peaked Gable Bend!)
 * ============================================================================ */
static bool build_part1_shower_holder(BrepCtx *ctx, BrepShell *out_sh, const char *step_dir) {
    printf("\n=== PART 1: SHOWER HOLDER (15 Steps — Pure Q + Peaked-Roof Non-90 Tie-Channel) ===\n");
    BrepShell acc; memset(&acc, 0, sizeof(acc));
    bool ok = true;

    /* 1. Cone (tapered wand cradle z=[0,42], r=14..18) */
    double rz_cone[4][2] = {{0.0, 0.0}, {14.0, 0.0}, {18.0, 42.0}, {0.0, 42.0}};
    make_lathe_poly_360(&acc, rz_cone, 4);
    ok &= verify_prim_step(ctx, "ShowerHolder", "1. cone (tapered cradle)", &acc);

    /* 2. Back block (transverse x in [-13, 13] inside R=14 cone base -> clean manifold intersection!) */
    {
        BrepShell blk; make_box_f(&blk, -13.0, -34.0, 2.0, 13.0, -8.0, 38.0);
        ok &= apply_bool_step(ctx, "ShowerHolder", "2. back block (UNION)", &acc, &blk, BREP_OP_UNION);
        brep_shell_free(&blk);
    }
    /* 3. Bore (tapered wand bore r=9..13) */
    {
        BrepShell bore;
        double rz_b[4][2] = {{0.0, -2.0}, {8.8, -2.0}, {13.2, 44.0}, {0.0, 44.0}};
        make_lathe_poly_360(&bore, rz_b, 4);
        ok &= apply_bool_step(ctx, "ShowerHolder", "3. bore (tapered wand DIFF)", &acc, &bore, BREP_OP_DIFFERENCE);
        brep_shell_free(&bore);
    }
    /* 4. Tube hole (rail mounting bore through back block) */
    {
        BrepShell th; make_cyl_f(&th, 0.0, -24.0, 5.5, -2.0, 44.0);
        ok &= apply_bool_step(ctx, "ShowerHolder", "4. tube hole (rail bore DIFF)", &acc, &th, BREP_OP_DIFFERENCE);
        brep_shell_free(&th);
    }
    /* 5. Front hose slot */
    {
        BrepShell sl; make_box_f(&sl, -5.5, 4.0, -2.0, 5.5, 24.0, 44.0);
        ok &= apply_bool_step(ctx, "ShowerHolder", "5. slot (front hose entry DIFF)", &acc, &sl, BREP_OP_DIFFERENCE);
        brep_shell_free(&sl);
    }
    /* 6. Extension arm */
    {
        BrepShell ext; make_box_f(&ext, -11.0, -44.0, 6.0, 11.0, -30.0, 30.0);
        ok &= apply_bool_step(ctx, "ShowerHolder", "6. extension arm (UNION)", &acc, &ext, BREP_OP_UNION);
        brep_shell_free(&ext);
    }
    /* 7. Extension trim (angled 30-deg Cayley planar trim on top-rear of extension) */
    {
        BrepShell box_l, trim;
        make_box_f(&box_l, -15.0, -20.0, 0.0, 15.0, 20.0, 20.0);
        xform_cayley_q(&trim, &box_l, 0, 30.0, 0.0, -38.0, 26.0);
        brep_shell_free(&box_l);
        ok &= apply_bool_step(ctx, "ShowerHolder", "7. extension trim (30deg Cayley DIFF)", &acc, &trim, BREP_OP_DIFFERENCE);
        brep_shell_free(&trim);
    }
    /* 8a. Straight tie-channel run with overhang-free 45-deg peaked/gable roof (pentagon along X!) */
    {
        BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]); }
        /* Extrude pentagon in (y, z) along +X from x=-16 to x=0 */
        br_set_i64(&u[1], 1, 1); br_set_i64(&v[2], 1, 1); br_set_i64(&n[0], 1, 1);
        br_set_i64(&tb[0], -16, 1); br_set_i64(&tt[0], 0, 1);
        /* 45-deg overhang-free gable cross section: y in [-17, -13], z in [16, 19], peak at (-15, 21) */
        BrepProfSeg2D segs[5];
        i64 py[5] = {-17, -13, -13, -15, -17};
        i64 pz[5] = { 16,  16,  19,  21,  19};
        for (int k = 0; k < 5; k++) {
            brep_prof_seg_init(&segs[k]);
            brep_prof_seg_set_line_i64(&segs[k], py[k], pz[k], py[(k+1)%5], pz[(k+1)%5], 700ULL + k);
        }
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 5; lp.segs = segs;
        BrepShell ch_str;
        brep_make_extrude_profile_rat(&ch_str, o, u, v, n, tb, tt, &lp, 1u, 1ULL, 2ULL, 0, 1);
        ok &= apply_bool_step(ctx, "ShowerHolder", "8a. straight peaked-roof tie-channel", &acc, &ch_str, BREP_OP_DIFFERENCE);
        brep_shell_free(&ch_str);
        brep_prof_loop_clear(&lp);
        for (int k = 0; k < 5; k++) brep_prof_seg_clear(&segs[k]);
        for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]); }
    }
    /* 8b. Non-90 deg bent tie-channel run (62-deg Cayley sweep!) with overhang-free peaked/gable roof! */
    {
        /* Sweep the exact same 4x(3+2) peaked-roof gable pentagon around axis (0, -25, 0), r in [8, 12],
         * starting along +Y and sweeping 62 deg CCW around -Z toward +X smoothly out the +X side of the back block! */
        BrepBigRat ao[3], rv[3], tv[3], av[3];
        for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&rv[c]); br_init(&tv[c]); br_init(&av[c]); }
        br_set_i64(&ao[0], 0, 1); br_set_i64(&ao[1], -25, 1); br_set_i64(&ao[2], 0, 1);
        /* Right-handed frame: r_vec = +Y, t_vec = +X, axis_vec = -Z (check: +Y x +X = -Z!) */
        br_set_i64(&rv[1], 1, 1); br_set_i64(&tv[0], 1, 1); br_set_i64(&av[2], -1, 1);
        /* In axis=-Z frame, z_local = -z_world, so world z=[16..21] is z_local=[-21..-16]! */
        i64 gr[5] = { 8, 12, 12, 10,  8};
        i64 gz[5] = {-16, -16, -19, -21, -19}; /* CCW/auto-normalized in (r, z_local) -> peaked roof at z_world=21! */
        BrepProfSeg2D segs[5];
        for (int k = 0; k < 5; k++) {
            brep_prof_seg_init(&segs[k]);
            brep_prof_seg_set_line_i64(&segs[k], gr[k], gz[k], gr[(k+1)%5], gz[(k+1)%5], 720ULL + k);
        }
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 5; lp.segs = segs;
        BrepRevolveAngle ang; brep_revolve_angle_init(&ang);
        brep_revolve_angle_cayley_from_deg(&ang, 62.0, 4096LL, 1e-8); /* 62 deg non-90 Cayley bend! */
        BrepShell ch_bend;
        brep_make_revolve_profile_rat(&ch_bend, ao, rv, tv, av, &lp, 1u, &ang, 1ULL, 2ULL, 0, 1);
        ok &= apply_bool_step(ctx, "ShowerHolder", "8b. 62deg Cayley peaked-roof bend", &acc, &ch_bend, BREP_OP_DIFFERENCE);
        brep_shell_free(&ch_bend);
        brep_revolve_angle_clear(&ang); brep_prof_loop_clear(&lp);
        for (int k = 0; k < 5; k++) brep_prof_seg_clear(&segs[k]);
        for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&rv[c]); br_clear(&tv[c]); br_clear(&av[c]); }
    }
    /* 8c. Non-90 deg Cayley arc tie-wrap relief pocket (37 deg arc!) on extension */
    {
        BrepShell arc_rel;
        make_cayley_arc_slot_z(&arc_rel, 0.0, -24.0, 16.5, 22.0, -108.5, -71.5, 11.0, 17.0); /* 37-deg Cayley arc! */
        ok &= apply_bool_step(ctx, "ShowerHolder", "8c. 37deg Cayley arc tie relief", &acc, &arc_rel, BREP_OP_DIFFERENCE);
        brep_shell_free(&arc_rel);
    }
    /* 9. Legs (left & right support legs) */
    {
        BrepShell legL, legR;
        make_box_f(&legL, -13.0, -29.0, -8.0, -7.0, -14.0, 4.0);
        make_box_f(&legR,   7.0, -29.0, -8.0, 13.0, -14.0, 4.0);
        ok &= apply_bool_step(ctx, "ShowerHolder", "9a. left leg (UNION)", &acc, &legL, BREP_OP_UNION);
        ok &= apply_bool_step(ctx, "ShowerHolder", "9b. right leg (UNION)", &acc, &legR, BREP_OP_UNION);
        brep_shell_free(&legL); brep_shell_free(&legR);
    }
    /* 10. Fillets & chamfers: exact rounded-fillet rear mounting boss + exact 45-deg back-block chamfers */
    {
        /* Rounded-corner extruded rear mounting boss (exact R=2 circular fillets along all 4 corners!) */
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&uv[c]); br_init(&vv[c]); br_init(&nm[c]); br_init(&tb[c]); br_init(&tt[c]); }
        /* Extrude rounded rect in (x, z) along -Y from y=-38 to y=-46 */
        br_set_i64(&uv[0], 1, 1); br_set_i64(&vv[2], 1, 1); br_set_i64(&nm[1], -1, 1);
        br_set_i64(&tb[1], -38, 1); br_set_i64(&tt[1], -46, 1);
        BrepProfSeg2D segs[8];
        for (int i = 0; i < 8; i++) brep_prof_seg_init(&segs[i]);
        /* Rounded rect x in [-6, 6], z in [8, 20], fillet radius r=2 */
        brep_prof_seg_set_line_i64(&segs[0], -4,  8,  4,  8, 901ULL);
        brep_prof_seg_set_arc_i64 (&segs[1],  4,  8,  6, 10,  4, 10, true, 902ULL);
        brep_prof_seg_set_line_i64(&segs[2],  6, 10,  6, 18, 903ULL);
        brep_prof_seg_set_arc_i64 (&segs[3],  6, 18,  4, 20,  4, 18, true, 904ULL);
        brep_prof_seg_set_line_i64(&segs[4],  4, 20, -4, 20, 905ULL);
        brep_prof_seg_set_arc_i64 (&segs[5], -4, 20, -6, 18, -4, 18, true, 906ULL);
        brep_prof_seg_set_line_i64(&segs[6], -6, 18, -6, 10, 907ULL);
        brep_prof_seg_set_arc_i64 (&segs[7], -6, 10, -4,  8, -4, 10, true, 908ULL);
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 8u; lp.segs = segs;
        BrepShell rboss;
        brep_make_extrude_profile_rat(&rboss, o, uv, vv, nm, tb, tt, &lp, 1u, 1ULL, 2ULL, 0, 1);
        ok &= apply_bool_step(ctx, "ShowerHolder", "10a. filleted rear boss (R=2 UNION)", &acc, &rboss, BREP_OP_UNION);
        brep_shell_free(&rboss);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 8; i++) brep_prof_seg_clear(&segs[i]);
        for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&uv[c]); br_clear(&vv[c]); br_clear(&nm[c]); br_clear(&tb[c]); br_clear(&tt[c]); }

        /* Exact integer 45-deg bevel chamfers on left & right vertical back-block corners (zero drift!) */
        BrepShell ch_l, ch_r;
        i64 xl[3] = {-14, -10, -14}, yl[3] = {-35, -35, -31};
        i64 xr[3] = { 10,  14,  14}, yr[3] = {-35, -35, -31};
        brep_make_extruded_poly_z_i64(&ch_l, xl, yl, 3u, 0, 42);
        brep_make_extruded_poly_z_i64(&ch_r, xr, yr, 3u, 0, 42);
        ok &= apply_bool_step(ctx, "ShowerHolder", "10b. back-block chamfer L (45deg)", &acc, &ch_l, BREP_OP_DIFFERENCE);
        ok &= apply_bool_step(ctx, "ShowerHolder", "10c. back-block chamfer R (45deg)", &acc, &ch_r, BREP_OP_DIFFERENCE);
        brep_shell_free(&ch_l); brep_shell_free(&ch_r);
    }

    if (step_dir && acc.n_faces > 0) {
        char sp[512]; snprintf(sp, sizeof(sp), "%s/part1_shower_holder.step", step_dir);
        u64 src = brep_minkowski_export_step_ap214(&acc, sp, "ShowerHolder");
        printf("  [STEP] %s rc=%llu\n", sp, (unsigned long long)src);
        ok &= (src == BREP_OK);
    }
    *out_sh = acc;
    return ok;
}

/* ============================================================================
 * PART 2 — BASEPLATE (8 Complete Features, 17° Tilted Cut + Rubber Recess!)
 * ============================================================================ */
static bool build_part2_baseplate(BrepCtx *ctx, BrepShell *out_sh, const char *step_dir) {
    printf("\n=== PART 2: BASEPLATE (8 Features — 17deg Tilted Cut + Coplanar Rubber Recess) ===\n");
    BrepShell acc; memset(&acc, 0, sizeof(acc));
    bool ok = true;

    /* 1. Disc tilted 17 deg around Y (exact pure-Q Cayley!) */
    {
        BrepShell dl; make_cyl_f(&dl, 0.0, 0.0, 25.0, -14.0, 12.0);
        xform_cayley_q(&acc, &dl, 1, 17.0, 0.0, 0.0, 0.0);
        brep_shell_free(&dl);
        ok &= verify_prim_step(ctx, "BasePlate", "1. disc (17deg tilted R=25)", &acc);
    }
    /* 2. Plug (coaxial mounting boss on tilted top) */
    {
        BrepShell pl, pt;
        make_cyl_f(&pl, 0.0, 0.0, 10.0, 10.0, 21.0);
        xform_cayley_q(&pt, &pl, 1, 17.0, 0.0, 0.0, 0.0);
        brep_shell_free(&pl);
        ok &= apply_bool_step(ctx, "BasePlate", "2. plug (coaxial 17deg boss UNION)", &acc, &pt, BREP_OP_UNION);
        brep_shell_free(&pt);
    }
    /* 3. Level-bottom cut on 17 deg tilted plane (horizontal z <= 0 plane slicing tilted disc!) */
    {
        BrepShell cut; make_box_f(&cut, -60.0, -60.0, -40.0, 60.0, 60.0, 0.0);
        ok &= apply_bool_step(ctx, "BasePlate", "3. level-bottom 17deg plane cut", &acc, &cut, BREP_OP_DIFFERENCE);
        brep_shell_free(&cut);
    }
    /* 4. Rubber recess (Fix #2c: coplanar annular rubber pad recess on z=0 elliptical bottom!) */
    {
        BrepShell rec; make_annulus_f(&rec, 0.0, 0.0, 21.5, 11.0, 0.0, 2.0);
        ok &= apply_bool_step(ctx, "BasePlate", "4. rubber recess (coplanar annular)", &acc, &rec, BREP_OP_DIFFERENCE);
        brep_shell_free(&rec);
    }
    /* 5. Screw hole (through-hole + countersink cone on z=0) */
    {
        BrepShell sh;
        double rz_scr6[6][2] = {{0.0, -2.0}, {6.0, -2.0}, {6.0, 0.5}, {3.25, 3.25}, {3.25, 32.0}, {0.0, 32.0}};
        make_lathe_poly_360(&sh, rz_scr6, 6);
        ok &= apply_bool_step(ctx, "BasePlate", "5. screw hole + countersink (DIFF)", &acc, &sh, BREP_OP_DIFFERENCE);
        brep_shell_free(&sh);
    }
    /* 6. Bed chamfer (conical 45-deg elephant's-foot chamfer around the z=0 build-plate rim!) */
    {
        BrepShell ch_bed;
        double rz_bc[4][2] = {{23.5, 0.0}, {28.5, 0.0}, {28.5, 2.0}, {25.5, 2.0}};
        make_lathe_poly_360(&ch_bed, rz_bc, 4);
        ok &= apply_bool_step(ctx, "BasePlate", "6. bed chamfer (z=0 45deg cone DIFF)", &acc, &ch_bed, BREP_OP_DIFFERENCE);
        brep_shell_free(&ch_bed);
    }
    /* 7. Ledge support (alignment ledge unioned onto tilted top/side) */
    {
        BrepShell ld; make_box_f(&ld, -24.0, -7.0, 0.0, -15.0, 7.0, 5.5);
        ok &= apply_bool_step(ctx, "BasePlate", "7. ledge support (UNION)", &acc, &ld, BREP_OP_UNION);
        brep_shell_free(&ld);
    }
    /* 8. Print raft (sacrificial 3D-print brim/raft ring at z=[-1, 0]) */
    {
        BrepShell raft; make_annulus_f(&raft, 0.0, 0.0, 29.0, 22.5, -1.0, 0.0);
        ok &= apply_bool_step(ctx, "BasePlate", "8. print raft brim (UNION)", &acc, &raft, BREP_OP_UNION);
        brep_shell_free(&raft);
    }

    if (step_dir && acc.n_faces > 0) {
        char sp[512]; snprintf(sp, sizeof(sp), "%s/part2_baseplate.step", step_dir);
        u64 src = brep_minkowski_export_step_ap214(&acc, sp, "BasePlate");
        printf("  [STEP] %s rc=%llu\n", sp, (unsigned long long)src);
        ok &= (src == BREP_OK);
    }
    *out_sh = acc;
    return ok;
}

/* ============================================================================
 * PART 3 — COLLET (9 Verified Steps — 8-Fold Bore, Slits, Cone, Chamfers, 37° Flex!)
 * ============================================================================ */
static bool build_part3_collet(BrepCtx *ctx, BrepShell *out_sh, const char *step_dir) {
    printf("\n=== PART 3: COLLET (9 Steps — 8-Fold Bore, Slits, Bottom Cone, Chamfers, 37deg Flex) ===\n");
    BrepShell acc; memset(&acc, 0, sizeof(acc));
    bool ok = true;

    /* 1. Cylinder R=12, z=[0, 26] */
    make_cyl_f(&acc, 0.0, 0.0, 12.0, 0.0, 26.0);
    ok &= verify_prim_step(ctx, "Collet", "1. cylinder (R=12 H=26)", &acc);

    /* 2. 8-fold pyramid bore (Fix #2.1 normalized convex hull UV!) */
    {
        BrepBigRat pts[16][3];
        for (int i = 0; i < 16; i++) for (int c = 0; c < 3; c++) br_init(&pts[i][c]);
        for (int i = 0; i < 8; i++) {
            double a = (2.0 * PI_C * i) / 8.0 + PI_C / 8.0;
            br_snap_from_double(&pts[i][0], 5.5 * cos(a), 10000LL, 1e-7);
            br_snap_from_double(&pts[i][1], 5.5 * sin(a), 10000LL, 1e-7);
            br_set_i64(&pts[i][2], -1, 1);
            br_snap_from_double(&pts[8+i][0], 8.5 * cos(a), 10000LL, 1e-7);
            br_snap_from_double(&pts[8+i][1], 8.5 * sin(a), 10000LL, 1e-7);
            br_set_i64(&pts[8+i][2], 27, 1);
        }
        BrepShell bore; brep_minkowski_make_convex_hull_rat(&bore, pts, 16);
        for (int i = 0; i < 16; i++) for (int c = 0; c < 3; c++) br_clear(&pts[i][c]);
        ok &= apply_bool_step(ctx, "Collet", "2. 8-fold pyramid bore (DIFF)", &acc, &bore, BREP_OP_DIFFERENCE);
        brep_shell_free(&bore);
    }
    /* 3. Top slits (4-fold at 0, 90, 180, 270 deg across quadrant boundaries!) */
    {
        BrepShell sl1, sl4;
        make_box_f(&sl1, 3.0, -0.5, 13.0, 15.0, 0.5, 28.0);
        BrepBigRat ao[3], ad[3];
        for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&ad[c]); }
        br_set_i64(&ad[2], 1, 1);
        brep_make_polar_array_n_rat(ctx, &sl4, &sl1, ao, ad, 4u, BREP_ARRAY_AUTO_UNION);
        ok &= apply_bool_step(ctx, "Collet", "3. top slits (4-fold quadrant seams)", &acc, &sl4, BREP_OP_DIFFERENCE);
        brep_shell_free(&sl1); brep_shell_free(&sl4);
        for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&ad[c]); }
    }
    /* 4. Bottom slits (Fix #2b: 4-fold rotated 45 deg in Q(sqrt(2)) cutting across bottom cone & bore!) */
    {
        BrepShell sl1, sl4;
        make_box_f(&sl1, 3.0, -0.5, -2.0, 15.0, 0.5, 12.0);
        BrepBigRat ao[3], ad[3];
        for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&ad[c]); }
        br_set_i64(&ad[2], 1, 1);
        brep_make_polar_array_rat(ctx, &sl4, &sl1, ao, ad, 4u, 1, 2, 8u, BREP_ARRAY_AUTO_UNION);
        ok &= apply_bool_step(ctx, "Collet", "4. bottom slits (4-fold 45deg DIFF)", &acc, &sl4, BREP_OP_DIFFERENCE);
        brep_shell_free(&sl1); brep_shell_free(&sl4);
        for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&ad[c]); }
    }
    /* 5. Bottom cone (Fix #2b: coaxial cone-cylinder seam sharing r_cone == r_cyl == 12 at z=5!) */
    {
        BrepShell bcone;
        double rz_bc[3][2] = {{9.5, 0.0}, {12.0, 0.0}, {12.0, 5.0}};
        make_lathe_poly_360(&bcone, rz_bc, 3);
        ok &= apply_bool_step(ctx, "Collet", "5. bottom cone (coaxial r_cone==r_cyl)", &acc, &bcone, BREP_OP_DIFFERENCE);
        brep_shell_free(&bcone);
    }
    /* 6a. Outer chamfer & 6b. Inner chamfer (Fix #2b) */
    {
        BrepShell och, ich;
        double rz_oc[3][2] = {{10.5, 26.0}, {12.0, 24.5}, {12.0, 26.0}};
        make_lathe_poly_360(&och, rz_oc, 3);
        ok &= apply_bool_step(ctx, "Collet", "6a. outer chamfer (coaxial R=12 DIFF)", &acc, &och, BREP_OP_DIFFERENCE);
        brep_shell_free(&och);

        double rz_ic[4][2] = {{0.0, 24.5}, {8.0, 24.5}, {9.8, 26.2}, {0.0, 26.2}};
        make_lathe_poly_360(&ich, rz_ic, 4);
        ok &= apply_bool_step(ctx, "Collet", "6b. inner bore chamfer (DIFF)", &acc, &ich, BREP_OP_DIFFERENCE);
        brep_shell_free(&ich);
    }
    /* 7. Non-90 deg flex zones (Fix #1: 37-deg Cayley circular-arc stress-relief windows!) */
    {
        BrepShell fz1, fz4;
        make_cayley_arc_slot_z(&fz1, 0.0, 0.0, 10.2, 13.0, 26.5, 63.5, 14.5, 18.5); /* 37-deg Cayley arc! */
        BrepBigRat ao[3], ad[3];
        for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&ad[c]); }
        br_set_i64(&ad[2], 1, 1);
        brep_make_polar_array_n_rat(ctx, &fz4, &fz1, ao, ad, 4u, BREP_ARRAY_AUTO_UNION);
        ok &= apply_bool_step(ctx, "Collet", "7. 37deg Cayley arc flex zones (4x)", &acc, &fz4, BREP_OP_DIFFERENCE);
        brep_shell_free(&fz1); brep_shell_free(&fz4);
        for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&ad[c]); }
    }
    /* 8. Print raft (sacrificial bottom printing ring z=[-1, 0]) */
    {
        BrepShell raft; make_annulus_f(&raft, 0.0, 0.0, 11.5, 7.0, -1.0, 0.0);
        ok &= apply_bool_step(ctx, "Collet", "8. print raft ring (UNION)", &acc, &raft, BREP_OP_UNION);
        brep_shell_free(&raft);
    }

    if (step_dir && acc.n_faces > 0) {
        char sp[512]; snprintf(sp, sizeof(sp), "%s/part3_collet.step", step_dir);
        u64 src = brep_minkowski_export_step_ap214(&acc, sp, "Collet");
        printf("  [STEP] %s rc=%llu\n", sp, (unsigned long long)src);
        ok &= (src == BREP_OK);
    }
    *out_sh = acc;
    return ok;
}

/* ============================================================================
 * PART 4 — WEDGE (8 Verified Steps — Pyramid, Inscribed Cone, 48° Flex, Crush-Rib Hole!)
 * ============================================================================ */
static bool build_part4_wedge(BrepCtx *ctx, BrepShell *out_sh, const char *step_dir) {
    printf("\n=== PART 4: WEDGE (8 Steps — Pyramid, Tangent Inscribed Cone, 48deg Flex, Crush-Rib Bore) ===\n");
    BrepShell acc; memset(&acc, 0, sizeof(acc));
    bool ok = true;

    /* 1. Diamond pyramid: integer base (+-14, 0, 0), (0, +-14, 0) to sharp apex (0, 0, 20) */
    {
        BrepBigRat pts[5][3];
        for (int i = 0; i < 5; i++) for (int c = 0; c < 3; c++) br_init(&pts[i][c]);
        i64 px[5] = {14, 0, -14, 0, 0}, py[5] = {0, 14, 0, -14, 0}, pz[5] = {0, 0, 0, 0, 20};
        for (int i = 0; i < 5; i++) {
            br_set_i64(&pts[i][0], px[i], 1); br_set_i64(&pts[i][1], py[i], 1); br_set_i64(&pts[i][2], pz[i], 1);
        }
        brep_minkowski_make_convex_hull_rat(&acc, pts, 5);
        for (int i = 0; i < 5; i++) for (int c = 0; c < 3; c++) br_clear(&pts[i][c]);
        ok &= verify_prim_step(ctx, "Wedge", "1. diamond pyramid (apex z=20)", &acc);
    }

    /* 2a. Exact Q(sqrt(2)) generator-tangent inscribed cone with SHARED APEX (0, 0, 20) (Fix #2a!) */
    {
        BrepNumField s2; nf_init_field(&s2, BREP_NF_SQRT2);
        BrepNfElem n0, nz0, nz1, nr0, nr1, seven, sq2;
        nfe_init(&n0, 2); nfe_init(&nz0, 2); nfe_init(&nz1, 2);
        nfe_init(&nr0, 2); nfe_init(&nr1, 2); nfe_init(&seven, 2); nfe_init(&sq2, 2);
        nfe_set_i64(&nz0, 2, 0, 1); nfe_set_i64(&nz1, 2, 20, 1);
        nfe_set_i64(&seven, 2, 7, 1); nfe_set_sqrt_d(&sq2, &s2, 2ULL);
        nfe_mul(&nr0, &s2, &seven, &sq2); /* EXACT inradius = 7*sqrt(2) -> tangent on ALL 4 faces! */
        nfe_set_i64(&nr1, 2, 0, 1);
        BrepShell icone;
        brep_make_cone_z_nf_elem(&icone, &s2, &n0, &n0, &nz0, &nz1, &nr0, &nr1);

        /* Verify exact generator-tangent INTERSECTION (keeps cone) AND UNION (keeps pyramid) LIVE! */
        BrepShell tmp_inter, tmp_union;
        memset(&tmp_inter, 0, sizeof(tmp_inter)); memset(&tmp_union, 0, sizeof(tmp_union));
        BrepNfElem id[3][3]; BrepVec3Nf zt;
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) { nfe_init(&id[r][c], 1); nfe_set_i64(&id[r][c], 1, r==c?1:0, 1); }
        nfe_init(&zt.x, 1); nfe_init(&zt.y, 1); nfe_init(&zt.z, 1);
        brep_shell_transform_field(&tmp_inter, &acc, &acc.nf, id, &zt);
        brep_shell_transform_field(&tmp_union, &acc, &acc.nf, id, &zt);
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&id[r][c]);
        nfe_clear(&zt.x); nfe_clear(&zt.y); nfe_clear(&zt.z);

        ok &= apply_bool_step(ctx, "Wedge", "2a. inscribed cone (Q(sqrt2) INTER)", &tmp_inter, &icone, BREP_OP_INTERSECTION);
        ok &= apply_bool_step(ctx, "Wedge", "2b. inscribed cone (Q(sqrt2) UNION)", &tmp_union, &icone, BREP_OP_UNION);
        brep_shell_free(&tmp_inter);
        brep_shell_free(&tmp_union);

        nfe_clear(&n0); nfe_clear(&nz0); nfe_clear(&nz1); nfe_clear(&nr0); nfe_clear(&nr1);
        nfe_clear(&seven); nfe_clear(&sq2); nf_clear_field(&s2);
        brep_shell_free(&icone);

        /* Truncate top apex cleanly at z=14 and blend the 4 sharp pyramid corners with coaxial cone r=12.4..3.4 */
        BrepShell top_cut; make_box_f(&top_cut, -20.0, -20.0, 14.0, 20.0, 20.0, 22.0);
        ok &= apply_bool_step(ctx, "Wedge", "2c. wedge top flat truncation (z=14)", &acc, &top_cut, BREP_OP_DIFFERENCE);
        brep_shell_free(&top_cut);

        BrepShell cblend;
        double rz_cb[4][2] = {{0.0, -1.0}, {12.4, -1.0}, {3.4, 15.0}, {0.0, 15.0}};
        make_lathe_poly_360(&cblend, rz_cb, 4);
        ok &= apply_bool_step(ctx, "Wedge", "2d. corner-rounding cone (INTER)", &acc, &cblend, BREP_OP_INTERSECTION);
        brep_shell_free(&cblend);
    }

    /* 3. Non-90 deg flex-zone relief cuts (Fix #1: twin 48-deg Cayley circular-arc relief slots!) */
    {
        BrepShell fz1, fz2;
        make_cayley_arc_slot_z(&fz1, 0.0, 0.0, 6.2, 13.5, 21.0, 69.0, 1.5, 7.5);     /* 48-deg Cayley arc */
        make_cayley_arc_slot_z(&fz2, 0.0, 0.0, 6.2, 13.5, 201.0, 249.0, 1.5, 7.5);   /* opposite 48-deg arc */
        ok &= apply_bool_step(ctx, "Wedge", "3a. 48deg Cayley flex relief #1", &acc, &fz1, BREP_OP_DIFFERENCE);
        ok &= apply_bool_step(ctx, "Wedge", "3b. 48deg Cayley flex relief #2", &acc, &fz2, BREP_OP_DIFFERENCE);
        brep_shell_free(&fz1); brep_shell_free(&fz2);
    }

    /* 4. Crush-rib hole (Fix #1: central 3-lobe 60-deg non-90 Cayley arc + crush-rib flat bore!) */
    {
        /* 3 non-90 deg (60-deg) relief arcs at R=2.1 alternating with 3 crush-rib flats (inradius 1.82mm):
         * 6 mixed line+arc segments in pure Q (deg=1) via Fix #1 Cayley snapping + loop sewing! */
        BrepProfSeg2D segs[6];
        for (int k = 0; k < 6; k++) brep_prof_seg_init(&segs[k]);
        double r_rel = 2.1;
        bool snap_ok = true;
        for (int lobe = 0; lobe < 3; lobe++) {
            double base = 120.0 * (double)lobe;
            double a0 = (base + 10.0) * PI_C / 180.0;
            double a1 = (base + 70.0) * PI_C / 180.0; /* 60-deg non-90 Cayley relief arc! */
            int idx = lobe * 2;
            snap_ok &= brep_prof_snap_arc_f64(&segs[idx + 0],
                r_rel*cos(a0), r_rel*sin(a0), r_rel*cos(a1), r_rel*sin(a1),
                0.0, 0.0, true, 800ULL + (u64)idx, 1000000LL, 1e-9);
            brep_prof_seg_set_line_i64(&segs[idx + 1], 0, 0, 1, 0, 801ULL + (u64)idx);
        }
        bool sew_ok = snap_ok && brep_prof_sew_loop_segments(segs, 6u);

        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 6u; lp.segs = segs;
        BrepBigRat o[3], u[3], v[3], n[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) { br_init(&o[c]); br_init(&u[c]); br_init(&v[c]); br_init(&n[c]); br_init(&tb[c]); br_init(&tt[c]); }
        br_set_i64(&u[0], 1, 1); br_set_i64(&v[1], 1, 1); br_set_i64(&n[2], 1, 1);
        br_set_i64(&tb[2], -2, 1); br_set_i64(&tt[2], 16, 1);
        BrepShell cr_bore; memset(&cr_bore, 0, sizeof(cr_bore));
        u64 brc = sew_ok ? brep_make_extrude_profile_rat(&cr_bore, o, u, v, n, tb, tt, &lp, 1u, 1ULL, 2ULL, 0, 1) : BREP_ERR_DEGENERATE;
        if (brc == BREP_OK) {
            ok &= apply_bool_step(ctx, "Wedge", "4. 3-lobe 60deg Cayley crush-rib hole", &acc, &cr_bore, BREP_OP_DIFFERENCE);
        } else {
            printf("  [FAIL] Wedge | crush-rib bore extrude failed rc=%llu\n", (unsigned long long)brc);
            g_feat_fail++; ok = false;
        }
        brep_shell_free(&cr_bore);
        brep_prof_loop_clear(&lp);
        for (int k = 0; k < 6; k++) brep_prof_seg_clear(&segs[k]);
        for (int c = 0; c < 3; c++) { br_clear(&o[c]); br_clear(&u[c]); br_clear(&v[c]); br_clear(&n[c]); br_clear(&tb[c]); br_clear(&tt[c]); }
    }

    if (step_dir && acc.n_faces > 0) {
        char sp[512]; snprintf(sp, sizeof(sp), "%s/part4_wedge.step", step_dir);
        u64 src = brep_minkowski_export_step_ap214(&acc, sp, "Wedge");
        printf("  [STEP] %s rc=%llu\n", sp, (unsigned long long)src);
        ok &= (src == BREP_OK);
    }
    *out_sh = acc;
    return ok;
}

static bool ensure_dir_exists(const char *path) {
    if (!path || path[0] == '\0') return false;
    char buf[512];
    size_t len = strlen(path);
    if (len >= sizeof(buf)) return false;
    memcpy(buf, path, len + 1u);
    for (size_t i = 1; i < len; i++) {
        if (buf[i] == '/') {
            buf[i] = '\0';
            if (mkdir(buf, 0755) != 0 && errno != EEXIST) return false;
            buf[i] = '/';
        }
    }
    return (mkdir(buf, 0755) == 0 || errno == EEXIST);
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    int only_part = 0; /* 0 = all 4 parts, 1..4 = single part */
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) { step_dir = argv[++i]; }
        else if (strcmp(argv[i], "--part") == 0) { only_part = atoi(argv[++i]); }
    }
    if (step_dir && !ensure_dir_exists(step_dir)) {
        fprintf(stderr, "Failed to create --step-dir '%s'\n", step_dir);
        return 2;
    }

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);
    double t_all0 = now_ms();

    printf("====================================================================================================\n");
    printf("Track 11 Complete 4-Part 3D-Printed Assembly Benchmark (Live Verified x86-64 Silicon)\n");
    printf("====================================================================================================\n");

    BrepShell p1, p2, p3, p4;
    memset(&p1, 0, sizeof(p1)); memset(&p2, 0, sizeof(p2));
    memset(&p3, 0, sizeof(p3)); memset(&p4, 0, sizeof(p4));

    bool ok1 = (only_part == 0 || only_part == 1) ? build_part1_shower_holder(&ctx, &p1, step_dir) : true;
    bool ok2 = (only_part == 0 || only_part == 2) ? build_part2_baseplate(&ctx, &p2, step_dir) : true;
    bool ok3 = (only_part == 0 || only_part == 3) ? build_part3_collet(&ctx, &p3, step_dir) : true;
    bool ok4 = (only_part == 0 || only_part == 4) ? build_part4_wedge(&ctx, &p4, step_dir) : true;

    /* Write FreeCAD 1.1.3 verification manifest.json with exact analytical volumes! */
    if (step_dir && only_part == 0) {
        char mp[512]; snprintf(mp, sizeof(mp), "%s/manifest.json", step_dir);
        FILE *fp = fopen(mp, "w");
        if (fp) {
            fprintf(fp, "{\n  \"cases\": [\n");
            fprintf(fp, "    {\"name\": \"part1_shower_holder\", \"path\": \"part1_shower_holder.step\", \"expected_volume\": %.9f, \"rel_tol\": 1e-2, \"expected_solids\": 1},\n", brep_shell_exact_volume(&p1));
            fprintf(fp, "    {\"name\": \"part2_baseplate\",     \"path\": \"part2_baseplate.step\",     \"expected_volume\": %.9f, \"rel_tol\": 1e-2, \"expected_solids\": 1},\n", brep_shell_exact_volume(&p2));
            fprintf(fp, "    {\"name\": \"part3_collet\",        \"path\": \"part3_collet.step\",        \"expected_volume\": %.9f, \"rel_tol\": 1e-2, \"expected_solids\": 1},\n", brep_shell_exact_volume(&p3));
            fprintf(fp, "    {\"name\": \"part4_wedge\",         \"path\": \"part4_wedge.step\",         \"expected_volume\": %.9f, \"rel_tol\": 1e-2, \"expected_solids\": 1}\n", brep_shell_exact_volume(&p4));
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }

    double t_all = now_ms() - t_all0;
    char x64buf[256];
    brep_x64_stats_snprint(&ctx.x64_stats, x64buf, sizeof(x64buf));

    printf("\n====================================================================================================\n");
    printf("4-PART ASSEMBLY SUMMARY: features=%d/%d PASS (fail=%d) | parts=[P1:%s P2:%s P3:%s P4:%s] | total=%.1f ms\n",
           g_feat_pass, g_feat_pass + g_feat_fail, g_feat_fail,
           ok1 ? "OK" : "FAIL", ok2 ? "OK" : "FAIL", ok3 ? "OK" : "FAIL", ok4 ? "OK" : "FAIL", t_all);
    printf("PART STATS:\n");
    printf("  Part 1 Shower holder : deg=%u faces=%3u sheets=%u chi=%2d vol=%.4f\n", p1.nf.deg, p1.n_faces, p1.n_sheets, p1.n_sheets ? p1.sheets[0].euler_chi : -99, brep_shell_exact_volume(&p1));
    printf("  Part 2 BasePlate     : deg=%u faces=%3u sheets=%u chi=%2d vol=%.4f\n", p2.nf.deg, p2.n_faces, p2.n_sheets, p2.n_sheets ? p2.sheets[0].euler_chi : -99, brep_shell_exact_volume(&p2));
    printf("  Part 3 Collet        : deg=%u faces=%3u sheets=%u chi=%2d vol=%.4f\n", p3.nf.deg, p3.n_faces, p3.n_sheets, p3.n_sheets ? p3.sheets[0].euler_chi : -99, brep_shell_exact_volume(&p3));
    printf("  Part 4 Wedge         : deg=%u faces=%3u sheets=%u chi=%2d vol=%.4f\n", p4.nf.deg, p4.n_faces, p4.n_sheets, p4.n_sheets ? p4.sheets[0].euler_chi : -99, brep_shell_exact_volume(&p4));
    printf("VERIFIED X86-64 SILICON: %s\n", x64buf);
    printf("====================================================================================================\n");

    brep_shell_free(&p1); brep_shell_free(&p2); brep_shell_free(&p3); brep_shell_free(&p4);
    return (g_feat_fail == 0 && ok1 && ok2 && ok3 && ok4) ? 0 : 1;
}
