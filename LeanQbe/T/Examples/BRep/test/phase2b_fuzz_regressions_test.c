/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 2B Fuzzer-Driven & CAD-Tracker Producer Bugfix Regression Suite
 *
 * Regression coverage for the 5 high-impact C11 producer defects discovered by
 * the Phase 2 Anti-Surprise Stateful Fuzzer and CAD Issue-Tracker Suite:
 *   1. BUG04 (nfe_sgn_general qpoly_xgcd perf cliff + D5 reducible exactness):
 *        - R_BUG04a: BREP_NF_PRIMITIVE (deg 4, 16z^4 - 20z^2 + 5 = 0) CylZ(r=12)
 *                    U 3 spokes rotated 0/72/144 deg (was >120s hang -> <2s).
 *        - R_BUG04b: Direct D5 dynamic splitting soundness over reducible
 *                    M(z) = (z^2 - 2)(z^2 - 3) with exact zero & 2^-110 perturbation.
 *   2. FUZZ-B11 (seed_191, pure planar Q odd-triangle-count multi-hole bridge):
 *        - ((Box([-4,8]x[-11,7]x[0,1]) -> Mirror(x-y=0)) \ Box([0,1]^3))
 *          -> LinearArray(step=(17,0,0), n=3) (F=18, S=1, chi=-4, T=72, Vol=621).
 *   3. FUZZ-B05 (seed_148, pure-integer Q Box \ Cyl -X tangent seam Cond4):
 *        - Box([-6,1]x[-1,2]x[0,10]) \ CylZ((0,0), r=6, z=[0,10])
 *          (F=10, S=2, chi=4, Vol=2.539761).
 *   4. FUZZ-B10 (seed_112 & seed_446, post-Mirror det=-1 curved solid Cond1):
 *        - R_FUZZ_B10a: ((Sphere(8) U CylZ(r=5,z=[0,1])) -> Mirror(y=0))
 *                       \ Box([0,1]x[0,1]x[0,10])
 *        - R_FUZZ_B10b: ((Sphere(10) \ Torus(0,0,10,R=1,r=2)) -> Mirror(x=0))
 *                       \ Sphere(10,0,0,r=1)
 *   5. FUZZ-B01 (seed_16, seed_38, & small-chord r=0.015 thin-gap cylinder mesh):
 *        - R_FUZZ_B01a: CylZ((0,-1), r=7, z=[0,1]) U CylZ((0,-1), r=6999/1000, z=[0,1])
 *        - R_FUZZ_B01b: CylZ((-2,-1), r=8, z=[0,1]) \ CylZ((-2,-1), r=7999/1000, z=[0,1])
 *        - R_FUZZ_B01c: CylZ((0,0), r=15/1000, z=[0,1]) \ CylZ((0,0), r=148/10000, z=[0,1])
 *
 * Every geometric case verifies:
 *   - Live brep_cert_check == BREP_OK (Cond 1-5)
 *   - Live x86-64 leanqbe_brep_check_sheet_topo on every sheet
 *   - Live x86-64 brep_x64_verify_mesh_out_watertight == BREP_OK (0 naked edges)
 *   - Zero 3D Moller-Trumbore self-intersections when enabled and n_tris <= 1200
 *     (larger high-triangle curved cases print MT=skip explicitly)
 *   - Independent exact/analytical volume agreement (plus mesh signed-volume bounds)
 *   - ISO 10303-214 AP214 STEP export + brep_verify_step_watertight == BREP_OK
 *     + manifest.json for FreeCAD 1.1.3 / OCCT BRepCheck=OK verification.
 */
#define _POSIX_C_SOURCE 200809L
#include "../runtime/brep_exact_core.h"
#include "../runtime/brep_profiles.h"
#include "../runtime/brep_minkowski.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    char   id[32];
    char   step_path[512];
    u32    exp_shells;
    double exp_vol;
    double vol_tol;
    bool   require_bop;
    bool   allow_polyline_c0;
    char   note[128];
} ManifestEntry;

typedef struct {
    BrepCtx       ctx;
    char          step_dir[256];
    ManifestEntry entries[16];
    u32           n_entries;
    u32           n_pass;
    u32           n_fail;
} SuiteState;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void ensure_dir(const char *path) {
    struct stat st;
    if (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) return;
    (void)mkdir(path, 0755);
}

static BrepBigRat rat_mk(i64 n, i64 d) {
    BrepBigRat r;
    br_init(&r);
    br_set_i64(&r, n, d);
    return r;
}

static void record_manifest(SuiteState *st, const char *id, const char *step_path,
                            u32 exp_shells, double exp_vol, double vol_tol,
                            bool require_bop, bool allow_polyline_c0, const char *note) {
    if (st->n_entries >= 16u) return;
    ManifestEntry *e = &st->entries[st->n_entries++];
    snprintf(e->id, sizeof(e->id), "%s", id);
    snprintf(e->step_path, sizeof(e->step_path), "%s", step_path);
    e->exp_shells = exp_shells;
    e->exp_vol = exp_vol;
    e->vol_tol = vol_tol;
    e->require_bop = require_bop;
    e->allow_polyline_c0 = allow_polyline_c0;
    snprintf(e->note, sizeof(e->note), "%s", note ? note : "");
}

static void fprint_json_escaped(FILE *fp, const char *s) {
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '\\' || *p == '"') {
            fputc('\\', fp);
            fputc(*p, fp);
        } else if (*p == '\n') {
            fputs("\\n", fp);
        } else {
            fputc(*p, fp);
        }
    }
}

static int write_manifest_json(const SuiteState *st) {
    if (!st->step_dir[0]) return 1;
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", st->step_dir);
    FILE *fp = fopen(mpath, "w");
    if (!fp) return 0;
    fprintf(fp, "{\n  \"cases\": [\n");
    for (u32 i = 0; i < st->n_entries; i++) {
        const ManifestEntry *e = &st->entries[i];
        double min_v = e->exp_vol - e->vol_tol;
        double max_v = e->exp_vol + e->vol_tol;
        if (min_v < 0.0) min_v = 0.0;
        fprintf(fp, "    {\n      \"name\": \"");
        fprint_json_escaped(fp, e->id);
        fprintf(fp, "\",\n      \"step_path\": \"");
        fprint_json_escaped(fp, e->step_path);
        fprintf(fp,
                "\",\n"
                "      \"expected_shells\": %u,\n"
                "      \"expected_vol\": %.12f,\n"
                "      \"min_vol\": %.12f,\n"
                "      \"max_vol\": %.12f,\n"
                "      \"require_closed\": true,\n"
                "      \"require_bop_check\": %s,\n"
                "      \"allow_polyline_c0\": %s,\n"
                "      \"note\": \"",
                e->exp_shells, e->exp_vol, min_v, max_v,
                e->require_bop ? "true" : "false",
                e->allow_polyline_c0 ? "true" : "false");
        fprint_json_escaped(fp, e->note);
        fprintf(fp, "\"\n    }%s\n", (i + 1u < st->n_entries) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    return 1;
}

/* Exact 3D Moller-Trumbore triangle-triangle intersection check (0 piercings) */
static inline void v3_sub_d(double o[3], const double a[3], const double b[3]) {
    o[0] = a[0] - b[0]; o[1] = a[1] - b[1]; o[2] = a[2] - b[2];
}
static inline void v3_cross_d(double o[3], const double a[3], const double b[3]) {
    o[0] = a[1]*b[2] - a[2]*b[1];
    o[1] = a[2]*b[0] - a[0]*b[2];
    o[2] = a[0]*b[1] - a[1]*b[0];
}
static inline double v3_dot_d(const double a[3], const double b[3]) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
}
static inline bool pt_same_d(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return (dx*dx + dy*dy + dz*dz) < 1e-20;
}
static bool seg_pierces_tri_d(const double p0[3], const double p1[3], const BrepTri *t) {
    double dir[3], e1[3], e2[3], h[3], s[3], q[3];
    v3_sub_d(dir, p1, p0);
    v3_sub_d(e1, t->b, t->a);
    v3_sub_d(e2, t->c, t->a);
    v3_cross_d(h, dir, e2);
    double det = v3_dot_d(e1, h);
    if (fabs(det) < 1e-14) return false;
    double inv_det = 1.0 / det;
    v3_sub_d(s, p0, t->a);
    double u = inv_det * v3_dot_d(s, h);
    if (u <= 1e-7 || u >= 1.0 - 1e-7) return false;
    v3_cross_d(q, s, e1);
    double v = inv_det * v3_dot_d(dir, q);
    if (v <= 1e-7 || u + v >= 1.0 - 1e-7) return false;
    double tt = inv_det * v3_dot_d(e2, q);
    return (tt > 1e-7 && tt < 1.0 - 1e-7);
}
static u32 count_mesh_self_intersections(const BrepMeshOut *m) {
    u32 hits = 0u;
    for (u32 i = 0; i < m->n_tris; i++) {
        const BrepTri *ti = &m->tris[i];
        double imin[3], imax[3];
        for (int c = 0; c < 3; c++) {
            double a = ti->a[c], b = ti->b[c], d = ti->c[c];
            imin[c] = fmin(a, fmin(b, d)) - 1e-7;
            imax[c] = fmax(a, fmax(b, d)) + 1e-7;
        }
        const double *ve[3] = { ti->a, ti->b, ti->c };
        for (u32 j = i + 1u; j < m->n_tris; j++) {
            const BrepTri *tj = &m->tris[j];
            bool ov = true;
            for (int c = 0; c < 3; c++) {
                double a = tj->a[c], b = tj->b[c], d = tj->c[c];
                if (fmax(a, fmax(b, d)) < imin[c] || fmin(a, fmin(b, d)) > imax[c]) {
                    ov = false; break;
                }
            }
            if (!ov) continue;
            const double *vj[3] = { tj->a, tj->b, tj->c };
            bool shares = false;
            for (int a = 0; a < 3 && !shares; a++)
                for (int b = 0; b < 3; b++)
                    if (pt_same_d(ve[a], vj[b])) { shares = true; break; }
            if (shares) continue;
            for (int e = 0; e < 3; e++) {
                if (seg_pierces_tri_d(ve[e], ve[(e + 1) % 3], tj) ||
                    seg_pierces_tri_d(vj[e], vj[(e + 1) % 3], ti)) {
                    hits++;
                    break;
                }
            }
        }
    }
    return hits;
}

static bool verify_sheet_topo_x64(BrepCtx *ctx, const BrepShell *sh) {
    if (sh->n_sheets == 0u) return (sh->n_faces == 0u);
    for (u32 s = 0; s < sh->n_sheets; s++) {
        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
        u32 *he_loc = (u32 *)malloc((sh->n_hes ? sh->n_hes : 1u) * sizeof(u32));
        u32 *tv_loc = (u32 *)malloc((sh->n_tverts ? sh->n_tverts : 1u) * sizeof(u32));
        u32 *te_loc = (u32 *)malloc((sh->n_tedges ? sh->n_tedges : 1u) * sizeof(u32));
        u32 *fa_loc = (u32 *)malloc((sh->n_faces ? sh->n_faces : 1u) * sizeof(u32));
        for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;
        for (u32 f = 0; f < sh->n_faces; f++) if (sh->faces[f].sheet_id == s) fa_loc[f] = l_fa++;
        for (u32 h = 0; h < sh->n_hes; h++) {
            u32 f = sh->hes[h].face_id;
            if (f < sh->n_faces && fa_loc[f] != UINT32_MAX) he_loc[h] = n_he_s++;
        }
        for (u32 v = 0; v < sh->n_tverts; v++) if (sh->tverts[v].sheet_id == s) tv_loc[v] = l_tv++;
        for (u32 e = 0; e < sh->n_tedges; e++) {
            u32 h0 = sh->tedges[e].he0;
            if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
        }
        BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s ? n_he_s : 1u, sizeof(BrepX64HalfEdge));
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
        u64 rc = BREP_OK;
#ifdef BREP_LINK_VERIFIED_X64
        rc = leanqbe_brep_check_sheet_topo(
            shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
        brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
#else
        (void)ctx;
        for (u32 i = 0; i < n_he_s; i++) {
            if (!shes[i].is_pole && shes[i].twin >= n_he_s) { rc = BREP_ERR_CERT_FAIL; break; }
        }
#endif
        free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
        if (rc != BREP_OK) return false;
    }
    return true;
}

static bool verify_shell_full(SuiteState *st, const char *id, const char *desc,
                              const BrepShell *sh, u32 exp_sheets, i32 exp_chi_sum,
                              double exp_vol, double rel_tol, double abs_tol,
                              double mesh_rel_tol,
                              bool check_even_tris, bool check_mt,
                              bool require_bop, bool allow_c0, double fc_vol_tol) {
    bool ok = true;
    char reason[256] = "";

    if (sh->n_sheets != exp_sheets) {
        snprintf(reason, sizeof(reason), "sheets=%u != exp %u", sh->n_sheets, exp_sheets);
        ok = false;
    }
    i32 chi_sum = 0;
    for (u32 s = 0; s < sh->n_sheets; s++) chi_sum += sh->sheets[s].euler_chi;
    if (ok && chi_sum != exp_chi_sum) {
        snprintf(reason, sizeof(reason), "chi_sum=%d != exp %d", chi_sum, exp_chi_sum);
        ok = false;
    }
    if (ok && !verify_sheet_topo_x64(&st->ctx, sh)) {
        snprintf(reason, sizeof(reason), "x64 check_sheet_topo FAILED");
        ok = false;
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(&st->ctx, &mesh, sh, 8u, 0ULL);
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0u)
                  ? brep_x64_verify_mesh_out_watertight(&st->ctx, &mesh)
                  : BREP_ERR_CERT_FAIL;
    if (ok && (mrc != BREP_OK || wrc != BREP_OK)) {
        snprintf(reason, sizeof(reason), "mesh watertight FAILED (mrc=%llu wrc=%llu T=%u)",
                 (unsigned long long)mrc, (unsigned long long)wrc, mesh.n_tris);
        ok = false;
    }
    if (ok && check_even_tris && (mesh.n_tris & 1u) != 0u) {
        snprintf(reason, sizeof(reason), "odd triangle count T=%u", mesh.n_tris);
        ok = false;
    }
    u32 mt = 0u;
    bool mt_ran = false;
    if (ok && check_mt && mesh.n_tris <= 1200u) {
        mt_ran = true;
        mt = count_mesh_self_intersections(&mesh);
        if (mt != 0u) {
            snprintf(reason, sizeof(reason), "Moller-Trumbore self-intersections=%u", mt);
            ok = false;
        }
    }

    double ev = brep_shell_exact_volume(sh);
    double mv = brep_mesh_signed_volume(&mesh);
    double tol = fmax(fabs(exp_vol) * rel_tol, abs_tol);
    if (ok && fabs(ev - exp_vol) > tol) {
        snprintf(reason, sizeof(reason), "exact_vol=%.8f != exp %.8f (tol=%.8f)", ev, exp_vol, tol);
        ok = false;
    }
    if (ok && mesh_rel_tol > 0.0) {
        double mtol = fmax(fabs(exp_vol) * mesh_rel_tol, 1e-12);
        if (fabs(mv - exp_vol) > mtol) {
            snprintf(reason, sizeof(reason), "mesh_vol=%.8f != exp %.8f (mesh_rel_tol=%.4f)",
                     mv, exp_vol, mesh_rel_tol);
            ok = false;
        }
    }

    if (ok && st->step_dir[0]) {
        ensure_dir(st->step_dir);
        char spath[512];
        snprintf(spath, sizeof(spath), "%s/%s.step", st->step_dir, id);
        u64 src = brep_export_step(sh, spath);
        BrepStepVerifyReport srep;
        memset(&srep, 0, sizeof(srep));
        u64 vrc = (src == BREP_OK) ? brep_verify_step_watertight(spath, sh, &srep) : src;
        /* Use analytic AP214 STEP except for spindle tori (R <= r), where brep_export_step_ap214
         * emits valid closed POLYLINE wires on TOROIDAL_SURFACE. */
        bool has_spindle_torus = false;
        for (u32 si = 0; si < sh->n_surfs; si++) {
            if (sh->surfs[si].kind == BREP_SURF_TORUS &&
                nfe_to_double(&sh->nf, &sh->surfs[si].r_major) <=
                nfe_to_double(&sh->nf, &sh->surfs[si].r_minor) + 1e-12) {
                has_spindle_torus = true;
                break;
            }
        }
        u64 arc = BREP_ERR_CERT_FAIL;
        if (vrc == BREP_OK) {
            if (!has_spindle_torus) arc = brep_minkowski_export_step_ap214(sh, spath, id);
            if (arc != BREP_OK) arc = brep_export_step_ap214(sh, spath, id);
        }
        if (arc != BREP_OK) {
            snprintf(reason, sizeof(reason), "STEP export/verify FAILED (src=%llu vrc=%llu arc=%llu)",
                     (unsigned long long)src, (unsigned long long)vrc, (unsigned long long)arc);
            ok = false;
        } else {
            record_manifest(st, id, spath, exp_sheets, exp_vol, fc_vol_tol, require_bop, allow_c0, desc);
        }
    }

    if (ok) {
        st->n_pass++;
        char mt_buf[16];
        if (mt_ran) snprintf(mt_buf, sizeof(mt_buf), "%u", mt);
        else        snprintf(mt_buf, sizeof(mt_buf), "skip");
        printf("[PASS] %-12s | %-44s | F=%2u S=%u chi=%2d T=%4u | Vol=%10.5f (exp=%10.5f, mesh=%10.5f) MT=%s WT=OK\n",
               id, desc, sh->n_faces, sh->n_sheets, chi_sum, mesh.n_tris, ev, exp_vol, mv, mt_buf);
    } else {
        st->n_fail++;
        fprintf(stderr, "[FAIL] %-12s | %s -> %s\n", id, desc, reason);
    }
    brep_mesh_free(&mesh);
    return ok;
}

static bool exec_checked_bool(SuiteState *st, BrepShell *out, const BrepShell *a, const BrepShell *b,
                              u64 op, const char *tag) {
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(&st->ctx, out, &wit, a, b, op);
    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = (rc == BREP_OK) ? brep_cert_check(&st->ctx, &rep, &wit, out, a, b) : rc;
    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        fprintf(stderr, "[FAIL] %s: exec=%llu cert=%llu (%s)\n",
                tag, (unsigned long long)rc, (unsigned long long)crc, rep.fail_reason);
        return false;
    }
    return true;
}

static u64 rotate_z_field(BrepShell *out, const BrepShell *src, const BrepNumField *nf,
                          const BrepNfElem *c, const BrepNfElem *s) {
    u32 d = nf->deg;
    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_copy(&rot[0][0], c);
    nfe_neg(&rot[0][1], s);
    nfe_copy(&rot[1][0], s);
    nfe_copy(&rot[1][1], c);
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    u64 rc = brep_shell_transform_field(out, src, nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return rc;
}

/* 1a. BUG04a: NF_PRIMITIVE (deg 4) curved hub + 3 spokes at 0, 72, 144 deg (was >120s hang!) */
static void test_BUG04a(SuiteState *st) {
    const i64 mp5[5] = { 5, 0, -20, 0, 16 };
    BrepBigInt bi[5];
    for (int i = 0; i < 5; i++) { brep_bi_init(&bi[i]); brep_bi_set_i64(&bi[i], mp5[i]); }
    BrepBigRat lo = rat_mk(9, 10), hi = rat_mk(1, 1);
    BrepNumField nf5;
    nf_init_primitive(&nf5, 4u, bi, &lo, &hi);
    br_clear(&lo); br_clear(&hi);
    for (int i = 0; i < 5; i++) brep_bi_clear(&bi[i]);

    BrepNfElem s1, c1, ck, sk, nck, nsk, t1, t2, zero, z1, rad;
    nfe_init(&s1, 4u); nfe_init(&c1, 4u); nfe_init(&ck, 4u); nfe_init(&sk, 4u);
    nfe_init(&nck, 4u); nfe_init(&nsk, 4u); nfe_init(&t1, 4u); nfe_init(&t2, 4u);
    nfe_init(&zero, 4u); nfe_init(&z1, 4u); nfe_init(&rad, 4u);
    br_set_i64(nfe_at(&s1, 1), 1, 1);
    br_set_i64(nfe_at(&c1, 0), -3, 2);
    br_set_i64(nfe_at(&c1, 2), 2, 1);
    nfe_set_i64(&zero, 4u, 0, 1);
    nfe_set_i64(&z1, 4u, 8, 1);
    nfe_set_i64(&rad, 4u, 12, 1);

    BrepShell acc = {0}, spoke0 = {0}, spoke_k = {0}, next = {0};
    brep_make_cyl_z_nf_elem(&acc, &nf5, &zero, &zero, &zero, &z1, &rad);
    brep_make_box_i64(&spoke0, -3, 0, 0, 3, 20, 8);

    nfe_set_i64(&ck, 4u, 1, 1); nfe_set_i64(&sk, 4u, 0, 1);
    double t0 = now_sec();
    bool ok = true;
    for (int k = 0; k < 3 && ok; k++) {
        u64 rrc = rotate_z_field(&spoke_k, &spoke0, &nf5, &ck, &sk);
        if (rrc != BREP_OK) { ok = false; break; }
        ok = exec_checked_bool(st, &next, &acc, &spoke_k, BREP_OP_UNION, "R_BUG04a.spoke");
        brep_shell_free(&spoke_k);
        brep_shell_free(&acc);
        if (ok) { acc = next; memset(&next, 0, sizeof(next)); }
        nfe_mul(&t1, &nf5, &ck, &c1); nfe_mul(&t2, &nf5, &sk, &s1); nfe_sub(&nck, &nf5, &t1, &t2);
        nfe_mul(&t1, &nf5, &sk, &c1); nfe_mul(&t2, &nf5, &ck, &s1); nfe_add(&nsk, &nf5, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }
    double dt = now_sec() - t0;
    if (!ok || dt > 10.0) {
        st->n_fail++;
        fprintf(stderr, "[FAIL] R_BUG04a     | ok=%d dt=%.3fs (must be <10s; was >120s hang)\n", ok, dt);
    } else {
        double exp_vol = M_PI * 144.0 * 8.0 + 3.0 * (120.0 - (3.0 * sqrt(135.0) + 144.0 * asin(0.25))) * 8.0;
        char desc[64];
        snprintf(desc, sizeof(desc), "NF_PRIMITIVE deg4 Cyl+3x72deg spokes (%.2fs)", dt);
        verify_shell_full(st, "R_BUG04a", desc, &acc, 1u, 2, exp_vol, 1e-3, 1.0,
                          0.01, false, false, true, true, 12.0);
    }

    brep_shell_free(&acc); brep_shell_free(&spoke0);
    brep_shell_free(&spoke_k); brep_shell_free(&next);
    nfe_clear(&s1); nfe_clear(&c1); nfe_clear(&ck); nfe_clear(&sk);
    nfe_clear(&nck); nfe_clear(&nsk); nfe_clear(&t1); nfe_clear(&t2);
    nfe_clear(&zero); nfe_clear(&z1); nfe_clear(&rad);
    nf_clear_field(&nf5);
}

/* 1b. BUG04b: D5 reducible minimal polynomial soundness check for nfe_sgn_general */
static void test_BUG04b_d5_exactness(SuiteState *st) {
    /* M(z) = (z^2 - 2)(z^2 - 3) = z^4 - 5z^2 + 6, isolating theta = sqrt(2) in [7/5, 3/2] */
    const i64 mp[5] = { 6, 0, -5, 0, 1 };
    BrepBigInt bi[5];
    for (int i = 0; i < 5; i++) { brep_bi_init(&bi[i]); brep_bi_set_i64(&bi[i], mp[i]); }
    BrepBigRat lo = rat_mk(7, 5), hi = rat_mk(3, 2);
    BrepNumField nf;
    nf_init_primitive(&nf, 4u, bi, &lo, &hi);
    br_clear(&lo); br_clear(&hi);
    for (int i = 0; i < 5; i++) brep_bi_clear(&bi[i]);

    BrepNfElem e0, e_other, e_pos, e_neg;
    nfe_init(&e0, 4u); nfe_init(&e_other, 4u); nfe_init(&e_pos, 4u); nfe_init(&e_neg, 4u);
    /* e0 = z^2 - 2 == 0 at theta = sqrt(2) */
    br_set_i64(nfe_at(&e0, 0), -2, 1); br_set_i64(nfe_at(&e0, 2), 1, 1);
    /* e_other = z^2 - 3 == -1 at theta = sqrt(2) */
    br_set_i64(nfe_at(&e_other, 0), -3, 1); br_set_i64(nfe_at(&e_other, 2), 1, 1);
    /* Deep cancellation beyond 48 dyadic bits (>2^100): e = 2^110 * (z^2 - 2) +/- 1 */
    BrepBigRat big, eps;
    br_init(&big); br_init(&eps);
    br_set_i64(&big, 1, 1);
    for (int k = 0; k < 110; k++) br_add(&big, &big, &big);
    br_set_i64(&eps, 1, 1);

    BrepBigRat two_big; br_init(&two_big);
    br_add(&two_big, &big, &big);
    two_big.num.sign = -two_big.num.sign;

    /* e_pos = big*z^2 - 2*big + 1 -> +1 at sqrt(2) */
    br_add(nfe_at(&e_pos, 0), &two_big, &eps);
    br_copy(nfe_at(&e_pos, 2), &big);
    /* e_neg = big*z^2 - 2*big - 1 -> -1 at sqrt(2) */
    br_sub(nfe_at(&e_neg, 0), &two_big, &eps);
    br_copy(nfe_at(&e_neg, 2), &big);

    i32 s0 = nfe_sgn(&nf, &e0);
    i32 s1 = nfe_sgn(&nf, &e_other);
    i32 s2 = nfe_sgn(&nf, &e_pos);
    i32 s3 = nfe_sgn(&nf, &e_neg);

    if (s0 == 0 && s1 == -1 && s2 == 1 && s3 == -1) {
        st->n_pass++;
        printf("[PASS] %-12s | %-44s | sgn(z^2-2)=0 sgn(z^2-3)=-1 sgn(+2^-110)=+1 sgn(-2^-110)=-1\n",
               "R_BUG04b", "D5 reducible M(z)=(z^2-2)(z^2-3) exact sign");
    } else {
        st->n_fail++;
        fprintf(stderr, "[FAIL] R_BUG04b     | D5 signs got (%d,%d,%d,%d), exp (0,-1,1,-1)\n", s0, s1, s2, s3);
    }

    br_clear(&big); br_clear(&eps); br_clear(&two_big);
    nfe_clear(&e0); nfe_clear(&e_other); nfe_clear(&e_pos); nfe_clear(&e_neg);
    nf_clear_field(&nf);
}

/* 2. FUZZ-B11 (seed_191): Pure planar Q multi-hole mirror + diff + linear_array (was T=61 odd!) */
static void test_FUZZ_B11(SuiteState *st) {
    BrepShell b0 = {0}, mir = {0}, notch = {0}, diff = {0}, arr = {0};
    brep_make_box_i64(&b0, -4, -11, 0, 8, 7, 1);
    BrepBigRat p[3] = { rat_mk(0,1), rat_mk(0,1), rat_mk(0,1) };
    BrepBigRat n[3] = { rat_mk(1,1), rat_mk(-1,1), rat_mk(0,1) };
    u64 rc1 = brep_make_mirror_plane_rat(&st->ctx, &mir, &b0, p, n, false, 0ULL);
    for (int c = 0; c < 3; c++) { br_clear(&p[c]); br_clear(&n[c]); }

    brep_make_box_i64(&notch, 0, 0, 0, 1, 1, 1);
    bool ok = (rc1 == BREP_OK) && exec_checked_bool(st, &diff, &mir, &notch, BREP_OP_DIFFERENCE, "R_FUZZ_B11.diff");

    BrepBigRat step[3] = { rat_mk(17,1), rat_mk(0,1), rat_mk(0,1) };
    u64 rc2 = ok ? brep_make_linear_array_rat(&st->ctx, &arr, &diff, 3u, step, 0ULL) : BREP_ERR_CERT_FAIL;
    for (int c = 0; c < 3; c++) br_clear(&step[c]);

    if (rc2 != BREP_OK) {
        st->n_fail++;
        fprintf(stderr, "[FAIL] R_FUZZ_B11   | mirror/diff/linear_array failed rc1=%llu rc2=%llu\n",
                (unsigned long long)rc1, (unsigned long long)rc2);
    } else {
        verify_shell_full(st, "R_FUZZ_B11", "Pure-Q Mirror\\Box->LinearArray(n=3, 3 holes)",
                          &arr, 1u, -4, 621.0, 1e-12, 1e-9,
                          1e-12, true, true, true, false, 1e-4);
    }
    brep_shell_free(&b0); brep_shell_free(&mir); brep_shell_free(&notch);
    brep_shell_free(&diff); brep_shell_free(&arr);
}

/* 3. FUZZ-B05 (seed_148): Pure integer Q Box([-6,1]x[-1,2]x[0,10]) \ CylZ((0,0), r=6) */
static void test_FUZZ_B05(SuiteState *st) {
    BrepShell box = {0}, cyl = {0}, res = {0};
    brep_make_box_i64(&box, -6, -1, 0, 1, 2, 10);
    BrepNfElem cx, cy, z0, z1, r, cp, sp;
    nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
    nfe_init(&r, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&cx, 1, 0, 1); nfe_set_i64(&cy, 1, 0, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z1, 1, 10, 1);
    nfe_set_i64(&r, 1, 6, 1); nfe_set_i64(&cp, 1, 1, 1); nfe_set_i64(&sp, 1, 0, 1);
    brep_make_cyl_z_nf(&cyl, BREP_NF_Q, cx, cy, z0, z1, r, cp, sp);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
    nfe_clear(&r); nfe_clear(&cp); nfe_clear(&sp);

    if (!exec_checked_bool(st, &res, &box, &cyl, BREP_OP_DIFFERENCE, "R_FUZZ_B05")) {
        st->n_fail++;
    } else {
        double f2 = 12.0 - sqrt(32.0) - 18.0 * asin(1.0 / 3.0);
        double fm1 = -6.0 + 0.5 * sqrt(35.0) + 18.0 * asin(1.0 / 6.0);
        double exp_vol = 10.0 * (f2 - fm1);
        /* 2 disjoint solids kissing on 1D tangent line x=-6, y=0 (like T46a/seed_223) */
        verify_shell_full(st, "R_FUZZ_B05", "Pure-Z Box[-6,1]x[-1,2] \\ Cyl(r=6) -X seam",
                          &res, 2u, 4, exp_vol, 1e-3, 1e-3,
                          0.01, true, true, false, true, 0.05);
    }
    brep_shell_free(&box); brep_shell_free(&cyl); brep_shell_free(&res);
}

/* 4a. FUZZ-B10a (seed_112): ((Sphere(8) U CylZ(r=5,z=[0,1])) -> Mirror(y=0)) \ Box([0,1]^2x[0,10]) */
static void test_FUZZ_B10a(SuiteState *st) {
    BrepShell sph = {0}, cyl = {0}, u1 = {0}, mir = {0}, box = {0}, res = {0};
    BrepNfElem z, z1, r8, r5, cp, sp;
    nfe_init(&z, 1); nfe_init(&z1, 1); nfe_init(&r8, 1); nfe_init(&r5, 1);
    nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&z, 1, 0, 1); nfe_set_i64(&z1, 1, 1, 1);
    nfe_set_i64(&r8, 1, 8, 1); nfe_set_i64(&r5, 1, 5, 1);
    nfe_set_i64(&cp, 1, 1, 1); nfe_set_i64(&sp, 1, 0, 1);
    brep_make_sphere_nf(&sph, BREP_NF_Q, z, z, z, r8);
    brep_make_cyl_z_nf(&cyl, BREP_NF_Q, z, z, z, z1, r5, cp, sp);
    nfe_clear(&z); nfe_clear(&z1); nfe_clear(&r8); nfe_clear(&r5);
    nfe_clear(&cp); nfe_clear(&sp);

    bool ok = exec_checked_bool(st, &u1, &sph, &cyl, BREP_OP_UNION, "R_FUZZ_B10a.u1");
    BrepBigRat p[3] = { rat_mk(0,1), rat_mk(0,1), rat_mk(0,1) };
    BrepBigRat n[3] = { rat_mk(0,1), rat_mk(-1,1), rat_mk(0,1) };
    u64 mrc = ok ? brep_make_mirror_plane_rat(&st->ctx, &mir, &u1, p, n, false, 0ULL) : BREP_ERR_CERT_FAIL;
    for (int c = 0; c < 3; c++) { br_clear(&p[c]); br_clear(&n[c]); }

    brep_make_box_i64(&box, 0, 0, 0, 1, 1, 10);
    ok = (mrc == BREP_OK) && exec_checked_bool(st, &res, &mir, &box, BREP_OP_DIFFERENCE, "R_FUZZ_B10a.diff");
    if (!ok) {
        st->n_fail++;
    } else {
        /* Exact analytical volume: (4/3)*pi*8^3 - int_{[0,1]^2} sqrt(64 - x^2 - y^2) dx dy = 2136.702405
         * (mesh/exact fallback on curved sphere has ~0.9% chordal shrinkage; FreeCAD evaluates analytic sphere) */
        double exp_vol = 2136.702405;
        verify_shell_full(st, "R_FUZZ_B10a", "(Sph(8) U Cyl(5)) -> Mirror(y=0) \\ Box",
                          &res, 1u, 2, exp_vol, 0.015, 2.0,
                          0.015, true, false, true, false, 1.0);
    }
    brep_shell_free(&sph); brep_shell_free(&cyl); brep_shell_free(&u1);
    brep_shell_free(&mir); brep_shell_free(&box); brep_shell_free(&res);
}

/* 4b. FUZZ-B10b (seed_446): ((Sphere(10) \ Torus(0,0,10,R=1,r=2)) -> Mirror(x=0)) \ Sphere(10,0,0,r=1) */
static void test_FUZZ_B10b(SuiteState *st) {
    BrepShell sph = {0}, tor0 = {0}, tor = {0}, d1 = {0}, mir = {0}, sph2 = {0}, res = {0};
    BrepNfElem z, r10, r1, r2;
    nfe_init(&z, 1); nfe_init(&r10, 1); nfe_init(&r1, 1); nfe_init(&r2, 1);
    nfe_set_i64(&z, 1, 0, 1); nfe_set_i64(&r10, 1, 10, 1);
    nfe_set_i64(&r1, 1, 1, 1); nfe_set_i64(&r2, 1, 2, 1);
    brep_make_sphere_nf(&sph, BREP_NF_Q, z, z, z, r10);
    brep_make_torus_nf(&tor0, BREP_NF_Q, r1, r2);
    /* Translate torus to (0, 0, 10) */
    BrepNfElem id[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) { nfe_init(&id[i][j], 1); nfe_set_i64(&id[i][j], 1, i == j ? 1 : 0, 1); }
    BrepVec3Nf tr;
    nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    nfe_set_i64(&tr.z, 1, 10, 1);
    brep_shell_transform_field(&tor, &tor0, &tor0.nf, id, &tr);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) nfe_clear(&id[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    brep_make_sphere_nf(&sph2, BREP_NF_Q, r10, z, z, r1);
    nfe_clear(&z); nfe_clear(&r10); nfe_clear(&r1); nfe_clear(&r2);

    bool ok = exec_checked_bool(st, &d1, &sph, &tor, BREP_OP_DIFFERENCE, "R_FUZZ_B10b.d1");
    BrepBigRat p[3] = { rat_mk(0,1), rat_mk(0,1), rat_mk(0,1) };
    BrepBigRat n[3] = { rat_mk(1,1), rat_mk(0,1), rat_mk(0,1) };
    u64 mrc = ok ? brep_make_mirror_plane_rat(&st->ctx, &mir, &d1, p, n, false, 0ULL) : BREP_ERR_CERT_FAIL;
    for (int c = 0; c < 3; c++) { br_clear(&p[c]); br_clear(&n[c]); }

    ok = (mrc == BREP_OK) && exec_checked_bool(st, &res, &mir, &sph2, BREP_OP_DIFFERENCE, "R_FUZZ_B10b.d2");
    if (!ok) {
        st->n_fail++;
    } else {
        /* Independent analytical/quadrature reference volume:
         * V(Sphere(10)) = (4/3)*pi*1000 = 4188.790205
         * minus V(lens(R=10,r=1,d=10)) = (77/120)*pi = 2.015855
         * minus V(Sphere(10) ^ SpindleTorus(0,0,10,R=1,r=2) odd-winding) = 33.242572
         * => 4153.531777 (C11 chordal fallback has ~1.04% shrinkage; FreeCAD analytic ~4153.68). */
        const double exp_vol = 4153.531777;
        verify_shell_full(st, "R_FUZZ_B10b", "(Sph(10)\\Torus) -> Mirror(x=0) \\ Sph(1)",
                          &res, 1u, 2, exp_vol, 0.02, 5.0,
                          0.02, true, false, false, true, 2.0);
    }
    brep_shell_free(&sph); brep_shell_free(&tor0); brep_shell_free(&tor);
    brep_shell_free(&d1); brep_shell_free(&mir); brep_shell_free(&sph2); brep_shell_free(&res);
}

/* 5a. FUZZ-B01a (seed_16): Coaxial thin-gap (1e-3mm) Cyl(r=7) U Cyl(r=6.999) */
static void test_FUZZ_B01a(SuiteState *st) {
    BrepShell a = {0}, b = {0}, res = {0};
    BrepNfElem cx, cy, z0, z1, r1, r2, cp, sp;
    nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
    nfe_init(&r1, 1); nfe_init(&r2, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&cx, 1, 0, 1); nfe_set_i64(&cy, 1, -1, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z1, 1, 1, 1);
    nfe_set_i64(&r1, 1, 7, 1); nfe_set_i64(&r2, 1, 6999, 1000);
    nfe_set_i64(&cp, 1, 1, 1); nfe_set_i64(&sp, 1, 0, 1);
    brep_make_cyl_z_nf(&a, BREP_NF_Q, cx, cy, z0, z1, r1, cp, sp);
    brep_make_cyl_z_nf(&b, BREP_NF_Q, cx, cy, z0, z1, r2, cp, sp);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
    nfe_clear(&r1); nfe_clear(&r2); nfe_clear(&cp); nfe_clear(&sp);

    if (!exec_checked_bool(st, &res, &a, &b, BREP_OP_UNION, "R_FUZZ_B01a")) {
        st->n_fail++;
    } else {
        double exp_vol = M_PI * 49.0;
        verify_shell_full(st, "R_FUZZ_B01a", "Coaxial 1e-3mm gap Cyl(r=7) U Cyl(r=6.999)",
                          &res, 1u, 2, exp_vol, 1e-3, 1e-2,
                          0.005, true, false, true, true, 0.5);
    }
    brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&res);
}

/* 5b. FUZZ-B01b (seed_38): Coaxial thin-gap (1e-3mm) Cyl(r=8) \ Cyl(r=7.999) */
static void test_FUZZ_B01b(SuiteState *st) {
    BrepShell a = {0}, b = {0}, res = {0};
    BrepNfElem cx, cy, z0, z1, r1, r2, cp, sp;
    nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
    nfe_init(&r1, 1); nfe_init(&r2, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&cx, 1, -2, 1); nfe_set_i64(&cy, 1, -1, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z1, 1, 1, 1);
    nfe_set_i64(&r1, 1, 8, 1); nfe_set_i64(&r2, 1, 7999, 1000);
    nfe_set_i64(&cp, 1, 1, 1); nfe_set_i64(&sp, 1, 0, 1);
    brep_make_cyl_z_nf(&a, BREP_NF_Q, cx, cy, z0, z1, r1, cp, sp);
    brep_make_cyl_z_nf(&b, BREP_NF_Q, cx, cy, z0, z1, r2, cp, sp);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
    nfe_clear(&r1); nfe_clear(&r2); nfe_clear(&cp); nfe_clear(&sp);

    if (!exec_checked_bool(st, &res, &a, &b, BREP_OP_DIFFERENCE, "R_FUZZ_B01b")) {
        st->n_fail++;
    } else {
        double exp_vol = M_PI * (64.0 - 7.999 * 7.999);
        /* Verify both exact volume AND symmetric-refinement mesh volume (was +418% error before P1-3!) */
        verify_shell_full(st, "R_FUZZ_B01b", "Coaxial 1e-3mm gap Cyl(r=8) \\ Cyl(r=7.999)",
                          &res, 1u, 0, exp_vol, 5e-3, 1e-3,
                          0.20, true, false, true, true, 0.005);
    }
    brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&res);
}

/* 5c. FUZZ-B01c (P1-1 small-chord): Coaxial Cyl(r=15/1000) \ Cyl(r=148/10000), chord3d < 0.02! */
static void test_FUZZ_B01c_small_chord(SuiteState *st) {
    BrepShell a = {0}, b = {0}, res = {0};
    BrepNfElem cx, cy, z0, z1, r1, r2, cp, sp;
    nfe_init(&cx, 1); nfe_init(&cy, 1); nfe_init(&z0, 1); nfe_init(&z1, 1);
    nfe_init(&r1, 1); nfe_init(&r2, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&cx, 1, 0, 1); nfe_set_i64(&cy, 1, 0, 1);
    nfe_set_i64(&z0, 1, 0, 1); nfe_set_i64(&z1, 1, 1, 1);
    nfe_set_i64(&r1, 1, 15, 1000); nfe_set_i64(&r2, 1, 148, 10000);
    nfe_set_i64(&cp, 1, 1, 1); nfe_set_i64(&sp, 1, 0, 1);
    brep_make_cyl_z_nf(&a, BREP_NF_Q, cx, cy, z0, z1, r1, cp, sp);
    brep_make_cyl_z_nf(&b, BREP_NF_Q, cx, cy, z0, z1, r2, cp, sp);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
    nfe_clear(&r1); nfe_clear(&r2); nfe_clear(&cp); nfe_clear(&sp);

    if (!exec_checked_bool(st, &res, &a, &b, BREP_OP_DIFFERENCE, "R_FUZZ_B01c")) {
        st->n_fail++;
    } else {
        double exp_vol = M_PI * (0.015 * 0.015 - 0.0148 * 0.0148);
        verify_shell_full(st, "R_FUZZ_B01c", "Small-chord Cyl(r=0.015) \\ Cyl(r=0.0148)",
                          &res, 1u, 0, exp_vol, 0.02, 1e-7,
                          0.25, true, true, true, true, 1e-6);
    }
    brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&res);
}

int main(int argc, char **argv) {
    SuiteState st;
    memset(&st, 0, sizeof(st));
    brep_ctx_init(&st.ctx, 0ULL);

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            snprintf(st.step_dir, sizeof(st.step_dir), "%s", argv[++i]);
        }
    }

    printf("====================================================================================================\n");
    printf("  Phase 2B Fuzzer-Driven & CAD-Tracker Producer Bugfix Regression Suite (9 checks / 5 root causes)\n");
    printf("====================================================================================================\n");

    test_BUG04a(&st);
    test_BUG04b_d5_exactness(&st);
    test_FUZZ_B11(&st);
    test_FUZZ_B05(&st);
    test_FUZZ_B10a(&st);
    test_FUZZ_B10b(&st);
    test_FUZZ_B01a(&st);
    test_FUZZ_B01b(&st);
    test_FUZZ_B01c_small_chord(&st);

    if (st.step_dir[0]) {
        write_manifest_json(&st);
    }

    printf("====================================================================================================\n");
    printf("  SUMMARY: %u / %u PASSED (failed=%u) | STEP exported: %u\n",
           st.n_pass, st.n_pass + st.n_fail, st.n_fail, st.n_entries);
    printf("  Live Verified x86-64: distinct=%u/%u total=%llu\n",
           brep_x64_stats_distinct(&st.ctx.x64_stats), BREP_X64_FN_TOTAL,
           (unsigned long long)brep_x64_stats_total(&st.ctx.x64_stats));
    printf("====================================================================================================\n");
    return (st.n_fail == 0u) ? 0 : 1;
}
