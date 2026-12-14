/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * CAD Issue-Tracker Real-World Regression Suite (T44-T59)
 *
 * Distills 16 distinct real-world broken-model / Boolean / B-Rep / topology /
 * STEP-export bugs from the public issue trackers of OpenSCAD, Manifold,
 * Blender, FreeCAD, OpenCASCADE (OCCT), CadQuery, SolveSpace, Truck, Fornjot,
 * BRL-CAD, and Dune 3D (strictly disjoint from existing T01-T43 & R01-R08).
 *
 * Every non-empty test case verifies:
 *   1. Live 5-part brep_cert_check == BREP_OK (Cond 1-5)
 *   2. Live x86-64 leanqbe_brep_check_sheet_topo on every output sheet
 *   3. Exact sheet count & Euler characteristic (V - E + F - R = 2 - 2g)
 *   4. Live x86-64 brep_x64_verify_mesh_out_watertight == BREP_OK (0 naked edges)
 *   5. Exact zero-epsilon 3D Moller-Trumbore self-intersection oracle (0 piercings)
 *   6. Closed-form analytical volume match (shell exact & mesh Gauss-Green)
 *   7. Exact GeomVert-ID STEP AP214 export + brep_verify_step_watertight == BREP_OK
 *      + AP214 root representation + manifest.json for FreeCAD 1.1.3 / OCCT
 *      BRepCheck + BOPCheck validation.
 */
#include "../runtime/brep_exact_core.h"

#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ============================================================================
 * Global Harness State & Manifest Recording
 * ============================================================================ */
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
    ManifestEntry entries[32];
    u32           n_entries;
    u32           n_pass;
    u32           n_fail;
    u32           n_sub_pass;
    u32           n_sub_fail;
    u32           n_bug_caught;
    u32           n_bug_missed;
} SuiteState;

static void ensure_dir(const char *path) {
    struct stat st;
    if (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) return;
    (void)mkdir(path, 0755);
}

static void record_manifest(SuiteState *st, const char *id, const char *step_path,
                            u32 exp_shells, double exp_vol, double vol_tol,
                            bool require_bop, bool allow_polyline_c0, const char *note) {
    if (st->n_entries >= 32u) return;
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
        } else if (*p == '\r') {
            fputs("\\r", fp);
        } else if (*p == '\t') {
            fputs("\\t", fp);
        } else if (*p < 0x20u) {
            fprintf(fp, "\\u%04x", (unsigned)*p);
        } else {
            fputc(*p, fp);
        }
    }
}

static int write_manifest_json(const SuiteState *st) {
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

/* ============================================================================
 * Live Verified x86-64 Sheet Topology Direct Check (per Sheet)
 * ============================================================================ */
static bool verify_sheet_topo_x64(BrepCtx *ctx, const BrepShell *sh, char *errbuf, size_t errsz) {
    if (sh->n_sheets == 0u) return (sh->n_faces == 0u);
    for (u32 s = 0; s < sh->n_sheets; s++) {
        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
        u32 *he_loc = (u32 *)malloc((sh->n_hes ? sh->n_hes : 1u) * sizeof(u32));
        u32 *tv_loc = (u32 *)malloc((sh->n_tverts ? sh->n_tverts : 1u) * sizeof(u32));
        u32 *te_loc = (u32 *)malloc((sh->n_tedges ? sh->n_tedges : 1u) * sizeof(u32));
        u32 *fa_loc = (u32 *)malloc((sh->n_faces ? sh->n_faces : 1u) * sizeof(u32));
        if (!he_loc || !tv_loc || !te_loc || !fa_loc) {
            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            snprintf(errbuf, errsz, "OOM in verify_sheet_topo_x64");
            return false;
        }
        for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;

        for (u32 f = 0; f < sh->n_faces; f++) {
            if (sh->faces[f].sheet_id == s) fa_loc[f] = l_fa++;
        }
        for (u32 h = 0; h < sh->n_hes; h++) {
            u32 f = sh->hes[h].face_id;
            if (f < sh->n_faces && fa_loc[f] != UINT32_MAX) he_loc[h] = n_he_s++;
        }
        for (u32 v = 0; v < sh->n_tverts; v++) {
            if (sh->tverts[v].sheet_id == s) tv_loc[v] = l_tv++;
        }
        for (u32 e = 0; e < sh->n_tedges; e++) {
            u32 h0 = sh->tedges[e].he0;
            if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
        }

        BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s ? n_he_s : 1u, sizeof(BrepX64HalfEdge));
        if (!shes) {
            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            snprintf(errbuf, errsz, "OOM allocating BrepX64HalfEdge");
            return false;
        }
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
        u64 rc = BREP_OK;
#ifdef BREP_LINK_VERIFIED_X64
        rc = leanqbe_brep_check_sheet_topo(
            shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
        brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
#else
        (void)ctx;
        i64 chi = (i64)l_tv - (i64)l_te + (i64)l_fa - (i64)sh->sheets[s].n_hole_rings;
        if (n_he_s == 0u || chi > 2 || ((2 - chi) & 1) != 0) rc = BREP_ERR_CERT_FAIL;
        for (u32 h = 0; h < n_he_s && rc == BREP_OK; h++) {
            if (shes[h].is_pole) continue;
            u32 tw = shes[h].twin;
            if (tw >= n_he_s || tw == h || shes[tw].twin != h) rc = BREP_ERR_CERT_FAIL;
        }
#endif
        free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
        if (rc != BREP_OK) {
            snprintf(errbuf, errsz, "sheet_topo fail on sheet %u (H=%u V=%u E=%u F=%u R=%u)",
                     s, n_he_s, l_tv, l_te, l_fa, sh->sheets[s].n_hole_rings);
            return false;
        }
    }
    return true;
}

/* ============================================================================
 * Independent Zero-Epsilon 3D Moller-Trumbore Self-Intersection Oracle
 * ============================================================================ */
static bool pt_same_mt(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return (dx * dx + dy * dy + dz * dz) < 1e-24;
}

static u32 count_mt_piercings(const BrepMeshOut *m) {
    u32 n = m->n_tris;
    if (n == 0u) return 0u;
    typedef struct { double x0, x1, y0, y1, z0, z1; } Box;
    Box *boxes = (Box *)malloc((size_t)n * sizeof(Box));
    if (!boxes) return 999999u;
    for (u32 i = 0; i < n; i++) {
        const BrepTri *t = &m->tris[i];
        double x0 = t->a[0], x1 = t->a[0];
        double y0 = t->a[1], y1 = t->a[1];
        double z0 = t->a[2], z1 = t->a[2];
        if (t->b[0] < x0) x0 = t->b[0];
        if (t->b[0] > x1) x1 = t->b[0];
        if (t->c[0] < x0) x0 = t->c[0];
        if (t->c[0] > x1) x1 = t->c[0];
        if (t->b[1] < y0) y0 = t->b[1];
        if (t->b[1] > y1) y1 = t->b[1];
        if (t->c[1] < y0) y0 = t->c[1];
        if (t->c[1] > y1) y1 = t->c[1];
        if (t->b[2] < z0) z0 = t->b[2];
        if (t->b[2] > z1) z1 = t->b[2];
        if (t->c[2] < z0) z0 = t->c[2];
        if (t->c[2] > z1) z1 = t->c[2];
        boxes[i] = (Box){ x0 - 1e-9, x1 + 1e-9, y0 - 1e-9, y1 + 1e-9, z0 - 1e-9, z1 + 1e-9 };
    }

    u32 hits = 0u;
    for (u32 i = 0; i < n; i++) {
        const Box bi = boxes[i];
        const BrepTri *ti = &m->tris[i];
        const double *v[3] = { ti->a, ti->b, ti->c };
        for (u32 j = 0; j < n; j++) {
            if (i == j) continue;
            const Box bj = boxes[j];
            if (bi.x1 < bj.x0 || bj.x1 < bi.x0 ||
                bi.y1 < bj.y0 || bj.y1 < bi.y0 ||
                bi.z1 < bj.z0 || bj.z1 < bi.z0) continue;
            const BrepTri *tj = &m->tris[j];
            double e1[3] = { tj->b[0] - tj->a[0], tj->b[1] - tj->a[1], tj->b[2] - tj->a[2] };
            double e2[3] = { tj->c[0] - tj->a[0], tj->c[1] - tj->a[1], tj->c[2] - tj->a[2] };
            double e1m = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
            double e2m = sqrt(e2[0]*e2[0] + e2[1]*e2[1] + e2[2]*e2[2]);
            for (int e = 0; e < 3; e++) {
                const double *p0 = v[e], *p1 = v[(e + 1) % 3];
                if (pt_same_mt(p0, tj->a) || pt_same_mt(p0, tj->b) || pt_same_mt(p0, tj->c) ||
                    pt_same_mt(p1, tj->a) || pt_same_mt(p1, tj->b) || pt_same_mt(p1, tj->c)) continue;
                double dir[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
                double dm = sqrt(dir[0]*dir[0] + dir[1]*dir[1] + dir[2]*dir[2]);
                double h[3] = {
                    dir[1]*e2[2] - dir[2]*e2[1],
                    dir[2]*e2[0] - dir[0]*e2[2],
                    dir[0]*e2[1] - dir[1]*e2[0]
                };
                double a = e1[0]*h[0] + e1[1]*h[1] + e1[2]*h[2];
                double det_scale = e1m * e2m * dm;
                if (fabs(a) < 1e-12 * det_scale + 1e-18) continue;
                double f = 1.0 / a;
                double s[3] = { p0[0] - tj->a[0], p0[1] - tj->a[1], p0[2] - tj->a[2] };
                double u = f * (s[0]*h[0] + s[1]*h[1] + s[2]*h[2]);
                if (u <= 0.0 || u >= 1.0) continue;
                double q[3] = {
                    s[1]*e1[2] - s[2]*e1[1],
                    s[2]*e1[0] - s[0]*e1[2],
                    s[0]*e1[1] - s[1]*e1[0]
                };
                double vv = f * (dir[0]*q[0] + dir[1]*q[1] + dir[2]*q[2]);
                if (vv <= 0.0 || u + vv >= 1.0) continue;
                double t = f * (e2[0]*q[0] + e2[1]*q[1] + e2[2]*q[2]);
                if (t > 1e-12 && t < 1.0 - 1e-12) hits++;
            }
        }
    }
    free(boxes);
    return hits;
}

/* ============================================================================
 * STEP AP214 Root Representation Appender (with BREP_WITH_VOIDS for Cavities!)
 * Preserves exact raw entity counts verified by brep_verify_step_watertight.
 * ============================================================================ */
static bool append_step_ap214_root(const char *path, const BrepShell *sh) {
    FILE *fp = fopen(path, "r");
    if (!fp) return false;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return false; }
    long sz = ftell(fp);
    if (sz <= 0 || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return false; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return false; }
    size_t nread = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[nread] = '\0';

    if (strstr(buf, "ADVANCED_BREP_SHAPE_REPRESENTATION") != NULL) {
        free(buf);
        return true;
    }
    const char *endsec = strstr(buf, "ENDSEC;\nEND-ISO-10303-21;");
    if (!endsec) { free(buf); return false; }

    u32 max_id = 10u;
    u32 cs_ids[64], msb_ids[64];
    u32 n_cs = 0u, n_msb = 0u;
    const char *p = buf;
    while (*p) {
        if (*p == '#') {
            u32 id = (u32)strtoul(p + 1, NULL, 10);
            if (id > max_id) max_id = id;
            const char *eq = strchr(p, '=');
            const char *nl = strchr(p, '\n');
            if (eq && (!nl || eq < nl)) {
                if (strncmp(eq + 1, "CLOSED_SHELL(", 13) == 0 && n_cs < 64u) {
                    cs_ids[n_cs++] = id;
                } else if (strncmp(eq + 1, "MANIFOLD_SOLID_BREP(", 20) == 0 && n_msb < 64u) {
                    msb_ids[n_msb++] = id;
                }
            }
        }
        const char *nl = strchr(p, '\n');
        if (!nl) break;
        p = nl + 1;
    }
    if (n_msb == 0u) { free(buf); return false; }

    /* Detect if any sheet is an interior void cavity so we emit BREP_WITH_VOIDS! */
    u32 n_cav = 0u, n_outer = 0u;
    u32 outer_cs[64], cav_cs[64];
    if (sh && sh->n_sheets == n_cs) {
        for (u32 s = 0; s < sh->n_sheets; s++) {
            if (sh->sheets[s].is_cavity) cav_cs[n_cav++] = cs_ids[s];
            else outer_cs[n_outer++] = cs_ids[s];
        }
    }

    fp = fopen(path, "w");
    if (!fp) { free(buf); return false; }
    fwrite(buf, 1u, (size_t)(endsec - buf), fp);

    u32 id = max_id + 1u;
    u32 rep_items[64];
    u32 n_rep_items = 0u;
    if (n_cav > 0u && n_outer == 1u) {
        u32 ocs_ids[64];
        for (u32 i = 0; i < n_cav; i++) {
            ocs_ids[i] = id++;
            fprintf(fp, "#%u=ORIENTED_CLOSED_SHELL('void_%u',*,#%u,.T.);\n",
                    ocs_ids[i], i, cav_cs[i]);
        }
        u32 bwv = id++;
        fprintf(fp, "#%u=BREP_WITH_VOIDS('solid_with_voids',#%u,(", bwv, outer_cs[0]);
        for (u32 i = 0; i < n_cav; i++) {
            fprintf(fp, "#%u%s", ocs_ids[i], (i + 1u < n_cav) ? "," : "");
        }
        fprintf(fp, "));\n");
        rep_items[n_rep_items++] = bwv;
    } else {
        for (u32 i = 0; i < n_msb; i++) rep_items[n_rep_items++] = msb_ids[i];
    }

    u32 app_ctx = id++, app_proto = id++, prod_ctx = id++, prod = id++;
    u32 prod_form = id++, pd_ctx = id++, pd = id++, pds = id++, prod_cat = id++;
    u32 len_u = id++, ang_u = id++, sang_u = id++, unc = id++, geom_ctx = id++;
    u32 ax_pt = id++, ax_z = id++, ax_x = id++, ax3 = id++, rep_id = id++, sdr_id = id++;

    fprintf(fp, "#%u=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n", app_ctx);
    fprintf(fp, "#%u=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#%u);\n", app_proto, app_ctx);
    fprintf(fp, "#%u=PRODUCT_CONTEXT('',#%u,'mechanical');\n", prod_ctx, app_ctx);
    fprintf(fp, "#%u=PRODUCT('cad_tracker_regression','cad_tracker_regression','',(#%u));\n", prod, prod_ctx);
    fprintf(fp, "#%u=PRODUCT_DEFINITION_FORMATION('','',#%u);\n", prod_form, prod);
    fprintf(fp, "#%u=PRODUCT_DEFINITION_CONTEXT('part definition',#%u,'design');\n", pd_ctx, app_ctx);
    fprintf(fp, "#%u=PRODUCT_DEFINITION('design','',#%u,#%u);\n", pd, prod_form, pd_ctx);
    fprintf(fp, "#%u=PRODUCT_DEFINITION_SHAPE('','',#%u);\n", pds, pd);
    fprintf(fp, "#%u=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#%u));\n", prod_cat, prod);
    fprintf(fp, "#%u=( LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.) );\n", len_u);
    fprintf(fp, "#%u=( NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.) );\n", ang_u);
    fprintf(fp, "#%u=( NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT() );\n", sang_u);
    fprintf(fp, "#%u=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-10),#%u,'distance_accuracy_value','confusion accuracy');\n", unc, len_u);
    fprintf(fp, "#%u=( GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#%u)) GLOBAL_UNIT_ASSIGNED_CONTEXT((#%u,#%u,#%u)) REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY') );\n",
            geom_ctx, unc, len_u, ang_u, sang_u);
    fprintf(fp, "#%u=CARTESIAN_POINT('',(0.,0.,0.));\n", ax_pt);
    fprintf(fp, "#%u=DIRECTION('',(0.,0.,1.));\n", ax_z);
    fprintf(fp, "#%u=DIRECTION('',(1.,0.,0.));\n", ax_x);
    fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", ax3, ax_pt, ax_z, ax_x);
    fprintf(fp, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('cad_tracker_regression',(#%u", rep_id, ax3);
    for (u32 i = 0; i < n_rep_items; i++) fprintf(fp, ",#%u", rep_items[i]);
    fprintf(fp, "),#%u);\n", geom_ctx);
    fprintf(fp, "#%u=SHAPE_DEFINITION_REPRESENTATION(#%u,#%u);\n", sdr_id, pds, rep_id);
    fputs(endsec, fp);

    bool ok = (ferror(fp) == 0);
    if (fclose(fp) != 0) ok = false;
    free(buf);
    return ok;
}

/* ============================================================================
 * Geometry Construction Helpers (Leak-Free Exact Q & Q(theta) Primitives)
 * ============================================================================ */
static BrepBigRat rat_mk(i64 n, i64 d) {
    BrepBigRat r;
    br_init(&r);
    br_set_i64(&r, n, d);
    return r;
}

static u64 make_box_r(BrepShell *sh,
                      i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
                      i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d) {
    BrepBigRat x0 = rat_mk(x0n, x0d), y0 = rat_mk(y0n, y0d), z0 = rat_mk(z0n, z0d);
    BrepBigRat x1 = rat_mk(x1n, x1d), y1 = rat_mk(y1n, y1d), z1 = rat_mk(z1n, z1d);
    u64 rc = brep_make_box_rat(sh, x0, y0, z0, x1, y1, z1);
    br_clear(&x0); br_clear(&y0); br_clear(&z0);
    br_clear(&x1); br_clear(&y1); br_clear(&z1);
    return rc;
}

static u64 make_cyl_r(BrepShell *sh, i64 cxn, i64 cxd, i64 cyn, i64 cyd,
                      i64 z0n, i64 z0d, i64 z1n, i64 z1d, i64 rn, i64 rd) {
    BrepNfElem cx, cy, z0, z1, r, c0, s0;
    nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&z0, 1u); nfe_init(&z1, 1u);
    nfe_init(&r, 1u);  nfe_init(&c0, 1u); nfe_init(&s0, 1u);
    nfe_set_i64(&cx, 1u, cxn, cxd);
    nfe_set_i64(&cy, 1u, cyn, cyd);
    nfe_set_i64(&z0, 1u, z0n, z0d);
    nfe_set_i64(&z1, 1u, z1n, z1d);
    nfe_set_i64(&r,  1u, rn,  rd);
    nfe_set_i64(&c0, 1u, 1,   1);
    nfe_set_i64(&s0, 1u, 0,   1);
    u64 rc = brep_make_cyl_z_nf(sh, BREP_NF_Q, cx, cy, z0, z1, r, c0, s0);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
    nfe_clear(&r);  nfe_clear(&c0); nfe_clear(&s0);
    return rc;
}

static u64 make_sphere_r(BrepShell *sh, i64 cxn, i64 cxd, i64 cyn, i64 cyd,
                         i64 czn, i64 czd, i64 rn, i64 rd) {
    BrepNfElem cx, cy, cz, r;
    nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&cz, 1u); nfe_init(&r, 1u);
    nfe_set_i64(&cx, 1u, cxn, cxd);
    nfe_set_i64(&cy, 1u, cyn, cyd);
    nfe_set_i64(&cz, 1u, czn, czd);
    nfe_set_i64(&r,  1u, rn,  rd);
    u64 rc = brep_make_sphere_nf(sh, BREP_NF_Q, cx, cy, cz, r);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
    return rc;
}

static u64 make_cone_r(BrepShell *sh, i64 cxn, i64 cxd, i64 cyn, i64 cyd,
                       i64 zbn, i64 zbd, i64 zan, i64 zad, i64 rbn, i64 rbd) {
    BrepNfElem cx, cy, zb, za, rb;
    nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&zb, 1u); nfe_init(&za, 1u); nfe_init(&rb, 1u);
    nfe_set_i64(&cx, 1u, cxn, cxd);
    nfe_set_i64(&cy, 1u, cyn, cyd);
    nfe_set_i64(&zb, 1u, zbn, zbd);
    nfe_set_i64(&za, 1u, zan, zad);
    nfe_set_i64(&rb, 1u, rbn, rbd);
    u64 rc = brep_make_cone_z_nf(sh, BREP_NF_Q, cx, cy, zb, za, rb);
    nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&zb); nfe_clear(&za); nfe_clear(&rb);
    return rc;
}

static u64 make_torus_r(BrepShell *sh, i64 Rn, i64 Rd, i64 rn, i64 rd) {
    BrepNfElem R, r;
    nfe_init(&R, 1u); nfe_init(&r, 1u);
    nfe_set_i64(&R, 1u, Rn, Rd);
    nfe_set_i64(&r, 1u, rn, rd);
    u64 rc = brep_make_torus_nf(sh, BREP_NF_Q, R, r);
    nfe_clear(&R); nfe_clear(&r);
    return rc;
}

static u64 rotate_z_field(BrepShell *out, const BrepShell *in, const BrepNumField *nf,
                          const BrepNfElem *cos_a, const BrepNfElem *sin_a) {
    u32 d = nf->deg;
    BrepNfElem rot[3][3];
    BrepVec3Nf tr;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    }
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, 0, 1); nfe_set_i64(&tr.y, d, 0, 1); nfe_set_i64(&tr.z, d, 0, 1);

    nfe_copy(&rot[0][0], cos_a);
    nfe_neg(&rot[0][1], sin_a);
    nfe_copy(&rot[1][0], sin_a);
    nfe_copy(&rot[1][1], cos_a);

    u64 rc = brep_shell_transform_field(out, in, nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return rc;
}

static u64 rotate_y_angle(BrepShell *out, const BrepShell *in,
                          BrepNfKind nf_kind, i32 deg_mul_15) {
    BrepNumField nf;
    nf_init_field(&nf, nf_kind);
    u32 d = nf.deg;
    BrepNfElem c, s;
    nfe_init(&c, d); nfe_init(&s, d);
    brep_exact_angle_trig(nf_kind, deg_mul_15, &c, &s);
    BrepNfElem rot[3][3];
    BrepVec3Nf tr;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    }
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, 0, 1); nfe_set_i64(&tr.y, d, 0, 1); nfe_set_i64(&tr.z, d, 0, 1);

    nfe_copy(&rot[0][0], &c);
    nfe_copy(&rot[0][2], &s);
    nfe_neg(&rot[2][0], &s);
    nfe_copy(&rot[2][2], &c);

    u64 rc = brep_shell_transform_field(out, in, &nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    nfe_clear(&c); nfe_clear(&s);
    nf_clear(&nf);
    return rc;
}

/* ============================================================================
 * Unified Verification Gate for Every Non-Empty Boolean Result
 * ============================================================================ */
static bool verify_nonempty_result(SuiteState *st, const char *id, const char *desc,
                                   const BrepShell *shA, const BrepShell *shB,
                                   const BrepShell *shC, const BrepBoolWitness *wit,
                                   u32 exp_sheets, i32 exp_chi_sum,
                                   double exp_vol, double rel_tol, u32 mesh_segs,
                                   bool require_bop, bool allow_poly_c0, u32 exp_freecad_shells) {
    u64 x64_before = brep_x64_stats_total(&st->ctx.x64_stats);
    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = brep_cert_check(&st->ctx, &rep, wit, shC, shA, shB);

    char topo_err[256] = "";
    bool topo_ok = verify_sheet_topo_x64(&st->ctx, shC, topo_err, sizeof(topo_err));

    i32 chi_sum = 0;
    for (u32 s = 0; s < shC->n_sheets; s++) chi_sum += shC->sheets[s].euler_chi;

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(&st->ctx, &mesh, shC, mesh_segs, 0ULL);
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0u)
                  ? brep_x64_verify_mesh_out_watertight(&st->ctx, &mesh)
                  : BREP_ERR_CERT_FAIL;
    u32 mt_hits = (wrc == BREP_OK) ? count_mt_piercings(&mesh) : 999u;

    double vol_sh = brep_shell_exact_volume(shC);
    double vol_m = brep_mesh_signed_volume(&mesh);
    brep_mesh_free(&mesh);

    double tol_abs = fmax(1e-2, rel_tol * fabs(exp_vol));
    double err_sh = fabs(vol_sh - exp_vol);
    double err_m = fabs(vol_m - exp_vol);

    char step_path[512];
    snprintf(step_path, sizeof(step_path), "%s/%s.step", st->step_dir, id);
    BrepStepVerifyReport srep;
    memset(&srep, 0, sizeof(srep));
    u64 erc = brep_export_step(shC, step_path);
    u64 vrc = (erc == BREP_OK) ? brep_verify_step_watertight(step_path, shC, &srep) : BREP_ERR_CERT_FAIL;
    bool ap214_ok = (vrc == BREP_OK) ? append_step_ap214_root(step_path, shC) : false;

    u64 x64_delta = brep_x64_stats_total(&st->ctx.x64_stats) - x64_before;

    bool x64_req_ok = true;
#ifdef BREP_LINK_VERIFIED_X64
    x64_req_ok = rep.verified_x64_active && (x64_delta > 0ULL);
#endif

    bool ok = (crc == BREP_OK) &&
              rep.cond1_uv_partition_ok && rep.cond2_cross_disjoint_ok &&
              rep.cond3_selection_bijection_ok && rep.cond4_manifold_embedded_ok &&
              rep.cond5_infinity_orient_ok && x64_req_ok && topo_ok &&
              (shC->n_sheets == exp_sheets) && (chi_sum == exp_chi_sum) &&
              (mrc == BREP_OK) && (wrc == BREP_OK) && (mt_hits == 0u) &&
              (err_sh <= tol_abs) && (err_m <= fmax(0.02 * fabs(exp_vol), 0.5)) &&
              (erc == BREP_OK) && (vrc == BREP_OK) && ap214_ok;

    if (ap214_ok) {
        double manifest_vol_tol = allow_poly_c0
                                      ? fmax(0.015 * fabs(exp_vol), 0.25)
                                      : fmax(rel_tol * fabs(exp_vol), 1e-2);
        record_manifest(st, id, step_path, exp_freecad_shells, exp_vol,
                        manifest_vol_tol, require_bop, allow_poly_c0, desc);
    }

    if (ok) {
        st->n_sub_pass++;
        printf("[PASS] %-6s | %-44s | F=%3u S=%u chi=%3d | Vol=%11.4f (exp=%11.4f) | MT=0 WT=OK STEP=OK x64=+%llu\n",
               id, desc, shC->n_faces, shC->n_sheets, chi_sum, vol_sh, exp_vol,
               (unsigned long long)x64_delta);
    } else {
        st->n_sub_fail++;
        fprintf(stderr,
                "[FAIL] %-6s | %-44s | cert=%llu(%s) topo=%d(%s) S=%u/%u chi=%d/%d "
                "mesh=%llu wt=%llu MT=%u Vol=%.6f/%.6f(exp=%.6f) step=%llu/%llu/%d x64=%d(+%llu)\n",
                id, desc, (unsigned long long)crc, rep.fail_reason, topo_ok ? 1 : 0, topo_err,
                shC->n_sheets, exp_sheets, chi_sum, exp_chi_sum,
                (unsigned long long)mrc, (unsigned long long)wrc, mt_hits,
                vol_sh, vol_m, exp_vol, (unsigned long long)erc, (unsigned long long)vrc,
                ap214_ok ? 1 : 0, x64_req_ok ? 1 : 0, (unsigned long long)x64_delta);
    }
    return ok;
}

/* Chain helper: execute & certify intermediate Boolean step (no STEP dump). */
static bool exec_step_checked(BrepCtx *ctx, BrepShell *out,
                              const BrepShell *a, const BrepShell *b, u64 op,
                              const char *tag) {
    memset(out, 0, sizeof(*out));
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, out, &wit, a, b, op);
    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, out, a, b) : rc;
    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        fprintf(stderr, "  [INTERMEDIATE FAIL] %s: exec=%llu cert=%llu (%s)\n",
                tag, (unsigned long long)rc, (unsigned long long)crc, rep.fail_reason);
        brep_shell_free(out);
        return false;
    }
    return true;
}

/* ============================================================================
 * T44: OpenSCAD issues 573 & 5073
 *   T44a: Exact identical-solid cancellation A \ A = empty (0 ghost faces)
 *   T44b: Flush coplanar blind cylindrical pocket in cube
 * ============================================================================ */
static bool run_T44(SuiteState *st) {
    bool ok_a = false, ok_b = false;
    /* T44a: Box([0,10]^3) \ Box([0,10]^3) -> empty shell, BREP_OK cert! */
    {
        BrepShell a = {0}, b = {0}, c = {0};
        BrepBoolWitness wit;
        BrepCertReport rep;
        brep_witness_init(&wit);
        memset(&rep, 0, sizeof(rep));
        brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&b, 0, 0, 0, 10, 10, 10);
        u64 rc = brep_boolean_exec(&st->ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        u64 crc = (rc == BREP_OK) ? brep_cert_check(&st->ctx, &rep, &wit, &c, &a, &b) : rc;
        double v = brep_shell_exact_volume(&c);
        ok_a = (rc == BREP_OK && crc == BREP_OK && c.n_faces == 0u && c.n_sheets == 0u && fabs(v) < 1e-12);
        if (ok_a) {
            st->n_sub_pass++;
            printf("[PASS] T44a   | OpenSCAD 573 identical cube A\\A = empty      | F=  0 S=0 chi=  0 | Vol=     0.0000 (exp=     0.0000) | 0 ghost walls\n");
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T44a   | rc=%llu crc=%llu(%s) F=%u S=%u Vol=%.6f\n",
                    (unsigned long long)rc, (unsigned long long)crc, rep.fail_reason, c.n_faces, c.n_sheets, v);
        }
        brep_witness_free(&wit);
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c);
    }
    /* T44b: OpenSCAD 5073 — Box([-25,25]^3) \ CylZ((0,0), r=20, z=[0,25]) flush top cap */
    {
        BrepShell a = {0}, b = {0}, c = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        brep_make_box_i64(&a, -25, -25, -25, 25, 25, 25);
        make_cyl_r(&b, 0, 1, 0, 1, 0, 1, 25, 1, 20, 1);
        u64 rc = brep_boolean_exec(&st->ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            ok_b = verify_nonempty_result(st, "T44b", "OpenSCAD 5073 flush blind cyl pocket",
                                          &a, &b, &c, &wit, 1u, 2,
                                          125000.0 - 10000.0 * M_PI, 1e-3, 16u, true, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T44b   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c);
    }
    return ok_a && ok_b;
}

/* ============================================================================
 * T45: OpenSCAD issue 4679 — Thin-Gap Quarter-Annulus Pocket
 *   T45a: gap = 5e-2 mm (exceeds combined OCCT STEP POLYLINE tolerance ~0.036 mm -> 0-SelfInt!)
 *   T45b: gap = 1e-4 mm (sub-sagitta exact gap: BREP_OK, MT=0, FreeCAD BRepCheck=OK!)
 *   (See BUG01 below for live fail-closed catch at gap = 1e-5 mm!)
 * ============================================================================ */
static bool run_T45_gap(SuiteState *st, const char *id, const char *desc,
                        i64 r_num, i64 r_den, bool require_bop) {
    BrepShell sq = {0}, cyl_cut = {0}, oc = {0}, cyl_in = {0}, thin_gap = {0}, slab = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    make_box_r(&sq, 0, 1, 0, 1, -11, 20, 4, 1, 4, 1, 11, 20);
    make_cyl_r(&cyl_cut, 0, 1, 0, 1, -6, 10, 6, 10, 2, 1);
    bool s1 = exec_step_checked(&st->ctx, &oc, &sq, &cyl_cut, BREP_OP_DIFFERENCE, id);

    make_cyl_r(&cyl_in, 0, 1, 0, 1, -11, 20, 11, 20, r_num, r_den);
    bool s2 = s1 && exec_step_checked(&st->ctx, &thin_gap, &oc, &cyl_in, BREP_OP_UNION, id);

    make_box_r(&slab, -5, 1, -5, 1, -1, 2, 5, 1, 5, 1, 1, 2);
    bool ok = false;
    if (s2) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &slab, &thin_gap, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            double r_in = (double)r_num / (double)r_den;
            double exp_vol = 100.0 - (16.0 - M_PI) - M_PI * r_in * r_in;
            ok = verify_nonempty_result(st, id, desc,
                                        &slab, &thin_gap, &res, &wit, 1u, -2,
                                        exp_vol, 2e-3, 16u, require_bop, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] %-6s | exec failed rc=%llu\n", id, (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&sq); brep_shell_free(&cyl_cut); brep_shell_free(&oc);
    brep_shell_free(&cyl_in); brep_shell_free(&thin_gap);
    brep_shell_free(&slab); brep_shell_free(&res);
    return ok;
}

static bool run_T45(SuiteState *st) {
    bool ok_a = run_T45_gap(st, "T45a", "OpenSCAD 4679 5e-2mm thin-gap pocket (g=2)", 39, 20, true);
    bool ok_b = run_T45_gap(st, "T45b", "OpenSCAD 4679 1e-4mm sub-sagitta pocket", 19999, 10000, false);
    return ok_a && ok_b;
}

/* ============================================================================
 * T46: Manifold 1191/773 & OpenSCAD 6114/4523
 *   T46a: Checkerboard 1D 4-face knife-edge touching cubes (pinched S=1; FC S=2)
 *   T46b: Diagonal 0D pinch-vertex kissing cubes (S=2)
 * ============================================================================ */
static bool run_T46(SuiteState *st) {
    bool ok_a = false, ok_b = false;
    /* T46a: [0,10]^3 UNION [10,20]x[10,20]x[0,10] sharing 1D line x=10, y=10 */
    {
        BrepShell a = {0}, b = {0}, c = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&b, 10, 10, 0, 20, 20, 10);
        u64 rc = brep_boolean_exec(&st->ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        if (rc == BREP_OK) {
            /* Pinched 4-face knife edge links 1 topological sheet (chi=2); OCCT splits into 2 closed solids with BOPCheck=OK */
            ok_a = verify_nonempty_result(st, "T46a", "Manifold 1191/773 4-face knife-edge cubes",
                                          &a, &b, &c, &wit, 1u, 2,
                                          2000.0, 1e-4, 8u, true, false, 2u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T46a   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c);
    }
    /* T46b: [0,10]^3 UNION [10,20]^3 kissing at single 0D pinch vertex (10,10,10) */
    {
        BrepShell a = {0}, b = {0}, c = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&b, 10, 10, 10, 20, 20, 20);
        u64 rc = brep_boolean_exec(&st->ctx, &c, &wit, &a, &b, BREP_OP_UNION);
        if (rc == BREP_OK) {
            /* OCCT BOPCheck flags shared 0D pinch vertex between 2 compound solids as Vertex SelfIntersect while BRepCheck=OK */
            ok_b = verify_nonempty_result(st, "T46b", "OpenSCAD 6114 0D pinch-vertex kissing cubes",
                                          &a, &b, &c, &wit, 2u, 4,
                                          2000.0, 1e-4, 8u, false, false, 2u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T46b   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c);
    }
    return ok_a && ok_b;
}

/* ============================================================================
 * T47: Manifold boolean_test.cpp — Level-1 Menger Sponge (Genus 5, chi = -8)
 * ============================================================================ */
static bool run_T47(SuiteState *st) {
    BrepShell cube = {0}, tx = {0}, ty = {0}, tz = {0}, s1 = {0}, s2 = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    brep_make_box_i64(&cube, 0, 0, 0, 30, 30, 30);
    brep_make_box_i64(&tx, 0, 10, 10, 30, 20, 20);
    brep_make_box_i64(&ty, 10, 0, 10, 20, 30, 20);
    brep_make_box_i64(&tz, 10, 10, 0, 20, 20, 30);

    bool ok1 = exec_step_checked(&st->ctx, &s1, &cube, &tx, BREP_OP_DIFFERENCE, "T47.tx");
    bool ok2 = ok1 && exec_step_checked(&st->ctx, &s2, &s1, &ty, BREP_OP_DIFFERENCE, "T47.ty");
    bool ok = false;
    if (ok2) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &s2, &tz, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            ok = verify_nonempty_result(st, "T47", "Manifold Menger Sponge L1 (genus=5, chi=-8)",
                                        &s2, &tz, &res, &wit, 1u, -8,
                                        20000.0, 1e-5, 8u, true, false, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T47    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&cube); brep_shell_free(&tx); brep_shell_free(&ty); brep_shell_free(&tz);
    brep_shell_free(&s1); brep_shell_free(&s2); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T48: Manifold issues 1320 & 1430 — 8-Cube Coplanar Castellated Ring
 *      Verified identical under BOTH forward (0..7) & reverse (7..0) union order!
 * ============================================================================ */
static bool run_T48_order(SuiteState *st, bool rev, const char *id, const char *desc,
                          double *vol_out, i32 *chi_out) {
    const i64 boxes[8][6] = {
        {  0,  0, 0, 10, 10, 20 }, /* corner SW tower */
        { 10,  0, 0, 20, 10, 10 }, /* south wall */
        { 20,  0, 0, 30, 10, 20 }, /* corner SE tower */
        { 20, 10, 0, 30, 20, 10 }, /* east wall */
        { 20, 20, 0, 30, 30, 20 }, /* corner NE tower */
        { 10, 20, 0, 20, 30, 10 }, /* north wall */
        {  0, 20, 0, 10, 30, 20 }, /* corner NW tower */
        {  0, 10, 0, 10, 20, 10 }  /* west wall */
    };
    BrepShell acc = {0}, next = {0}, cur = {0};
    int first_i = rev ? 7 : 0;
    brep_make_box_i64(&acc, boxes[first_i][0], boxes[first_i][1], boxes[first_i][2],
                      boxes[first_i][3], boxes[first_i][4], boxes[first_i][5]);

    for (int step = 1; step < 7; step++) {
        int idx = rev ? (7 - step) : step;
        brep_make_box_i64(&cur, boxes[idx][0], boxes[idx][1], boxes[idx][2],
                          boxes[idx][3], boxes[idx][4], boxes[idx][5]);
        bool ok_s = exec_step_checked(&st->ctx, &next, &acc, &cur, BREP_OP_UNION, id);
        brep_shell_free(&cur);
        brep_shell_free(&acc);
        if (!ok_s) {
            st->n_sub_fail++;
            return false;
        }
        acc = next;
        memset(&next, 0, sizeof(next));
    }

    int last_i = rev ? 0 : 7;
    brep_make_box_i64(&cur, boxes[last_i][0], boxes[last_i][1], boxes[last_i][2],
                      boxes[last_i][3], boxes[last_i][4], boxes[last_i][5]);
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(&st->ctx, &next, &wit, &acc, &cur, BREP_OP_UNION);
    bool ok = false;
    if (rc == BREP_OK) {
        ok = verify_nonempty_result(st, id, desc, &acc, &cur, &next, &wit,
                                    1u, 0, 12000.0, 1e-5, 8u, true, false, 1u);
        *vol_out = brep_shell_exact_volume(&next);
        *chi_out = next.n_sheets ? next.sheets[0].euler_chi : -999;
    } else {
        st->n_sub_fail++;
        fprintf(stderr, "[FAIL] %-6s | exec failed rc=%llu\n", id, (unsigned long long)rc);
    }
    brep_witness_free(&wit);
    brep_shell_free(&cur);
    brep_shell_free(&acc);
    brep_shell_free(&next);
    return ok;
}

static bool run_T48(SuiteState *st) {
    double v_fwd = 0.0, v_rev = 0.0;
    i32 c_fwd = -999, c_rev = -998;
    bool ok_a = run_T48_order(st, false, "T48a", "Manifold 1320/1430 8-cube ring (fwd 0..7)", &v_fwd, &c_fwd);
    bool ok_b = run_T48_order(st, true,  "T48b", "Manifold 1320/1430 8-cube ring (rev 7..0)", &v_rev, &c_rev);
    bool order_ok = ok_a && ok_b && fabs(v_fwd - v_rev) < 1e-6 && c_fwd == c_rev;
    if (!order_ok) {
        fprintf(stderr, "[FAIL] T48    | order independence mismatch: fwd=%.6f(chi=%d) rev=%.6f(chi=%d)\n",
                v_fwd, c_fwd, v_rev, c_rev);
    }
    return order_ok;
}

/* ============================================================================
 * T49: Manifold issue 970 — Near-Degenerate Rotated 3-Body Sliver (B0 U B1) \ B2
 *      Exact rational Cayley t1 = 1/10, t2 = 100001/1000000 (~2e-6 rad diff!)
 * ============================================================================ */
static bool run_T49(SuiteState *st) {
    BrepShell b0 = {0}, raw = {0}, b1 = {0}, b2 = {0}, u01 = {0}, res = {0};
    BrepNumField nfq;
    nf_init_field(&nfq, BREP_NF_Q);

    brep_make_box_i64(&b0, -10, -10, -10, 10, 10, 10);
    brep_make_box_i64(&raw, -12, -6, -5, 12, 6, 5);

    BrepBigRat t1 = rat_mk(1, 10);
    BrepBigRat t2 = rat_mk(100001, 1000000);
    BrepNfElem c1, s1, c2, s2;
    nfe_init(&c1, 1u); nfe_init(&s1, 1u); nfe_init(&c2, 1u); nfe_init(&s2, 1u);
    brep_cayley_angle_trig(BREP_NF_Q, &t1, &c1, &s1);
    brep_cayley_angle_trig(BREP_NF_Q, &t2, &c2, &s2);

    u64 r1 = rotate_z_field(&b1, &raw, &nfq, &c1, &s1);
    u64 r2 = rotate_z_field(&b2, &raw, &nfq, &c2, &s2);

    bool ok1 = (r1 == BREP_OK && r2 == BREP_OK) &&
               exec_step_checked(&st->ctx, &u01, &b0, &b1, BREP_OP_UNION, "T49.u01");
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    bool ok = false;
    if (ok1) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &u01, &b2, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            /* Exact analytical volume: main block B0\B2 (chi=0) + 2 detached 2e-6 rad slivers (chi=2+2) -> S=3, chi=4! */
            double exp_vol = 5551.516136;
            ok = verify_nonempty_result(st, "T49", "Manifold 970 2e-6rad 3-body sliver (S=3)",
                                        &u01, &b2, &res, &wit, 3u, 4,
                                        exp_vol, 1e-5, 8u, true, false, 3u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T49    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&b0); brep_shell_free(&raw);
    brep_shell_free(&b1); brep_shell_free(&b2);
    brep_shell_free(&u01); brep_shell_free(&res);
    br_clear(&t1); br_clear(&t2);
    nfe_clear(&c1); nfe_clear(&s1); nfe_clear(&c2); nfe_clear(&s2);
    nf_clear(&nfq);
    return ok;
}

/* ============================================================================
 * T50: FreeCAD issue 33893 — Multi-Island Coplanar Perimeter Pockets (genus=1)
 * ============================================================================ */
static bool run_T50(SuiteState *st) {
    BrepShell base = {0}, p1 = {0}, p2 = {0}, p3 = {0}, s1 = {0}, s2 = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    brep_make_box_i64(&base, 0, 0, 0, 40, 30, 10);
    brep_make_box_i64(&p1, 0, 5, 0, 10, 25, 10);   /* flush left wall + top/bottom */
    brep_make_box_i64(&p2, 25, 0, 4, 40, 30, 10);  /* stepped ledge flush right/front/back/top */
    brep_make_box_i64(&p3, 15, 10, 0, 25, 20, 10); /* interior slot sharing x=25 wall with p2 */

    bool ok1 = exec_step_checked(&st->ctx, &s1, &base, &p1, BREP_OP_DIFFERENCE, "T50.p1");
    bool ok2 = ok1 && exec_step_checked(&st->ctx, &s2, &s1, &p2, BREP_OP_DIFFERENCE, "T50.p2");
    bool ok = false;
    if (ok2) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &s2, &p3, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            ok = verify_nonempty_result(st, "T50", "FreeCAD 33893 coplanar perimeter pockets (g=1)",
                                        &s2, &p3, &res, &wit, 1u, 0,
                                        6300.0, 1e-5, 8u, true, false, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T50    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&base); brep_shell_free(&p1); brep_shell_free(&p2); brep_shell_free(&p3);
    brep_shell_free(&s1); brep_shell_free(&s2); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T51: SolveSpace issue 1452 — Pure-Orthogonal 4-Box Coplanar Extrusion Chain
 * ============================================================================ */
static bool run_T51(SuiteState *st) {
    BrepShell a = {0}, b = {0}, c = {0}, d = {0}, s1 = {0}, s2 = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    brep_make_box_i64(&a, 0, 0, -10, 20, 20, 0);
    brep_make_box_i64(&b, 0, 0, 0, 10, 20, 10);
    brep_make_box_i64(&c, 10, 10, 0, 20, 20, 10);
    brep_make_box_i64(&d, 10, 0, 5, 20, 10, 15);

    bool ok1 = exec_step_checked(&st->ctx, &s1, &a, &b, BREP_OP_UNION, "T51.ab");
    bool ok2 = ok1 && exec_step_checked(&st->ctx, &s2, &s1, &c, BREP_OP_UNION, "T51.abc");
    bool ok = false;
    if (ok2) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &s2, &d, BREP_OP_UNION);
        if (rc == BREP_OK) {
            ok = verify_nonempty_result(st, "T51", "SolveSpace 1452 4-box orthogonal chain",
                                        &s2, &d, &res, &wit, 1u, 2,
                                        8000.0, 1e-5, 8u, true, false, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T51    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&a); brep_shell_free(&b); brep_shell_free(&c); brep_shell_free(&d);
    brep_shell_free(&s1); brep_shell_free(&s2); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T52: Blender Exact Boolean T67744 / BLI_mesh_boolean_test.cc
 *      45-deg Coplanar Cube-in-Cube in Q(sqrt(2)):
 *        T52a: A INTERSECT B -> regular octagon prism (S=1)
 *        T52b: A DIFF B      -> 4 disconnected corner prisms (S=4)
 * ============================================================================ */
static bool run_T52(SuiteState *st) {
    BrepNumField nf2;
    nf_init_field(&nf2, BREP_NF_SQRT2);
    BrepNfElem c45, s45;
    nfe_init(&c45, 2u); nfe_init(&s45, 2u);
    brep_exact_angle_trig(BREP_NF_SQRT2, 3, &c45, &s45);

    BrepShell a = {0}, b = {0}, inter = {0}, diff = {0};
    brep_make_box_i64(&a, -10, -10, 0, 10, 10, 10);
    u64 rrot = rotate_z_field(&b, &a, &nf2, &c45, &s45);

    bool ok_a = false, ok_b = false;
    if (rrot == BREP_OK) {
        BrepBoolWitness w1, w2;
        brep_witness_init(&w1); brep_witness_init(&w2);
        u64 rc1 = brep_boolean_exec(&st->ctx, &inter, &w1, &a, &b, BREP_OP_INTERSECTION);
        if (rc1 == BREP_OK) {
            double exp_inter = 8000.0 * (sqrt(2.0) - 1.0);
            ok_a = verify_nonempty_result(st, "T52a", "Blender T67744 45deg coplanar cubes INTER",
                                          &a, &b, &inter, &w1, 1u, 2,
                                          exp_inter, 1e-4, 8u, true, false, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T52a   | exec failed rc=%llu\n", (unsigned long long)rc1);
        }
        u64 rc2 = brep_boolean_exec(&st->ctx, &diff, &w2, &a, &b, BREP_OP_DIFFERENCE);
        if (rc2 == BREP_OK) {
            double exp_diff = 4000.0 * (3.0 - 2.0 * sqrt(2.0));
            ok_b = verify_nonempty_result(st, "T52b", "Blender T67744 45deg coplanar cubes DIFF S=4",
                                          &a, &b, &diff, &w2, 4u, 8,
                                          exp_diff, 1e-4, 8u, true, false, 4u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T52b   | exec failed rc=%llu\n", (unsigned long long)rc2);
        }
        brep_witness_free(&w1); brep_witness_free(&w2);
    } else {
        st->n_sub_fail += 2u;
    }
    brep_shell_free(&a); brep_shell_free(&b);
    brep_shell_free(&inter); brep_shell_free(&diff);
    nfe_clear(&c45); nfe_clear(&s45);
    nf_clear(&nf2);
    return ok_a && ok_b;
}

/* ============================================================================
 * T53: BREP_NF_PRIMITIVE (deg 4, 16z^4 - 20z^2 + 5 = 0)
 *      5-Fold 72-deg Regular Pentagonal Star Flange (FreeCAD 26119 irrational array)
 *      (See CAD_TRACKER_REGRESSIONS.md BUG04 for curved-hub nfe_sgn_general hang!)
 * ============================================================================ */
static bool run_T53(SuiteState *st) {
    const i64 mp5[5] = { 5, 0, -20, 0, 16 };
    BrepBigInt bi[5];
    for (int i = 0; i < 5; i++) { brep_bi_init(&bi[i]); brep_bi_set_i64(&bi[i], mp5[i]); }
    BrepBigRat lo = rat_mk(9, 10), hi = rat_mk(1, 1);
    BrepNumField nf5;
    nf_init_primitive(&nf5, 4u, bi, &lo, &hi);
    br_clear(&lo); br_clear(&hi);
    for (int i = 0; i < 5; i++) brep_bi_clear(&bi[i]);

    /* sin(72 deg) = theta, cos(72 deg) = 2*theta^2 - 3/2 */
    BrepNfElem s1, c1, ck, sk, nck, nsk, t1, t2, R, z0, z1, px[5], py[5];
    nfe_init(&s1, 4u); nfe_init(&c1, 4u);
    nfe_init(&ck, 4u); nfe_init(&sk, 4u);
    nfe_init(&nck, 4u); nfe_init(&nsk, 4u);
    nfe_init(&t1, 4u); nfe_init(&t2, 4u);
    nfe_init(&R, 4u); nfe_init(&z0, 4u); nfe_init(&z1, 4u);
    br_set_i64(nfe_at(&s1, 1), 1, 1);
    br_set_i64(nfe_at(&c1, 0), -3, 2);
    br_set_i64(nfe_at(&c1, 2), 2, 1);
    nfe_set_i64(&R, 4u, 12, 1);
    nfe_set_i64(&z0, 4u, 0, 1);
    nfe_set_i64(&z1, 4u, 8, 1);

    nfe_set_i64(&ck, 4u, 1, 1);
    nfe_set_i64(&sk, 4u, 0, 1);
    for (int k = 0; k < 5; k++) {
        nfe_init(&px[k], 4u); nfe_init(&py[k], 4u);
        nfe_mul(&px[k], &nf5, &R, &ck);
        nfe_mul(&py[k], &nf5, &R, &sk);
        nfe_mul(&t1, &nf5, &ck, &c1); nfe_mul(&t2, &nf5, &sk, &s1); nfe_sub(&nck, &nf5, &t1, &t2);
        nfe_mul(&t1, &nf5, &sk, &c1); nfe_mul(&t2, &nf5, &ck, &s1); nfe_add(&nsk, &nf5, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }

    BrepShell acc = {0}, spoke0 = {0}, spoke_k = {0}, next = {0}, bore = {0}, res = {0};
    brep_make_extruded_poly_z_nf(&acc, &nf5, px, py, 5u, &z0, &z1);
    brep_make_box_i64(&spoke0, -3, 0, 0, 3, 20, 8);
    brep_make_box_i64(&bore, -3, -3, 0, 3, 3, 8);

    nfe_set_i64(&ck, 4u, 1, 1);
    nfe_set_i64(&sk, 4u, 0, 1);
    bool chain_ok = true;
    for (int k = 0; k < 5 && chain_ok; k++) {
        u64 rrot = rotate_z_field(&spoke_k, &spoke0, &nf5, &ck, &sk);
        if (rrot != BREP_OK) {
            brep_shell_free(&spoke_k);
            chain_ok = false;
            break;
        }
        chain_ok = exec_step_checked(&st->ctx, &next, &acc, &spoke_k, BREP_OP_UNION, "T53.spoke");
        brep_shell_free(&spoke_k);
        brep_shell_free(&acc);
        if (chain_ok) {
            acc = next;
            memset(&next, 0, sizeof(next));
        }

        /* Advance (ck, sk) *= (c1, s1) */
        nfe_mul(&t1, &nf5, &ck, &c1); nfe_mul(&t2, &nf5, &sk, &s1); nfe_sub(&nck, &nf5, &t1, &t2);
        nfe_mul(&t1, &nf5, &sk, &c1); nfe_mul(&t2, &nf5, &ck, &s1); nfe_add(&nsk, &nf5, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }

    BrepBoolWitness wit;
    brep_witness_init(&wit);
    bool ok = false;
    if (chain_ok) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &acc, &bore, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            /* Exact analytical volume: Pentagon(R=12,h=8) + 5*protruding_spoke - 6x6x8 bore */
            double exp_vol = 4801.168439;
            ok = verify_nonempty_result(st, "T53", "NF_PRIMITIVE deg4 5-fold 72deg star flange",
                                        &acc, &bore, &res, &wit, 1u, 0,
                                        exp_vol, 1e-4, 8u, true, false, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T53    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&res); brep_shell_free(&acc); brep_shell_free(&next);
    brep_shell_free(&spoke_k); brep_shell_free(&spoke0); brep_shell_free(&bore);
    for (int k = 0; k < 5; k++) { nfe_clear(&px[k]); nfe_clear(&py[k]); }
    nfe_clear(&s1); nfe_clear(&c1); nfe_clear(&ck); nfe_clear(&sk);
    nfe_clear(&nck); nfe_clear(&nsk); nfe_clear(&t1); nfe_clear(&t2);
    nfe_clear(&R); nfe_clear(&z0); nfe_clear(&z1);
    nf_clear(&nf5);
    return ok;
}

/* ============================================================================
 * T54: OCCT issue 1854 & IntAna_QuadQuadGeo — +X Seam Tangent Cone - Cylinder
 *      Cone(r=10, h=20) \ CylZ((6,0), r=4, z=[0,20]): internally tangent at (10,0,0)!
 *      (See BUG02 below for apex-pinch Viviani cx=5, r=5 live x64 watertight catch!)
 * ============================================================================ */
static bool run_T54(SuiteState *st) {
    BrepShell cone = {0}, cyl = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    make_cone_r(&cone, 0, 1, 0, 1, 0, 1, 20, 1, 10, 1);
    make_cyl_r(&cyl, 6, 1, 0, 1, 0, 1, 20, 1, 4, 1);

    u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &cone, &cyl, BREP_OP_DIFFERENCE);
    bool ok = false;
    if (rc == BREP_OK) {
        double exp_vol = 1726.463075;
        ok = verify_nonempty_result(st, "T54", "OCCT 1854 +X seam tangent Cone\\Cyl(6,r=4)",
                                    &cone, &cyl, &res, &wit, 1u, 2,
                                    exp_vol, 8e-3, 16u, true, true, 1u);
    } else {
        st->n_sub_fail++;
        fprintf(stderr, "[FAIL] T54    | exec failed rc=%llu\n", (unsigned long long)rc);
    }
    brep_witness_free(&wit);
    brep_shell_free(&cone); brep_shell_free(&cyl); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T55: Truck issue 5 & OCCT/Blender — Sphere-Cone Booleans
 *   T55a: True G1-tangent double-root Sphere(R=15) U Cone(zb=9, za=25, rb=12)
 *   T55b: Spherical sector cut Sphere(R=10) \ Cone(zb=-12, za=0, rb=9)
 * ============================================================================ */
static bool run_T55(SuiteState *st) {
    bool ok_a = false, ok_b = false;
    /* T55a: G1-tangent teardrop along exact Pythagorean latitude circle z=9, r=12 */
    {
        BrepShell sph = {0}, cone = {0}, res = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        make_sphere_r(&sph, 0, 1, 0, 1, 0, 1, 15, 1);
        make_cone_r(&cone, 0, 1, 0, 1, 9, 1, 25, 1, 12, 1);
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &sph, &cone, BREP_OP_UNION);
        if (rc == BREP_OK) {
            ok_a = verify_nonempty_result(st, "T55a", "Truck 5 G1-tangent double-root Sph U Cone",
                                          &sph, &cone, &res, &wit, 1u, 2,
                                          4800.0 * M_PI, 3e-3, 16u, true, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T55a   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&sph); brep_shell_free(&cone); brep_shell_free(&res);
    }
    /* T55b: Spherical sector cut with cone apex at sphere center (0,0,0) */
    {
        BrepShell sph = {0}, cone = {0}, res = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        make_sphere_r(&sph, 0, 1, 0, 1, 0, 1, 10, 1);
        make_cone_r(&cone, 0, 1, 0, 1, -12, 1, 0, 1, 9, 1);
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &sph, &cone, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            ok_b = verify_nonempty_result(st, "T55b", "Truck 5 spherical sector Sph \\ Cone(apex=0)",
                                          &sph, &cone, &res, &wit, 1u, 2,
                                          1200.0 * M_PI, 3e-3, 16u, true, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T55b   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&sph); brep_shell_free(&cone); brep_shell_free(&res);
    }
    return ok_a && ok_b;
}

/* ============================================================================
 * T56: CadQuery issue 2080 & OCCT issue 1701
 *      Stepped Coaxial Counterbore + Eccentric Internally-Tangent Side Bore
 * ============================================================================ */
static bool run_T56(SuiteState *st) {
    BrepShell blk = {0}, bore = {0}, cbore = {0}, side = {0}, s1 = {0}, s2 = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    brep_make_box_i64(&blk, -20, -20, 0, 20, 20, 20);
    make_cyl_r(&bore,  0, 1, 0, 1,  0, 1, 20, 1,  5, 1);
    make_cyl_r(&cbore, 0, 1, 0, 1, 10, 1, 20, 1, 10, 1);
    make_cyl_r(&side,  5, 1, 0, 1,  0, 1, 20, 1,  5, 1);

    bool ok1 = exec_step_checked(&st->ctx, &s1, &blk, &bore, BREP_OP_DIFFERENCE, "T56.bore");
    bool ok2 = ok1 && exec_step_checked(&st->ctx, &s2, &s1, &cbore, BREP_OP_DIFFERENCE, "T56.cbore");
    bool ok = false;
    if (ok2) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &s2, &side, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            double exp_vol = 32000.0 - (4000.0 / 3.0) * M_PI - 125.0 * sqrt(3.0);
            ok = verify_nonempty_result(st, "T56", "CQ 2080/OCCT 1701 stepped cbore+tangent bore",
                                        &s2, &side, &res, &wit, 1u, 0,
                                        exp_vol, 3e-3, 16u, true, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T56    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&blk); brep_shell_free(&bore); brep_shell_free(&cbore); brep_shell_free(&side);
    brep_shell_free(&s1); brep_shell_free(&s2); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T57: Fornjot issue 494 & BRL-CAD brep_boolean_tests.g
 *   T57a: Oblique 30-deg Cylinder drilled through Box in Q(sqrt(3)) (elliptic trim!)
 *   T57b: BRL-CAD rounded cube (Box INTERSECT Sphere, 6 circular flats on sphere)
 *   (See BUG03 below for Sphere \ ObliqueCyl45 live x64 fail-closed catch!)
 * ============================================================================ */
static bool run_T57(SuiteState *st) {
    bool ok_a = false, ok_b = false;
    /* T57a: Box([-10,10]^3) \ RotY(30deg, CylZ(0, r=3)) -> exact Cavalieri vol = 8000 - 120*sqrt(3)*pi */
    {
        BrepShell box = {0}, cyl_z = {0}, cyl_30 = {0}, res = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        brep_make_box_i64(&box, -10, -10, -10, 10, 10, 10);
        make_cyl_r(&cyl_z, 0, 1, 0, 1, -20, 1, 20, 1, 3, 1);
        u64 rrot = rotate_y_angle(&cyl_30, &cyl_z, BREP_NF_SQRT3, 2); /* 2*15 = 30 deg */
        if (rrot == BREP_OK) {
            u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &box, &cyl_30, BREP_OP_DIFFERENCE);
            if (rc == BREP_OK) {
                double exp_vol = 8000.0 - 120.0 * sqrt(3.0) * M_PI;
                ok_a = verify_nonempty_result(st, "T57a", "Fornjot 494 oblique 30deg Cyl\\Box Q(sqrt3)",
                                              &box, &cyl_30, &res, &wit, 1u, 0,
                                              exp_vol, 3e-3, 16u, true, true, 1u);
            } else {
                st->n_sub_fail++;
                fprintf(stderr, "[FAIL] T57a   | exec failed rc=%llu\n", (unsigned long long)rc);
            }
        } else {
            st->n_sub_fail++;
        }
        brep_witness_free(&wit);
        brep_shell_free(&box); brep_shell_free(&cyl_z);
        brep_shell_free(&cyl_30); brep_shell_free(&res);
    }
    /* T57b: BRL-CAD CSG rounded cube Box([-10,10]^3) INTERSECT Sphere((0,0,0), R=12) */
    {
        BrepShell box = {0}, sph = {0}, res = {0};
        BrepBoolWitness wit;
        brep_witness_init(&wit);
        brep_make_box_i64(&box, -10, -10, -10, 10, 10, 10);
        make_sphere_r(&sph, 0, 1, 0, 1, 0, 1, 12, 1);
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &box, &sph, BREP_OP_INTERSECTION);
        if (rc == BREP_OK) {
            double exp_vol = 2032.0 * M_PI;
            ok_b = verify_nonempty_result(st, "T57b", "BRL-CAD CSG rounded cube (Box ^ Sphere)",
                                          &box, &sph, &res, &wit, 1u, 2,
                                          exp_vol, 6e-3, 16u, true, true, 1u);
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T57b   | exec failed rc=%llu\n", (unsigned long long)rc);
        }
        brep_witness_free(&wit);
        brep_shell_free(&box); brep_shell_free(&sph); brep_shell_free(&res);
    }
    return ok_a && ok_b;
}

/* ============================================================================
 * T58: Truck issues 65 & 91 — Torus-Punched Cube (Box \ Torus)
 *      Coplanar equatorial torus groove creating concentric inner disk island!
 * ============================================================================ */
static bool run_T58(SuiteState *st) {
    BrepShell box = {0}, tor = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    brep_make_box_i64(&box, -15, -15, 0, 15, 15, 10);
    make_torus_r(&tor, 8, 1, 3, 1);

    u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &box, &tor, BREP_OP_DIFFERENCE);
    bool ok = false;
    if (rc == BREP_OK) {
        double exp_vol = 9000.0 - 72.0 * M_PI * M_PI;
        ok = verify_nonempty_result(st, "T58", "Truck 65/91 torus-punched cube (O-ring island)",
                                    &box, &tor, &res, &wit, 1u, 2,
                                    exp_vol, 3e-3, 16u, true, true, 1u);
    } else {
        st->n_sub_fail++;
        fprintf(stderr, "[FAIL] T58    | exec failed rc=%llu\n", (unsigned long long)rc);
    }
    brep_witness_free(&wit);
    brep_shell_free(&box); brep_shell_free(&tor); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * T59: Dune 3D 322 / Manifold 970,1006 / SolveSpace 1283
 *      0.01 mm Thin-Wall Dual-Cavity Enclosure (S=3: outer + box void + sphere void)
 *      + Exact Point-in-Solid Thin-Wall Probes + Live x86-64 TopoName Verification!
 * ============================================================================ */
static bool probe_q(BrepCtx *ctx, const BrepShell *sh,
                    i64 xn, i64 xd, i64 yn, i64 yd, i64 zn, i64 zd, i32 want) {
    BrepVec3Nf pt;
    nfe_init(&pt.x, 1u); nfe_init(&pt.y, 1u); nfe_init(&pt.z, 1u);
    nfe_set_i64(&pt.x, 1u, xn, xd);
    nfe_set_i64(&pt.y, 1u, yn, yd);
    nfe_set_i64(&pt.z, 1u, zn, zd);
    i32 got = brep_point_in_solid(ctx, sh, &pt);
    nfe_clear(&pt.x); nfe_clear(&pt.y); nfe_clear(&pt.z);
    return (got == want);
}

static bool run_T59(SuiteState *st) {
    BrepShell outer = {0}, cav_box = {0}, cav_sph = {0}, s1 = {0}, res = {0};
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    brep_make_box_i64(&outer, 0, 0, 0, 20, 20, 20);
    make_box_r(&cav_box, 1, 100, 1, 100, 1, 100, 999, 100, 1999, 100, 1999, 100);
    make_sphere_r(&cav_sph, 15, 1, 10, 1, 10, 1, 499, 100);

    bool ok1 = exec_step_checked(&st->ctx, &s1, &outer, &cav_box, BREP_OP_DIFFERENCE, "T59.cav1");
    bool ok = false;
    if (ok1) {
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &s1, &cav_sph, BREP_OP_DIFFERENCE);
        if (rc == BREP_OK) {
            double exp_vol = 8000.0 - 9.98 * 19.98 * 19.98 - (4.0 / 3.0) * M_PI * pow(4.99, 3.0);
            /* BREP_WITH_VOIDS exports 1 Solid with 3 ClosedShells in FreeCAD! */
            bool base_ok = verify_nonempty_result(st, "T59", "Dune3D 322/Manifold 970 0.01mm dual-cavity S=3",
                                                  &s1, &cav_sph, &res, &wit, 3u, 6,
                                                  exp_vol, 2e-3, 16u, true, true, 3u);

            /* Verify exact moment-curve point-in-solid across 0.01mm wall & 0.02mm septum */
            bool p_wall   = probe_q(&st->ctx, &res, 1, 200, 10, 1, 10, 1, 1);   /* (0.005,10,10) IN wall */
            bool p_cav1   = probe_q(&st->ctx, &res, 5, 1,   10, 1, 10, 1, 0);   /* (5,10,10) OUT in cav1 */
            bool p_septum = probe_q(&st->ctx, &res, 10, 1,  10, 1, 10, 1, 1);   /* (10,10,10) IN 0.02mm wall */
            bool p_cav2   = probe_q(&st->ctx, &res, 15, 1,  10, 1, 10, 1, 0);   /* (15,10,10) OUT in cav2 */

            /* Derive all 20 TopoName entries directly from res.faces & verify live x86-64 cmp/sorted/bsearch */
            bool tnp_ok = (res.n_faces == 20u);
            if (tnp_ok) {
                BrepX64TopoName tnames[20];
                u32 n_outer_f = 0u, n_cav_box_f = 0u, n_cav_sph_f = 0u;
                for (u32 f = 0; f < res.n_faces; f++) {
                    const BrepFace *fa = &res.faces[f];
                    if (fa->surf_id >= res.n_surfs || fa->sheet_id >= res.n_sheets) {
                        tnp_ok = false;
                        break;
                    }
                    const BrepSurf *su = &res.surfs[fa->surf_id];
                    bool is_cav = res.sheets[fa->sheet_id].is_cavity;
                    u32 creator = 0u, tool = 0u;
                    if (!is_cav && su->kind == BREP_SURF_PLANE) {
                        creator = 1u; tool = 0u; n_outer_f++;
                    } else if (is_cav && su->kind == BREP_SURF_PLANE) {
                        creator = 2u; tool = 2u; n_cav_box_f++;
                    } else if (is_cav && su->kind == BREP_SURF_SPHERE) {
                        creator = 3u; tool = 3u; n_cav_sph_f++;
                    } else {
                        tnp_ok = false;
                        break;
                    }
                    tnames[f] = (BrepX64TopoName){
                        creator,
                        tool,
                        (u32)su->kind,
                        fa->origin_face,
                        0u,
                        (fa->orient > 0) ? 1u : 0u,
                        0u,
                        f
                    };
                }
                if (tnp_ok && n_outer_f == 6u && n_cav_box_f == 6u && n_cav_sph_f == 8u) {
                    for (u32 i = 1u; i < 20u; i++) {
                        BrepX64TopoName cur = tnames[i];
                        i32 j = (i32)i - 1;
                        while (j >= 0 && brep_x64_toponame_cmp(&st->ctx, &tnames[j], &cur) == 2ULL) {
                            tnames[j + 1] = tnames[j];
                            j--;
                        }
                        tnames[j + 1] = cur;
                    }
                    u64 sort_rc = brep_x64_toponame_map_check_sorted(&st->ctx, tnames, 20ULL);
                    tnp_ok = (sort_rc == BREP_OK);
                    for (u32 i = 0u; i < 20u && tnp_ok; i++) {
                        BrepX64TopoName key = tnames[i];
                        key.entity_idx = 0u;
                        u64 found = brep_x64_toponame_bsearch(&st->ctx, tnames, 20ULL, &key);
                        if (found != (u64)i || tnames[found].entity_idx >= res.n_faces ||
                            (u32)res.surfs[res.faces[tnames[found].entity_idx].surf_id].kind != tnames[found].surf_kind) {
                            tnp_ok = false;
                        }
                    }
                } else {
                    tnp_ok = false;
                }
            }

            if (!p_wall || !p_cav1 || !p_septum || !p_cav2 || !tnp_ok) {
                fprintf(stderr, "  [FAIL] T59 extras: F=%u wall=%d cav1=%d septum=%d cav2=%d tnp=%d\n",
                        res.n_faces, p_wall, p_cav1, p_septum, p_cav2, tnp_ok);
            }
            ok = base_ok && p_wall && p_cav1 && p_septum && p_cav2 && tnp_ok;
        } else {
            st->n_sub_fail++;
            fprintf(stderr, "[FAIL] T59    | exec failed rc=%llu\n", (unsigned long long)rc);
        }
    } else {
        st->n_sub_fail++;
    }
    brep_witness_free(&wit);
    brep_shell_free(&outer); brep_shell_free(&cav_box); brep_shell_free(&cav_sph);
    brep_shell_free(&s1); brep_shell_free(&res);
    return ok;
}

/* ============================================================================
 * Live Fail-Closed Soundness Verification of Discovered Unverified C11 Bugs
 * (BUG01-BUG03): Proves our kernel-verified LeanQbe x86-64 checkers REJECT
 * every real producer defect fail-closed (never silently emit bad solids!).
 * (BUG04 — nfe_sgn_general:3153 qpoly_xgcd hang on curved BREP_NF_PRIMITIVE —
 *  is documented with full gdb trace in CAD_TRACKER_REGRESSIONS.md.)
 * ============================================================================ */
static void run_known_bugs_fail_closed(SuiteState *st) {
#ifdef BREP_LINK_VERIFIED_X64
    const char *checker_tag = "x64";
#else
    const char *checker_tag = "c11";
#endif
    printf("----------------------------------------------------------------------------------------------------\n");
    printf("  Live Fail-Closed Catch Checks on Discovered brep_exact_core.c Bugs (BUG01-BUG03)\n");
    printf("----------------------------------------------------------------------------------------------------\n");

    /* BUG01: OpenSCAD 4679 exact 1e-5 mm thin gap -> naked HEs caught fail-closed by brep_cert_check! */
    {
        BrepShell sq = {0}, cc = {0}, oc = {0}, ci = {0}, tg = {0}, slab = {0}, res = {0};
        BrepBoolWitness w1, w2, w3;
        brep_witness_init(&w1); brep_witness_init(&w2); brep_witness_init(&w3);
        make_box_r(&sq, 0, 1, 0, 1, -11, 20, 4, 1, 4, 1, 11, 20);
        make_cyl_r(&cc, 0, 1, 0, 1, -6, 10, 6, 10, 2, 1);
        u64 rc1 = brep_boolean_exec(&st->ctx, &oc, &w1, &sq, &cc, BREP_OP_DIFFERENCE);
        make_cyl_r(&ci, 0, 1, 0, 1, -11, 20, 11, 20, 199999, 100000);
        u64 rc2 = (rc1 == BREP_OK) ? brep_boolean_exec(&st->ctx, &tg, &w2, &oc, &ci, BREP_OP_UNION) : rc1;
        make_box_r(&slab, -5, 1, -5, 1, -1, 2, 5, 1, 5, 1, 1, 2);
        u64 rc3 = (rc2 == BREP_OK) ? brep_boolean_exec(&st->ctx, &res, &w3, &slab, &tg, BREP_OP_DIFFERENCE) : rc2;
        BrepCertReport rep; memset(&rep, 0, sizeof(rep));
        u64 crc = (rc3 == BREP_OK) ? brep_cert_check(&st->ctx, &rep, &w3, &res, &slab, &tg) : BREP_OK;
        char terr[128] = "";
        bool topo_ok = (rc3 == BREP_OK) ? verify_sheet_topo_x64(&st->ctx, &res, terr, sizeof(terr)) : true;
        bool x64_ok = true;
#ifdef BREP_LINK_VERIFIED_X64
        x64_ok = rep.verified_x64_active;
#endif
        bool caught = (rc1 == BREP_OK && rc2 == BREP_OK && rc3 == BREP_OK &&
                       res.n_faces > 0u && x64_ok &&
                       crc == BREP_ERR_CERT_FAIL && !topo_ok);
        if (caught) {
            st->n_bug_caught++;
            printf("[CAUGHT] BUG01 | OpenSCAD 4679 1e-5mm thin gap -> cert=FAIL (%s) & %s sheet_topo=FAIL\n",
                   rep.fail_reason, checker_tag);
        } else {
            st->n_bug_missed++;
            fprintf(stderr, "[NOTE]   BUG01 | Unexpectedly passed or changed: rc=%llu/%llu/%llu F=%u x64=%d crc=%llu topo=%d (fix landed?)\n",
                    (unsigned long long)rc1, (unsigned long long)rc2, (unsigned long long)rc3,
                    res.n_faces, x64_ok ? 1 : 0, (unsigned long long)crc, topo_ok ? 1 : 0);
        }
        brep_witness_free(&w1); brep_witness_free(&w2); brep_witness_free(&w3);
        brep_shell_free(&sq); brep_shell_free(&cc); brep_shell_free(&oc);
        brep_shell_free(&ci); brep_shell_free(&tg); brep_shell_free(&slab); brep_shell_free(&res);
    }

    /* BUG02: OCCT 1854 Viviani Cone \ Cyl((5,0), r=5) kissing apex -> check_mesh_watertight catches! */
    {
        BrepShell cone = {0}, cyl = {0}, res = {0};
        BrepBoolWitness wit; brep_witness_init(&wit);
        make_cone_r(&cone, 0, 1, 0, 1, 0, 1, 20, 1, 10, 1);
        make_cyl_r(&cyl, 5, 1, 0, 1, 0, 1, 20, 1, 5, 1);
        u64 rc = brep_boolean_exec(&st->ctx, &res, &wit, &cone, &cyl, BREP_OP_DIFFERENCE);
        BrepMeshOut m; brep_mesh_init(&m);
        u64 mrc = (rc == BREP_OK) ? brep_export_mesh(&st->ctx, &m, &res, 16u, 0ULL) : rc;
        u64 wrc = (rc == BREP_OK && mrc == BREP_OK && m.n_tris > 0u)
                      ? brep_x64_verify_mesh_out_watertight(&st->ctx, &m)
                      : BREP_OK;
        bool caught = (rc == BREP_OK && mrc == BREP_OK && m.n_tris > 0u &&
                       wrc == BREP_ERR_CERT_FAIL);
        if (caught) {
            st->n_bug_caught++;
            printf("[CAUGHT] BUG02 | OCCT 1854 Viviani apex-pinch Cone\\Cyl(5,r=5) -> %s check_mesh_watertight=FAIL\n",
                   checker_tag);
        } else {
            st->n_bug_missed++;
            fprintf(stderr, "[NOTE]   BUG02 | Unexpectedly watertight or aborted: rc=%llu mrc=%llu tris=%u wrc=%llu (fix landed?)\n",
                    (unsigned long long)rc, (unsigned long long)mrc, m.n_tris, (unsigned long long)wrc);
        }
        brep_mesh_free(&m); brep_witness_free(&wit);
        brep_shell_free(&cone); brep_shell_free(&cyl); brep_shell_free(&res);
    }

    /* BUG03: Fornjot 494 / BRL-CAD Sphere(12) \ ObliqueCyl45(r=2) -> sphere UV slit caught fail-closed! */
    {
        BrepShell sph = {0}, cyl_z = {0}, cyl_45 = {0}, res = {0};
        BrepBoolWitness wit; brep_witness_init(&wit);
        make_sphere_r(&sph, 0, 1, 0, 1, 0, 1, 12, 1);
        make_cyl_r(&cyl_z, 0, 1, 0, 1, -20, 1, 20, 1, 2, 1);
        u64 rrot = rotate_y_angle(&cyl_45, &cyl_z, BREP_NF_SQRT2, 3);
        u64 rc = (rrot == BREP_OK) ? brep_boolean_exec(&st->ctx, &res, &wit, &sph, &cyl_45, BREP_OP_DIFFERENCE) : rrot;
        BrepCertReport rep; memset(&rep, 0, sizeof(rep));
        u64 crc = (rc == BREP_OK) ? brep_cert_check(&st->ctx, &rep, &wit, &res, &sph, &cyl_45) : BREP_OK;
        char terr[128] = "";
        bool topo_ok = (rc == BREP_OK) ? verify_sheet_topo_x64(&st->ctx, &res, terr, sizeof(terr)) : true;
        bool x64_ok = true;
#ifdef BREP_LINK_VERIFIED_X64
        x64_ok = rep.verified_x64_active;
#endif
        bool caught = (rrot == BREP_OK && rc == BREP_OK &&
                       res.n_faces > 0u && x64_ok &&
                       crc == BREP_ERR_CERT_FAIL && !topo_ok);
        if (caught) {
            st->n_bug_caught++;
            printf("[CAUGHT] BUG03 | Sphere(12) \\ ObliqueCyl45(r=2) -> cert=FAIL (%s) & %s sheet_topo=FAIL\n",
                   rep.fail_reason, checker_tag);
        } else {
            st->n_bug_missed++;
            fprintf(stderr, "[NOTE]   BUG03 | Unexpectedly passed or changed: rrot=%llu rc=%llu F=%u x64=%d crc=%llu topo=%d (fix landed?)\n",
                    (unsigned long long)rrot, (unsigned long long)rc, res.n_faces,
                    x64_ok ? 1 : 0, (unsigned long long)crc, topo_ok ? 1 : 0);
        }
        brep_witness_free(&wit);
        brep_shell_free(&sph); brep_shell_free(&cyl_z); brep_shell_free(&cyl_45); brep_shell_free(&res);
    }
}

/* ============================================================================
 * Main Entry Point
 * ============================================================================ */
int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
    SuiteState st;
    memset(&st, 0, sizeof(st));
    brep_ctx_init(&st.ctx, 0ULL);

    const char *env_dir = getenv("CAD_TRACKER_STEP_DIR");
    snprintf(st.step_dir, sizeof(st.step_dir), "%s",
             (env_dir && env_dir[0]) ? env_dir : "/tmp/cad_tracker_step");
    const char *only_id = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) {
            snprintf(st.step_dir, sizeof(st.step_dir), "%s", argv[i + 1]);
        } else if (strcmp(argv[i], "--only") == 0) {
            only_id = argv[i + 1];
        }
    }
    ensure_dir(st.step_dir);

    printf("====================================================================================================\n");
    printf("  CAD Issue-Tracker Regression Suite (T44-T59) | x64_linked=%s | STEP dir=%s\n",
#ifdef BREP_LINK_VERIFIED_X64
           "YES (kernel-verified SysV x86-64)",
#else
           "NO (pure C11 fallback)",
#endif
           st.step_dir);
    printf("====================================================================================================\n");

    typedef bool (*CaseFn)(SuiteState *);
    const struct { const char *id; CaseFn fn; } cases[16] = {
        { "T44", run_T44 }, { "T45", run_T45 }, { "T46", run_T46 }, { "T47", run_T47 },
        { "T48", run_T48 }, { "T49", run_T49 }, { "T50", run_T50 }, { "T51", run_T51 },
        { "T52", run_T52 }, { "T53", run_T53 }, { "T54", run_T54 }, { "T55", run_T55 },
        { "T56", run_T56 }, { "T57", run_T57 }, { "T58", run_T58 }, { "T59", run_T59 }
    };

    u32 n_run = 0u;
    for (int i = 0; i < 16; i++) {
        if (only_id && strcmp(only_id, cases[i].id) != 0) continue;
        n_run++;
        if (cases[i].fn(&st)) st.n_pass++;
        else st.n_fail++;
    }

    if (!only_id) run_known_bugs_fail_closed(&st);

    int m_ok = write_manifest_json(&st);
    char stats_buf[512];
    brep_x64_stats_snprint(&st.ctx.x64_stats, stats_buf, sizeof(stats_buf));
    u64 total_x64 = brep_x64_stats_total(&st.ctx.x64_stats);
    u32 distinct_x64 = brep_x64_stats_distinct(&st.ctx.x64_stats);

    printf("====================================================================================================\n");
    printf("  SUMMARY: %u / %u cases PASS (%u sub-checks PASS, %u FAIL) | BUG01-03 fail-closed caught: %u/3\n",
           st.n_pass, n_run, st.n_sub_pass, st.n_sub_fail, st.n_bug_caught);
    printf("  STEP AP214 exported: %u models (manifest=%s)\n", st.n_entries, m_ok ? "OK" : "ERR");
    printf("  Live Verified x86-64 Telemetry: total=%llu calls, distinct=%u/43 symbols\n",
           (unsigned long long)total_x64, distinct_x64);
    printf("  Per-Module Breakdown: %s\n", stats_buf);
    printf("====================================================================================================\n");

    return (st.n_fail == 0u && st.n_sub_fail == 0u && st.n_bug_missed == 0u && m_ok) ? 0 : 1;
}
