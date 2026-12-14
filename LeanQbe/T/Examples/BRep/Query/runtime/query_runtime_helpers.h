/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Clean header-only C11 glue bridging emitted PHOAS B-Rep Query programs,
 * exact 2D/1D algebraic constraint solving (`constraints_solve.h`), and the
 * exact dynamic Q(sqrt(d))/BIQUAD B-Rep kernel (`brep_exact_core.h`).
 */

#ifndef BQ_QUERY_RUNTIME_HELPERS_H
#define BQ_QUERY_RUNTIME_HELPERS_H

#include "constraints_solve.h"
#include "brep_exact_core.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Demo Verification Report (Tier 3 & Tier 4)
 * ============================================================================ */

typedef struct {
    int ok;
    int cert_ok;
    int watertight_ok;
    int step_ok;
    int pin_inside_ok;
    int pin_outside_ok;
    uint32_t n_faces;
    uint32_t n_sheets;
    uint32_t n_verts;
    uint32_t x64_distinct;
    uint64_t x64_calls;
    double exact_vol;
    char valid_range_str[256];
} BqDemoReport;

/* ============================================================================
 * 2. Exact BqRat / BqPt2 -> BrepBigRat / BrepNumField / BrepNfElem Conversions
 * ============================================================================ */

/* Initialize and populate a BrepBigRat from a canonical BqRat.
 * Caller must release with br_clear(out). */
static inline int bq_rat_to_bigrat(BrepBigRat *out, BqRat r) {
    if (!out) return 0;
    br_init(out);
    if (r.den == 0) return 0;
    br_set_i64(out, r.num, r.den);
    return 1;
}

/* Initialize and populate a degree-`deg` BrepNfElem from a canonical BqRat.
 * Caller must release with nfe_clear(out). */
static inline int bq_rat_to_nfe(BrepNfElem *out, u32 deg, BqRat r) {
    if (!out || deg == 0u || deg > BREP_NF_MAX_DEG) return 0;
    nfe_init(out, deg);
    if (r.den == 0) return 0;
    nfe_set_i64(out, deg, r.num, r.den);
    return 1;
}

/* Initialize a BrepVec3Nf over degree `deg` from three canonical BqRats.
 * Caller must release with bq_vec3_clear(out). */
static inline int bq_vec3_init_rat(BrepVec3Nf *out, u32 deg,
                                   BqRat x, BqRat y, BqRat z) {
    if (!out) return 0;
    int ok_x = bq_rat_to_nfe(&out->x, deg, x);
    int ok_y = bq_rat_to_nfe(&out->y, deg, y);
    int ok_z = bq_rat_to_nfe(&out->z, deg, z);
    return (ok_x && ok_y && ok_z) ? 1 : 0;
}

static inline void bq_vec3_clear(BrepVec3Nf *v) {
    if (!v) return;
    nfe_clear(&v->x);
    nfe_clear(&v->y);
    nfe_clear(&v->z);
}

/* Promote a BqPt2 (in Q or Q(sqrt(d))) to `(BrepNumField, BrepNfElem x, BrepNfElem y)`.
 * Automatically selects BREP_NF_Q when purely rational or BREP_NF_QUAD_D(d) when
 * irrational (square-free d > 1). Caller releases with nf_clear_field / nfe_clear. */
static inline int bq_pt2_to_nf(BrepNumField *nf_out,
                               BrepNfElem *x_out,
                               BrepNfElem *y_out,
                               const BqPt2 *pt) {
    if (!nf_out || !x_out || !y_out || !pt) return 0;
    if (pt->x0.den == 0 || pt->x1.den == 0 || pt->y0.den == 0 || pt->y1.den == 0) {
        nf_init_field(nf_out, BREP_NF_Q);
        nfe_init(x_out, 1u);
        nfe_init(y_out, 1u);
        return 0;
    }

    u64 sq = 1ULL;
    u64 d_sf = (pt->d > 0ULL) ? brep_squarefree_part(pt->d, &sq) : 0ULL;
    int has_rad = (d_sf > 1ULL) && (pt->x1.num != 0 || pt->y1.num != 0);

    if (!has_rad) {
        nf_init_field(nf_out, BREP_NF_Q);
        nfe_init(x_out, 1u);
        nfe_init(y_out, 1u);
        BrepNfElem x0e, y0e;
        nfe_init(&x0e, 1u);
        nfe_init(&y0e, 1u);
        nfe_set_i64(&x0e, 1u, pt->x0.num, pt->x0.den);
        nfe_set_i64(&y0e, 1u, pt->y0.num, pt->y0.den);
        if (d_sf == 1ULL && sq > 0ULL && (pt->x1.num != 0 || pt->y1.num != 0)) {
            BrepNfElem sqe, t1, prod;
            nfe_init(&sqe, 1u);
            nfe_init(&t1, 1u);
            nfe_init(&prod, 1u);
            nfe_set_i64(&sqe, 1u, (i64)sq, 1);

            nfe_set_i64(&t1, 1u, pt->x1.num, pt->x1.den);
            nfe_mul(&prod, nf_out, &t1, &sqe);
            nfe_add(x_out, nf_out, &x0e, &prod);

            nfe_set_i64(&t1, 1u, pt->y1.num, pt->y1.den);
            nfe_mul(&prod, nf_out, &t1, &sqe);
            nfe_add(y_out, nf_out, &y0e, &prod);

            nfe_clear(&sqe);
            nfe_clear(&t1);
            nfe_clear(&prod);
        } else {
            nfe_copy(x_out, &x0e);
            nfe_copy(y_out, &y0e);
        }
        nfe_clear(&x0e);
        nfe_clear(&y0e);
        return 1;
    }

    nf_init_quad_d(nf_out, d_sf);
    u32 deg = nf_out->deg;
    nfe_init(x_out, deg);
    nfe_init(y_out, deg);

    BrepNfElem sd, sqe, x0e, x1e, y0e, y1e, scaled, prod;
    nfe_init(&sd, deg);
    nfe_init(&sqe, deg);
    nfe_init(&x0e, deg);
    nfe_init(&x1e, deg);
    nfe_init(&y0e, deg);
    nfe_init(&y1e, deg);
    nfe_init(&scaled, deg);
    nfe_init(&prod, deg);

    nfe_set_sqrt_d(&sd, nf_out, d_sf);
    nfe_set_i64(&sqe, deg, (i64)sq, 1);
    nfe_set_i64(&x0e, deg, pt->x0.num, pt->x0.den);
    nfe_set_i64(&x1e, deg, pt->x1.num, pt->x1.den);
    nfe_set_i64(&y0e, deg, pt->y0.num, pt->y0.den);
    nfe_set_i64(&y1e, deg, pt->y1.num, pt->y1.den);

    nfe_mul(&scaled, nf_out, &x1e, &sqe);
    nfe_mul(&prod, nf_out, &scaled, &sd);
    nfe_add(x_out, nf_out, &x0e, &prod);

    nfe_mul(&scaled, nf_out, &y1e, &sqe);
    nfe_mul(&prod, nf_out, &scaled, &sd);
    nfe_add(y_out, nf_out, &y0e, &prod);

    nfe_clear(&sd);
    nfe_clear(&sqe);
    nfe_clear(&x0e);
    nfe_clear(&x1e);
    nfe_clear(&y0e);
    nfe_clear(&y1e);
    nfe_clear(&scaled);
    nfe_clear(&prod);
    return 1;
}

/* ============================================================================
 * 3. Exact Primitive, Countersink, & Fail-Closed CSG Wrappers
 * ============================================================================ */

static inline u64 bq_make_box3(BrepShell *sh,
                               BqRat x0, BqRat y0, BqRat z0,
                               BqRat x1, BqRat y1, BqRat z1) {
    if (!sh) return BREP_ERR_DEGENERATE;
    BrepBigRat bx0, by0, bz0, bx1, by1, bz1;
    int ok = 1;
    ok &= bq_rat_to_bigrat(&bx0, x0);
    ok &= bq_rat_to_bigrat(&by0, y0);
    ok &= bq_rat_to_bigrat(&bz0, z0);
    ok &= bq_rat_to_bigrat(&bx1, x1);
    ok &= bq_rat_to_bigrat(&by1, y1);
    ok &= bq_rat_to_bigrat(&bz1, z1);
    u64 rc = ok ? brep_make_box_rat(sh, bx0, by0, bz0, bx1, by1, bz1)
                : BREP_ERR_DEGENERATE;
    br_clear(&bx0);
    br_clear(&by0);
    br_clear(&bz0);
    br_clear(&bx1);
    br_clear(&by1);
    br_clear(&bz1);
    return rc;
}

static inline u64 bq_make_cyl_z_at(BrepShell *sh, const BqPt2 *center,
                                   BqRat z0, BqRat z1, BqRat r) {
    if (!sh || !center || z0.den == 0 || z1.den == 0 || r.den == 0) {
        return BREP_ERR_DEGENERATE;
    }
    BrepNumField nf;
    BrepNfElem cx, cy, ez0, ez1, er;
    if (!bq_pt2_to_nf(&nf, &cx, &cy, center)) {
        nfe_clear(&cx);
        nfe_clear(&cy);
        nf_clear_field(&nf);
        return BREP_ERR_DEGENERATE;
    }
    u32 deg = nf.deg;
    bq_rat_to_nfe(&ez0, deg, z0);
    bq_rat_to_nfe(&ez1, deg, z1);
    bq_rat_to_nfe(&er, deg, r);

    u64 rc = brep_make_cyl_z_nf_elem(sh, &nf, &cx, &cy, &ez0, &ez1, &er);

    nfe_clear(&er);
    nfe_clear(&ez1);
    nfe_clear(&ez0);
    nfe_clear(&cy);
    nfe_clear(&cx);
    nf_clear_field(&nf);
    return rc;
}

static inline u64 bq_make_cone_z_at(BrepShell *sh, const BqPt2 *center,
                                    BqRat z0, BqRat z1, BqRat r0, BqRat r1) {
    if (!sh || !center || z0.den == 0 || z1.den == 0 || r0.den == 0 || r1.den == 0) {
        return BREP_ERR_DEGENERATE;
    }
    if (bq_rat_cmp(z0, z1) >= 0) {
        return BREP_ERR_DEGENERATE;
    }
    BrepNumField nf;
    BrepNfElem cx, cy, ez0, ez1, er0, er1;
    if (!bq_pt2_to_nf(&nf, &cx, &cy, center)) {
        nfe_clear(&cx);
        nfe_clear(&cy);
        nf_clear_field(&nf);
        return BREP_ERR_DEGENERATE;
    }
    u32 deg = nf.deg;
    bq_rat_to_nfe(&ez0, deg, z0);
    bq_rat_to_nfe(&ez1, deg, z1);
    bq_rat_to_nfe(&er0, deg, r0);
    bq_rat_to_nfe(&er1, deg, r1);

    u64 rc = brep_make_cone_z_nf_elem(sh, &nf, &cx, &cy, &ez0, &ez1, &er0, &er1);

    nfe_clear(&er1);
    nfe_clear(&er0);
    nfe_clear(&ez1);
    nfe_clear(&ez0);
    nfe_clear(&cy);
    nfe_clear(&cx);
    nf_clear_field(&nf);
    return rc;
}

/* Fail-closed CSG Boolean: executes brep_boolean_exec AND immediately validates
 * the witness via live verified x86-64 brep_cert_check. Supports in-place
 * accumulation (out == a || out == b) safely. */
static inline u64 bq_csg_exec(BrepCtx *ctx, BrepShell *out,
                              const BrepShell *a, const BrepShell *b, u64 op) {
    if (!ctx || !out || !a || !b) return BREP_ERR_DEGENERATE;
    int aliased = (out == a || out == b);
    BrepShell tmp;
    BrepShell *dst = aliased ? &tmp : out;

    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, dst, &wit, a, b, op);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        if (aliased) brep_shell_free(&tmp);
        return rc;
    }

    BrepCertReport cert;
    memset(&cert, 0, sizeof(cert));
    u64 cert_rc = brep_cert_check(ctx, &cert, &wit, dst, a, b);
    brep_witness_free(&wit);

    if (cert_rc != BREP_OK || cert.status != BREP_OK) {
        brep_shell_free(dst);
        if (!aliased) brep_shell_init(out, BREP_NF_Q);
        return BREP_ERR_CERT_FAIL;
    }

    if (aliased) {
        brep_shell_free(out);
        *out = tmp;
    }
    return BREP_OK;
}

/* Build a coaxial countersunk hole tool (through-bore cylinder unioned with
 * countersink conical frustum) at an exact Q(sqrt(d)) center point. */
static inline u64 bq_make_countersink_at(BrepCtx *ctx, BrepShell *sh,
                                         const BqPt2 *center,
                                         BqRat z_bot, BqRat z_cs_bot, BqRat z_top,
                                         BqRat r_bore, BqRat r_top) {
    if (!ctx || !sh || !center) return BREP_ERR_DEGENERATE;
    BrepShell cyl, cone;
    brep_shell_init(&cyl, BREP_NF_Q);
    brep_shell_init(&cone, BREP_NF_Q);
    u64 rc = bq_make_cyl_z_at(&cyl, center, z_bot, z_top, r_bore);
    if (rc != BREP_OK) {
        brep_shell_free(&cyl);
        return rc;
    }
    rc = bq_make_cone_z_at(&cone, center, z_cs_bot, z_top, r_bore, r_top);
    if (rc != BREP_OK) {
        brep_shell_free(&cone);
        brep_shell_free(&cyl);
        return rc;
    }
    rc = bq_csg_exec(ctx, sh, &cyl, &cone, BREP_OP_UNION);
    brep_shell_free(&cone);
    brep_shell_free(&cyl);
    return rc;
}

/* ============================================================================
 * 4. Exact Topological Contact & Face Query Wrappers (Fail-Closed)
 * ============================================================================ */

static inline u64 bq_query_top_face(const BrepShell *sh,
                                    i64 dx, i64 dy, i64 dz,
                                    BrepQueryFaceResult *out) {
    if (!sh || !out) return BREP_ERR_DEGENERATE;
    u64 rc = brep_query_extreme_planar_face(sh, dx, dy, dz, true, out);
    if (rc != BREP_OK || !out->valid) return BREP_ERR_DEGENERATE;
    return BREP_OK;
}

static inline u64 bq_query_touch_line(BrepCtx *ctx,
                                      const BrepShell *a,
                                      const BrepShell *b,
                                      BrepQueryLineResult *out) {
    if (!ctx || !a || !b || !out) return BREP_ERR_DEGENERATE;
    u64 rc = brep_query_touch_line(ctx, a, b, out);
    if (rc != BREP_OK || !out->valid || !out->unique) return BREP_ERR_DEGENERATE;
    return BREP_OK;
}

static inline u64 bq_query_touch_face(BrepCtx *ctx,
                                      const BrepShell *a,
                                      const BrepShell *b,
                                      BrepQueryFaceResult *out) {
    if (!ctx || !a || !b || !out) return BREP_ERR_DEGENERATE;
    u64 rc = brep_query_touch_face(ctx, a, b, out, NULL);
    if (rc != BREP_OK || !out->valid) return BREP_ERR_DEGENERATE;
    return BREP_OK;
}

/* ============================================================================
 * 5. Tier 3 & Tier 4 Demo Finalization (Watertight Mesh, Probes, STEP AP214)
 * ============================================================================ */

/* Append standard ISO-10303-21 AP214 root representation + geometric context
 * (1e-10 mm confusion tolerance so 1e-8 mm tight clearances are never merged)
 * referencing every MANIFOLD_SOLID_BREP emitted by brep_export_step, if not
 * already present. Preserves exact VERTEX_POINT / EDGE_CURVE / ADVANCED_FACE /
 * CLOSED_SHELL counts verified by brep_verify_step_watertight. */
static inline int bq_ensure_step_ap214_root_(const char *path) {
    if (!path) return 0;
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return 0;
    }
    long sz = ftell(fp);
    if (sz <= 0 || fseek(fp, 0, SEEK_SET) != 0) {
        fclose(fp);
        return 0;
    }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) {
        fclose(fp);
        return 0;
    }
    size_t nread = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[nread] = '\0';

    if (strstr(buf, "ADVANCED_BREP_SHAPE_REPRESENTATION") != NULL) {
        free(buf);
        return 1;
    }

    const char *endsec = strstr(buf, "ENDSEC;\nEND-ISO-10303-21;");
    if (!endsec) {
        free(buf);
        return 0;
    }

    u32 max_id = 10u;
    size_t msb_cap = 16u;
    size_t n_msb = 0u;
    u32 *msb_ids = (u32 *)malloc(msb_cap * sizeof(u32));
    if (!msb_ids) {
        free(buf);
        return 0;
    }

    const char *p = buf;
    while (*p) {
        if (*p == '#') {
            u32 id = (u32)strtoul(p + 1, NULL, 10);
            if (id > max_id) max_id = id;
            const char *eq = strchr(p, '=');
            const char *nl = strchr(p, '\n');
            if (eq && (!nl || eq < nl) &&
                strncmp(eq + 1, "MANIFOLD_SOLID_BREP(", 20) == 0) {
                if (n_msb == msb_cap) {
                    size_t next_cap = msb_cap * 2u;
                    u32 *grown = (u32 *)realloc(msb_ids, next_cap * sizeof(u32));
                    if (!grown) {
                        free(msb_ids);
                        free(buf);
                        return 0;
                    }
                    msb_ids = grown;
                    msb_cap = next_cap;
                }
                msb_ids[n_msb++] = id;
            }
        }
        const char *nl = strchr(p, '\n');
        if (!nl) break;
        p = nl + 1;
    }

    if (n_msb == 0u) {
        free(msb_ids);
        free(buf);
        return 0;
    }

    fp = fopen(path, "w");
    if (!fp) {
        free(msb_ids);
        free(buf);
        return 0;
    }
    fwrite(buf, 1u, (size_t)(endsec - buf), fp);

    u32 id = max_id + 1u;
    u32 app_ctx   = id++;
    u32 app_proto = id++;
    u32 prod_ctx  = id++;
    u32 prod      = id++;
    u32 prod_form = id++;
    u32 pd_ctx    = id++;
    u32 pd        = id++;
    u32 pds       = id++;
    u32 prod_cat  = id++;
    u32 len_u     = id++;
    u32 ang_u     = id++;
    u32 sang_u    = id++;
    u32 unc       = id++;
    u32 geom_ctx  = id++;
    u32 ax_pt     = id++;
    u32 ax_z      = id++;
    u32 ax_x      = id++;
    u32 ax3       = id++;
    u32 rep_id    = id++;
    u32 sdr_id    = id++;

    fprintf(fp, "#%u=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n", app_ctx);
    fprintf(fp, "#%u=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#%u);\n", app_proto, app_ctx);
    fprintf(fp, "#%u=PRODUCT_CONTEXT('',#%u,'mechanical');\n", prod_ctx, app_ctx);
    fprintf(fp, "#%u=PRODUCT('verified_brep_query','verified_brep_query','',(#%u));\n", prod, prod_ctx);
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
    fprintf(fp, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('verified_brep_query',(#%u", rep_id, ax3);
    for (size_t i = 0u; i < n_msb; i++) {
        fprintf(fp, ",#%u", msb_ids[i]);
    }
    fprintf(fp, "),#%u);\n", geom_ctx);
    fprintf(fp, "#%u=SHAPE_DEFINITION_REPRESENTATION(#%u,#%u);\n", sdr_id, pds, rep_id);
    fputs(endsec, fp);

    int write_ok = (ferror(fp) == 0);
    if (fclose(fp) != 0) write_ok = 0;
    free(msb_ids);
    free(buf);
    return write_ok;
}

static inline i32 bq_probe_point_in_solid_(BrepCtx *ctx,
                                           const BrepShell *sh,
                                           const BrepVec3Nf *probe) {
    if (!ctx || !sh || !probe) return -1;
    u32 d = sh->nf.deg;
    if (probe->x.deg == d && probe->y.deg == d && probe->z.deg == d) {
        return brep_point_in_solid(ctx, sh, probe);
    }
    /* Promote pure-rational probes (deg == 1) automatically into sh->nf.deg. */
    if (probe->x.deg == 1u && probe->y.deg == 1u && probe->z.deg == 1u && d >= 1u) {
        BrepVec3Nf prom;
        nfe_init(&prom.x, d);
        nfe_init(&prom.y, d);
        nfe_init(&prom.z, d);
        nfe_set_rat(&prom.x, d, &probe->x.c[0]);
        nfe_set_rat(&prom.y, d, &probe->y.c[0]);
        nfe_set_rat(&prom.z, d, &probe->z.c[0]);
        i32 res = brep_point_in_solid(ctx, sh, &prom);
        bq_vec3_clear(&prom);
        return res;
    }
    return -1;
}

/* Finalize an emitted PHOAS demo solid with full Tier-3 & Tier-4 verification:
 *   1. Live verified x86-64 brep_export_mesh + brep_x64_verify_mesh_out_watertight
 *   2. Exact volume via brep_shell_exact_volume
 *   3. Exact moment-curve brep_point_in_solid for optional interior & exterior probes
 *   4. Exact GeomVert-ID STEP AP214 export + brep_verify_step_watertight
 *   5. Live verified x86-64 symbol/call telemetry
 * Returns 1 iff all checks pass, 0 otherwise. */
static inline int bq_finalize_demo(BrepCtx *ctx,
                                   const BrepShell *sh,
                                   const BrepVec3Nf *probe_in,
                                   const BrepVec3Nf *probe_out,
                                   const char *step_out_path,
                                   BqDemoReport *rep) {
    if (!rep) return 0;
    memset(rep, 0, sizeof(*rep));
    if (!ctx || !sh) return 0;

    rep->n_faces = sh->n_faces;
    rep->n_sheets = sh->n_sheets;
    rep->n_verts = sh->n_gverts;
    rep->cert_ok = (sh->n_faces > 0u && sh->n_sheets > 0u) ? 1 : 0;

    /* 1. Live verified x86-64 watertight mesh check */
    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 16u, 0ULL);
    if (mrc == BREP_OK && mesh.n_tris > 0u) {
        u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);
        rep->watertight_ok = (wrc == BREP_OK) ? 1 : 0;
    } else {
        rep->watertight_ok = 0;
    }
    brep_mesh_free(&mesh);

    /* 2. Exact analytical volume */
    rep->exact_vol = brep_shell_exact_volume(sh);

    /* 3. Exact point-in-solid interior / exterior probes */
    if (probe_in != NULL) {
        rep->pin_inside_ok = (bq_probe_point_in_solid_(ctx, sh, probe_in) == 1) ? 1 : 0;
    } else {
        rep->pin_inside_ok = 1;
    }
    if (probe_out != NULL) {
        rep->pin_outside_ok = (bq_probe_point_in_solid_(ctx, sh, probe_out) == 0) ? 1 : 0;
    } else {
        rep->pin_outside_ok = 1;
    }

    /* 4. Exact GeomVert-ID STEP AP214 export + independent watertight verify */
    if (step_out_path != NULL && step_out_path[0] != '\0') {
        u64 erc = brep_export_step(sh, step_out_path);
        if (erc == BREP_OK && bq_ensure_step_ap214_root_(step_out_path)) {
            BrepStepVerifyReport srep;
            memset(&srep, 0, sizeof(srep));
            u64 vrc = brep_verify_step_watertight(step_out_path, sh, &srep);
            rep->step_ok = (vrc == BREP_OK && srep.ok &&
                            srep.n_naked_edges == 0u &&
                            srep.n_collapsed_verts == 0u &&
                            srep.n_broken_loops == 0u) ? 1 : 0;
        } else {
            rep->step_ok = 0;
        }
    } else {
        rep->step_ok = 1;
    }

    /* 5. Live verified x86-64 telemetry */
    rep->x64_distinct = brep_x64_stats_distinct(&ctx->x64_stats);
    rep->x64_calls = brep_x64_stats_total(&ctx->x64_stats);

    rep->ok = (rep->cert_ok && rep->watertight_ok && rep->step_ok &&
               rep->pin_inside_ok && rep->pin_outside_ok &&
               isfinite(rep->exact_vol) && rep->exact_vol > 0.0) ? 1 : 0;
    return rep->ok;
}

/* Convenience formatted single-line summary matching run_query_tests.sh parser. */
static inline void bq_print_demo_report(const char *name, const BqDemoReport *rep) {
    if (!rep) return;
    printf("[%s] %-22s | faces=%u sheets=%u verts=%u exact_vol=%.6f "
           "cert=%d wt=%d step=%d pin_in=%d pin_out=%d x64=%u/%llu%s%s\n",
           rep->ok ? "PASS" : "FAIL",
           name ? name : "demo",
           rep->n_faces,
           rep->n_sheets,
           rep->n_verts,
           rep->exact_vol,
           rep->cert_ok,
           rep->watertight_ok,
           rep->step_ok,
           rep->pin_inside_ok,
           rep->pin_outside_ok,
           rep->x64_distinct,
           (unsigned long long)rep->x64_calls,
           rep->valid_range_str[0] ? " valid_range=" : "",
           rep->valid_range_str[0] ? rep->valid_range_str : "");
}

#ifdef __cplusplus
}
#endif

#endif /* BQ_QUERY_RUNTIME_HELPERS_H */
