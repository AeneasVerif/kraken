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

#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(BREP_NF_INLINE_DEG) || (BREP_NF_MAX_DEG > 4)
#define BQ_HAS_NF_PRIMITIVE 1
#else
#define BQ_HAS_NF_PRIMITIVE 0
#endif

#ifndef BQ_HAS_FLINT_SOLVE
#if (defined(BREP_QUERY_USE_FLINT_VR) || defined(BREP_QUERY_USE_FLINT_SOLVE))
#  if defined(__has_include)
#    if __has_include("flint_solve.h")
#      define BQ_HAS_FLINT_SOLVE 1
#    else
#      define BQ_HAS_FLINT_SOLVE 0
#    endif
#  else
#    define BQ_HAS_FLINT_SOLVE 1
#  endif
#else
#  define BQ_HAS_FLINT_SOLVE 0
#endif
#endif

#if BQ_HAS_FLINT_SOLVE
#include "flint_solve.h"
#endif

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

/* ============================================================================
 * 6. Uniform Algebraic Scalar Pool (`BqAlgPool`, `BqAlg`, `BqVecR`, v0.2)
 *    Arena-managed field & element handles (pointer-stable so BrepBigInt
 *    inline_limbs self-pointers NEVER invalidate on growth, zero leaks).
 * ============================================================================ */

#define BQ_ALG_INVALID_ID ((size_t)-1)
#define BQ_MAX_VEC_LEN    16u

static inline BrepBigRat *bq_nfe_at(BrepNfElem *e, u32 i) {
#if BQ_HAS_NF_PRIMITIVE
    return nfe_at(e, i);
#else
    return &e->c[i];
#endif
}

static inline const BrepBigRat *bq_nfe_at_c(const BrepNfElem *e, u32 i) {
#if BQ_HAS_NF_PRIMITIVE
    return nfe_at_c(e, i);
#else
    return &e->c[i];
#endif
}

typedef struct {
    size_t field_id;
    size_t elem_id;
} BqAlg;

typedef struct {
    BqAlg x;
    BqAlg y;
} BqPt2Alg;

typedef struct {
    BqAlg x;
    BqAlg y;
    BqAlg z;
} BqPt3Alg;

typedef struct {
    BqPt3Alg p0;
    BqPt3Alg p1;
} BqLineSegAlg;

typedef struct {
    BqPt3Alg origin;
    BqPt3Alg x_axis;
    BqPt3Alg z_axis;
} BqFrameAlg;

typedef struct {
    size_t len;
    BqAlg  items[BQ_MAX_VEC_LEN];
} BqVecR;

typedef struct {
    BrepNumField **fields;
    size_t         n_fields;
    size_t         cap_fields;
    BrepNfElem   **elems;
    size_t         n_elems;
    size_t         cap_elems;
    void         **owned_ptrs;
    size_t         n_owned;
    size_t         cap_owned;
} BqAlgPool;

static inline BqAlg bq_alg_invalid(void) {
    BqAlg a;
    a.field_id = BQ_ALG_INVALID_ID;
    a.elem_id = BQ_ALG_INVALID_ID;
    return a;
}

static inline int bq_alg_is_valid(BqAlg a) {
    return (a.field_id != BQ_ALG_INVALID_ID && a.elem_id != BQ_ALG_INVALID_ID) ? 1 : 0;
}

static inline BqVecR bq_vecr_empty(void) {
    BqVecR v;
    v.len = 0u;
    for (size_t i = 0u; i < BQ_MAX_VEC_LEN; i++) v.items[i] = bq_alg_invalid();
    return v;
}

static inline BqAlg bq_vecr_head(BqVecR v) {
    return (v.len > 0u) ? v.items[0] : bq_alg_invalid();
}

static inline BqVecR bq_vecr_tail(BqVecR v) {
    BqVecR out = bq_vecr_empty();
    if (v.len <= 1u) return out;
    out.len = v.len - 1u;
    for (size_t i = 0u; i < out.len; i++) out.items[i] = v.items[i + 1u];
    return out;
}

static inline BqVecR bq_vecr_cons(BqAlg head, BqVecR tail) {
    BqVecR out = bq_vecr_empty();
    if (tail.len >= BQ_MAX_VEC_LEN) return out;
    out.len = tail.len + 1u;
    out.items[0] = head;
    for (size_t i = 0u; i < tail.len; i++) out.items[i + 1u] = tail.items[i];
    return out;
}

static inline int bq_alg_pool_track(BqAlgPool *pool, void *ptr) {
    if (!pool || !ptr) return 0;
    if (pool->n_owned == pool->cap_owned) {
        size_t ncap = (pool->cap_owned == 0u) ? 16u : (pool->cap_owned * 2u);
        void **grown = (void **)realloc(pool->owned_ptrs, ncap * sizeof(void *));
        if (!grown) return 0;
        pool->owned_ptrs = grown;
        pool->cap_owned = ncap;
    }
    pool->owned_ptrs[pool->n_owned++] = ptr;
    return 1;
}

static inline size_t bq_alg_pool_add_field(BqAlgPool *pool, const BrepNumField *nf) {
    if (!pool || !nf) return BQ_ALG_INVALID_ID;
    for (size_t i = 0u; i < pool->n_fields; i++) {
        if (nf_fields_equal(pool->fields[i], nf)) return i;
    }
    if (pool->n_fields == pool->cap_fields) {
        size_t ncap = (pool->cap_fields == 0u) ? 16u : (pool->cap_fields * 2u);
        BrepNumField **grown = (BrepNumField **)realloc(
            pool->fields, ncap * sizeof(BrepNumField *));
        if (!grown) return BQ_ALG_INVALID_ID;
        pool->fields = grown;
        pool->cap_fields = ncap;
    }
    BrepNumField *slot = (BrepNumField *)malloc(sizeof(BrepNumField));
    if (!slot) return BQ_ALG_INVALID_ID;
    nf_init_field(slot, BREP_NF_Q);
    nf_copy_field(slot, nf);
    size_t id = pool->n_fields++;
    pool->fields[id] = slot;
    return id;
}

static inline size_t bq_alg_pool_add_elem(BqAlgPool *pool,
                                          size_t field_id,
                                          const BrepNfElem *src) {
    if (!pool || !src || field_id >= pool->n_fields) return BQ_ALG_INVALID_ID;
    if (pool->n_elems == pool->cap_elems) {
        size_t ncap = (pool->cap_elems == 0u) ? 64u : (pool->cap_elems * 2u);
        BrepNfElem **grown = (BrepNfElem **)realloc(pool->elems, ncap * sizeof(BrepNfElem *));
        if (!grown) return BQ_ALG_INVALID_ID;
        pool->elems = grown;
        pool->cap_elems = ncap;
    }
    BrepNfElem *slot = (BrepNfElem *)malloc(sizeof(BrepNfElem));
    if (!slot) return BQ_ALG_INVALID_ID;
    nfe_init(slot, src->deg);
    nfe_copy(slot, src);
    size_t id = pool->n_elems++;
    pool->elems[id] = slot;
    return id;
}

static inline int bq_alg_pool_init(BqAlgPool *pool) {
    if (!pool) return 0;
    memset(pool, 0, sizeof(*pool));
    BrepNumField qf;
    nf_init_field(&qf, BREP_NF_Q);
    size_t fid = bq_alg_pool_add_field(pool, &qf);
    nf_clear_field(&qf);
    return (fid == 0u) ? 1 : 0;
}

static inline void bq_alg_pool_free(BqAlgPool *pool) {
    if (!pool) return;
    for (size_t i = 0u; i < pool->n_elems; i++) {
        if (pool->elems[i]) {
            nfe_clear(pool->elems[i]);
            free(pool->elems[i]);
        }
    }
    free(pool->elems);
    for (size_t i = 0u; i < pool->n_fields; i++) {
        if (pool->fields[i]) {
            nf_clear_field(pool->fields[i]);
            free(pool->fields[i]);
        }
    }
    free(pool->fields);
    for (size_t i = 0u; i < pool->n_owned; i++) {
        free(pool->owned_ptrs[i]);
    }
    free(pool->owned_ptrs);
    memset(pool, 0, sizeof(*pool));
}

static inline BqAlg bq_alg_store(BqAlgPool *pool, size_t field_id, const BrepNfElem *el) {
    size_t eid = bq_alg_pool_add_elem(pool, field_id, el);
    if (eid == BQ_ALG_INVALID_ID) return bq_alg_invalid();
    BqAlg a;
    a.field_id = field_id;
    a.elem_id = eid;
    return a;
}

/* ============================================================================
 * 7. Arbitrary-Precision Decimal Helpers, Field Unification, & BqAlg Ops
 * ============================================================================ */

static inline char *bq_strdup_(const char *s) {
    if (!s) return NULL;
    size_t len = strlen(s);
    char *copy = (char *)malloc(len + 1u);
    if (!copy) return NULL;
    memcpy(copy, s, len + 1u);
    return copy;
}

static inline int bq_bigint_to_i64_(const BrepBigInt *bi, int64_t *out) {
    if (!bi || !out) return 0;
    if (bi->sign == 0 || bi->len == 0u) {
        *out = 0;
        return 1;
    }
    if (bi->len > 2u) return 0;
    const u32 *ls = (bi->cap > 0u && bi->limbs) ? bi->limbs : bi->inline_limbs;
    uint64_t mag = (uint64_t)ls[0];
    if (bi->len == 2u) mag |= ((uint64_t)ls[1] << 32);
    if (mag > (uint64_t)INT64_MAX) return 0;
    *out = (bi->sign < 0) ? -(int64_t)mag : (int64_t)mag;
    return 1;
}

static inline char *bq_bigint_to_dec_(const BrepBigInt *bi) {
    if (!bi || bi->sign == 0 || bi->len == 0u) return bq_strdup_("0");
    size_t n = (size_t)bi->len;
    const u32 *src = (bi->cap > 0u && bi->limbs) ? bi->limbs : bi->inline_limbs;
    u32 *tmp = (u32 *)malloc(n * sizeof(u32));
    if (!tmp) return NULL;
    memcpy(tmp, src, n * sizeof(u32));
    size_t chunk_cap = n * 2u + 4u;
    uint32_t *chunks = (uint32_t *)malloc(chunk_cap * sizeof(uint32_t));
    if (!chunks) {
        free(tmp);
        return NULL;
    }
    size_t n_chunks = 0u;
    while (n > 0u) {
        uint64_t rem = 0ULL;
        for (size_t i = n; i > 0u; i--) {
            uint64_t cur = (rem << 32) | (uint64_t)tmp[i - 1u];
            tmp[i - 1u] = (u32)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        while (n > 0u && tmp[n - 1u] == 0u) n--;
        if (n_chunks == chunk_cap) {
            size_t ncap = chunk_cap * 2u;
            uint32_t *grown = (uint32_t *)realloc(chunks, ncap * sizeof(uint32_t));
            if (!grown) {
                free(chunks);
                free(tmp);
                return NULL;
            }
            chunks = grown;
            chunk_cap = ncap;
        }
        chunks[n_chunks++] = (uint32_t)rem;
    }
    free(tmp);
    size_t buf_sz = n_chunks * 9u + 4u;
    char *out = (char *)malloc(buf_sz);
    if (!out) {
        free(chunks);
        return NULL;
    }
    size_t pos = 0u;
    if (bi->sign < 0) out[pos++] = '-';
    if (n_chunks == 0u) {
        out[pos++] = '0';
        out[pos] = '\0';
    } else {
        int w = snprintf(out + pos, buf_sz - pos, "%u", chunks[n_chunks - 1u]);
        if (w > 0) pos += (size_t)w;
        for (size_t i = n_chunks - 1u; i > 0u; i--) {
            w = snprintf(out + pos, buf_sz - pos, "%09u", chunks[i - 1u]);
            if (w > 0) pos += (size_t)w;
        }
    }
    free(chunks);
    return out;
}

static inline int bq_br_parse_dec_int_(BrepBigRat *out, const char *s) {
    br_init(out);
    if (!s || !*s) return 0;
    int neg = 0;
    if (*s == '-') {
        neg = 1;
        s++;
    } else if (*s == '+') {
        s++;
    }
    if (*s < '0' || *s > '9') return 0;
    br_set_i64(out, 0, 1);
    BrepBigRat cmul, cval, tmp;
    br_init(&cmul);
    br_init(&cval);
    br_init(&tmp);
    while (*s) {
        int64_t val = 0;
        int64_t scale = 1;
        int digits = 0;
        while (*s >= '0' && *s <= '9' && digits < 9) {
            val = val * 10 + (int64_t)(*s - '0');
            scale *= 10;
            s++;
            digits++;
        }
        if (digits == 0) {
            br_clear(&tmp);
            br_clear(&cval);
            br_clear(&cmul);
            return 0;
        }
        br_set_i64(&cmul, scale, 1);
        br_set_i64(&cval, val, 1);
        br_mul(&tmp, out, &cmul);
        br_add(out, &tmp, &cval);
    }
    if (neg && !br_is_zero(out)) {
        br_set_i64(&cmul, -1, 1);
        br_mul(&tmp, out, &cmul);
        br_copy(out, &tmp);
    }
    br_clear(&tmp);
    br_clear(&cval);
    br_clear(&cmul);
    return 1;
}

static inline int bq_br_from_dec_rat_(BrepBigRat *out,
                                      const char *num_str,
                                      const char *den_str) {
    br_init(out);
    BrepBigRat bn;
    if (!bq_br_parse_dec_int_(&bn, num_str)) {
        br_clear(&bn);
        return 0;
    }
    if (!den_str || den_str[0] == '\0') {
        br_copy(out, &bn);
        br_clear(&bn);
        return 1;
    }
    BrepBigRat bd;
    if (!bq_br_parse_dec_int_(&bd, den_str) || br_is_zero(&bd)) {
        br_clear(&bd);
        br_clear(&bn);
        return 0;
    }
    br_div(out, &bn, &bd);
    br_clear(&bd);
    br_clear(&bn);
    return 1;
}

static inline BqAlg bq_alg_from_i64_rat(BqAlgPool *pool, int64_t num, int64_t den) {
    if (!pool || pool->n_fields == 0u || den == 0) return bq_alg_invalid();
    BrepNfElem el;
    nfe_init(&el, 1u);
    nfe_set_i64(&el, 1u, num, den);
    BqAlg a = bq_alg_store(pool, 0u, &el);
    nfe_clear(&el);
    return a;
}

static inline BqAlg bq_alg_from_dec_rat(BqAlgPool *pool,
                                        const char *num_str,
                                        const char *den_str) {
    if (!pool || pool->n_fields == 0u) return bq_alg_invalid();
    BrepBigRat r;
    if (!bq_br_from_dec_rat_(&r, num_str, den_str)) {
        br_clear(&r);
        return bq_alg_invalid();
    }
    BrepNfElem el;
    nfe_init(&el, 1u);
    nfe_set_rat(&el, 1u, &r);
    br_clear(&r);
    BqAlg a = bq_alg_store(pool, 0u, &el);
    nfe_clear(&el);
    return a;
}

static inline BqAlg bq_alg_from_bq_rat(BqAlgPool *pool, BqRat r) {
    if (r.den == 0) return bq_alg_invalid();
    return bq_alg_from_i64_rat(pool, r.num, r.den);
}

static inline int bq_alg_is_pure_rat_(const BrepNfElem *el) {
    if (!el || el->deg == 0u) return 0;
    for (u32 i = 1u; i < el->deg; i++) {
        if (!br_is_zero(bq_nfe_at_c(el, i))) return 0;
    }
    return 1;
}

static inline int bq_alg_to_bq_rat(const BqAlgPool *pool, BqAlg a, BqRat *out) {
    if (!pool || !out || !bq_alg_is_valid(a) || a.elem_id >= pool->n_elems) return 0;
    const BrepNfElem *el = pool->elems[a.elem_id];
    if (!bq_alg_is_pure_rat_(el)) return 0;
    int64_t num = 0, den = 0;
    const BrepBigRat *c0 = bq_nfe_at_c(el, 0u);
    if (!bq_bigint_to_i64_(&c0->num, &num)) return 0;
    if (!bq_bigint_to_i64_(&c0->den, &den) || den <= 0) return 0;
    *out = bq_rat_make(num, den);
    return (out->den != 0) ? 1 : 0;
}

static inline int bq_pt2_to_alg(BqAlgPool *pool, const BqPt2 *pt, BqPt2Alg *out) {
    if (out) {
        out->x = bq_alg_invalid();
        out->y = bq_alg_invalid();
    }
    if (!pool || !pt || !out) return 0;
    BrepNumField nf;
    BrepNfElem ex, ey;
    if (!bq_pt2_to_nf(&nf, &ex, &ey, pt)) {
        nfe_clear(&ex);
        nfe_clear(&ey);
        nf_clear_field(&nf);
        return 0;
    }
    size_t fid = bq_alg_pool_add_field(pool, &nf);
    nf_clear_field(&nf);
    if (fid == BQ_ALG_INVALID_ID) {
        nfe_clear(&ex);
        nfe_clear(&ey);
        return 0;
    }
    out->x = bq_alg_store(pool, fid, &ex);
    out->y = bq_alg_store(pool, fid, &ey);
    nfe_clear(&ex);
    nfe_clear(&ey);
    return (bq_alg_is_valid(out->x) && bq_alg_is_valid(out->y)) ? 1 : 0;
}

static inline int bq_line_result_to_seg_alg(BqAlgPool *pool,
                                            const BrepNumField *nf_a,
                                            const BrepNumField *nf_b,
                                            const BrepQueryLineResult *ql,
                                            BqLineSegAlg *out) {
    if (out) {
        out->p0.x = bq_alg_invalid();
        out->p0.y = bq_alg_invalid();
        out->p0.z = bq_alg_invalid();
        out->p1.x = bq_alg_invalid();
        out->p1.y = bq_alg_invalid();
        out->p1.z = bq_alg_invalid();
    }
    if (!pool || !nf_a || !nf_b || !ql || !out || !ql->valid) return 0;
    BrepNumField jnf;
    if (!nf_join_fields(&jnf, nf_a, nf_b)) return 0;
    size_t fid = bq_alg_pool_add_field(pool, &jnf);
    nf_clear_field(&jnf);
    if (fid == BQ_ALG_INVALID_ID) return 0;
    out->p0.x = bq_alg_store(pool, fid, &ql->p0.x);
    out->p0.y = bq_alg_store(pool, fid, &ql->p0.y);
    out->p0.z = bq_alg_store(pool, fid, &ql->p0.z);
    out->p1.x = bq_alg_store(pool, fid, &ql->p1.x);
    out->p1.y = bq_alg_store(pool, fid, &ql->p1.y);
    out->p1.z = bq_alg_store(pool, fid, &ql->p1.z);
    return (bq_alg_is_valid(out->p0.x) && bq_alg_is_valid(out->p0.y) &&
            bq_alg_is_valid(out->p0.z) && bq_alg_is_valid(out->p1.x) &&
            bq_alg_is_valid(out->p1.y) && bq_alg_is_valid(out->p1.z)) ? 1 : 0;
}

#if BQ_HAS_FLINT_SOLVE

static inline void bq_flint_bigrat_clear_(FlintBigRat *r) {
    if (!r) return;
    free(r->num_str);
    free(r->den_str);
    memset(r, 0, sizeof(*r));
}

static inline void bq_flint_field_clear_(FlintNfField *f) {
    if (!f) return;
    for (size_t i = 0u; i <= FLINT_SOLVE_MAX_DEG; i++) {
        bq_flint_bigrat_clear_(&f->minpoly[i]);
    }
    bq_flint_bigrat_clear_(&f->theta_lo);
    bq_flint_bigrat_clear_(&f->theta_hi);
    f->deg = 0u;
}

static inline int bq_flint_bigrat_to_br_(BrepBigRat *out, const FlintBigRat *fr) {
    br_init(out);
    if (!fr) return 0;
    if (fr->exact_i64) {
        br_set_i64(out, fr->num, (fr->den == 0) ? 1 : fr->den);
        return 1;
    }
    return bq_br_from_dec_rat_(out, fr->num_str, fr->den_str);
}

static inline int bq_br_to_flint_bigrat_(FlintBigRat *out, const BrepBigRat *br) {
    if (!out || !br) return 0;
    memset(out, 0, sizeof(*out));
    out->approx = br_to_double(br);
    int64_t n = 0, d = 0;
    if (bq_bigint_to_i64_(&br->num, &n) && bq_bigint_to_i64_(&br->den, &d) && d > 0) {
        out->num = n;
        out->den = d;
        out->exact_i64 = 1;
        return 1;
    }
    out->exact_i64 = 0;
    out->num_str = bq_bigint_to_dec_(&br->num);
    out->den_str = bq_bigint_to_dec_(&br->den);
    if (!out->num_str || !out->den_str) {
        bq_flint_bigrat_clear_(out);
        return 0;
    }
    return 1;
}

static inline int bq_bigint_to_flint_bigrat_(FlintBigRat *out, const BrepBigInt *bi) {
    if (!out || !bi) return 0;
    memset(out, 0, sizeof(*out));
    int64_t n = 0;
    if (bq_bigint_to_i64_(bi, &n)) {
        out->num = n;
        out->den = 1;
        out->exact_i64 = 1;
        out->approx = (double)n;
        return 1;
    }
    out->exact_i64 = 0;
    out->num_str = bq_bigint_to_dec_(bi);
    out->den_str = NULL;
    out->approx = 0.0;
    return (out->num_str != NULL) ? 1 : 0;
}

static inline int bq_nf_to_flint_field_(FlintNfField *out, const BrepNumField *nf) {
    if (!out || !nf || nf->deg == 0u || nf->deg > FLINT_SOLVE_MAX_DEG) return 0;
    memset(out, 0, sizeof(*out));
    out->deg = (size_t)nf->deg;
    out->theta_approx = nf->theta_approx;
    if (!bq_br_to_flint_bigrat_(&out->theta_lo, &nf->theta_lo) ||
        !bq_br_to_flint_bigrat_(&out->theta_hi, &nf->theta_hi)) {
        bq_flint_field_clear_(out);
        return 0;
    }
    for (u32 j = 0u; j <= nf->deg; j++) {
#if BQ_HAS_NF_PRIMITIVE
        if (nf->has_minpoly_bi) {
            if (!bq_bigint_to_flint_bigrat_(&out->minpoly[j], &nf->minpoly_bi[j])) {
                bq_flint_field_clear_(out);
                return 0;
            }
            continue;
        }
#endif
        if (j <= 4u) {
            out->minpoly[j].num = nf->minpoly[j];
            out->minpoly[j].den = 1;
            out->minpoly[j].exact_i64 = 1;
            out->minpoly[j].approx = (double)nf->minpoly[j];
        } else {
            bq_flint_field_clear_(out);
            return 0;
        }
    }
    return 1;
}

static inline int bq_flint_field_to_nf_(BrepNumField *out, const FlintNfField *ff) {
    if (!out || !ff || ff->deg == 0u || ff->deg > BREP_NF_MAX_DEG) return 0;
    if (ff->deg == 1u) {
        nf_init_field(out, BREP_NF_Q);
        return 1;
    }
    BrepBigRat tlo, thi;
    br_init(&tlo);
    br_init(&thi);
    int ok_lo = bq_flint_bigrat_to_br_(&tlo, &ff->theta_lo);
    int ok_hi = ok_lo ? bq_flint_bigrat_to_br_(&thi, &ff->theta_hi) : 0;
    if (!ok_lo || !ok_hi) {
        br_clear(&tlo);
        br_clear(&thi);
        return 0;
    }
    /* Fast path for positive square-free quadratic z^2 - d = 0 with theta >= 0. */
    if (ff->deg == 2u && ff->minpoly[2].exact_i64 && ff->minpoly[1].exact_i64 &&
        ff->minpoly[0].exact_i64 &&
        ff->minpoly[2].num == 1 && ff->minpoly[2].den == 1 &&
        ff->minpoly[1].num == 0 && ff->minpoly[0].den == 1 &&
        ff->minpoly[0].num < -1 && ff->minpoly[0].num > INT64_MIN) {
        BrepBigRat zero;
        br_init(&zero);
        br_set_i64(&zero, 0, 1);
        int nonneg = (br_cmp(&tlo, &zero) >= 0);
        br_clear(&zero);
        if (nonneg) {
            u64 d = (u64)(-ff->minpoly[0].num);
            u64 sq = 0ULL;
            u64 d_sf = brep_squarefree_part(d, &sq);
            if (sq == 1ULL && d_sf > 1ULL) {
                nf_init_quad_d(out, d_sf);
                br_clear(&tlo);
                br_clear(&thi);
                return 1;
            }
        }
    }
#if BQ_HAS_NF_PRIMITIVE
    BrepBigRat mr[BREP_NF_MAX_DEG + 1u];
    BrepBigInt mbi[BREP_NF_MAX_DEG + 1u];
    for (u32 j = 0u; j <= (u32)ff->deg; j++) br_init(&mr[j]);
    int ok = 1;
    for (u32 j = 0u; j <= (u32)ff->deg; j++) {
        BrepBigRat tmp;
        if (!bq_flint_bigrat_to_br_(&tmp, &ff->minpoly[j])) {
            br_clear(&tmp);
            ok = 0;
            break;
        }
        br_copy(&mr[j], &tmp);
        br_clear(&tmp);
        int64_t den_i64 = 0;
        if (!bq_bigint_to_i64_(&mr[j].den, &den_i64) || den_i64 != 1) {
            ok = 0;
            break;
        }
        mbi[j] = mr[j].num;
        if (mbi[j].cap == 0u) mbi[j].limbs = mbi[j].inline_limbs;
    }
    if (ok) {
        nf_init_primitive(out, (u32)ff->deg, mbi, &tlo, &thi);
    }
    for (u32 j = 0u; j <= (u32)ff->deg; j++) br_clear(&mr[j]);
    br_clear(&tlo);
    br_clear(&thi);
    return ok;
#else
    br_clear(&tlo);
    br_clear(&thi);
    return 0;
#endif
}

static inline void bq_nfe_horner_eval_(BrepNfElem *out,
                                       const BrepNumField *dst_nf,
                                       const BrepNfElem *src_elem,
                                       const BrepNfElem *gen_in_dst) {
    u32 d = dst_nf->deg;
    nfe_init(out, d);
    if (src_elem->deg == 0u) return;
    BrepNfElem acc, nxt, prod, term;
    nfe_init(&acc, d);
    nfe_init(&nxt, d);
    nfe_init(&prod, d);
    nfe_init(&term, d);
    for (u32 idx = src_elem->deg; idx > 0u; idx--) {
        u32 j = idx - 1u;
        nfe_mul(&prod, dst_nf, &acc, gen_in_dst);
        nfe_set_rat(&term, d, bq_nfe_at_c(src_elem, j));
        nfe_add(&nxt, dst_nf, &prod, &term);
        nfe_copy(&acc, &nxt);
    }
    nfe_copy(out, &acc);
    nfe_clear(&term);
    nfe_clear(&prod);
    nfe_clear(&nxt);
    nfe_clear(&acc);
}

#endif /* BQ_HAS_FLINT_SOLVE */

/* Unify `n` algebraic scalars `vals[0..n-1]` into a single common BrepNumField
 * `*common_fid_out`, writing embedded handles into `emb_out[0..n-1]`. */
static inline int bq_alg_unify_many(BqAlgPool *pool,
                                    const BqAlg *vals,
                                    size_t n,
                                    size_t *common_fid_out,
                                    BqAlg *emb_out) {
    if (!pool || !common_fid_out || pool->n_fields == 0u) return 0;
    size_t cur_fid = 0u;
    for (size_t i = 0u; i < n; i++) {
        if (!bq_alg_is_valid(vals[i]) || vals[i].field_id >= pool->n_fields ||
            vals[i].elem_id >= pool->n_elems) {
            return 0;
        }
        size_t vfid = vals[i].field_id;
        if (vfid == cur_fid || nf_fields_equal(pool->fields[cur_fid], pool->fields[vfid])) {
            emb_out[i].field_id = cur_fid;
            emb_out[i].elem_id = vals[i].elem_id;
            continue;
        }
        const BrepNumField *nf_cur = pool->fields[cur_fid];
        const BrepNumField *nf_val = pool->fields[vfid];
        if (nf_val->kind == BREP_NF_Q || bq_alg_is_pure_rat_(pool->elems[vals[i].elem_id])) {
            BrepNfElem el;
            nfe_init(&el, nf_cur->deg);
            nfe_set_rat(&el, nf_cur->deg, bq_nfe_at_c(pool->elems[vals[i].elem_id], 0u));
            emb_out[i] = bq_alg_store(pool, cur_fid, &el);
            nfe_clear(&el);
            if (!bq_alg_is_valid(emb_out[i])) return 0;
            continue;
        }
        if (nf_cur->kind == BREP_NF_Q) {
            cur_fid = vfid;
            u32 ndeg = nf_val->deg;
            for (size_t k = 0u; k < i; k++) {
                BrepNfElem el;
                nfe_init(&el, ndeg);
                nfe_set_rat(&el, ndeg, bq_nfe_at_c(pool->elems[emb_out[k].elem_id], 0u));
                emb_out[k] = bq_alg_store(pool, cur_fid, &el);
                nfe_clear(&el);
                if (!bq_alg_is_valid(emb_out[k])) return 0;
            }
            emb_out[i] = vals[i];
            continue;
        }
        /* Try built-in fast field join (Q(sqrt d), biquad, etc.) first. */
        BrepNumField joined;
        int fast_ok = 0;
        if (nf_join_fields(&joined, nf_cur, nf_val)) {
            size_t jfid = bq_alg_pool_add_field(pool, &joined);
            nf_clear_field(&joined);
            if (jfid == BQ_ALG_INVALID_ID) return 0;
            BqAlg *tmp_emb = (BqAlg *)malloc((i + 1u) * sizeof(BqAlg));
            if (!tmp_emb) return 0;
            const BrepNumField *jnf = pool->fields[jfid];
            fast_ok = 1;
            for (size_t k = 0u; k < i; k++) {
                BrepNfElem el;
                nfe_init(&el, jnf->deg);
                if (!nfe_embed_field(&el, jnf, pool->elems[emb_out[k].elem_id],
                                     pool->fields[cur_fid])) {
                    nfe_clear(&el);
                    fast_ok = 0;
                    break;
                }
                tmp_emb[k] = bq_alg_store(pool, jfid, &el);
                nfe_clear(&el);
                if (!bq_alg_is_valid(tmp_emb[k])) {
                    free(tmp_emb);
                    return 0;
                }
            }
            if (fast_ok) {
                BrepNfElem el;
                nfe_init(&el, jnf->deg);
                if (!nfe_embed_field(&el, jnf, pool->elems[vals[i].elem_id],
                                     pool->fields[vfid])) {
                    nfe_clear(&el);
                    fast_ok = 0;
                } else {
                    tmp_emb[i] = bq_alg_store(pool, jfid, &el);
                    nfe_clear(&el);
                    if (!bq_alg_is_valid(tmp_emb[i])) {
                        free(tmp_emb);
                        return 0;
                    }
                }
            }
            if (fast_ok) {
                memcpy(emb_out, tmp_emb, (i + 1u) * sizeof(BqAlg));
                free(tmp_emb);
                cur_fid = jfid;
                continue;
            }
            free(tmp_emb);
        }
#if BQ_HAS_FLINT_SOLVE && BQ_HAS_NF_PRIMITIVE
        /* General real primitive field join via FLINT D5 splitting. */
        FlintNfField fa_f, fb_f;
        FlintNfJoinOut jout;
        memset(&fa_f, 0, sizeof(fa_f));
        memset(&fb_f, 0, sizeof(fb_f));
        memset(&jout, 0, sizeof(jout));
        if (!bq_nf_to_flint_field_(&fa_f, pool->fields[cur_fid]) ||
            !bq_nf_to_flint_field_(&fb_f, pool->fields[vfid])) {
            bq_flint_field_clear_(&fa_f);
            bq_flint_field_clear_(&fb_f);
            return 0;
        }
        int jrc = flint_nf_join_primitive(&fa_f, &fb_f, &jout);
        bq_flint_field_clear_(&fa_f);
        bq_flint_field_clear_(&fb_f);
        if (jrc != FLINT_SOLVE_OK || !jout.a_in_joined || !jout.b_in_joined) {
            flint_nf_join_free(&jout);
            return 0;
        }
        BrepNumField jnf_tmp;
        if (!bq_flint_field_to_nf_(&jnf_tmp, &jout.joined)) {
            flint_nf_join_free(&jout);
            return 0;
        }
        size_t jfid = bq_alg_pool_add_field(pool, &jnf_tmp);
        nf_clear_field(&jnf_tmp);
        if (jfid == BQ_ALG_INVALID_ID) {
            flint_nf_join_free(&jout);
            return 0;
        }
        const BrepNumField *jnf = pool->fields[jfid];
        BrepNfElem alpha_in_j, beta_in_j;
        nfe_init(&alpha_in_j, jnf->deg);
        nfe_init(&beta_in_j, jnf->deg);
        int conv_ok = 1;
        for (u32 c = 0u; c < jnf->deg; c++) {
            BrepBigRat r1, r2;
            br_init(&r1);
            br_init(&r2);
            int ok1 = bq_flint_bigrat_to_br_(&r1, &jout.a_in_joined[c]);
            int ok2 = ok1 ? bq_flint_bigrat_to_br_(&r2, &jout.b_in_joined[c]) : 0;
            if (!ok1 || !ok2) {
                br_clear(&r1);
                br_clear(&r2);
                conv_ok = 0;
                break;
            }
            br_copy(bq_nfe_at(&alpha_in_j, c), &r1);
            br_copy(bq_nfe_at(&beta_in_j, c), &r2);
            br_clear(&r1);
            br_clear(&r2);
        }
        flint_nf_join_free(&jout);
        if (!conv_ok) {
            nfe_clear(&alpha_in_j);
            nfe_clear(&beta_in_j);
            return 0;
        }
        for (size_t k = 0u; k < i; k++) {
            BrepNfElem el;
            bq_nfe_horner_eval_(&el, jnf, pool->elems[emb_out[k].elem_id], &alpha_in_j);
            emb_out[k] = bq_alg_store(pool, jfid, &el);
            nfe_clear(&el);
            if (!bq_alg_is_valid(emb_out[k])) {
                nfe_clear(&alpha_in_j);
                nfe_clear(&beta_in_j);
                return 0;
            }
        }
        BrepNfElem el_i;
        bq_nfe_horner_eval_(&el_i, jnf, pool->elems[vals[i].elem_id], &beta_in_j);
        emb_out[i] = bq_alg_store(pool, jfid, &el_i);
        nfe_clear(&el_i);
        nfe_clear(&alpha_in_j);
        nfe_clear(&beta_in_j);
        if (!bq_alg_is_valid(emb_out[i])) return 0;
        cur_fid = jfid;
#else
        return 0;
#endif
    }
    *common_fid_out = cur_fid;
    return 1;
}

static inline BqAlg bq_alg_neg(BqAlgPool *pool, BqAlg a) {
    if (!pool || !bq_alg_is_valid(a) || a.elem_id >= pool->n_elems) return bq_alg_invalid();
    const BrepNfElem *src = pool->elems[a.elem_id];
    BrepNfElem dst;
    nfe_init(&dst, src->deg);
    nfe_neg(&dst, src);
    BqAlg out = bq_alg_store(pool, a.field_id, &dst);
    nfe_clear(&dst);
    return out;
}

static inline BqAlg bq_alg_binop_(BqAlgPool *pool, BqAlg a, BqAlg b, int op) {
    BqAlg in[2] = { a, b };
    BqAlg emb[2];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, in, 2u, &fid, emb)) return bq_alg_invalid();
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ea = pool->elems[emb[0].elem_id];
    const BrepNfElem *eb = pool->elems[emb[1].elem_id];
    BrepNfElem res;
    nfe_init(&res, nf->deg);
    if (op == 0) nfe_add(&res, nf, ea, eb);
    else if (op == 1) nfe_sub(&res, nf, ea, eb);
    else nfe_mul(&res, nf, ea, eb);
    BqAlg out = bq_alg_store(pool, fid, &res);
    nfe_clear(&res);
    return out;
}

static inline BqAlg bq_alg_add(BqAlgPool *pool, BqAlg a, BqAlg b) {
    return bq_alg_binop_(pool, a, b, 0);
}

static inline BqAlg bq_alg_sub(BqAlgPool *pool, BqAlg a, BqAlg b) {
    return bq_alg_binop_(pool, a, b, 1);
}

static inline BqAlg bq_alg_mul(BqAlgPool *pool, BqAlg a, BqAlg b) {
    return bq_alg_binop_(pool, a, b, 2);
}

static inline int bq_alg_sgn(const BqAlgPool *pool, BqAlg a, int *sgn_out) {
    if (!pool || !sgn_out || !bq_alg_is_valid(a) ||
        a.field_id >= pool->n_fields || a.elem_id >= pool->n_elems) {
        return 0;
    }
    *sgn_out = (int)nfe_sgn(pool->fields[a.field_id], pool->elems[a.elem_id]);
    return 1;
}

/* ============================================================================
 * 8. General 0-D Semi-Algebraic Polynomial Solver Bridge (`theSolve` / `forEachSolve`)
 * ============================================================================ */

typedef struct {
    BqAlg    coeff;
    uint32_t exp[BQ_MAX_VEC_LEN];
} BqPolyTermAlg;

typedef struct {
    const BqPolyTermAlg *terms;
    size_t               n_terms;
} BqPolyAlg;

typedef enum {
    BQ_INEQ_GT = 0,
    BQ_INEQ_GE = 1,
    BQ_INEQ_NE = 2
} BqIneqKind;

typedef struct {
    BqPolyAlg  poly;
    BqIneqKind kind;
} BqSemiAlgIneqAlg;

typedef struct {
    uint32_t                nvars;
    const BqPolyAlg        *eqs;
    size_t                  n_eqs;
    const BqSemiAlgIneqAlg *ineqs;
    size_t                  n_ineqs;
} BqPolySysAlg;

#if BQ_HAS_FLINT_SOLVE

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} BqStrList_;

static inline void bq_strlist_free_(BqStrList_ *sl) {
    if (!sl) return;
    for (size_t i = 0u; i < sl->len; i++) free(sl->items[i]);
    free(sl->items);
    sl->items = NULL;
    sl->len = 0u;
    sl->cap = 0u;
}

static inline const char *bq_strlist_push_(BqStrList_ *sl, char *s) {
    if (!sl || !s) {
        free(s);
        return NULL;
    }
    if (sl->len == sl->cap) {
        size_t ncap = (sl->cap == 0u) ? 16u : (sl->cap * 2u);
        char **grown = (char **)realloc(sl->items, ncap * sizeof(char *));
        if (!grown) {
            free(s);
            return NULL;
        }
        sl->items = grown;
        sl->cap = ncap;
    }
    sl->items[sl->len++] = s;
    return s;
}

static inline int bq_br_to_solve_term_(FlintSolveTerm *dst,
                                       const BrepBigRat *r,
                                       const uint32_t *exp,
                                       uint32_t nvars,
                                       int add_z,
                                       uint32_t z_pow,
                                       BqStrList_ *strs) {
    memset(dst, 0, sizeof(*dst));
    for (uint32_t v = 0u; v < nvars; v++) dst->exp[v] = exp ? exp[v] : 0u;
    if (add_z) dst->exp[nvars] = z_pow;
    int64_t n = 0, d = 0;
    if (bq_bigint_to_i64_(&r->num, &n) && bq_bigint_to_i64_(&r->den, &d) && d > 0) {
        dst->num = n;
        dst->den = d;
        return 1;
    }
    dst->num = 0;
    dst->den = 1;
    dst->num_str = bq_strlist_push_(strs, bq_bigint_to_dec_(&r->num));
    dst->den_str = bq_strlist_push_(strs, bq_bigint_to_dec_(&r->den));
    return (dst->num_str != NULL && dst->den_str != NULL) ? 1 : 0;
}

static inline int bq_expand_poly_to_flint_(FlintSolvePoly *dst,
                                           FlintSolveTerm **buf_out,
                                           const BqPolyAlg *src,
                                           const BqAlgPool *pool,
                                           const BqAlg *emb_coeffs,
                                           size_t *cursor,
                                           uint32_t nvars,
                                           int need_z,
                                           u32 nf_deg,
                                           BqStrList_ *strs) {
    size_t max_terms = src->n_terms * (size_t)nf_deg;
    if (max_terms == 0u) {
        *buf_out = NULL;
        dst->terms = NULL;
        dst->n_terms = 0u;
        return 1;
    }
    FlintSolveTerm *terms = (FlintSolveTerm *)malloc(max_terms * sizeof(FlintSolveTerm));
    if (!terms) return 0;
    size_t nt = 0u;
    for (size_t ti = 0u; ti < src->n_terms; ti++) {
        BqAlg ec = emb_coeffs[(*cursor)++];
        const BrepNfElem *el = pool->elems[ec.elem_id];
        for (u32 j = 0u; j < nf_deg; j++) {
            const BrepBigRat *cj = bq_nfe_at_c(el, j);
            if (br_is_zero(cj)) continue;
            if (!bq_br_to_solve_term_(&terms[nt], cj, src->terms[ti].exp,
                                      nvars, need_z, (uint32_t)j, strs)) {
                free(terms);
                return 0;
            }
            nt++;
        }
    }
    *buf_out = terms;
    dst->terms = (nt > 0u) ? terms : NULL;
    dst->n_terms = nt;
    return 1;
}

#endif /* BQ_HAS_FLINT_SOLVE */

/* Solve a general 0-D semi-algebraic polynomial system over `sys->nvars` unknowns,
 * supporting algebraic chaining via outer `BqAlg` coefficients and proof-carrying
 * `flint_solve_check_rur_cert` verification on every returned root. */
static inline int bq_solve_poly_sys_alg(BqAlgPool *pool,
                                        const BqPolySysAlg *sys,
                                        BqVecR **vecs_out,
                                        size_t *n_out) {
    if (!pool || !sys || !vecs_out || !n_out) return 0;
    *vecs_out = NULL;
    *n_out = 0u;
    if (sys->nvars > BQ_MAX_VEC_LEN) return 0;

    /* Special exact 0-variable case: verify constant equalities & inequalities directly. */
    if (sys->nvars == 0u) {
        for (size_t e = 0u; e < sys->n_eqs; e++) {
            BqAlg acc = bq_alg_from_i64_rat(pool, 0, 1);
            for (size_t t = 0u; t < sys->eqs[e].n_terms; t++) {
                acc = bq_alg_add(pool, acc, sys->eqs[e].terms[t].coeff);
            }
            int sgn = 0;
            if (!bq_alg_sgn(pool, acc, &sgn)) return 0;
            if (sgn != 0) return 1; /* 0 solutions */
        }
        for (size_t q = 0u; q < sys->n_ineqs; q++) {
            BqAlg acc = bq_alg_from_i64_rat(pool, 0, 1);
            for (size_t t = 0u; t < sys->ineqs[q].poly.n_terms; t++) {
                acc = bq_alg_add(pool, acc, sys->ineqs[q].poly.terms[t].coeff);
            }
            int sgn = 0;
            if (!bq_alg_sgn(pool, acc, &sgn)) return 0;
            BqIneqKind k = sys->ineqs[q].kind;
            if ((k == BQ_INEQ_GT && sgn <= 0) ||
                (k == BQ_INEQ_GE && sgn < 0) ||
                (k == BQ_INEQ_NE && sgn == 0)) {
                return 1; /* 0 solutions */
            }
        }
        BqVecR *arr = (BqVecR *)malloc(sizeof(BqVecR));
        if (!arr || !bq_alg_pool_track(pool, arr)) {
            free(arr);
            return 0;
        }
        arr[0] = bq_vecr_empty();
        *vecs_out = arr;
        *n_out = 1u;
        return 1;
    }

#if BQ_HAS_FLINT_SOLVE
    if (sys->nvars > FLINT_SOLVE_MAX_VARS) return 0;
    size_t total_terms = 0u;
    for (size_t e = 0u; e < sys->n_eqs; e++) total_terms += sys->eqs[e].n_terms;
    for (size_t q = 0u; q < sys->n_ineqs; q++) total_terms += sys->ineqs[q].poly.n_terms;

    BqAlg *raw_coeffs = NULL;
    BqAlg *emb_coeffs = NULL;
    if (total_terms > 0u) {
        raw_coeffs = (BqAlg *)malloc(total_terms * sizeof(BqAlg));
        emb_coeffs = (BqAlg *)malloc(total_terms * sizeof(BqAlg));
        if (!raw_coeffs || !emb_coeffs) {
            free(raw_coeffs);
            free(emb_coeffs);
            return 0;
        }
        size_t idx = 0u;
        for (size_t e = 0u; e < sys->n_eqs; e++) {
            for (size_t t = 0u; t < sys->eqs[e].n_terms; t++) {
                raw_coeffs[idx++] = sys->eqs[e].terms[t].coeff;
            }
        }
        for (size_t q = 0u; q < sys->n_ineqs; q++) {
            for (size_t t = 0u; t < sys->ineqs[q].poly.n_terms; t++) {
                raw_coeffs[idx++] = sys->ineqs[q].poly.terms[t].coeff;
            }
        }
    }

    size_t common_fid = 0u;
    if (total_terms > 0u &&
        !bq_alg_unify_many(pool, raw_coeffs, total_terms, &common_fid, emb_coeffs)) {
        free(raw_coeffs);
        free(emb_coeffs);
        return 0;
    }
    free(raw_coeffs);

    const BrepNumField *cnf = pool->fields[common_fid];
    int need_z = (cnf->deg > 1u) ? 1 : 0;
    uint32_t total_vars = sys->nvars + (uint32_t)need_z;
    if (total_vars > FLINT_SOLVE_MAX_VARS) {
        free(emb_coeffs);
        return 0;
    }

    int z_exact_pt = 0;
    if (need_z && br_cmp(&cnf->theta_lo, &cnf->theta_hi) == 0) z_exact_pt = 1;
    size_t extra_eqs = need_z ? (z_exact_pt ? 2u : 1u) : 0u;
    size_t extra_ineqs = (need_z && !z_exact_pt) ? 2u : 0u;
    size_t tot_eqs = sys->n_eqs + extra_eqs;
    size_t tot_ineqs = sys->n_ineqs + extra_ineqs;

    FlintSolvePoly *feqs = tot_eqs ? (FlintSolvePoly *)calloc(tot_eqs, sizeof(FlintSolvePoly)) : NULL;
    FlintSolveTerm **feq_bufs = tot_eqs ? (FlintSolveTerm **)calloc(tot_eqs, sizeof(FlintSolveTerm *)) : NULL;
    FlintSolveIneq *fineqs = tot_ineqs ? (FlintSolveIneq *)calloc(tot_ineqs, sizeof(FlintSolveIneq)) : NULL;
    FlintSolveTerm **fin_bufs = tot_ineqs ? (FlintSolveTerm **)calloc(tot_ineqs, sizeof(FlintSolveTerm *)) : NULL;
    BqStrList_ strs;
    memset(&strs, 0, sizeof(strs));
    int ok = 1;
    if ((tot_eqs && (!feqs || !feq_bufs)) || (tot_ineqs && (!fineqs || !fin_bufs))) ok = 0;

    size_t cursor = 0u;
    for (size_t e = 0u; ok && e < sys->n_eqs; e++) {
        ok = bq_expand_poly_to_flint_(&feqs[e], &feq_bufs[e], &sys->eqs[e],
                                      pool, emb_coeffs, &cursor, sys->nvars,
                                      need_z, cnf->deg, &strs);
    }
    for (size_t q = 0u; ok && q < sys->n_ineqs; q++) {
        ok = bq_expand_poly_to_flint_(&fineqs[q].poly, &fin_bufs[q], &sys->ineqs[q].poly,
                                      pool, emb_coeffs, &cursor, sys->nvars,
                                      need_z, cnf->deg, &strs);
        if (sys->ineqs[q].kind == BQ_INEQ_GT) fineqs[q].kind = FLINT_INEQ_GT;
        else if (sys->ineqs[q].kind == BQ_INEQ_GE) fineqs[q].kind = FLINT_INEQ_GE;
        else fineqs[q].kind = FLINT_INEQ_NE;
    }
    free(emb_coeffs);

    /* Adjoin minimal polynomial M_0(z) = 0 and isolating bracket for chained outer scalars. */
    if (ok && need_z) {
        FlintSolveTerm *mp_terms = (FlintSolveTerm *)calloc(
            (size_t)cnf->deg + 1u, sizeof(FlintSolveTerm));
        if (!mp_terms) {
            ok = 0;
        } else {
            size_t nt = 0u;
            for (u32 j = 0u; j <= cnf->deg; j++) {
#if BQ_HAS_NF_PRIMITIVE
                if (cnf->has_minpoly_bi) {
                    if (cnf->minpoly_bi[j].sign == 0 || cnf->minpoly_bi[j].len == 0u) continue;
                    memset(&mp_terms[nt], 0, sizeof(FlintSolveTerm));
                    mp_terms[nt].exp[sys->nvars] = (uint32_t)j;
                    int64_t val = 0;
                    if (bq_bigint_to_i64_(&cnf->minpoly_bi[j], &val)) {
                        mp_terms[nt].num = val;
                        mp_terms[nt].den = 1;
                    } else {
                        mp_terms[nt].num = 0;
                        mp_terms[nt].den = 1;
                        mp_terms[nt].num_str = bq_strlist_push_(
                            &strs, bq_bigint_to_dec_(&cnf->minpoly_bi[j]));
                        if (!mp_terms[nt].num_str) { ok = 0; break; }
                    }
                    nt++;
                    continue;
                }
#endif
                if (j <= 4u && cnf->minpoly[j] != 0) {
                    memset(&mp_terms[nt], 0, sizeof(FlintSolveTerm));
                    mp_terms[nt].num = cnf->minpoly[j];
                    mp_terms[nt].den = 1;
                    mp_terms[nt].exp[sys->nvars] = (uint32_t)j;
                    nt++;
                }
            }
            feq_bufs[sys->n_eqs] = mp_terms;
            feqs[sys->n_eqs].terms = (nt > 0u) ? mp_terms : NULL;
            feqs[sys->n_eqs].n_terms = nt;
        }
        if (ok && z_exact_pt) {
            FlintSolveTerm *zt = (FlintSolveTerm *)calloc(2u, sizeof(FlintSolveTerm));
            if (!zt) {
                ok = 0;
            } else {
                BrepBigRat neg_lo, m1;
                br_init(&neg_lo);
                br_init(&m1);
                br_set_i64(&m1, -1, 1);
                br_mul(&neg_lo, &cnf->theta_lo, &m1);
                zt[0].num = 1;
                zt[0].den = 1;
                zt[0].exp[sys->nvars] = 1u;
                ok = bq_br_to_solve_term_(&zt[1], &neg_lo, NULL, sys->nvars, 1, 0u, &strs);
                br_clear(&m1);
                br_clear(&neg_lo);
                feq_bufs[sys->n_eqs + 1u] = zt;
                feqs[sys->n_eqs + 1u].terms = zt;
                feqs[sys->n_eqs + 1u].n_terms = 2u;
            }
        } else if (ok) {
            /* z - theta_lo >= 0  AND  theta_hi - z >= 0 */
            FlintSolveTerm *tlo = (FlintSolveTerm *)calloc(2u, sizeof(FlintSolveTerm));
            FlintSolveTerm *thi = (FlintSolveTerm *)calloc(2u, sizeof(FlintSolveTerm));
            if (!tlo || !thi) {
                free(tlo);
                free(thi);
                ok = 0;
            } else {
                BrepBigRat neg_lo, m1;
                br_init(&neg_lo);
                br_init(&m1);
                br_set_i64(&m1, -1, 1);
                br_mul(&neg_lo, &cnf->theta_lo, &m1);
                tlo[0].num = 1;
                tlo[0].den = 1;
                tlo[0].exp[sys->nvars] = 1u;
                ok &= bq_br_to_solve_term_(&tlo[1], &neg_lo, NULL, sys->nvars, 1, 0u, &strs);
                thi[0].num = -1;
                thi[0].den = 1;
                thi[0].exp[sys->nvars] = 1u;
                ok &= bq_br_to_solve_term_(&thi[1], &cnf->theta_hi, NULL, sys->nvars, 1, 0u, &strs);
                br_clear(&m1);
                br_clear(&neg_lo);
                fin_bufs[sys->n_ineqs] = tlo;
                fineqs[sys->n_ineqs].poly.terms = tlo;
                fineqs[sys->n_ineqs].poly.n_terms = 2u;
                fineqs[sys->n_ineqs].kind = FLINT_INEQ_GE;
                fin_bufs[sys->n_ineqs + 1u] = thi;
                fineqs[sys->n_ineqs + 1u].poly.terms = thi;
                fineqs[sys->n_ineqs + 1u].poly.n_terms = 2u;
                fineqs[sys->n_ineqs + 1u].kind = FLINT_INEQ_GE;
            }
        }
    }

    FlintSolveResult fres;
    memset(&fres, 0, sizeof(fres));
    if (ok) {
        FlintPolySystem fsys;
        fsys.nvars = total_vars;
        fsys.eqs = feqs;
        fsys.n_eqs = tot_eqs;
        fsys.ineqs = fineqs;
        fsys.n_ineqs = tot_ineqs;
        fsys.max_deg = (size_t)BREP_NF_MAX_DEG;
        int rc = flint_solve_system(&fsys, &fres);
        if (rc != FLINT_SOLVE_OK || !fres.is_zero_dim) {
            ok = 0;
        } else {
            for (size_t r = 0u; r < fres.n_roots; r++) {
                if (flint_solve_check_rur_cert(&fsys, &fres.roots[r]) != FLINT_SOLVE_OK) {
                    ok = 0;
                    break;
                }
            }
        }
    }

    if (ok && fres.n_roots > 0u) {
        BqVecR *arr = (BqVecR *)malloc(fres.n_roots * sizeof(BqVecR));
        if (!arr || !bq_alg_pool_track(pool, arr)) {
            free(arr);
            ok = 0;
        } else {
            for (size_t r = 0u; ok && r < fres.n_roots; r++) {
                const FlintSolveRoot *rt = &fres.roots[r];
                BrepNumField rnf;
                if (!bq_flint_field_to_nf_(&rnf, &rt->field)) {
                    ok = 0;
                    break;
                }
                size_t rfid = bq_alg_pool_add_field(pool, &rnf);
                u32 rdeg = rnf.deg;
                nf_clear_field(&rnf);
                if (rfid == BQ_ALG_INVALID_ID) {
                    ok = 0;
                    break;
                }
                arr[r] = bq_vecr_empty();
                arr[r].len = (size_t)sys->nvars;
                for (uint32_t v = 0u; ok && v < sys->nvars; v++) {
                    BrepNfElem el;
                    nfe_init(&el, rdeg);
                    for (u32 j = 0u; j < rdeg; j++) {
                        BrepBigRat br;
                        if (!bq_flint_bigrat_to_br_(&br, &rt->coords[(size_t)v * rt->field.deg + j])) {
                            br_clear(&br);
                            ok = 0;
                            break;
                        }
                        br_copy(bq_nfe_at(&el, j), &br);
                        br_clear(&br);
                    }
                    if (ok) {
                        arr[r].items[v] = bq_alg_store(pool, rfid, &el);
                        if (!bq_alg_is_valid(arr[r].items[v])) ok = 0;
                    }
                    nfe_clear(&el);
                }
            }
            if (ok) {
                *vecs_out = arr;
                *n_out = fres.n_roots;
            }
        }
    }

    flint_solve_result_free(&fres);
    if (feq_bufs) {
        for (size_t i = 0u; i < tot_eqs; i++) free(feq_bufs[i]);
        free(feq_bufs);
    }
    free(feqs);
    if (fin_bufs) {
        for (size_t i = 0u; i < tot_ineqs; i++) free(fin_bufs[i]);
        free(fin_bufs);
    }
    free(fineqs);
    bq_strlist_free_(&strs);
    return ok;
#else
    return 0;
#endif
}

static inline int bq_the_solve_alg(BqAlgPool *pool,
                                   const BqPolySysAlg *sys,
                                   BqVecR *out) {
    if (!out) return 0;
    *out = bq_vecr_empty();
    BqVecR *sols = NULL;
    size_t n = 0u;
    if (!bq_solve_poly_sys_alg(pool, sys, &sols, &n) || n != 1u || !sols) return 0;
    *out = sols[0];
    return 1;
}

static inline int bq_for_each_solve_alg(BqAlgPool *pool,
                                        const BqPolySysAlg *sys,
                                        BqVecR **vecs_out,
                                        size_t *n_out) {
    return bq_solve_poly_sys_alg(pool, sys, vecs_out, n_out);
}

/* Exact guarded square root of an algebraic scalar `a >= 0`:
 * - Negative -> fail closed (`bq_alg_invalid()`).
 * - Rational `p / q` -> exact rational or `BREP_NF_QUAD_D(d_sf)`!
 * - Irrational in `Q(theta)` -> solved & RUR-certified via `bq_the_solve_alg`. */
static inline BqAlg bq_alg_sqrt(BqAlgPool *pool, BqAlg a) {
    int sgn = 0;
    if (!bq_alg_sgn(pool, a, &sgn) || sgn < 0) return bq_alg_invalid();
    if (sgn == 0) return bq_alg_from_i64_rat(pool, 0, 1);
    BqRat r;
    if (bq_alg_to_bq_rat(pool, a, &r) && r.num > 0 && r.den > 0) {
        uint64_t sn = 0ULL, sd = 0ULL;
        uint64_t dn = bq_squarefree_u64((uint64_t)r.num, &sn);
        uint64_t dd = bq_squarefree_u64((uint64_t)r.den, &sd);
        if (dd > 0ULL && dn <= UINT64_MAX / dd && sd <= (uint64_t)INT64_MAX / dd) {
            uint64_t sc = 0ULL;
            uint64_t d_sf = bq_squarefree_u64(dn * dd, &sc);
            if (sn <= (uint64_t)INT64_MAX / sc && d_sf <= (uint64_t)INT64_MAX) {
                int64_t coeff_num = (int64_t)(sn * sc);
                int64_t coeff_den = (int64_t)(sd * dd);
                if (d_sf == 1ULL) {
                    return bq_alg_from_i64_rat(pool, coeff_num, coeff_den);
                }
                BrepNumField qnf;
                nf_init_quad_d(&qnf, d_sf);
                size_t fid = bq_alg_pool_add_field(pool, &qnf);
                BrepNfElem el, c_el, s_el;
                nfe_init(&el, qnf.deg);
                nfe_init(&c_el, qnf.deg);
                nfe_init(&s_el, qnf.deg);
                nfe_set_i64(&c_el, qnf.deg, coeff_num, coeff_den);
                nfe_set_sqrt_d(&s_el, &qnf, d_sf);
                nfe_mul(&el, &qnf, &c_el, &s_el);
                BqAlg out = bq_alg_store(pool, fid, &el);
                nfe_clear(&s_el);
                nfe_clear(&c_el);
                nfe_clear(&el);
                nf_clear_field(&qnf);
                return out;
            }
        }
    }
    /* General algebraic radicand: solve x^2 - a = 0, x > 0. */
    BqPolyTermAlg eq_terms[2];
    memset(eq_terms, 0, sizeof(eq_terms));
    eq_terms[0].coeff = bq_alg_from_i64_rat(pool, 1, 1);
    eq_terms[0].exp[0] = 2u;
    eq_terms[1].coeff = bq_alg_neg(pool, a);
    BqPolyAlg eqs[1] = { { eq_terms, 2u } };

    BqPolyTermAlg iq_terms[1];
    memset(iq_terms, 0, sizeof(iq_terms));
    iq_terms[0].coeff = bq_alg_from_i64_rat(pool, 1, 1);
    iq_terms[0].exp[0] = 1u;
    BqSemiAlgIneqAlg ineqs[1] = { { { iq_terms, 1u }, BQ_INEQ_GT } };

    BqPolySysAlg sys = { 1u, eqs, 1u, ineqs, 1u };
    BqVecR sol;
    if (!bq_the_solve_alg(pool, &sys, &sol) || sol.len != 1u) return bq_alg_invalid();
    return sol.items[0];
}

/* ============================================================================
 * 9. Exact Algebraic 3D Primitive Wrappers (`BqAlg` -> `BrepShell`)
 * ============================================================================ */

static inline int bq_nfe_lt_(const BrepNumField *nf,
                             const BrepNfElem *a,
                             const BrepNfElem *b) {
    BrepNfElem diff;
    nfe_init(&diff, nf->deg);
    nfe_sub(&diff, nf, b, a);
    i32 s = nfe_sgn(nf, &diff);
    nfe_clear(&diff);
    return (s > 0) ? 1 : 0;
}

static inline u64 bq_make_box3_alg(BqAlgPool *pool, BrepShell *sh,
                                   BqAlg x0, BqAlg y0, BqAlg z0,
                                   BqAlg x1, BqAlg y1, BqAlg z1) {
    if (!pool || !sh) return BREP_ERR_DEGENERATE;
    BqAlg vals[6] = { x0, y0, z0, x1, y1, z1 };
    BqAlg emb[6];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, vals, 6u, &fid, emb)) return BREP_ERR_DEGENERATE;
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ex0 = pool->elems[emb[0].elem_id];
    const BrepNfElem *ey0 = pool->elems[emb[1].elem_id];
    const BrepNfElem *ez0 = pool->elems[emb[2].elem_id];
    const BrepNfElem *ex1 = pool->elems[emb[3].elem_id];
    const BrepNfElem *ey1 = pool->elems[emb[4].elem_id];
    const BrepNfElem *ez1 = pool->elems[emb[5].elem_id];
    if (!bq_nfe_lt_(nf, ex0, ex1) || !bq_nfe_lt_(nf, ey0, ey1) || !bq_nfe_lt_(nf, ez0, ez1)) {
        return BREP_ERR_DEGENERATE;
    }
    if (nf->kind == BREP_NF_Q) {
        return brep_make_box_rat(sh, *bq_nfe_at_c(ex0, 0u), *bq_nfe_at_c(ey0, 0u),
                                 *bq_nfe_at_c(ez0, 0u), *bq_nfe_at_c(ex1, 0u),
                                 *bq_nfe_at_c(ey1, 0u), *bq_nfe_at_c(ez1, 0u));
    }
    return brep_make_box_nf(sh, nf, ex0, ey0, ez0, ex1, ey1, ez1);
}

static inline u64 bq_make_cyl_z_alg(BqAlgPool *pool, BrepShell *sh,
                                    BqAlg cx, BqAlg cy, BqAlg r,
                                    BqAlg z0, BqAlg z1) {
    if (!pool || !sh) return BREP_ERR_DEGENERATE;
    BqAlg vals[5] = { cx, cy, r, z0, z1 };
    BqAlg emb[5];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, vals, 5u, &fid, emb)) return BREP_ERR_DEGENERATE;
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ecx = pool->elems[emb[0].elem_id];
    const BrepNfElem *ecy = pool->elems[emb[1].elem_id];
    const BrepNfElem *er  = pool->elems[emb[2].elem_id];
    const BrepNfElem *ez0 = pool->elems[emb[3].elem_id];
    const BrepNfElem *ez1 = pool->elems[emb[4].elem_id];
    if (nfe_sgn(nf, er) <= 0 || !bq_nfe_lt_(nf, ez0, ez1)) return BREP_ERR_DEGENERATE;
    return brep_make_cyl_z_nf_elem(sh, nf, ecx, ecy, ez0, ez1, er);
}

static inline u64 bq_make_cone_z_alg(BqAlgPool *pool, BrepShell *sh,
                                     BqAlg cx, BqAlg cy,
                                     BqAlg r0, BqAlg r1,
                                     BqAlg z0, BqAlg z1) {
    if (!pool || !sh) return BREP_ERR_DEGENERATE;
    BqAlg vals[6] = { cx, cy, r0, r1, z0, z1 };
    BqAlg emb[6];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, vals, 6u, &fid, emb)) return BREP_ERR_DEGENERATE;
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ecx = pool->elems[emb[0].elem_id];
    const BrepNfElem *ecy = pool->elems[emb[1].elem_id];
    const BrepNfElem *er0 = pool->elems[emb[2].elem_id];
    const BrepNfElem *er1 = pool->elems[emb[3].elem_id];
    const BrepNfElem *ez0 = pool->elems[emb[4].elem_id];
    const BrepNfElem *ez1 = pool->elems[emb[5].elem_id];
    BrepNfElem rsum;
    nfe_init(&rsum, nf->deg);
    nfe_add(&rsum, nf, er0, er1);
    i32 s_rsum = nfe_sgn(nf, &rsum);
    nfe_clear(&rsum);
    if (nfe_sgn(nf, er0) < 0 || nfe_sgn(nf, er1) < 0 || s_rsum <= 0 ||
        !bq_nfe_lt_(nf, ez0, ez1)) {
        return BREP_ERR_DEGENERATE;
    }
    return brep_make_cone_z_nf_elem(sh, nf, ecx, ecy, ez0, ez1, er0, er1);
}

static inline u64 bq_make_sphere_alg(BqAlgPool *pool, BrepShell *sh,
                                     BqAlg cx, BqAlg cy, BqAlg cz, BqAlg r) {
    if (!pool || !sh) return BREP_ERR_DEGENERATE;
    BqAlg vals[4] = { cx, cy, cz, r };
    BqAlg emb[4];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, vals, 4u, &fid, emb)) return BREP_ERR_DEGENERATE;
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ecx = pool->elems[emb[0].elem_id];
    const BrepNfElem *ecy = pool->elems[emb[1].elem_id];
    const BrepNfElem *ecz = pool->elems[emb[2].elem_id];
    const BrepNfElem *er  = pool->elems[emb[3].elem_id];
    if (nfe_sgn(nf, er) <= 0) return BREP_ERR_DEGENERATE;
    if (nf->kind <= BREP_NF_SQRT2_SQRT3) {
        return brep_make_sphere_nf(sh, nf->kind, *ecx, *ecy, *ecz, *er);
    }
    if (bq_alg_is_pure_rat_(er)) {
        BrepShell unit_sh;
        brep_shell_init(&unit_sh, BREP_NF_Q);
        BrepNfElem z0, r0;
        nfe_init(&z0, 1u);
        nfe_init(&r0, 1u);
        nfe_set_rat(&r0, 1u, bq_nfe_at_c(er, 0u));
        u64 rc = brep_make_sphere_nf(&unit_sh, BREP_NF_Q, z0, z0, z0, r0);
        nfe_clear(&r0);
        nfe_clear(&z0);
        if (rc != BREP_OK) {
            brep_shell_free(&unit_sh);
            return rc;
        }
        BrepNfElem rot[3][3];
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                nfe_init(&rot[i][j], nf->deg);
                if (i == j) nfe_set_i64(&rot[i][j], nf->deg, 1, 1);
            }
        }
        BrepVec3Nf trans;
        nfe_init(&trans.x, nf->deg);
        nfe_init(&trans.y, nf->deg);
        nfe_init(&trans.z, nf->deg);
        nfe_copy(&trans.x, ecx);
        nfe_copy(&trans.y, ecy);
        nfe_copy(&trans.z, ecz);
        rc = brep_shell_transform_field(sh, &unit_sh, nf, rot, &trans);
        bq_vec3_clear(&trans);
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
        }
        brep_shell_free(&unit_sh);
        return rc;
    }
    return BREP_ERR_UNSUPPORTED;
}

static inline u64 bq_make_extrude_poly_z_alg(BqAlgPool *pool, BrepShell *sh,
                                             const BqAlg *xs, const BqAlg *ys,
                                             u32 n_verts, BqAlg z0, BqAlg z1) {
    if (!pool || !sh || !xs || !ys || n_verts < 3u) return BREP_ERR_DEGENERATE;
    size_t n_all = (size_t)n_verts * 2u + 2u;
    BqAlg *vals = (BqAlg *)malloc(n_all * sizeof(BqAlg));
    BqAlg *emb  = (BqAlg *)malloc(n_all * sizeof(BqAlg));
    if (!vals || !emb) {
        free(vals);
        free(emb);
        return BREP_ERR_OOM;
    }
    for (u32 i = 0u; i < n_verts; i++) {
        vals[i] = xs[i];
        vals[(size_t)n_verts + i] = ys[i];
    }
    vals[(size_t)n_verts * 2u] = z0;
    vals[(size_t)n_verts * 2u + 1u] = z1;
    size_t fid = 0u;
    int uok = bq_alg_unify_many(pool, vals, n_all, &fid, emb);
    free(vals);
    if (!uok) {
        free(emb);
        return BREP_ERR_DEGENERATE;
    }
    const BrepNumField *nf = pool->fields[fid];
    const BrepNfElem *ez0 = pool->elems[emb[(size_t)n_verts * 2u].elem_id];
    const BrepNfElem *ez1 = pool->elems[emb[(size_t)n_verts * 2u + 1u].elem_id];
    if (!bq_nfe_lt_(nf, ez0, ez1)) {
        free(emb);
        return BREP_ERR_DEGENERATE;
    }
    BrepNfElem *exs = (BrepNfElem *)malloc((size_t)n_verts * sizeof(BrepNfElem));
    BrepNfElem *eys = (BrepNfElem *)malloc((size_t)n_verts * sizeof(BrepNfElem));
    if (!exs || !eys) {
        free(exs);
        free(eys);
        free(emb);
        return BREP_ERR_OOM;
    }
    for (u32 i = 0u; i < n_verts; i++) {
        nfe_init(&exs[i], nf->deg);
        nfe_init(&eys[i], nf->deg);
        nfe_copy(&exs[i], pool->elems[emb[i].elem_id]);
        nfe_copy(&eys[i], pool->elems[emb[(size_t)n_verts + i].elem_id]);
    }
    u64 rc = brep_make_extruded_poly_z_nf(sh, nf, exs, eys, n_verts, ez0, ez1);
    for (u32 i = 0u; i < n_verts; i++) {
        nfe_clear(&eys[i]);
        nfe_clear(&exs[i]);
    }
    free(eys);
    free(exs);
    free(emb);
    return rc;
}

#ifdef __cplusplus
}
#endif

#endif /* BQ_QUERY_RUNTIME_HELPERS_H */
