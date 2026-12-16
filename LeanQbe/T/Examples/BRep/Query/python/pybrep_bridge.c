/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Thin C11 ctypes bridge exposing opaque-pointer handles to BrepCtx / BrepShell,
 * exact primitives, fail-closed CSG Booleans, topological queries, watertight
 * mesh & STEP AP214 export, exact 2D constraint solving, and 1D #validRange /
 * LeanQbe-verified FLINT QqbarCert & Groebner entrypoints.
 */

#include "brep_exact_core.h"
#include "constraints_solve.h"
#include "query_runtime_helpers.h"

#ifdef BREP_QUERY_USE_FLINT_VR
#include "flint_valid_range.h"
#endif

#ifdef PYBREP_HAVE_FLINT_SOLVE
#include "flint_solve.h"
#endif

#include <math.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define PYB_API __attribute__((visibility("default")))
#else
#define PYB_API
#endif

/* ============================================================================
 * 1. Flat POD ABI Structs (Zero Opaque-Layout Coupling with Wave-2 BRepNF)
 * ============================================================================ */

typedef struct {
    uint64_t d;
    int64_t  x0_num;
    int64_t  x0_den;
    int64_t  x1_num;
    int64_t  x1_den;
    int64_t  y0_num;
    int64_t  y0_den;
    int64_t  y1_num;
    int64_t  y1_den;
    double   dx;
    double   dy;
} PybPt2;

typedef struct {
    int32_t kind;
    int32_t pad;
    int64_t num[6];
    int64_t den[6];
} PybConstraint;

typedef struct {
    uint32_t n_faces;
    uint32_t n_sheets;
    uint32_t n_gverts;
    uint32_t n_gcurves;
    uint32_t n_tverts;
    uint32_t n_tedges;
    uint32_t n_hes;
    uint32_t n_hole_rings;
    int32_t  euler_chi;
    int32_t  genus;
    uint32_t nf_kind;
    uint32_t nf_deg;
    uint64_t nf_quad_d;
    uint64_t nf_quad_d2;
    double   exact_vol;
    double   bbox[6];
} PybShellStats;

typedef struct {
    double   *positions;
    double   *normals;
    uint32_t *face_ids;
    uint32_t  n_tris;
    int32_t   watertight_ok;
} PybMeshBuf;

typedef struct {
    int32_t  ok;
    int32_t  pad;
    uint32_t n_cartesian_points;
    uint32_t n_vertex_points;
    uint32_t n_edge_curves;
    uint32_t n_oriented_edges;
    uint32_t n_edge_loops;
    uint32_t n_advanced_faces;
    uint32_t n_closed_shells;
    uint32_t n_degenerate_edges;
    uint32_t n_naked_edges;
    uint32_t n_broken_loops;
    uint32_t n_collapsed_verts;
    char     fail_reason[256];
    uint32_t x64_verified;
    uint32_t used_export_v2;
    uint32_t pad2;
    uint64_t x64_err_code;
} PybStepOut;
_Static_assert(sizeof(PybStepOut) == 328, "PybStepOut ABI");

typedef struct {
    int32_t  valid;
    uint32_t face_id;
    uint32_t surf_id;
    uint32_t pad;
    double   origin[3];
    double   ax_u[3];
    double   ax_v[3];
    double   normal[3];
    double   plane_d;
    double   z_approx;
} PybFaceQueryOut;

typedef struct {
    int32_t valid;
    int32_t unique;
    double  p0[3];
    double  p1[3];
    double  dir[3];
} PybLineQueryOut;

typedef struct {
    int64_t  lo_num;
    int64_t  lo_den;
    int64_t  hi_num;
    int64_t  hi_den;
    int32_t  is_rational;
    int32_t  is_quad;
    uint64_t quad_d;
    int64_t  quad_r0_num;
    int64_t  quad_r0_den;
    int64_t  quad_r1_num;
    int64_t  quad_r1_den;
    uint64_t barrier_idx;
} PybRoot;

typedef struct {
    int64_t lo_num;
    int64_t lo_den;
    int64_t hi_num;
    int64_t hi_den;
    int32_t lo_closed;
    int32_t hi_closed;
    PybRoot lo_root;
    PybRoot hi_root;
} PybInterval;

typedef struct {
    int64_t num;
    int64_t den;
    int32_t exact_i64;
    int32_t pad;
    double  approx;
} PybFlintRat;

typedef struct {
    PybFlintRat lo;
    PybFlintRat hi;
    double      mid_f64;
    int32_t     is_exact_rat;
    int32_t     pad;
    uint64_t    factor_mask;
} PybFlintRoot;

typedef struct {
    int64_t  coeff;
    uint32_t exp[4];
} PybFlintTerm;

typedef struct {
    int32_t  is_unit_ideal;
    int32_t  probe_in_ideal;
    uint64_t gb_len;
    int32_t  has_uni_poly;
    int32_t  pad;
    uint64_t uni_deg;
} PybFlintGbInfo;

typedef int (*PybParamPredCb)(int64_t num, int64_t den);

/* ============================================================================
 * 2. Internal Helpers
 * ============================================================================ */

static void pyb_set_err(char *buf, size_t sz, const char *msg) {
    if (!buf || sz == 0u) return;
    if (!msg) {
        buf[0] = '\0';
        return;
    }
    size_t len = strlen(msg);
    if (len >= sz) len = sz - 1u;
    memcpy(buf, msg, len);
    buf[len] = '\0';
}

static double pyb_key_to_f64(u64 k) {
    u64 bits = brep_key_to_f64_bits(k);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

static BqPt2 pyb_to_bq_pt2(const PybPt2 *in) {
    BqPt2 pt;
    memset(&pt, 0, sizeof(pt));
    if (!in) return pt;
    pt.d = (in->d == 0ULL) ? 1ULL : in->d;
    pt.x0 = bq_rat_make(in->x0_num, in->x0_den);
    pt.x1 = bq_rat_make(in->x1_num, in->x1_den);
    pt.y0 = bq_rat_make(in->y0_num, in->y0_den);
    pt.y1 = bq_rat_make(in->y1_num, in->y1_den);
    double sd = sqrt((double)pt.d);
    pt.dx = bq_rat_to_double(pt.x0) + bq_rat_to_double(pt.x1) * sd;
    pt.dy = bq_rat_to_double(pt.y0) + bq_rat_to_double(pt.y1) * sd;
    return pt;
}

static void pyb_from_bq_pt2(PybPt2 *out, const BqPt2 *in) {
    memset(out, 0, sizeof(*out));
    if (!in) return;
    out->d = in->d;
    out->x0_num = in->x0.num;
    out->x0_den = in->x0.den;
    out->x1_num = in->x1.num;
    out->x1_den = in->x1.den;
    out->y0_num = in->y0.num;
    out->y0_den = in->y0.den;
    out->y1_num = in->y1.num;
    out->y1_den = in->y1.den;
    out->dx = in->dx;
    out->dy = in->dy;
}

static void pyb_vec3_to_double(const BrepNumField *nf, const BrepVec3Nf *v, double out[3]) {
    out[0] = nfe_to_double(nf, &v->x);
    out[1] = nfe_to_double(nf, &v->y);
    out[2] = nfe_to_double(nf, &v->z);
}

static void pyb_copy_root(PybRoot *dst, const BqRoot *src) {
    memset(dst, 0, sizeof(*dst));
    dst->lo_num = src->lo.num;
    dst->lo_den = src->lo.den;
    dst->hi_num = src->hi.num;
    dst->hi_den = src->hi.den;
    dst->is_rational = src->is_rational;
    dst->is_quad = src->is_quad;
    dst->quad_d = src->quad_d;
    dst->quad_r0_num = src->quad_r0.num;
    dst->quad_r0_den = src->quad_r0.den;
    dst->quad_r1_num = src->quad_r1.num;
    dst->quad_r1_den = src->quad_r1.den;
    dst->barrier_idx = (uint64_t)src->barrier_idx;
}

static const char *pyb_brep_err_name(u64 rc) {
    switch (rc) {
    case BREP_OK: return "BREP_OK";
    case BREP_ERR_OOM: return "BREP_ERR_OOM";
    case BREP_ERR_BUDGET: return "BREP_ERR_BUDGET";
    case BREP_ERR_DEGENERATE: return "BREP_ERR_DEGENERATE";
    case BREP_ERR_UNSUPPORTED: return "BREP_ERR_UNSUPPORTED";
    case BREP_ERR_CAPACITY: return "BREP_ERR_CAPACITY";
    case BREP_ERR_CERT_FAIL: return "BREP_ERR_CERT_FAIL";
    default: return "BREP_ERR_UNKNOWN";
    }
}

/* ============================================================================
 * 3. Capabilities & Lifecycle
 * ============================================================================ */

PYB_API uint32_t pyb_capabilities(void) {
    uint32_t caps = 1u; /* brep_core */
#ifdef BREP_QUERY_USE_FLINT_VR
    caps |= 2u; /* flint_vr */
#endif
#ifdef PYBREP_HAVE_FLINT_SOLVE
    caps |= 4u; /* flint_solve */
#endif
#if defined(BREP_NF_INLINE_DEG) || (defined(BREP_NF_MAX_DEG) && BREP_NF_MAX_DEG > 4)
    caps |= 8u; /* nf_primitive */
#endif
    return caps;
}

PYB_API uint32_t pyb_max_field_deg(void) {
    return (uint32_t)BREP_NF_MAX_DEG;
}

PYB_API void *pyb_ctx_new(void) {
    BrepCtx *ctx = (BrepCtx *)calloc(1u, sizeof(BrepCtx));
    if (!ctx) return NULL;
    if (brep_ctx_init(ctx, 0ULL) != BREP_OK) {
        free(ctx);
        return NULL;
    }
    return (void *)ctx;
}

PYB_API void pyb_ctx_free(void *ctx) {
    free(ctx);
}

PYB_API void pyb_shell_free(void *sh) {
    if (!sh) return;
    BrepShell *s = (BrepShell *)sh;
    brep_shell_free(s);
    free(s);
}

PYB_API void *pyb_translate_rat(const void *sh_in,
                                int64_t dxn, int64_t dxd,
                                int64_t dyn, int64_t dyd,
                                int64_t dzn, int64_t dzd) {
    if (!sh_in || dxd == 0 || dyd == 0 || dzd == 0) return NULL;
    const BrepShell *in = (const BrepShell *)sh_in;
    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) return NULL;

    u32 deg = in->nf.deg;
    if (deg == 0u) deg = 1u;

    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], deg);
            nfe_set_i64(&rot[i][j], deg, (i == j) ? 1 : 0, 1);
        }
    }
    BrepVec3Nf trans;
    nfe_init(&trans.x, deg);
    nfe_init(&trans.y, deg);
    nfe_init(&trans.z, deg);
    nfe_set_i64(&trans.x, deg, dxn, dxd);
    nfe_set_i64(&trans.y, deg, dyn, dyd);
    nfe_set_i64(&trans.z, deg, dzn, dzd);

    u64 rc = brep_shell_transform_field(out, in, &in->nf, rot, &trans);

    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_clear(&rot[i][j]);
        }
    }
    nfe_clear(&trans.x);
    nfe_clear(&trans.y);
    nfe_clear(&trans.z);

    if (rc != BREP_OK) {
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_shell_clone(const void *sh_in) {
    return pyb_translate_rat(sh_in, 0, 1, 0, 1, 0, 1);
}

/* ============================================================================
 * 4. Exact Rational & Algebraic Primitive Constructors
 * ============================================================================ */

PYB_API void *pyb_make_box_rat(int64_t x0n, int64_t x0d,
                               int64_t y0n, int64_t y0d,
                               int64_t z0n, int64_t z0d,
                               int64_t x1n, int64_t x1d,
                               int64_t y1n, int64_t y1d,
                               int64_t z1n, int64_t z1d) {
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    u64 rc = bq_make_box3(
        sh,
        bq_rat_make(x0n, x0d), bq_rat_make(y0n, y0d), bq_rat_make(z0n, z0d),
        bq_rat_make(x1n, x1d), bq_rat_make(y1n, y1d), bq_rat_make(z1n, z1d)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_cyl_z_pt2(const PybPt2 *center,
                                 int64_t z0n, int64_t z0d,
                                 int64_t z1n, int64_t z1d,
                                 int64_t rn, int64_t rd) {
    if (!center) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    BqPt2 pt = pyb_to_bq_pt2(center);
    u64 rc = bq_make_cyl_z_at(
        sh, &pt,
        bq_rat_make(z0n, z0d), bq_rat_make(z1n, z1d), bq_rat_make(rn, rd)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_cyl_z_rat(int64_t cxn, int64_t cxd,
                                 int64_t cyn, int64_t cyd,
                                 int64_t z0n, int64_t z0d,
                                 int64_t z1n, int64_t z1d,
                                 int64_t rn, int64_t rd) {
    PybPt2 center;
    memset(&center, 0, sizeof(center));
    center.d = 1ULL;
    center.x0_num = cxn;
    center.x0_den = cxd;
    center.x1_num = 0;
    center.x1_den = 1;
    center.y0_num = cyn;
    center.y0_den = cyd;
    center.y1_num = 0;
    center.y1_den = 1;
    return pyb_make_cyl_z_pt2(&center, z0n, z0d, z1n, z1d, rn, rd);
}

PYB_API void *pyb_make_cone_z_pt2(const PybPt2 *center,
                                  int64_t z0n, int64_t z0d,
                                  int64_t z1n, int64_t z1d,
                                  int64_t r0n, int64_t r0d,
                                  int64_t r1n, int64_t r1d) {
    if (!center) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    BqPt2 pt = pyb_to_bq_pt2(center);
    u64 rc = bq_make_cone_z_at(
        sh, &pt,
        bq_rat_make(z0n, z0d), bq_rat_make(z1n, z1d),
        bq_rat_make(r0n, r0d), bq_rat_make(r1n, r1d)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_cone_z_rat(int64_t cxn, int64_t cxd,
                                  int64_t cyn, int64_t cyd,
                                  int64_t z0n, int64_t z0d,
                                  int64_t z1n, int64_t z1d,
                                  int64_t r0n, int64_t r0d,
                                  int64_t r1n, int64_t r1d) {
    PybPt2 center;
    memset(&center, 0, sizeof(center));
    center.d = 1ULL;
    center.x0_num = cxn;
    center.x0_den = cxd;
    center.x1_num = 0;
    center.x1_den = 1;
    center.y0_num = cyn;
    center.y0_den = cyd;
    center.y1_num = 0;
    center.y1_den = 1;
    return pyb_make_cone_z_pt2(&center, z0n, z0d, z1n, z1d, r0n, r0d, r1n, r1d);
}

PYB_API void *pyb_make_countersink_pt2(void *ctx,
                                       const PybPt2 *center,
                                       int64_t z_bot_n, int64_t z_bot_d,
                                       int64_t z_cs_bot_n, int64_t z_cs_bot_d,
                                       int64_t z_top_n, int64_t z_top_d,
                                       int64_t r_bore_n, int64_t r_bore_d,
                                       int64_t r_top_n, int64_t r_top_d) {
    if (!ctx || !center) return NULL;
    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    brep_shell_init(sh, BREP_NF_Q);
    BqPt2 pt = pyb_to_bq_pt2(center);
    u64 rc = bq_make_countersink_at(
        (BrepCtx *)ctx, sh, &pt,
        bq_rat_make(z_bot_n, z_bot_d),
        bq_rat_make(z_cs_bot_n, z_cs_bot_d),
        bq_rat_make(z_top_n, z_top_d),
        bq_rat_make(r_bore_n, r_bore_d),
        bq_rat_make(r_top_n, r_top_d)
    );
    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_sphere_rat(int64_t cxn, int64_t cxd,
                                  int64_t cyn, int64_t cyd,
                                  int64_t czn, int64_t czd,
                                  int64_t rn, int64_t rd) {
    BqRat rc_r = bq_rat_make(rn, rd);
    BqRat rc_x = bq_rat_make(cxn, cxd);
    BqRat rc_y = bq_rat_make(cyn, cyd);
    BqRat rc_z = bq_rat_make(czn, czd);
    if (rc_r.den == 0 || rc_r.num <= 0 ||
        rc_x.den == 0 || rc_y.den == 0 || rc_z.den == 0) {
        return NULL;
    }

    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) return NULL;
    BrepNfElem ex, ey, ez, er;
    nfe_init(&ex, 1u);
    nfe_init(&ey, 1u);
    nfe_init(&ez, 1u);
    nfe_init(&er, 1u);
    nfe_set_i64(&ex, 1u, rc_x.num, rc_x.den);
    nfe_set_i64(&ey, 1u, rc_y.num, rc_y.den);
    nfe_set_i64(&ez, 1u, rc_z.num, rc_z.den);
    nfe_set_i64(&er, 1u, rc_r.num, rc_r.den);

    u64 rc = brep_make_sphere_nf(sh, BREP_NF_Q, ex, ey, ez, er);

    nfe_clear(&er);
    nfe_clear(&ez);
    nfe_clear(&ey);
    nfe_clear(&ex);

    if (rc != BREP_OK) {
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_extruded_poly_z_rat(const int64_t *xn, const int64_t *xd,
                                           const int64_t *yn, const int64_t *yd,
                                           uint32_t n_verts,
                                           int64_t z0n, int64_t z0d,
                                           int64_t z1n, int64_t z1d) {
    if (!xn || !xd || !yn || !yd || n_verts < 3u) return NULL;
    BqRat rz0 = bq_rat_make(z0n, z0d);
    BqRat rz1 = bq_rat_make(z1n, z1d);
    if (rz0.den == 0 || rz1.den == 0 || bq_rat_cmp(rz0, rz1) >= 0) return NULL;

    BrepBigRat *xs = (BrepBigRat *)calloc(n_verts, sizeof(BrepBigRat));
    BrepBigRat *ys = (BrepBigRat *)calloc(n_verts, sizeof(BrepBigRat));
    if (!xs || !ys) {
        free(xs);
        free(ys);
        return NULL;
    }
    int ok = 1;
    for (uint32_t i = 0u; i < n_verts; i++) {
        br_init(&xs[i]);
        br_init(&ys[i]);
        BqRat rx = bq_rat_make(xn[i], xd[i]);
        BqRat ry = bq_rat_make(yn[i], yd[i]);
        if (rx.den == 0 || ry.den == 0) {
            ok = 0;
        } else {
            br_set_i64(&xs[i], rx.num, rx.den);
            br_set_i64(&ys[i], ry.num, ry.den);
        }
    }
    BrepBigRat bz0, bz1;
    br_init(&bz0);
    br_init(&bz1);
    br_set_i64(&bz0, rz0.num, rz0.den);
    br_set_i64(&bz1, rz1.num, rz1.den);

    BrepShell *sh = NULL;
    if (ok) {
        sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
        if (sh) {
            u64 rc = brep_make_extruded_poly_z_rat(sh, xs, ys, n_verts, bz0, bz1);
            if (rc != BREP_OK) {
                brep_shell_free(sh);
                free(sh);
                sh = NULL;
            }
        }
    }

    for (uint32_t i = 0u; i < n_verts; i++) {
        br_clear(&xs[i]);
        br_clear(&ys[i]);
    }
    free(xs);
    free(ys);
    br_clear(&bz0);
    br_clear(&bz1);
    return (void *)sh;
}

/* ============================================================================
 * 5. Fail-Closed CSG Boolean & Exact Topological Queries
 * ============================================================================ */

PYB_API void *pyb_boolean_op(void *ctx_in, const void *a_in, const void *b_in,
                             uint64_t op, int *cert_ok_out,
                             char *err_buf, size_t err_sz) {
    if (cert_ok_out) *cert_ok_out = 0;
    pyb_set_err(err_buf, err_sz, "");
    if (!ctx_in || !a_in || !b_in) {
        pyb_set_err(err_buf, err_sz, "null context or shell argument");
        return NULL;
    }
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *a = (const BrepShell *)a_in;
    const BrepShell *b = (const BrepShell *)b_in;

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        pyb_set_err(err_buf, err_sz, "out of memory allocating output shell");
        return NULL;
    }
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, out, &wit, a, b, op);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        brep_shell_free(out);
        free(out);
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_boolean_exec failed: %s", pyb_brep_err_name(rc));
        pyb_set_err(err_buf, err_sz, msg);
        return NULL;
    }

    BrepCertReport cert;
    memset(&cert, 0, sizeof(cert));
    u64 crc = brep_cert_check(ctx, &cert, &wit, out, a, b);
    brep_witness_free(&wit);

    if (crc != BREP_OK || cert.status != BREP_OK) {
        brep_shell_free(out);
        free(out);
        if (cert.fail_reason[0] != '\0') {
            pyb_set_err(err_buf, err_sz, cert.fail_reason);
        } else {
            char msg[128];
            snprintf(msg, sizeof(msg), "brep_cert_check failed: %s", pyb_brep_err_name(crc));
            pyb_set_err(err_buf, err_sz, msg);
        }
        return NULL;
    }

    if (cert_ok_out) *cert_ok_out = 1;
    return (void *)out;
}

PYB_API int32_t pyb_query_top_face(const void *sh_in,
                                   int64_t dx, int64_t dy, int64_t dz,
                                   int32_t require_unique,
                                   PybFaceQueryOut *out) {
    if (!sh_in || !out) return 0;
    memset(out, 0, sizeof(*out));
    const BrepShell *sh = (const BrepShell *)sh_in;
    BrepQueryFaceResult res;
    brep_query_face_result_init(&res, sh->nf.deg > 0u ? sh->nf.deg : 1u);
    u64 rc = brep_query_extreme_planar_face(sh, dx, dy, dz, require_unique != 0, &res);
    int32_t ok = (rc == BREP_OK && res.valid) ? 1 : 0;
    if (ok) {
        out->valid = 1;
        out->face_id = res.face_id;
        out->surf_id = res.surf_id;
        pyb_vec3_to_double(&sh->nf, &res.orig, out->origin);
        pyb_vec3_to_double(&sh->nf, &res.ax_u, out->ax_u);
        pyb_vec3_to_double(&sh->nf, &res.ax_v, out->ax_v);
        pyb_vec3_to_double(&sh->nf, &res.normal, out->normal);
        out->plane_d = nfe_to_double(&sh->nf, &res.plane_d);
        out->z_approx = res.z_approx;
    }
    brep_query_face_result_clear(&res);
    return ok;
}

PYB_API int32_t pyb_query_touch_line(void *ctx_in,
                                     const void *a_in, const void *b_in,
                                     PybLineQueryOut *out) {
    if (!ctx_in || !a_in || !b_in || !out) return 0;
    memset(out, 0, sizeof(*out));
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *a = (const BrepShell *)a_in;
    const BrepShell *b = (const BrepShell *)b_in;

    BrepNumField joined;
    if (!nf_join_fields(&joined, &a->nf, &b->nf)) return 0;
    BrepQueryLineResult res;
    brep_query_line_result_init(&res, joined.deg > 0u ? joined.deg : 1u);
    u64 rc = brep_query_touch_line(ctx, a, b, &res);
    int32_t ok = (rc == BREP_OK && res.valid && res.unique) ? 1 : 0;
    if (rc == BREP_OK && res.valid) {
        out->valid = 1;
        out->unique = res.unique ? 1 : 0;
        pyb_vec3_to_double(&joined, &res.p0, out->p0);
        pyb_vec3_to_double(&joined, &res.p1, out->p1);
        pyb_vec3_to_double(&joined, &res.dir, out->dir);
    }
    brep_query_line_result_clear(&res);
    nf_clear_field(&joined);
    return ok;
}

PYB_API int32_t pyb_query_touch_face(void *ctx_in,
                                     const void *a_in, const void *b_in,
                                     PybFaceQueryOut *out) {
    if (!ctx_in || !a_in || !b_in || !out) return 0;
    memset(out, 0, sizeof(*out));
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *a = (const BrepShell *)a_in;
    const BrepShell *b = (const BrepShell *)b_in;

    BrepNumField joined;
    if (!nf_join_fields(&joined, &a->nf, &b->nf)) return 0;
    BrepQueryFaceResult res;
    brep_query_face_result_init(&res, joined.deg > 0u ? joined.deg : 1u);
    u64 rc = brep_query_touch_face(ctx, a, b, &res, NULL);
    int32_t ok = (rc == BREP_OK && res.valid) ? 1 : 0;
    if (ok) {
        out->valid = 1;
        out->face_id = res.face_id;
        out->surf_id = res.surf_id;
        pyb_vec3_to_double(&joined, &res.orig, out->origin);
        pyb_vec3_to_double(&joined, &res.ax_u, out->ax_u);
        pyb_vec3_to_double(&joined, &res.ax_v, out->ax_v);
        pyb_vec3_to_double(&joined, &res.normal, out->normal);
        out->plane_d = nfe_to_double(&joined, &res.plane_d);
        out->z_approx = res.z_approx;
    }
    brep_query_face_result_clear(&res);
    nf_clear_field(&joined);
    return ok;
}

PYB_API int32_t pyb_point_in_solid_rat(void *ctx_in, const void *sh_in,
                                       int64_t xn, int64_t xd,
                                       int64_t yn, int64_t yd,
                                       int64_t zn, int64_t zd) {
    if (!ctx_in || !sh_in) return -1;
    BqRat rx = bq_rat_make(xn, xd);
    BqRat ry = bq_rat_make(yn, yd);
    BqRat rz = bq_rat_make(zn, zd);
    if (rx.den == 0 || ry.den == 0 || rz.den == 0) return -1;

    BrepVec3Nf probe;
    if (!bq_vec3_init_rat(&probe, 1u, rx, ry, rz)) {
        bq_vec3_clear(&probe);
        return -1;
    }
    i32 res = bq_probe_point_in_solid_((BrepCtx *)ctx_in, (const BrepShell *)sh_in, &probe);
    bq_vec3_clear(&probe);
    return (int32_t)res;
}

PYB_API int32_t pyb_orient3d_i64(int64_t ax, int64_t ay, int64_t az,
                                 int64_t bx, int64_t by, int64_t bz,
                                 int64_t cx, int64_t cy, int64_t cz,
                                 int64_t dx, int64_t dy, int64_t dz) {
    return (int32_t)brep_orient3d_i64(ax, ay, az, bx, by, bz, cx, cy, cz, dx, dy, dz);
}

/* Exact Q(sqrt(d)) high-cancellation sign probe for benchmarks (e.g. Lucas-Fibonacci) */
PYB_API int32_t pyb_quad_sgn_i64(int64_t a_num, int64_t a_den,
                                 int64_t b_num, int64_t b_den,
                                 uint64_t d) {
    return (int32_t)bq_quad_sgn(bq_rat_make(a_num, a_den), bq_rat_make(b_num, b_den), d);
}

/* ============================================================================
 * 6. Shell Stats, Watertight Mesh Export & STEP AP214 Export
 * ============================================================================ */

PYB_API int32_t pyb_shell_stats(const void *sh_in, PybShellStats *out) {
    if (!sh_in || !out) return 0;
    memset(out, 0, sizeof(*out));
    const BrepShell *sh = (const BrepShell *)sh_in;

    out->n_faces = sh->n_faces;
    out->n_sheets = sh->n_sheets;
    out->n_gverts = sh->n_gverts;
    out->n_gcurves = sh->n_gcurves;
    out->n_tverts = sh->n_tverts;
    out->n_tedges = sh->n_tedges;
    out->n_hes = sh->n_hes;

    uint32_t total_rings = 0u;
    int32_t total_chi = 0;
    int32_t total_genus = 0;
    for (u32 i = 0u; i < sh->n_sheets; i++) {
        total_rings += sh->sheets[i].n_hole_rings;
        total_chi += sh->sheets[i].euler_chi;
        total_genus += sh->sheets[i].genus;
    }
    out->n_hole_rings = total_rings;
    out->euler_chi = total_chi;
    out->genus = total_genus;

    out->nf_kind = (uint32_t)sh->nf.kind;
    out->nf_deg = sh->nf.deg;
    out->nf_quad_d = sh->nf.quad_d;
    out->nf_quad_d2 = sh->nf.quad_d2;
    out->exact_vol = (sh->n_faces > 0u) ? brep_shell_exact_volume(sh) : 0.0;

    if (sh->n_faces > 0u) {
        out->bbox[0] = pyb_key_to_f64(sh->bbox.xmin_k);
        out->bbox[1] = pyb_key_to_f64(sh->bbox.ymin_k);
        out->bbox[2] = pyb_key_to_f64(sh->bbox.zmin_k);
        out->bbox[3] = pyb_key_to_f64(sh->bbox.xmax_k);
        out->bbox[4] = pyb_key_to_f64(sh->bbox.ymax_k);
        out->bbox[5] = pyb_key_to_f64(sh->bbox.zmax_k);
    }
    return 1;
}

PYB_API int32_t pyb_export_mesh(void *ctx_in, const void *sh_in,
                                uint32_t segs_per_quad, PybMeshBuf *out) {
    if (!ctx_in || !sh_in || !out) return 0;
    memset(out, 0, sizeof(*out));
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *sh = (const BrepShell *)sh_in;

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 rc = brep_export_mesh(ctx, &mesh, sh, segs_per_quad > 0u ? segs_per_quad : 16u, 0ULL);
    if (rc != BREP_OK) {
        brep_mesh_free(&mesh);
        return 0;
    }

    int32_t wt = 0;
    if (mesh.n_tris > 0u) {
        u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);
        wt = (wrc == BREP_OK) ? 1 : 0;
    }

    if (mesh.n_tris == 0u) {
        out->n_tris = 0u;
        out->watertight_ok = wt;
        brep_mesh_free(&mesh);
        return 1;
    }

    size_t n = (size_t)mesh.n_tris;
    double *pos = (double *)malloc(n * 9u * sizeof(double));
    double *nrm = (double *)malloc(n * 9u * sizeof(double));
    uint32_t *fids = (uint32_t *)malloc(n * sizeof(uint32_t));
    if (!pos || !nrm || !fids) {
        free(pos);
        free(nrm);
        free(fids);
        brep_mesh_free(&mesh);
        return 0;
    }

    for (size_t i = 0u; i < n; i++) {
        const BrepTri *t = &mesh.tris[i];
        double *p = pos + i * 9u;
        p[0] = t->a[0]; p[1] = t->a[1]; p[2] = t->a[2];
        p[3] = t->b[0]; p[4] = t->b[1]; p[5] = t->b[2];
        p[6] = t->c[0]; p[7] = t->c[1]; p[8] = t->c[2];

        double nx = t->n[0], ny = t->n[1], nz = t->n[2];
        double nl = sqrt(nx * nx + ny * ny + nz * nz);
        if (nl > 1e-30) {
            nx /= nl;
            ny /= nl;
            nz /= nl;
        }
        double *q = nrm + i * 9u;
        q[0] = nx; q[1] = ny; q[2] = nz;
        q[3] = nx; q[4] = ny; q[5] = nz;
        q[6] = nx; q[7] = ny; q[8] = nz;

        fids[i] = t->face_id;
    }

    brep_mesh_free(&mesh);
    out->positions = pos;
    out->normals = nrm;
    out->face_ids = fids;
    out->n_tris = (uint32_t)n;
    out->watertight_ok = wt;
    return 1;
}

PYB_API void pyb_free_mesh(PybMeshBuf *buf) {
    if (!buf) return;
    free(buf->positions);
    free(buf->normals);
    free(buf->face_ids);
    memset(buf, 0, sizeof(*buf));
}

/* ============================================================================
 * 6b. Verified x86-64 STEP Export, #validMap2D, SLVS1/SLVS2 Krawczyk & Telemetry
 * ============================================================================ */

static _Atomic uint64_t g_pyb_step_x64_mask = 0ULL;
static _Atomic uint64_t g_pyb_step_x64_calls = 0ULL;
static _Atomic uint64_t g_pyb_vm2d_x64_mask = 0ULL;
static _Atomic uint64_t g_pyb_vm2d_x64_calls = 0ULL;
static _Atomic uint64_t g_pyb_slvs1_x64_mask = 0ULL;
static _Atomic uint64_t g_pyb_slvs1_x64_calls = 0ULL;
static _Atomic uint64_t g_pyb_slvs2_x64_mask = 0ULL;
static _Atomic uint64_t g_pyb_slvs2_x64_calls = 0ULL;

static inline uint32_t pyb_popcount64_(uint64_t x) {
    uint32_t c = 0u;
    while (x != 0ULL) { x &= (x - 1ULL); c++; }
    return c;
}

/* Canonical STEP v2 structs come from runtime/brep_step_v2_proto.h via brep_exact_core.h */
typedef BrepStepVert PybStepVertX64;
typedef BrepStepEdge PybStepEdgeX64;
typedef BrepStepHe   PybStepHeX64;
typedef BrepStepLoop PybStepLoopX64;
typedef BrepStepFace PybStepFaceX64;
typedef BrepStepDesc PybStepDescX64;

typedef struct {
    uint32_t u_lo;
    uint32_t u_hi;
    uint32_t u_sample;
    uint32_t proj_nonzero;
    uint32_t pad0;
    uint32_t pad1;
    uint32_t pad2;
    uint32_t pad3;
} PybVm2dFiber;

typedef struct {
    uint32_t u_lo;
    uint32_t u_hi;
    uint32_t v_lo;
    uint32_t v_hi;
    uint32_t u_sample;
    uint32_t v_sample;
    uint32_t fiber_idx;
    uint32_t status;
    uint32_t sample_valid;
    uint32_t barriers_nonzero;
    uint32_t pad0;
    uint32_t pad1;
} PybVm2dCell;

_Static_assert(sizeof(PybVm2dFiber) == 32, "PybVm2dFiber ABI");
_Static_assert(sizeof(PybVm2dCell) == 48, "PybVm2dCell ABI");

typedef struct {
    uint32_t active_mask;
    uint32_t total_distinct_syms;
    uint64_t total_calls;
    uint64_t pure_gpr_fn_mask;
    uint32_t pure_gpr_distinct;
    uint32_t pad0;
    uint64_t pure_gpr_calls;
    uint64_t cs_fn_mask;
    uint32_t cs_distinct;
    uint32_t pad1;
    uint64_t cs_calls;
    uint64_t cs_fallbacks;
    uint64_t step_fn_mask;
    uint32_t step_distinct;
    uint32_t pad2;
    uint64_t step_calls;
    uint64_t vm2d_fn_mask;
    uint32_t vm2d_distinct;
    uint32_t pad3;
    uint64_t vm2d_calls;
    uint64_t slvs1_fn_mask;
    uint32_t slvs1_distinct;
    uint32_t pad4;
    uint64_t slvs1_calls;
    uint64_t slvs2_fn_mask;
    uint32_t slvs2_distinct;
    uint32_t pad5;
    uint64_t slvs2_calls;
    uint64_t stepv_fn_mask;
    uint32_t stepv_distinct;
    uint32_t pad6;
    uint64_t stepv_calls;
} PybVerifiedX64Stats;

#ifdef BREP_LINK_VERIFIED_STEP_X64

static int64_t pyb_f64_to_um_(double x) {
    if (!isfinite(x)) return 0;
    if (x > 1e12) x = 1e12;
    if (x < -1e12) x = -1e12;
    return (int64_t)llround(x * 1e6);
}

static uint64_t pyb_f64_to_u64_um_(double x) {
    if (!isfinite(x) || x <= 0.0) return 0ULL;
    if (x > 1e12) x = 1e12;
    long long v = llround(x * 1e6);
    return (v > 0) ? (uint64_t)v : 0ULL;
}

typedef struct {
    PybStepVertX64 *verts;
    PybStepEdgeX64 *edges;
    PybStepHeX64   *hes;
    PybStepLoopX64 *loops;
    PybStepFaceX64 *faces;
    PybStepDescX64  desc;
} PybStepOwnedX64;

static void pyb_step_owned_free_(PybStepOwnedX64 *o) {
    if (!o) return;
    free(o->verts);
    free(o->edges);
    free(o->hes);
    free(o->loops);
    free(o->faces);
    memset(o, 0, sizeof(*o));
}

/* Convert BrepShell into canonical LP64 PybStepDescX64.
 * Returns 1 if canonicalized, 2 if shell contains unsupported closed/degenerate
 * pole topology (skip canonical x64 check), 0 on OOM. */
static int pyb_step_x64_build_desc_(const BrepShell *sh, PybStepOwnedX64 *out) {
    memset(out, 0, sizeof(*out));
    if (!sh || sh->n_gverts == 0u || sh->n_gcurves == 0u ||
        sh->n_hes == 0u || sh->n_faces == 0u || sh->n_sheets == 0u) {
        return 2;
    }

    uint32_t *edge_map = (uint32_t *)malloc(sh->n_gcurves * sizeof(uint32_t));
    if (!edge_map) return 0;
    uint32_t n_edges = 0u;
    for (uint32_t i = 0u; i < sh->n_gcurves; i++) {
        const BrepGeomCurve *gc = &sh->gcurves[i];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts ||
            gc->v_start == gc->v_end) {
            edge_map[i] = UINT32_MAX;
        } else {
            edge_map[i] = n_edges++;
        }
    }
    if (n_edges == 0u) {
        free(edge_map);
        return 2;
    }

    out->verts = (PybStepVertX64 *)calloc(sh->n_gverts, sizeof(PybStepVertX64));
    out->edges = (PybStepEdgeX64 *)calloc(n_edges, sizeof(PybStepEdgeX64));
    out->faces = (PybStepFaceX64 *)calloc(sh->n_faces, sizeof(PybStepFaceX64));
    uint8_t *he_vis = (uint8_t *)calloc(sh->n_hes, 1u);
    if (!out->verts || !out->edges || !out->faces || !he_vis) {
        free(he_vis);
        free(edge_map);
        pyb_step_owned_free_(out);
        return 0;
    }

    for (uint32_t i = 0u; i < sh->n_gverts; i++) {
        out->verts[i].geom_vert_id = (uint64_t)i;
        out->verts[i].x_um = pyb_f64_to_um_(sh->gverts[i].dx);
        out->verts[i].y_um = pyb_f64_to_um_(sh->gverts[i].dy);
        out->verts[i].z_um = pyb_f64_to_um_(sh->gverts[i].dz);
    }

    for (uint32_t i = 0u; i < sh->n_gcurves; i++) {
        uint32_t ei = edge_map[i];
        if (ei == UINT32_MAX) continue;
        const BrepGeomCurve *gc = &sh->gcurves[i];
        if (gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) {
            free(he_vis);
            free(edge_map);
            pyb_step_owned_free_(out);
            return 0;
        }
        double dx = sh->gverts[gc->v_end].dx - sh->gverts[gc->v_start].dx;
        double dy = sh->gverts[gc->v_end].dy - sh->gverts[gc->v_start].dy;
        double dz = sh->gverts[gc->v_end].dz - sh->gverts[gc->v_start].dz;
        double len = sqrt(dx * dx + dy * dy + dz * dz);
        double inv = (len > 1e-30) ? (1.0 / len) : 1.0;
        uint64_t lum = pyb_f64_to_u64_um_(len);
        if (lum == 0ULL) lum = 1ULL;
        out->edges[ei].geom_edge_id = (uint64_t)ei;
        out->edges[ei].v_start = gc->v_start;
        out->edges[ei].v_end = gc->v_end;
        out->edges[ei].dir_x_um = pyb_f64_to_um_(dx * inv);
        out->edges[ei].dir_y_um = pyb_f64_to_um_(dy * inv);
        out->edges[ei].dir_z_um = pyb_f64_to_um_(dz * inv);
        out->edges[ei].len_um = lum;
        out->edges[ei].curve_kind = 1u;
        out->edges[ei].flags = 0u;
        out->edges[ei].pad = 0ULL;
    }

    uint32_t he_cap = sh->n_hes + 16u;
    uint32_t lp_cap = sh->n_faces * 2u + 16u;
    uint32_t n_hes = 0u;
    uint32_t n_loops = 0u;
    out->hes = (PybStepHeX64 *)calloc(he_cap, sizeof(PybStepHeX64));
    out->loops = (PybStepLoopX64 *)calloc(lp_cap, sizeof(PybStepLoopX64));
    if (!out->hes || !out->loops) {
        free(he_vis);
        free(edge_map);
        pyb_step_owned_free_(out);
        return 0;
    }

    int noncanonical = 0;
    for (uint32_t fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs) {
            free(he_vis);
            free(edge_map);
            pyb_step_owned_free_(out);
            return 0;
        }
        const BrepSurf *s = &sh->surfs[f->surf_id];
        uint32_t lp_start = n_loops;
        for (uint32_t h = 0u; h < sh->n_hes; h++) {
            if (he_vis[h] || sh->hes[h].face_id != fi) continue;
            uint32_t cur = h, guard = 0u;
            uint32_t hs_start = n_hes;
            uint32_t is_outer = (sh->hes[h].loop_idx == 0u) ? 1u : 0u;
            while (cur < sh->n_hes && !he_vis[cur] && guard++ <= sh->n_hes) {
                he_vis[cur] = 1u;
                uint32_t gcid = sh->hes[cur].geom_curve_id;
                if (gcid < sh->n_gcurves && edge_map[gcid] != UINT32_MAX) {
                    const BrepGeomCurve *gc = &sh->gcurves[gcid];
                    uint32_t sn = (sh->hes[cur].src_geom_vert == gc->v_start &&
                                   sh->hes[cur].dst_geom_vert == gc->v_end) ? 1u : 0u;
                    if (n_hes == he_cap) {
                        he_cap *= 2u;
                        PybStepHeX64 *nh = (PybStepHeX64 *)realloc(
                            out->hes, he_cap * sizeof(PybStepHeX64));
                        if (!nh) {
                            free(he_vis);
                            free(edge_map);
                            pyb_step_owned_free_(out);
                            return 0;
                        }
                        out->hes = nh;
                    }
                    out->hes[n_hes].geom_edge_id = edge_map[gcid];
                    out->hes[n_hes].sense = sn;
                    out->hes[n_hes].loop_id = n_loops;
                    out->hes[n_hes].pad = 0u;
                    n_hes++;
                }
                uint32_t nxt = sh->hes[cur].next_he;
                if (nxt >= sh->n_hes) {
                    free(he_vis);
                    free(edge_map);
                    pyb_step_owned_free_(out);
                    return 0;
                }
                cur = nxt;
                if (cur == h) break;
            }
            uint32_t hc = n_hes - hs_start;
            if (hc >= 2u) {
                if (n_loops == lp_cap) {
                    lp_cap *= 2u;
                    PybStepLoopX64 *nl = (PybStepLoopX64 *)realloc(
                        out->loops, lp_cap * sizeof(PybStepLoopX64));
                    if (!nl) {
                        free(he_vis);
                        free(edge_map);
                        pyb_step_owned_free_(out);
                        return 0;
                    }
                    out->loops = nl;
                }
                out->loops[n_loops].he_start = hs_start;
                out->loops[n_loops].he_cnt = hc;
                out->loops[n_loops].is_outer = is_outer;
                out->loops[n_loops].face_id = fi;
                n_loops++;
            } else if (hc > 0u) {
                noncanonical = 1;
            }
        }
        uint32_t lc = n_loops - lp_start;
        if (lc == 0u) noncanonical = 1;

        double o[3] = {0.0, 0.0, 0.0}, ax[3] = {0.0, 0.0, 1.0}, e1[3] = {1.0, 0.0, 0.0};
        pyb_vec3_to_double(&sh->nf, &s->origin, o);
        pyb_vec3_to_double(&sh->nf, &s->axis, ax);
        pyb_vec3_to_double(&sh->nf, &s->e1, e1);
        double al = sqrt(ax[0]*ax[0] + ax[1]*ax[1] + ax[2]*ax[2]);
        if (al > 1e-30) { ax[0] /= al; ax[1] /= al; ax[2] /= al; }
        double el = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
        if (el > 1e-30) { e1[0] /= el; e1[1] /= el; e1[2] /= el; }

        uint32_t sk = 0u;
        if (s->kind == BREP_SURF_PLANE) sk = 1u;
        else if (s->kind == BREP_SURF_CYLINDER) sk = 2u;
        else if (s->kind == BREP_SURF_SPHERE) sk = 3u;
        else if (s->kind == BREP_SURF_CONE) sk = 4u;
        else if (s->kind == BREP_SURF_TORUS) sk = 5u;

        out->faces[fi].face_id = fi;
        out->faces[fi].sheet_id = f->sheet_id;
        out->faces[fi].surf_kind = sk;
        out->faces[fi].orient = (f->orient >= 0) ? 1u : 0u;
        out->faces[fi].loop_start = lp_start;
        out->faces[fi].loop_cnt = lc;
        out->faces[fi].orig_x_um = pyb_f64_to_um_(o[0]);
        out->faces[fi].orig_y_um = pyb_f64_to_um_(o[1]);
        out->faces[fi].orig_z_um = pyb_f64_to_um_(o[2]);
        out->faces[fi].ax_x_um = pyb_f64_to_um_(ax[0]);
        out->faces[fi].ax_y_um = pyb_f64_to_um_(ax[1]);
        out->faces[fi].ax_z_um = pyb_f64_to_um_(ax[2]);
        out->faces[fi].ref_x_um = pyb_f64_to_um_(e1[0]);
        out->faces[fi].ref_y_um = pyb_f64_to_um_(e1[1]);
        out->faces[fi].ref_z_um = pyb_f64_to_um_(e1[2]);
        out->faces[fi].r_major_um = pyb_f64_to_u64_um_(nfe_to_double(&sh->nf, &s->r_major));
        out->faces[fi].r_minor_um = pyb_f64_to_u64_um_(nfe_to_double(&sh->nf, &s->r_minor));
        out->faces[fi].pad0 = 0ULL;
        out->faces[fi].pad1 = 0ULL;
    }

    free(he_vis);
    free(edge_map);
    if (noncanonical || n_hes == 0u || n_loops == 0u) {
        pyb_step_owned_free_(out);
        return 2;
    }

    out->desc.verts = out->verts;
    out->desc.n_verts = (uint64_t)sh->n_gverts;
    out->desc.edges = out->edges;
    out->desc.n_edges = (uint64_t)n_edges;
    out->desc.hes = out->hes;
    out->desc.n_hes = (uint64_t)n_hes;
    out->desc.loops = out->loops;
    out->desc.n_loops = (uint64_t)n_loops;
    out->desc.faces = out->faces;
    out->desc.n_faces = (uint64_t)sh->n_faces;
    out->desc.n_sheets = (uint64_t)sh->n_sheets;
    out->desc.flags = 0ULL;
    return 1;
}

static int pyb_step_x64_validate_shell_(const BrepShell *sh) {
    PybStepOwnedX64 owned;
    int brc = pyb_step_x64_build_desc_(sh, &owned);
    if (brc == 2) return 1; /* non-canonical pole/closed-curve shell */
    if (brc == 0) return 0; /* OOM */

    atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 1ULL << 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_step_x64_calls, 1ULL, memory_order_relaxed);
    uint64_t rc1 = leanqbe_brep_step_validate_verts_edges(&owned.desc);
    if (rc1 != BREP_OK) {
        pyb_step_owned_free_(&owned);
        return 0;
    }
    atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 1ULL << 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_step_x64_calls, 1ULL, memory_order_relaxed);
    uint64_t rc2 = leanqbe_brep_step_validate_topo(&owned.desc);
    if (rc2 != BREP_OK) {
        pyb_step_owned_free_(&owned);
        return 0;
    }
    atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 1ULL << 2, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_step_x64_calls, 1ULL, memory_order_relaxed);
    uint64_t rc3 = leanqbe_brep_step_validate_loops(&owned.desc);
    if (rc3 != BREP_OK) {
        pyb_step_owned_free_(&owned);
        return 0;
    }

    /* Also run verified x86-64 canonical STEP emitter live into bounded buffer (fail-closed)! */
    if (owned.desc.n_verts > 1000000ULL || owned.desc.n_edges > 1000000ULL ||
        owned.desc.n_hes > 2000000ULL || owned.desc.n_loops > 1000000ULL ||
        owned.desc.n_faces > 1000000ULL || owned.desc.n_sheets > 100000ULL) {
        pyb_step_owned_free_(&owned);
        return 0;
    }
    size_t cap = 4096u + (size_t)owned.desc.n_verts * 192u +
                 (size_t)owned.desc.n_edges * 320u +
                 (size_t)owned.desc.n_hes * 96u +
                 (size_t)owned.desc.n_loops * 128u +
                 (size_t)owned.desc.n_faces * 512u +
                 (size_t)owned.desc.n_sheets * 256u;
    uint8_t *tmp = (uint8_t *)malloc(cap);
    if (!tmp) {
        pyb_step_owned_free_(&owned);
        return 0;
    }
    uint64_t out_len = 0ULL;
    atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 1ULL << 3, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_step_x64_calls, 1ULL, memory_order_relaxed);
    uint64_t rc4 = leanqbe_brep_step_export_canonical(&owned.desc, tmp, (uint64_t)cap,
                                                      &out_len);
    free(tmp);
    if (rc4 != BREP_OK || out_len == 0ULL) {
        pyb_step_owned_free_(&owned);
        return 0;
    }

    pyb_step_owned_free_(&owned);
    return 1;
}
#endif

#ifdef BREP_LINK_VERIFIED_VM2D_X64
extern uint64_t leanqbe_bq_check_vm2d_cell_bounds(const PybVm2dCell *cell);
extern uint64_t leanqbe_bq_check_vm2d_fiber_partition(const PybVm2dFiber *fibers,
                                                      uint64_t n_fibers,
                                                      uint64_t dom_u_lo,
                                                      uint64_t dom_u_hi);
extern uint64_t leanqbe_bq_check_vm2d_cover_all(const PybVm2dFiber *fibers,
                                                uint64_t n_fibers,
                                                const PybVm2dCell *cells,
                                                uint64_t n_cells,
                                                uint64_t dom_v_lo,
                                                uint64_t dom_v_hi);
#endif

#ifdef BREP_LINK_VERIFIED_SLVS1_X64
extern uint64_t leanqbe_slvs1_expected_bytes(uint64_t flags, uint64_t n_vars,
                                             uint64_t m_eqs, uint64_t n_nodes,
                                             uint64_t n_consts, uint64_t n_guards);
extern uint64_t leanqbe_slvs1_scratch_bytes(uint64_t flags, uint64_t n_vars,
                                            uint64_t m_eqs, uint64_t n_nodes);
extern uint64_t leanqbe_slvs1_check_krawczyk_iv64(const uint8_t *in_buf, uint64_t in_len,
                                                  uint8_t *scr_buf, uint64_t scr_len,
                                                  uint8_t *out_buf, uint64_t out_len);
#endif

#ifdef BREP_LINK_VERIFIED_SLVS2_X64
extern uint64_t leanqbe_slvs2_expected_bytes(uint64_t flags, uint64_t n_vars,
                                             uint64_t m_eqs, uint64_t n_nodes,
                                             uint64_t n_consts, uint64_t n_guards);
extern uint64_t leanqbe_slvs2_scratch_bytes(uint64_t flags, uint64_t n_vars,
                                            uint64_t m_eqs, uint64_t n_nodes);
extern uint64_t leanqbe_slvs2_check_krawczyk_iv64(const uint8_t *in_buf, uint64_t in_len,
                                                  uint8_t *scr_buf, uint64_t scr_len,
                                                  uint8_t *out_buf, uint64_t out_len);
extern void leanqbe_slvs2_ball_sin_cos(BrepFb64 *s_out, BrepFb64 *c_out,
                                       const BrepFb64 *x, BrepFb64 *work);
extern void leanqbe_slvs2_ball_asin(BrepFb64 *res, const BrepFb64 *a, BrepFb64 *work);
extern void leanqbe_slvs2_ball_acos(BrepFb64 *res, const BrepFb64 *a, BrepFb64 *work);
#endif

PYB_API int32_t pyb_export_step_canonical_x64(const void *sh_in, uint8_t *buf,
                                              size_t cap, size_t *out_len) {
    if (out_len) *out_len = 0u;
#ifdef BREP_LINK_VERIFIED_STEP_X64
    if (!sh_in || !buf || cap == 0u || !out_len) return 0;
    PybStepOwnedX64 owned;
    int brc = pyb_step_x64_build_desc_((const BrepShell *)sh_in, &owned);
    if (brc != 1) return 0;
    uint64_t len64 = 0ULL;
    atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 1ULL << 3, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_step_x64_calls, 1ULL, memory_order_relaxed);
    uint64_t rc = leanqbe_brep_step_export_canonical(&owned.desc, buf, (uint64_t)cap, &len64);
    pyb_step_owned_free_(&owned);
    if (rc != BREP_OK) return 0;
    *out_len = (size_t)len64;
    return 1;
#else
    (void)sh_in; (void)buf; (void)cap;
    return 0;
#endif
}

PYB_API uint64_t pyb_check_vm2d_cell_bounds(const PybVm2dCell *cell) {
#ifdef BREP_LINK_VERIFIED_VM2D_X64
    if (!cell) return 0ULL;
    atomic_fetch_or_explicit(&g_pyb_vm2d_x64_mask, 1ULL << 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_vm2d_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_bq_check_vm2d_cell_bounds(cell);
#else
    (void)cell;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_check_vm2d_fiber_partition(const PybVm2dFiber *fibers, uint64_t n_fibers,
                                                uint64_t dom_u_lo, uint64_t dom_u_hi) {
#ifdef BREP_LINK_VERIFIED_VM2D_X64
    if (!fibers || n_fibers == 0ULL) return 0ULL;
    atomic_fetch_or_explicit(&g_pyb_vm2d_x64_mask, 1ULL << 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_vm2d_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_bq_check_vm2d_fiber_partition(fibers, n_fibers, dom_u_lo, dom_u_hi);
#else
    (void)fibers; (void)n_fibers; (void)dom_u_lo; (void)dom_u_hi;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_check_vm2d_cover_all(const PybVm2dFiber *fibers, uint64_t n_fibers,
                                          const PybVm2dCell *cells, uint64_t n_cells,
                                          uint64_t dom_v_lo, uint64_t dom_v_hi) {
#ifdef BREP_LINK_VERIFIED_VM2D_X64
    if (!fibers || !cells || n_fibers == 0ULL || n_cells == 0ULL) return 0ULL;
    atomic_fetch_or_explicit(&g_pyb_vm2d_x64_mask, 1ULL << 2, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_vm2d_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_bq_check_vm2d_cover_all(fibers, n_fibers, cells, n_cells, dom_v_lo, dom_v_hi);
#else
    (void)fibers; (void)n_fibers; (void)cells; (void)n_cells; (void)dom_v_lo; (void)dom_v_hi;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs1_expected_bytes(uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
                                          uint64_t n_nodes, uint64_t n_consts,
                                          uint64_t n_guards) {
#ifdef BREP_LINK_VERIFIED_SLVS1_X64
    atomic_fetch_or_explicit(&g_pyb_slvs1_x64_mask, 1ULL << 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs1_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs1_expected_bytes(flags, n_vars, m_eqs, n_nodes, n_consts, n_guards);
#else
    (void)flags; (void)n_vars; (void)m_eqs; (void)n_nodes; (void)n_consts; (void)n_guards;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs1_scratch_bytes(uint64_t flags, uint64_t n_vars,
                                         uint64_t m_eqs, uint64_t n_nodes) {
#ifdef BREP_LINK_VERIFIED_SLVS1_X64
    atomic_fetch_or_explicit(&g_pyb_slvs1_x64_mask, 1ULL << 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs1_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs1_scratch_bytes(flags, n_vars, m_eqs, n_nodes);
#else
    (void)flags; (void)n_vars; (void)m_eqs; (void)n_nodes;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs1_check_krawczyk_iv64(const uint8_t *in_buf, uint64_t in_len,
                                               uint8_t *scr_buf, uint64_t scr_len,
                                               uint8_t *out_buf, uint64_t out_len) {
#ifdef BREP_LINK_VERIFIED_SLVS1_X64
    if (!in_buf || !scr_buf || !out_buf) return 0ULL;
    atomic_fetch_or_explicit(&g_pyb_slvs1_x64_mask, 1ULL << 2, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs1_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs1_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf, out_len);
#else
    (void)in_buf; (void)in_len; (void)scr_buf; (void)scr_len; (void)out_buf; (void)out_len;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs2_expected_bytes(uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
                                          uint64_t n_nodes, uint64_t n_consts,
                                          uint64_t n_guards) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 0, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs2_expected_bytes(flags, n_vars, m_eqs, n_nodes, n_consts, n_guards);
#else
    (void)flags; (void)n_vars; (void)m_eqs; (void)n_nodes; (void)n_consts; (void)n_guards;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs2_scratch_bytes(uint64_t flags, uint64_t n_vars,
                                         uint64_t m_eqs, uint64_t n_nodes) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs2_scratch_bytes(flags, n_vars, m_eqs, n_nodes);
#else
    (void)flags; (void)n_vars; (void)m_eqs; (void)n_nodes;
    return 0ULL;
#endif
}

PYB_API uint64_t pyb_slvs2_check_krawczyk_iv64(const uint8_t *in_buf, uint64_t in_len,
                                               uint8_t *scr_buf, uint64_t scr_len,
                                               uint8_t *out_buf, uint64_t out_len) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    if (!in_buf || !scr_buf || !out_buf) return 0ULL;
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 2, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    return leanqbe_slvs2_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf, out_len);
#else
    (void)in_buf; (void)in_len; (void)scr_buf; (void)scr_len; (void)out_buf; (void)out_len;
    return 0ULL;
#endif
}

PYB_API int32_t pyb_slvs2_ball_sin_cos(BrepFb64 *s_out, BrepFb64 *c_out,
                                       const BrepFb64 *x) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    if (!x || (!s_out && !c_out)) return 0;
    BrepFb64 work[24];
    memset(work, 0, sizeof(work));
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 3, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    leanqbe_slvs2_ball_sin_cos(s_out, c_out, x, work);
    return 1;
#else
    (void)s_out; (void)c_out; (void)x;
    return 0;
#endif
}

PYB_API int32_t pyb_slvs2_ball_asin(BrepFb64 *res, const BrepFb64 *a) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    if (!res || !a) return 0;
    BrepFb64 work[24];
    memset(work, 0, sizeof(work));
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 4, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    leanqbe_slvs2_ball_asin(res, a, work);
    return 1;
#else
    (void)res; (void)a;
    return 0;
#endif
}

PYB_API int32_t pyb_slvs2_ball_acos(BrepFb64 *res, const BrepFb64 *a) {
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    if (!res || !a) return 0;
    BrepFb64 work[24];
    memset(work, 0, sizeof(work));
    atomic_fetch_or_explicit(&g_pyb_slvs2_x64_mask, 1ULL << 5, memory_order_relaxed);
    atomic_fetch_add_explicit(&g_pyb_slvs2_x64_calls, 1ULL, memory_order_relaxed);
    leanqbe_slvs2_ball_acos(res, a, work);
    return 1;
#else
    (void)res; (void)a;
    return 0;
#endif
}

PYB_API uint32_t pyb_verified_x64_active_mask(void) {
    uint32_t mask = 0u;
#ifdef BREP_LINK_VERIFIED_X64
    mask |= 1u << 0;
#endif
#ifdef BQ_LINK_VERIFIED_X64
    mask |= 1u << 1;
#endif
#ifdef BREP_LINK_VERIFIED_STEP_X64
    mask |= 1u << 2;
#endif
#ifdef BREP_LINK_VERIFIED_VM2D_X64
    mask |= 1u << 3;
#endif
#ifdef BREP_LINK_VERIFIED_SLVS1_X64
    mask |= 1u << 4;
#endif
#ifdef BREP_LINK_VERIFIED_RUR_NFP_X64
    mask |= 1u << 5;
#endif
#ifdef BREP_LINK_VERIFIED_SLVS2_X64
    mask |= 1u << 6;
#endif
#if defined(BREP_LINK_VERIFIED_STEP_VERIFY_X64) || defined(BREP_LINK_VERIFIED_X64_STEP_V2)
    mask |= 1u << 7;
#endif
    return mask;
}

PYB_API void pyb_verified_x64_stats(void *ctx_in, PybVerifiedX64Stats *out) {
    if (!out) return;
    memset(out, 0, sizeof(*out));
    out->active_mask = pyb_verified_x64_active_mask();

    if (ctx_in) {
        const BrepCtx *ctx = (const BrepCtx *)ctx_in;
        out->pure_gpr_fn_mask = ctx->x64_stats.fn_mask;
        out->pure_gpr_distinct = brep_x64_stats_distinct(&ctx->x64_stats);
        out->pure_gpr_calls = brep_x64_stats_total(&ctx->x64_stats);
    }

    BqX64CallStats cs;
    bq_x64_stats_get(&cs);
    out->cs_fn_mask = cs.fn_mask;
    out->cs_distinct = cs.distinct_fns;
    out->cs_calls = cs.total_calls;
    out->cs_fallbacks = cs.fallback_calls;

    out->step_fn_mask = atomic_load_explicit(&g_pyb_step_x64_mask, memory_order_relaxed);
    out->step_distinct = pyb_popcount64_(out->step_fn_mask);
    out->step_calls = atomic_load_explicit(&g_pyb_step_x64_calls, memory_order_relaxed);

    out->vm2d_fn_mask = atomic_load_explicit(&g_pyb_vm2d_x64_mask, memory_order_relaxed);
    out->vm2d_distinct = pyb_popcount64_(out->vm2d_fn_mask);
    out->vm2d_calls = atomic_load_explicit(&g_pyb_vm2d_x64_calls, memory_order_relaxed);

    out->slvs1_fn_mask = atomic_load_explicit(&g_pyb_slvs1_x64_mask, memory_order_relaxed);
    out->slvs1_distinct = pyb_popcount64_(out->slvs1_fn_mask);
    out->slvs1_calls = atomic_load_explicit(&g_pyb_slvs1_x64_calls, memory_order_relaxed);

    out->slvs2_fn_mask = atomic_load_explicit(&g_pyb_slvs2_x64_mask, memory_order_relaxed);
    out->slvs2_distinct = pyb_popcount64_(out->slvs2_fn_mask);
    out->slvs2_calls = atomic_load_explicit(&g_pyb_slvs2_x64_calls, memory_order_relaxed);

    u64 sv_exp = 0ULL, sv_ver = 0ULL;
    brep_step_v2_global_stats(&sv_exp, &sv_ver);
    out->stepv_calls = sv_ver;
    out->stepv_fn_mask = (sv_ver > 0ULL) ? 1ULL : 0ULL;
    out->stepv_distinct = (sv_ver > 0ULL) ? 1u : 0u;

    out->total_distinct_syms = out->pure_gpr_distinct + out->cs_distinct +
                               out->step_distinct + out->vm2d_distinct +
                               out->slvs1_distinct + out->slvs2_distinct +
                               out->stepv_distinct;
    out->total_calls = out->pure_gpr_calls + out->cs_calls +
                       out->step_calls + out->vm2d_calls +
                       out->slvs1_calls + out->slvs2_calls +
                       out->stepv_calls;
}

PYB_API void pyb_verified_x64_stats_reset(void *ctx_in) {
    if (ctx_in) {
        BrepCtx *ctx = (BrepCtx *)ctx_in;
        memset(&ctx->x64_stats, 0, sizeof(ctx->x64_stats));
        ctx->stat_verified_x64_calls = 0ULL;
    }
    bq_x64_stats_reset();
    brep_step_v2_global_stats_reset();
    atomic_store_explicit(&g_pyb_step_x64_mask, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_step_x64_calls, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_vm2d_x64_mask, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_vm2d_x64_calls, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_slvs1_x64_mask, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_slvs1_x64_calls, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_slvs2_x64_mask, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_pyb_slvs2_x64_calls, 0ULL, memory_order_relaxed);
}

PYB_API int32_t pyb_export_step_ex(const void *sh_in, const char *path,
                                   int32_t ap242, PybStepOut *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!sh_in || !path || path[0] == '\0') {
        if (out) pyb_set_err(out->fail_reason, sizeof(out->fail_reason), "invalid shell or path");
        return 0;
    }
    const BrepShell *sh = (const BrepShell *)sh_in;
    u64 exp_before = 0ULL, ver_before = 0ULL, exp_after = 0ULL, ver_after = 0ULL;
    brep_step_v2_global_stats(&exp_before, &ver_before);
    u64 flags = ap242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214;
    u64 erc = brep_export_step_verified_v2(NULL, sh, path, "PyBRepQuery", flags);
    brep_step_v2_global_stats(&exp_after, &ver_after);
    if (erc != BREP_OK) {
        if (out) {
            char msg[128];
            snprintf(msg, sizeof(msg), "brep_export_step_verified_v2 failed: %s",
                     pyb_brep_err_name(erc));
            pyb_set_err(out->fail_reason, sizeof(out->fail_reason), msg);
        }
        return 0;
    }

    BrepStepVerifyReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 vrc = brep_verify_step_watertight(path, sh, &rep);
    int32_t ok = (vrc == BREP_OK && rep.ok &&
                  rep.n_naked_edges == 0u &&
                  rep.n_collapsed_verts == 0u &&
                  rep.n_broken_loops == 0u) ? 1 : 0;

#ifdef BREP_LINK_VERIFIED_STEP_X64
    if (ok) {
        if (exp_after > exp_before) {
            atomic_fetch_or_explicit(&g_pyb_step_x64_mask, 0xFULL, memory_order_relaxed);
            atomic_fetch_add_explicit(&g_pyb_step_x64_calls, exp_after - exp_before,
                                      memory_order_relaxed);
        } else if (!pyb_step_x64_validate_shell_(sh)) {
            ok = 0;
            pyb_set_err(rep.fail_reason, sizeof(rep.fail_reason),
                        "verified x86-64 STEP topology/loop validator rejected shell");
        }
    }
#endif

    if (out) {
        out->ok = ok;
        out->n_cartesian_points = rep.n_cartesian_points;
        out->n_vertex_points = rep.n_vertex_points;
        out->n_edge_curves = rep.n_edge_curves;
        out->n_oriented_edges = rep.n_oriented_edges;
        out->n_edge_loops = rep.n_edge_loops;
        out->n_advanced_faces = rep.n_advanced_faces;
        out->n_closed_shells = rep.n_closed_shells;
        out->n_degenerate_edges = rep.n_degenerate_edges;
        out->n_naked_edges = rep.n_naked_edges;
        out->n_broken_loops = rep.n_broken_loops;
        out->n_collapsed_verts = rep.n_collapsed_verts;
        pyb_set_err(out->fail_reason, sizeof(out->fail_reason), rep.fail_reason);
        out->x64_verified = (rep.x64_verified || (ok && ver_after > ver_before)) ? 1u : 0u;
        out->used_export_v2 = (exp_after > exp_before) ? 1u : 0u;
        out->x64_err_code = rep.x64_err_code;
    }
    return ok;
}

PYB_API int32_t pyb_export_step(const void *sh_in, const char *path, PybStepOut *out) {
    return pyb_export_step_ex(sh_in, path, 0, out);
}

PYB_API int32_t pyb_verify_step_file_x64(const char *path, int32_t strict, PybStepOut *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!path || path[0] == '\0') {
        if (out) pyb_set_err(out->fail_reason, sizeof(out->fail_reason), "invalid path");
        return 0;
    }
    BrepStepVerifyReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 vrc = brep_verify_step_file_x64(NULL, path, strict ? 1ULL : 0ULL, &rep);
    int32_t ok = (vrc == BREP_OK && rep.ok) ? 1 : 0;
    if (out) {
        out->ok = ok;
        out->x64_verified = rep.x64_verified;
        out->x64_err_code = rep.x64_err_code;
        pyb_set_err(out->fail_reason, sizeof(out->fail_reason), rep.fail_reason);
    }
    return ok;
}

/* ============================================================================
 * 7. Exact 2D Algebraic Constraint Solver
 * ============================================================================ */

static int pyb_convert_constraints(const PybConstraint *in, uint32_t n_cs,
                                   BqConstraint **out_ptr) {
    *out_ptr = NULL;
    if (n_cs == 0u) return 1;
    if (!in) return 0;
    BqConstraint *arr = (BqConstraint *)calloc(n_cs, sizeof(BqConstraint));
    if (!arr) return 0;

    for (uint32_t i = 0u; i < n_cs; i++) {
        const PybConstraint *c = &in[i];
        BqConstraintKind k = (BqConstraintKind)c->kind;
        switch (k) {
        case BQ_C_LINE_EQ:
            arr[i] = bq_c_line_eq(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2])
            );
            break;
        case BQ_C_CIRCLE_EQ:
            arr[i] = bq_c_circle_eq(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2])
            );
            break;
        case BQ_C_LEFT_OF:
            arr[i] = bq_c_left_of(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2]),
                bq_rat_make(c->num[3], c->den[3])
            );
            break;
        case BQ_C_RIGHT_OF:
            arr[i] = bq_c_right_of(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2]),
                bq_rat_make(c->num[3], c->den[3])
            );
            break;
        case BQ_C_BETWEEN:
            arr[i] = bq_c_between(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2]),
                bq_rat_make(c->num[3], c->den[3])
            );
            break;
        case BQ_C_SAME_SIDE:
            arr[i] = bq_c_same_side(
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2]),
                bq_rat_make(c->num[3], c->den[3]),
                bq_rat_make(c->num[4], c->den[4]),
                bq_rat_make(c->num[5], c->den[5])
            );
            break;
        case BQ_C_HALFSPACE_GT:
        case BQ_C_HALFSPACE_GE:
        case BQ_C_HALFSPACE_LT:
        case BQ_C_HALFSPACE_LE:
            arr[i] = bq_c_halfspace(
                k,
                bq_rat_make(c->num[0], c->den[0]),
                bq_rat_make(c->num[1], c->den[1]),
                bq_rat_make(c->num[2], c->den[2])
            );
            break;
        default:
            free(arr);
            return 0;
        }
    }
    *out_ptr = arr;
    return 1;
}

PYB_API int32_t pyb_solve_2d(const PybConstraint *cs, uint32_t n_cs,
                             PybPt2 *pts_out, uint32_t max_pts, uint32_t *n_out) {
    if (!n_out) return 0;
    *n_out = 0u;
    BqConstraint *bcs = NULL;
    if (!pyb_convert_constraints(cs, n_cs, &bcs)) return 0;

    BqPt2 *bpts = (max_pts > 0u) ? (BqPt2 *)calloc(max_pts, sizeof(BqPt2)) : NULL;
    if (max_pts > 0u && !bpts) {
        free(bcs);
        return 0;
    }

    size_t n_found = 0u;
    int ok = bq_solve_2d(bcs, (size_t)n_cs, bpts, (size_t)max_pts, &n_found);
    if (ok) {
        *n_out = (uint32_t)n_found;
        if (pts_out && bpts) {
            uint32_t n_copy = (n_found < (size_t)max_pts) ? (uint32_t)n_found : max_pts;
            for (uint32_t i = 0u; i < n_copy; i++) {
                pyb_from_bq_pt2(&pts_out[i], &bpts[i]);
            }
        }
    }
    free(bpts);
    free(bcs);
    return ok ? 1 : 0;
}

PYB_API int32_t pyb_the_point_2d(const PybConstraint *cs, uint32_t n_cs, PybPt2 *pt_out) {
    if (!pt_out) return 0;
    memset(pt_out, 0, sizeof(*pt_out));
    BqConstraint *bcs = NULL;
    if (!pyb_convert_constraints(cs, n_cs, &bcs)) return 0;
    BqPt2 bpt;
    memset(&bpt, 0, sizeof(bpt));
    int ok = bq_the_point_2d(bcs, (size_t)n_cs, &bpt);
    if (ok) pyb_from_bq_pt2(pt_out, &bpt);
    free(bcs);
    return ok ? 1 : 0;
}

/* ============================================================================
 * 8. Exact 1D #validRange & Direct LeanQbe-Verified FLINT Wrappers
 * ============================================================================ */

typedef struct {
    PybParamPredCb fn;
} PybPredTrampoline;

static int pyb_pred_trampoline(int64_t num, int64_t den, void *user) {
    const PybPredTrampoline *tr = (const PybPredTrampoline *)user;
    return (tr && tr->fn) ? tr->fn(num, den) : 0;
}

PYB_API int32_t pyb_valid_range_1d(const int64_t *all_coeffs,
                                   const uint32_t *offsets,
                                   const uint32_t *degs,
                                   uint32_t n_barriers,
                                   int64_t dom_lo_n, int64_t dom_lo_d,
                                   int64_t dom_hi_n, int64_t dom_hi_d,
                                   PybParamPredCb pred,
                                   PybInterval *ivs_out, uint32_t max_ivs,
                                   uint32_t *n_ivs_out,
                                   char *fmt_buf, size_t fmt_sz) {
    if (!pred || !n_ivs_out) return 0;
    *n_ivs_out = 0u;
    if (fmt_buf && fmt_sz > 0u) fmt_buf[0] = '\0';

    BqPolyI64 *barriers = NULL;
    if (n_barriers > 0u) {
        if (!all_coeffs || !offsets || !degs) return 0;
        barriers = (BqPolyI64 *)calloc(n_barriers, sizeof(BqPolyI64));
        if (!barriers) return 0;
        for (uint32_t i = 0u; i < n_barriers; i++) {
            barriers[i].coeffs = all_coeffs + offsets[i];
            barriers[i].deg = (size_t)degs[i];
        }
    }

    uint32_t cap = (max_ivs > 0u) ? max_ivs : 1u;
    BqInterval *bivs = (BqInterval *)calloc(cap, sizeof(BqInterval));
    if (!bivs) {
        free(barriers);
        return 0;
    }

    PybPredTrampoline tr = { pred };
    size_t n_ivs = 0u;
    int ok = bq_valid_range_1d(
        barriers, (size_t)n_barriers,
        bq_rat_make(dom_lo_n, dom_lo_d),
        bq_rat_make(dom_hi_n, dom_hi_d),
        pyb_pred_trampoline, &tr,
        bivs, (size_t)cap, &n_ivs
    );

    if (ok) {
        *n_ivs_out = (uint32_t)n_ivs;
        uint32_t n_copy = (n_ivs < (size_t)max_ivs) ? (uint32_t)n_ivs : max_ivs;
        if (ivs_out) {
            for (uint32_t i = 0u; i < n_copy; i++) {
                memset(&ivs_out[i], 0, sizeof(ivs_out[i]));
                ivs_out[i].lo_num = bivs[i].lo.num;
                ivs_out[i].lo_den = bivs[i].lo.den;
                ivs_out[i].hi_num = bivs[i].hi.num;
                ivs_out[i].hi_den = bivs[i].hi.den;
                ivs_out[i].lo_closed = bivs[i].lo_closed;
                ivs_out[i].hi_closed = bivs[i].hi_closed;
                pyb_copy_root(&ivs_out[i].lo_root, &bivs[i].lo_root);
                pyb_copy_root(&ivs_out[i].hi_root, &bivs[i].hi_root);
            }
        }
        if (fmt_buf && fmt_sz > 0u) {
            uint32_t n_fmt = (n_ivs < (size_t)cap) ? (uint32_t)n_ivs : cap;
            bq_intervals_snprint(bivs, (size_t)n_fmt, fmt_buf, fmt_sz);
        }
    }

    free(bivs);
    free(barriers);
    return ok ? 1 : 0;
}

PYB_API int32_t pyb_flint_isolate_factors_i64(const int64_t *all_coeffs,
                                              const uint32_t *offsets,
                                              const uint32_t *degs,
                                              uint32_t n_factors,
                                              PybFlintRoot *roots_out,
                                              uint32_t max_roots,
                                              uint32_t *n_roots_out,
                                              PybFlintRat *samples_out,
                                              uint32_t max_samples,
                                              uint32_t *n_samples_out) {
#ifdef BREP_QUERY_USE_FLINT_VR
    if (!n_roots_out || !n_samples_out) return FLINT_VR_ERR_INPUT;
    *n_roots_out = 0u;
    *n_samples_out = 0u;
    if (n_factors > 0u && (!all_coeffs || !offsets || !degs)) {
        return FLINT_VR_ERR_INPUT;
    }

    FlintVrPolyI64 *facs = NULL;
    if (n_factors > 0u) {
        facs = (FlintVrPolyI64 *)calloc(n_factors, sizeof(FlintVrPolyI64));
        if (!facs) return FLINT_VR_ERR_OOM;
        for (uint32_t i = 0u; i < n_factors; i++) {
            facs[i].coeffs = all_coeffs + offsets[i];
            facs[i].deg = (size_t)degs[i];
        }
    }

    if (max_roots == UINT32_MAX) {
        free(facs);
        return FLINT_VR_ERR_INPUT;
    }
    size_t max_sz = (size_t)-1;
    size_t rcap = (max_roots > 0u) ? (size_t)max_roots : 1u;
    size_t scap = ((size_t)max_samples > rcap + 1u) ? (size_t)max_samples : (rcap + 1u);
    if (rcap > max_sz / sizeof(FlintVrRoot) || scap > max_sz / sizeof(FlintVrRat)) {
        free(facs);
        return FLINT_VR_ERR_OOM;
    }
    FlintVrRoot *froots = (FlintVrRoot *)calloc(rcap, sizeof(FlintVrRoot));
    FlintVrRat *fsamples = (FlintVrRat *)calloc(scap, sizeof(FlintVrRat));
    if (!froots || !fsamples) {
        free(fsamples);
        free(froots);
        free(facs);
        return FLINT_VR_ERR_OOM;
    }

    FlintVrResult res;
    memset(&res, 0, sizeof(res));
    res.roots = froots;
    res.max_roots = (size_t)rcap;
    res.samples = fsamples;

    int rc = flint_vr_isolate_factors_i64(facs, (size_t)n_factors, &res);
    if (rc == FLINT_VR_OK) {
        *n_roots_out = (uint32_t)res.n_roots;
        *n_samples_out = (uint32_t)res.n_samples;
        if (roots_out) {
            uint32_t nr = (res.n_roots < (size_t)max_roots) ? (uint32_t)res.n_roots : max_roots;
            for (uint32_t i = 0u; i < nr; i++) {
                memset(&roots_out[i], 0, sizeof(roots_out[i]));
                roots_out[i].lo.num = froots[i].lo.num;
                roots_out[i].lo.den = froots[i].lo.den;
                roots_out[i].lo.exact_i64 = froots[i].lo.exact_i64;
                roots_out[i].lo.approx = froots[i].lo.approx;
                roots_out[i].hi.num = froots[i].hi.num;
                roots_out[i].hi.den = froots[i].hi.den;
                roots_out[i].hi.exact_i64 = froots[i].hi.exact_i64;
                roots_out[i].hi.approx = froots[i].hi.approx;
                roots_out[i].mid_f64 = froots[i].mid_f64;
                roots_out[i].is_exact_rat = froots[i].is_exact_rat;
                roots_out[i].factor_mask = froots[i].factor_mask;
            }
        }
        if (samples_out) {
            uint32_t ns = (res.n_samples < (size_t)max_samples)
                              ? (uint32_t)res.n_samples
                              : max_samples;
            for (uint32_t i = 0u; i < ns; i++) {
                memset(&samples_out[i], 0, sizeof(samples_out[i]));
                samples_out[i].num = fsamples[i].num;
                samples_out[i].den = fsamples[i].den;
                samples_out[i].exact_i64 = fsamples[i].exact_i64;
                samples_out[i].approx = fsamples[i].approx;
            }
        }
    }

    free(fsamples);
    free(froots);
    free(facs);
    return (int32_t)rc;
#else
    (void)all_coeffs; (void)offsets; (void)degs; (void)n_factors;
    (void)roots_out; (void)max_roots; (void)n_roots_out;
    (void)samples_out; (void)max_samples; (void)n_samples_out;
    return -99;
#endif
}

PYB_API int32_t pyb_flint_buchberger_elim_i64(uint32_t nvars,
                                              const PybFlintTerm *all_terms,
                                              const uint32_t *gen_offsets,
                                              const uint32_t *gen_lens,
                                              uint32_t n_gens,
                                              const PybFlintTerm *probe_terms,
                                              uint32_t n_probe_terms,
                                              int64_t *uni_coeffs_out,
                                              uint32_t max_uni_deg,
                                              PybFlintGbInfo *info_out) {
#ifdef BREP_QUERY_USE_FLINT_VR
    if (!info_out || nvars == 0u || nvars > 4u || n_gens == 0u) {
        return FLINT_VR_ERR_INPUT;
    }
    if (!all_terms || !gen_offsets || !gen_lens) {
        return FLINT_VR_ERR_INPUT;
    }
    memset(info_out, 0, sizeof(*info_out));

    size_t max_sz = (size_t)-1;
    size_t total_terms = 0u;
    for (uint32_t i = 0u; i < n_gens; i++) {
        if (gen_lens[i] > 0u) {
            size_t off = (size_t)gen_offsets[i];
            size_t len = (size_t)gen_lens[i];
            if (off > max_sz - len) {
                return FLINT_VR_ERR_INPUT;
            }
            size_t end = off + len;
            if (end > total_terms) total_terms = end;
        }
    }
    FlintVrTerm *fterms = (total_terms > 0u)
                              ? (FlintVrTerm *)calloc(total_terms, sizeof(FlintVrTerm))
                              : NULL;
    FlintVrMpolyI64 *fgens = (FlintVrMpolyI64 *)calloc(n_gens, sizeof(FlintVrMpolyI64));
    if ((total_terms > 0u && !fterms) || !fgens) {
        free(fterms);
        free(fgens);
        return FLINT_VR_ERR_OOM;
    }
    for (size_t t = 0u; t < total_terms; t++) {
        fterms[t].coeff = all_terms[t].coeff;
        for (int v = 0; v < 4; v++) fterms[t].exp[v] = all_terms[t].exp[v];
    }
    for (uint32_t i = 0u; i < n_gens; i++) {
        fgens[i].terms = (gen_lens[i] > 0u) ? (fterms + gen_offsets[i]) : NULL;
        fgens[i].n_terms = (size_t)gen_lens[i];
    }

    FlintVrTerm *fprobe_terms = NULL;
    FlintVrMpolyI64 fprobe;
    const FlintVrMpolyI64 *probe_ptr = NULL;
    if (probe_terms && n_probe_terms > 0u) {
        fprobe_terms = (FlintVrTerm *)calloc(n_probe_terms, sizeof(FlintVrTerm));
        if (!fprobe_terms) {
            free(fterms);
            free(fgens);
            return FLINT_VR_ERR_OOM;
        }
        for (uint32_t t = 0u; t < n_probe_terms; t++) {
            fprobe_terms[t].coeff = probe_terms[t].coeff;
            for (int v = 0; v < 4; v++) fprobe_terms[t].exp[v] = probe_terms[t].exp[v];
        }
        fprobe.terms = fprobe_terms;
        fprobe.n_terms = (size_t)n_probe_terms;
        probe_ptr = &fprobe;
    }

    FlintVrGbInfo finfo;
    memset(&finfo, 0, sizeof(finfo));
    int rc = flint_vr_buchberger_elim_i64(
        nvars, fgens, (size_t)n_gens, probe_ptr,
        uni_coeffs_out, (size_t)max_uni_deg, &finfo
    );
    if (rc == FLINT_VR_OK) {
        info_out->is_unit_ideal = finfo.is_unit_ideal;
        info_out->probe_in_ideal = finfo.probe_in_ideal;
        info_out->gb_len = (uint64_t)finfo.gb_len;
        info_out->has_uni_poly = finfo.has_uni_poly;
        info_out->uni_deg = (uint64_t)finfo.uni_deg;
    }

    free(fprobe_terms);
    free(fterms);
    free(fgens);
    return (int32_t)rc;
#else
    (void)nvars; (void)all_terms; (void)gen_offsets; (void)gen_lens; (void)n_gens;
    (void)probe_terms; (void)n_probe_terms; (void)uni_coeffs_out;
    (void)max_uni_deg; (void)info_out;
    return -99;
#endif
}
