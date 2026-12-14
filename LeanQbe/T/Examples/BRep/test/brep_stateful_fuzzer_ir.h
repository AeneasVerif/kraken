/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stateful CSG Fuzzer IR, Number-Field / Rigid-Transform Helpers,
 * 10-Family Shape Builder, and Declarative JSON Trace Codec.
 */
#ifndef BREP_STATEFUL_FUZZER_IR_H
#define BREP_STATEFUL_FUZZER_IR_H

#include "../runtime/brep_exact_core.h"
#include "../runtime/brep_minkowski.h"
#include "../runtime/brep_profiles.h"

#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define FUZZ_MAX_STEPS 8u
#define FUZZ_MAX_FAIL_LOG 1024u

/* ============================================================================
 * 1. Program IR, Classifications & Coverage Counters
 * ============================================================================ */
typedef struct {
    i64 num;
    i64 den;
} RatVal;

typedef enum {
    FT_Q           = 0,
    FT_SQRT2       = 1,
    FT_SQRT3       = 2,
    FT_SQRT2_SQRT3 = 3,
    FT_PRIM5       = 4,
    FT_COUNT       = 5
} FieldTag;

typedef enum {
    SHAPE_BOX         = 0,
    SHAPE_CYL         = 1,
    SHAPE_CONE        = 2,
    SHAPE_SPHERE      = 3,
    SHAPE_TORUS       = 4,
    SHAPE_WEDGE       = 5,
    SHAPE_PROFILE_ARC = 6,
    SHAPE_REVOLVE     = 7,
    SHAPE_ROUNDED_BOX = 8,
    SHAPE_CAPSULE     = 9,
    SHAPE_COUNT       = 10
} ShapeKind;

typedef enum {
    OP_INIT         = 0,
    OP_UNION        = 1,
    OP_INTERSECT    = 2,
    OP_DIFF         = 3,
    OP_RDIFF        = 4,
    OP_MIRROR       = 5,
    OP_POLAR_ARRAY  = 6,
    OP_LINEAR_ARRAY = 7,
    OP_TRANSFORM    = 8,
    OP_MINK_DILATE  = 9,
    OP_MINK_OPEN    = 10,
    OP_MINK_CLOSE   = 11,
    OP_MINK_SHELL   = 12,
    OP_COUNT        = 13
} OpKind;

typedef enum {
    BIAS_COPLANAR_FLUSH    = 0,
    BIAS_COAXIAL_TANGENT   = 1,
    BIAS_THIN_SLIT_GAP     = 2,
    BIAS_FLOAT_SKETCH_SNAP = 3,
    BIAS_CROSS_FIELD_JOIN  = 4,
    BIAS_MIRROR_ARRAY      = 5,
    BIAS_TILTED_CUT        = 6,
    BIAS_PINCH_EDGE_VERTEX = 7,
    BIAS_MINKOWSKI_OP      = 8,
    BIAS_GENERAL_OVERLAP   = 9,
    BIAS_COUNT             = 10
} ContactBias;

typedef enum {
    CLS_VERIFIED_OK             = 0,
    CLS_FAIL_CLOSED_UNSUPPORTED = 1,
    CLS_CERT_CAUGHT_BUG         = 2,
    CLS_TIMEOUT_HANG            = 3,
    CLS_CRASH_ASAN              = 4
} SeedClass;

typedef struct {
    ShapeKind kind;
    FieldTag  field;
    i32       subkind;
    RatVal    x0, y0, z0;
    RatVal    x1, y1, z1;
    RatVal    r0, r1;
    double    arc_deg;
    double    f64_eps;
    bool      use_f64;
    i32       rot_axis;  /* 0=none, 1=X, 2=Y, 3=Z */
    i32       rot_mode;  /* 0=none, 1=deg15, 2=cayley, 3=prim5 */
    i32       rot_deg15; /* 1..23 for deg15, 1..4 for prim5, or cyl phase */
    RatVal    cayley_t;
} ShapeSpec;

typedef struct {
    OpKind      op;
    ContactBias bias;
    ShapeSpec   shape;
    RatVal      p[3];       /* mirror point / axis origin / translation / step */
    RatVal      n[3];       /* mirror normal / axis dir */
    RatVal      param;      /* minkowski r or wall_t */
    u32         count;      /* array count */
    u32         flags;      /* array flags or shell open_face */
    bool        include_orig;
} FuzzStep;

typedef struct {
    u64      seed;
    u32      n_steps;
    FuzzStep steps[FUZZ_MAX_STEPS];
} FuzzProgram;

typedef struct {
    u64        seed;
    SeedClass  cls;
    i32        fail_step;
    u64        last_rc;
    u32        n_faces;
    u32        n_sheets;
    u32        n_tris;
    i32        chi_sum;
    double     exact_vol;
    double     mesh_vol;
    u32        surf_mask;     /* bits 1..6 for BrepSurfKind */
    u32        bias_mask;     /* bits 0..BIAS_COUNT-1 */
    u32        op_mask;       /* bits 0..OP_COUNT-1 */
    u32        field_mask;    /* bits 0..FT_COUNT-1 */
    bool       has_curved;
    bool       step_exported;
    u32        last_bias;
    u32        last_op;
    BrepX64CallStats x64_stats;
    char       fail_reason[256];
    char       trace_path[384];
    char       step_path[384];
} SeedResult;

typedef struct {
    u32 verified_ok;
    u32 fail_closed;
    u32 cert_bug;
    u32 timeout_hang;
    u32 crash_asan;
} CovCell;

static inline const char *field_name(FieldTag f) {
    static const char *const k[FT_COUNT] = { "Q", "SQRT2", "SQRT3", "SQRT2_SQRT3", "PRIMITIVE_5" };
    return ((u32)f < (u32)FT_COUNT) ? k[f] : "Q";
}

static inline FieldTag parse_field_name(const char *s) {
    if (strcmp(s, "SQRT2") == 0) return FT_SQRT2;
    if (strcmp(s, "SQRT3") == 0) return FT_SQRT3;
    if (strcmp(s, "SQRT2_SQRT3") == 0) return FT_SQRT2_SQRT3;
    if (strcmp(s, "PRIMITIVE_5") == 0) return FT_PRIM5;
    return FT_Q;
}

static inline const char *shape_name(ShapeKind k) {
    static const char *const names[SHAPE_COUNT] = {
        "box", "cyl", "cone", "sphere", "torus",
        "wedge", "profile_arc", "revolve", "rounded_box", "capsule"
    };
    return ((u32)k < (u32)SHAPE_COUNT) ? names[k] : "box";
}

static inline ShapeKind parse_shape_name(const char *s) {
    for (u32 i = 0; i < (u32)SHAPE_COUNT; i++) {
        if (strcmp(s, shape_name((ShapeKind)i)) == 0) return (ShapeKind)i;
    }
    return SHAPE_BOX;
}

static inline const char *op_name(OpKind k) {
    static const char *const names[OP_COUNT] = {
        "init", "union", "intersect", "diff", "rdiff",
        "mirror", "polar_array", "linear_array", "transform",
        "mink_dilate", "mink_open", "mink_close", "mink_shell"
    };
    return ((u32)k < (u32)OP_COUNT) ? names[k] : "init";
}

static inline OpKind parse_op_name(const char *s) {
    for (u32 i = 0; i < (u32)OP_COUNT; i++) {
        if (strcmp(s, op_name((OpKind)i)) == 0) return (OpKind)i;
    }
    return OP_INIT;
}

static inline const char *bias_name(ContactBias b) {
    static const char *const names[BIAS_COUNT] = {
        "coplanar_flush", "coaxial_tangent", "thin_slit_gap", "float_sketch_snap",
        "cross_field_join", "mirror_array", "tilted_cut", "pinch_edge_vertex",
        "minkowski_op", "general_overlap"
    };
    return ((u32)b < (u32)BIAS_COUNT) ? names[b] : "general_overlap";
}

static inline ContactBias parse_bias_name(const char *s) {
    for (u32 i = 0; i < (u32)BIAS_COUNT; i++) {
        if (strcmp(s, bias_name((ContactBias)i)) == 0) return (ContactBias)i;
    }
    return BIAS_GENERAL_OVERLAP;
}

static inline const char *class_name(SeedClass c) {
    switch (c) {
        case CLS_VERIFIED_OK:             return "VERIFIED_OK";
        case CLS_FAIL_CLOSED_UNSUPPORTED: return "FAIL_CLOSED_UNSUPPORTED";
        case CLS_CERT_CAUGHT_BUG:         return "CERT_CAUGHT_PRODUCER_BUG";
        case CLS_TIMEOUT_HANG:            return "TIMEOUT_HANG";
        case CLS_CRASH_ASAN:              return "CRASH/ASAN";
    }
    return "UNKNOWN";
}

static inline const char *rc_name(u64 rc) {
    switch (rc) {
        case BREP_OK:              return "BREP_OK";
        case BREP_ERR_OOM:         return "BREP_ERR_OOM";
        case BREP_ERR_BUDGET:      return "BREP_ERR_BUDGET";
        case BREP_ERR_DEGENERATE:  return "BREP_ERR_DEGENERATE";
        case BREP_ERR_UNSUPPORTED: return "BREP_ERR_UNSUPPORTED";
        case BREP_ERR_CAPACITY:    return "BREP_ERR_CAPACITY";
        case BREP_ERR_CERT_FAIL:   return "BREP_ERR_CERT_FAIL";
    }
    return "BREP_ERR_UNKNOWN";
}

/* ============================================================================
 * 2. Deterministic SplitMix64 PRNG & Rational Utilities
 * ============================================================================ */
typedef struct { u64 s; } Rng;

static inline u64 rng_next(Rng *r) {
    u64 z = (r->s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline u32 rng_u32(Rng *r, u32 bound) {
    return (bound == 0u) ? 0u : (u32)(rng_next(r) % (u64)bound);
}

static inline i64 rng_i64(Rng *r, i64 lo, i64 hi) {
    if (hi <= lo) return lo;
    return lo + (i64)(rng_next(r) % (u64)(hi - lo + 1));
}

static inline RatVal rv_mk(i64 n, i64 d) {
    if (d == 0) d = 1;
    if (d < 0) {
        if (d == INT64_MIN) {
            n = -(n / 2);
            d = -(d / 2);
        } else {
            n = (n == INT64_MIN) ? INT64_MAX : -n;
            d = -d;
        }
    }
    return (RatVal){ n, d };
}

static inline double rv_dbl(RatVal v) {
    return (double)v.num / (double)(v.den ? v.den : 1);
}

static inline RatVal rv_add_frac(RatVal a, i64 bn, i64 bd) {
    if (bd <= 0) bd = 1;
    /* Keep denominators bounded to avoid i64 overflow */
    if (a.den == bd) return rv_mk(a.num + bn, bd);
    if (a.den <= 100000 && bd <= 100000) {
        return rv_mk(a.num * bd + bn * a.den, a.den * bd);
    }
    return rv_mk((i64)llround((rv_dbl(a) + (double)bn / (double)bd) * 1000.0), 1000);
}

static inline BrepBigRat br_from_rv(RatVal v) {
    BrepBigRat r;
    br_init(&r);
    br_set_i64(&r, v.num, v.den ? v.den : 1);
    return r;
}

static inline void ensure_dir_p(const char *path) {
    if (!path || !path[0]) return;
    char tmp[512];
    snprintf(tmp, sizeof(tmp), "%s", path);
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            (void)mkdir(tmp, 0755);
            *p = '/';
        }
    }
    (void)mkdir(tmp, 0755);
}

/* ============================================================================
 * 3. Number Field & Transform Helpers (Q, SQRT2, SQRT3, SQRT2_SQRT3, PRIM5)
 * ============================================================================ */
static inline void init_field_tag(BrepNumField *nf, FieldTag ft) {
    switch (ft) {
        case FT_Q:           nf_init_field(nf, BREP_NF_Q); return;
        case FT_SQRT2:       nf_init_field(nf, BREP_NF_SQRT2); return;
        case FT_SQRT3:       nf_init_field(nf, BREP_NF_SQRT3); return;
        case FT_SQRT2_SQRT3: nf_init_field(nf, BREP_NF_SQRT2_SQRT3); return;
        case FT_PRIM5: {
            /* 16*z^4 - 20*z^2 + 5 = 0, theta = sin(72 deg) in [9/10, 1] */
            const i64 mp5[5] = { 5, 0, -20, 0, 16 };
            BrepBigInt bi[5];
            for (int i = 0; i < 5; i++) { brep_bi_init(&bi[i]); brep_bi_set_i64(&bi[i], mp5[i]); }
            BrepBigRat lo = br_from_rv(rv_mk(9, 10)), hi = br_from_rv(rv_mk(1, 1));
            nf_init_primitive(nf, 4u, bi, &lo, &hi);
            br_clear(&lo); br_clear(&hi);
            for (int i = 0; i < 5; i++) brep_bi_clear(&bi[i]);
            return;
        }
        default:
            nf_init_field(nf, BREP_NF_Q);
            return;
    }
}

static inline BrepNfKind field_for_deg15(i32 deg15) {
    i32 m = ((deg15 % 24) + 24) % 24;
    if (m % 6 == 0) return BREP_NF_Q;
    if (m % 3 == 0) return BREP_NF_SQRT2;
    if (m % 2 == 0) return BREP_NF_SQRT3;
    return BREP_NF_SQRT2_SQRT3;
}

static inline void prim5_trig_pow(const BrepNumField *nf5, i32 k, BrepNfElem *c_out, BrepNfElem *s_out) {
    BrepNfElem c1, s1, ck, sk, nck, nsk, t1, t2;
    nfe_init(&c1, 4u); nfe_init(&s1, 4u);
    nfe_init(&ck, 4u); nfe_init(&sk, 4u);
    nfe_init(&nck, 4u); nfe_init(&nsk, 4u);
    nfe_init(&t1, 4u); nfe_init(&t2, 4u);
    br_set_i64(nfe_at(&s1, 1), 1, 1);
    br_set_i64(nfe_at(&c1, 0), -3, 2);
    br_set_i64(nfe_at(&c1, 2), 2, 1);
    nfe_set_i64(&ck, 4u, 1, 1);
    nfe_set_i64(&sk, 4u, 0, 1);
    i32 steps = ((k % 5) + 5) % 5;
    for (i32 i = 0; i < steps; i++) {
        nfe_mul(&t1, nf5, &ck, &c1); nfe_mul(&t2, nf5, &sk, &s1); nfe_sub(&nck, nf5, &t1, &t2);
        nfe_mul(&t1, nf5, &sk, &c1); nfe_mul(&t2, nf5, &ck, &s1); nfe_add(&nsk, nf5, &t1, &t2);
        nfe_copy(&ck, &nck); nfe_copy(&sk, &nsk);
    }
    nfe_copy(c_out, &ck);
    nfe_copy(s_out, &sk);
    nfe_clear(&c1); nfe_clear(&s1); nfe_clear(&ck); nfe_clear(&sk);
    nfe_clear(&nck); nfe_clear(&nsk); nfe_clear(&t1); nfe_clear(&t2);
}

static inline u64 apply_rigid_xform(BrepShell *out, const BrepShell *in,
                             i32 rot_axis, i32 rot_mode, i32 rot_deg15, RatVal cayley_t,
                             const RatVal trans[3], FieldTag min_field) {
    BrepNumField base_nf, rot_nf, dst_nf;
    init_field_tag(&base_nf, min_field);
    if (rot_mode == 1 && rot_axis > 0) {
        nf_init_field(&rot_nf, field_for_deg15(rot_deg15));
    } else if (rot_mode == 3 && rot_axis > 0) {
        init_field_tag(&rot_nf, FT_PRIM5);
    } else {
        nf_init_field(&rot_nf, BREP_NF_Q);
    }
    BrepNumField tmp_nf;
    if (!nf_join_fields(&tmp_nf, &in->nf, &base_nf)) {
        nf_clear_field(&base_nf); nf_clear_field(&rot_nf);
        return BREP_ERR_UNSUPPORTED;
    }
    if (!nf_join_fields(&dst_nf, &tmp_nf, &rot_nf)) {
        nf_clear_field(&tmp_nf); nf_clear_field(&base_nf); nf_clear_field(&rot_nf);
        return BREP_ERR_UNSUPPORTED;
    }
    nf_clear_field(&tmp_nf);
    nf_clear_field(&base_nf);

    u32 d = dst_nf.deg;
    BrepNfElem ca, sa;
    nfe_init(&ca, d); nfe_init(&sa, d);
    nfe_set_i64(&ca, d, 1, 1); nfe_set_i64(&sa, d, 0, 1);

    if (rot_axis > 0 && rot_mode == 1) {
        BrepNfKind rk = field_for_deg15(rot_deg15);
        BrepNfElem rc, rs;
        nfe_init(&rc, rot_nf.deg); nfe_init(&rs, rot_nf.deg);
        brep_exact_angle_trig(rk, rot_deg15, &rc, &rs);
        bool e1 = nfe_embed_field(&ca, &dst_nf, &rc, &rot_nf);
        bool e2 = nfe_embed_field(&sa, &dst_nf, &rs, &rot_nf);
        nfe_clear(&rc); nfe_clear(&rs);
        if (!e1 || !e2) {
            nfe_clear(&ca); nfe_clear(&sa);
            nf_clear_field(&rot_nf); nf_clear_field(&dst_nf);
            return BREP_ERR_UNSUPPORTED;
        }
    } else if (rot_axis > 0 && rot_mode == 2) {
        BrepBigRat t = br_from_rv(cayley_t);
        BrepNfElem rc, rs;
        nfe_init(&rc, 1u); nfe_init(&rs, 1u);
        brep_cayley_angle_trig(BREP_NF_Q, &t, &rc, &rs);
        BrepNumField qf; nf_init_field(&qf, BREP_NF_Q);
        (void)nfe_embed_field(&ca, &dst_nf, &rc, &qf);
        (void)nfe_embed_field(&sa, &dst_nf, &rs, &qf);
        nf_clear_field(&qf); nfe_clear(&rc); nfe_clear(&rs); br_clear(&t);
    } else if (rot_axis > 0 && rot_mode == 3) {
        BrepNfElem rc, rs;
        nfe_init(&rc, 4u); nfe_init(&rs, 4u);
        prim5_trig_pow(&rot_nf, rot_deg15, &rc, &rs);
        bool e1 = nfe_embed_field(&ca, &dst_nf, &rc, &rot_nf);
        bool e2 = nfe_embed_field(&sa, &dst_nf, &rs, &rot_nf);
        nfe_clear(&rc); nfe_clear(&rs);
        if (!e1 || !e2) {
            nfe_clear(&ca); nfe_clear(&sa);
            nf_clear_field(&rot_nf); nf_clear_field(&dst_nf);
            return BREP_ERR_UNSUPPORTED;
        }
    }
    nf_clear_field(&rot_nf);

    BrepNfElem rot[3][3];
    BrepVec3Nf tr;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    }
    if (rot_axis == 1) {
        nfe_copy(&rot[1][1], &ca); nfe_neg(&rot[1][2], &sa);
        nfe_copy(&rot[2][1], &sa); nfe_copy(&rot[2][2], &ca);
    } else if (rot_axis == 2) {
        nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][2], &sa);
        nfe_neg(&rot[2][0], &sa);  nfe_copy(&rot[2][2], &ca);
    } else if (rot_axis == 3) {
        nfe_copy(&rot[0][0], &ca); nfe_neg(&rot[0][1], &sa);
        nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);
    }
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, trans[0].num, trans[0].den ? trans[0].den : 1);
    nfe_set_i64(&tr.y, d, trans[1].num, trans[1].den ? trans[1].den : 1);
    nfe_set_i64(&tr.z, d, trans[2].num, trans[2].den ? trans[2].den : 1);

    u64 rc = brep_shell_transform_field(out, in, &dst_nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    nfe_clear(&ca); nfe_clear(&sa);
    nf_clear_field(&dst_nf);
    return rc;
}

/* ============================================================================
 * 4. Shape Builder (All 10 Primitive/Profile/Revolve/Minkowski Families)
 * ============================================================================ */
static inline void init_xy_extrude_frame(BrepBigRat o[3], BrepBigRat uv[3], BrepBigRat vv[3],
                                  BrepBigRat nm[3], BrepBigRat tb[3], BrepBigRat tt[3],
                                  RatVal z0, RatVal z1) {
    for (int c = 0; c < 3; c++) {
        br_init(&o[c]); br_init(&uv[c]); br_init(&vv[c]);
        br_init(&nm[c]); br_init(&tb[c]); br_init(&tt[c]);
    }
    br_set_i64(&uv[0], 1, 1);
    br_set_i64(&vv[1], 1, 1);
    br_set_i64(&nm[2], 1, 1);
    br_set_i64(&tb[2], z0.num, z0.den ? z0.den : 1);
    br_set_i64(&tt[2], z1.num, z1.den ? z1.den : 1);
}

static inline void clear_xy_extrude_frame(BrepBigRat o[3], BrepBigRat uv[3], BrepBigRat vv[3],
                                   BrepBigRat nm[3], BrepBigRat tb[3], BrepBigRat tt[3]) {
    for (int c = 0; c < 3; c++) {
        br_clear(&o[c]); br_clear(&uv[c]); br_clear(&vv[c]);
        br_clear(&nm[c]); br_clear(&tb[c]); br_clear(&tt[c]);
    }
}

static inline u64 build_shape(const ShapeSpec *sp, BrepShell *out) {
    memset(out, 0, sizeof(*out));
    BrepShell raw;
    memset(&raw, 0, sizeof(raw));
    u64 rc = BREP_ERR_DEGENERATE;

    switch (sp->kind) {
        case SHAPE_BOX: {
            if (sp->use_f64) {
                double x0 = rv_dbl(sp->x0) + sp->f64_eps;
                double y0 = rv_dbl(sp->y0);
                double z0 = rv_dbl(sp->z0);
                double x1 = rv_dbl(sp->x1);
                double y1 = rv_dbl(sp->y1) + sp->f64_eps;
                double z1 = rv_dbl(sp->z1);
                rc = brep_make_box_f64_exact(&raw, x0, y0, z0, x1, y1, z1);
            } else {
                BrepNumField nf;
                init_field_tag(&nf, sp->field);
                u32 d = nf.deg;
                BrepNfElem x0, y0, z0, x1, y1, z1;
                nfe_init(&x0, d); nfe_init(&y0, d); nfe_init(&z0, d);
                nfe_init(&x1, d); nfe_init(&y1, d); nfe_init(&z1, d);
                nfe_set_i64(&x0, d, sp->x0.num, sp->x0.den);
                nfe_set_i64(&y0, d, sp->y0.num, sp->y0.den);
                nfe_set_i64(&z0, d, sp->z0.num, sp->z0.den);
                nfe_set_i64(&x1, d, sp->x1.num, sp->x1.den);
                nfe_set_i64(&y1, d, sp->y1.num, sp->y1.den);
                nfe_set_i64(&z1, d, sp->z1.num, sp->z1.den);
                rc = brep_make_box_nf(&raw, &nf, &x0, &y0, &z0, &x1, &y1, &z1);
                nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&z0);
                nfe_clear(&x1); nfe_clear(&y1); nfe_clear(&z1);
                nf_clear_field(&nf);
            }
            break;
        }
        case SHAPE_CYL: {
            if (sp->rot_mode == 0 && sp->rot_deg15 != 0 && sp->field != FT_PRIM5) {
                BrepNfKind rk = field_for_deg15(sp->rot_deg15);
                BrepNumField rnf; nf_init_field(&rnf, rk);
                u32 d = rnf.deg;
                BrepNfElem cx, cy, z0, z1, r, cs, sn;
                nfe_init(&cx, d); nfe_init(&cy, d); nfe_init(&z0, d); nfe_init(&z1, d);
                nfe_init(&r, d); nfe_init(&cs, d); nfe_init(&sn, d);
                nfe_set_i64(&cx, d, sp->x0.num, sp->x0.den);
                nfe_set_i64(&cy, d, sp->y0.num, sp->y0.den);
                nfe_set_i64(&z0, d, sp->z0.num, sp->z0.den);
                nfe_set_i64(&z1, d, sp->z1.num, sp->z1.den);
                nfe_set_i64(&r,  d, sp->r0.num, sp->r0.den);
                brep_exact_angle_trig(rk, sp->rot_deg15, &cs, &sn);
                rc = brep_make_cyl_z_nf(&raw, rk, cx, cy, z0, z1, r, cs, sn);
                nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
                nfe_clear(&r); nfe_clear(&cs); nfe_clear(&sn);
                nf_clear_field(&rnf);
            } else {
                BrepNumField nf;
                init_field_tag(&nf, sp->field);
                u32 d = nf.deg;
                BrepNfElem cx, cy, z0, z1, r;
                nfe_init(&cx, d); nfe_init(&cy, d); nfe_init(&z0, d); nfe_init(&z1, d); nfe_init(&r, d);
                nfe_set_i64(&cx, d, sp->x0.num, sp->x0.den);
                nfe_set_i64(&cy, d, sp->y0.num, sp->y0.den);
                nfe_set_i64(&z0, d, sp->z0.num, sp->z0.den);
                nfe_set_i64(&z1, d, sp->z1.num, sp->z1.den);
                nfe_set_i64(&r,  d, sp->r0.num, sp->r0.den);
                rc = brep_make_cyl_z_nf_elem(&raw, &nf, &cx, &cy, &z0, &z1, &r);
                nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&r);
                nf_clear_field(&nf);
            }
            break;
        }
        case SHAPE_CONE: {
            BrepNumField nf;
            init_field_tag(&nf, sp->field);
            u32 d = nf.deg;
            BrepNfElem cx, cy, z0, z1, r0, r1;
            nfe_init(&cx, d); nfe_init(&cy, d); nfe_init(&z0, d); nfe_init(&z1, d);
            nfe_init(&r0, d); nfe_init(&r1, d);
            nfe_set_i64(&cx, d, sp->x0.num, sp->x0.den);
            nfe_set_i64(&cy, d, sp->y0.num, sp->y0.den);
            nfe_set_i64(&z0, d, sp->z0.num, sp->z0.den);
            nfe_set_i64(&z1, d, sp->z1.num, sp->z1.den);
            nfe_set_i64(&r0, d, sp->r0.num, sp->r0.den);
            nfe_set_i64(&r1, d, sp->r1.num, sp->r1.den);
            rc = brep_make_cone_z_nf_elem(&raw, &nf, &cx, &cy, &z0, &z1, &r0, &r1);
            nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&z0); nfe_clear(&z1);
            nfe_clear(&r0); nfe_clear(&r1);
            nf_clear_field(&nf);
            break;
        }
        case SHAPE_SPHERE: {
            BrepNfKind nk = (sp->field == FT_PRIM5) ? BREP_NF_Q : (BrepNfKind)sp->field;
            BrepNumField nf; nf_init_field(&nf, nk);
            u32 d = nf.deg;
            BrepNfElem cx, cy, cz, r;
            nfe_init(&cx, d); nfe_init(&cy, d); nfe_init(&cz, d); nfe_init(&r, d);
            nfe_set_i64(&cx, d, sp->x0.num, sp->x0.den);
            nfe_set_i64(&cy, d, sp->y0.num, sp->y0.den);
            nfe_set_i64(&cz, d, sp->z0.num, sp->z0.den);
            nfe_set_i64(&r,  d, sp->r0.num, sp->r0.den);
            rc = brep_make_sphere_nf(&raw, nk, cx, cy, cz, r);
            nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&r);
            nf_clear_field(&nf);
            break;
        }
        case SHAPE_TORUS: {
            BrepShell t0; memset(&t0, 0, sizeof(t0));
            BrepNfElem R, r;
            nfe_init(&R, 1u); nfe_init(&r, 1u);
            nfe_set_i64(&R, 1u, sp->r0.num, sp->r0.den);
            nfe_set_i64(&r, 1u, sp->r1.num, sp->r1.den);
            rc = brep_make_torus_nf(&t0, BREP_NF_Q, R, r);
            nfe_clear(&R); nfe_clear(&r);
            if (rc == BREP_OK) {
                RatVal tr[3] = { sp->x0, sp->y0, sp->z0 };
                rc = apply_rigid_xform(&raw, &t0, 0, 0, 0, rv_mk(0, 1), tr, sp->field);
            }
            brep_shell_free(&t0);
            break;
        }
        case SHAPE_WEDGE: {
            if (sp->subkind == 3) {
                /* Exact deg-4 BREP_NF_PRIMITIVE regular pentagon prism */
                BrepNumField nf5; init_field_tag(&nf5, FT_PRIM5);
                BrepNfElem px[5], py[5], R, z0, z1, ck, sk;
                nfe_init(&R, 4u); nfe_init(&z0, 4u); nfe_init(&z1, 4u);
                nfe_init(&ck, 4u); nfe_init(&sk, 4u);
                nfe_set_i64(&R, 4u, sp->r0.num, sp->r0.den);
                nfe_set_i64(&z0, 4u, sp->z0.num, sp->z0.den);
                nfe_set_i64(&z1, 4u, sp->z1.num, sp->z1.den);
                BrepNfElem cx, cy;
                nfe_init(&cx, 4u); nfe_init(&cy, 4u);
                nfe_set_i64(&cx, 4u, sp->x0.num, sp->x0.den);
                nfe_set_i64(&cy, 4u, sp->y0.num, sp->y0.den);
                for (int k = 0; k < 5; k++) {
                    nfe_init(&px[k], 4u); nfe_init(&py[k], 4u);
                    prim5_trig_pow(&nf5, k, &ck, &sk);
                    nfe_mul(&px[k], &nf5, &R, &ck);
                    nfe_add(&px[k], &nf5, &px[k], &cx);
                    nfe_mul(&py[k], &nf5, &R, &sk);
                    nfe_add(&py[k], &nf5, &py[k], &cy);
                }
                rc = brep_make_extruded_poly_z_nf(&raw, &nf5, px, py, 5u, &z0, &z1);
                for (int k = 0; k < 5; k++) { nfe_clear(&px[k]); nfe_clear(&py[k]); }
                nfe_clear(&cx); nfe_clear(&cy);
                nfe_clear(&R); nfe_clear(&z0); nfe_clear(&z1);
                nfe_clear(&ck); nfe_clear(&sk);
                nf_clear_field(&nf5);
            } else {
                BrepBigRat xs[8], ys[8];
                for (int i = 0; i < 8; i++) { br_init(&xs[i]); br_init(&ys[i]); }
                BrepBigRat bx0 = br_from_rv(sp->x0), by0 = br_from_rv(sp->y0);
                BrepBigRat bx1 = br_from_rv(sp->x1), by1 = br_from_rv(sp->y1);
                BrepBigRat bz0 = br_from_rv(sp->z0), bz1 = br_from_rv(sp->z1);
                BrepBigRat xm, ym, two;
                br_init(&xm); br_init(&ym); br_init(&two); br_set_i64(&two, 2, 1);
                br_add(&xm, &bx0, &bx1); br_div(&xm, &xm, &two);
                br_add(&ym, &by0, &by1); br_div(&ym, &ym, &two);
                u32 nv = 3u;
                if (sp->subkind == 0) {
                    /* Diagonal right-triangle wedge (tilted plane!) */
                    br_copy(&xs[0], &bx0); br_copy(&ys[0], &by0);
                    br_copy(&xs[1], &bx1); br_copy(&ys[1], &by0);
                    br_copy(&xs[2], &bx0); br_copy(&ys[2], &by1);
                    nv = 3u;
                } else if (sp->subkind == 1) {
                    /* Non-convex L-bracket prism */
                    br_copy(&xs[0], &bx0); br_copy(&ys[0], &by0);
                    br_copy(&xs[1], &bx1); br_copy(&ys[1], &by0);
                    br_copy(&xs[2], &bx1); br_copy(&ys[2], &ym);
                    br_copy(&xs[3], &xm);  br_copy(&ys[3], &ym);
                    br_copy(&xs[4], &xm);  br_copy(&ys[4], &by1);
                    br_copy(&xs[5], &bx0); br_copy(&ys[5], &by1);
                    nv = 6u;
                } else {
                    /* Sloped trapezoid prism */
                    br_copy(&xs[0], &bx0); br_copy(&ys[0], &by0);
                    br_copy(&xs[1], &bx1); br_copy(&ys[1], &by0);
                    br_copy(&xs[2], &xm);  br_copy(&ys[2], &by1);
                    br_copy(&xs[3], &bx0); br_copy(&ys[3], &by1);
                    nv = 4u;
                }
                rc = brep_make_extruded_poly_z_rat(&raw, xs, ys, nv, bz0, bz1);
                for (int i = 0; i < 8; i++) { br_clear(&xs[i]); br_clear(&ys[i]); }
                br_clear(&bx0); br_clear(&by0); br_clear(&bx1); br_clear(&by1);
                br_clear(&bz0); br_clear(&bz1); br_clear(&xm); br_clear(&ym); br_clear(&two);
            }
            break;
        }
        case SHAPE_PROFILE_ARC: {
            BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
            init_xy_extrude_frame(o, uv, vv, nm, tb, tt, sp->z0, sp->z1);
            if (sp->subkind == 0) {
                /* Rounded rectangle */
                double x0 = rv_dbl(sp->x0), y0 = rv_dbl(sp->y0);
                double x1 = rv_dbl(sp->x1), y1 = rv_dbl(sp->y1);
                double r  = rv_dbl(sp->r0);
                if (x1 - x0 > 2.0 * r + 0.1 && y1 - y0 > 2.0 * r + 0.1 && r > 0.05) {
                    BrepProfSeg2D segs[8];
                    for (int i = 0; i < 8; i++) brep_prof_seg_init(&segs[i]);
                    bool ok = true;
                    BrepBigRat bx0 = br_from_rv(sp->x0), by0 = br_from_rv(sp->y0);
                    BrepBigRat bx1 = br_from_rv(sp->x1), by1 = br_from_rv(sp->y1);
                    BrepBigRat brr = br_from_rv(sp->r0);
                    BrepBigRat x0p, x1m, y0p, y1m;
                    br_init(&x0p); br_init(&x1m); br_init(&y0p); br_init(&y1m);
                    br_add(&x0p, &bx0, &brr); br_sub(&x1m, &bx1, &brr);
                    br_add(&y0p, &by0, &brr); br_sub(&y1m, &by1, &brr);
                    brep_prof_seg_set_line_rat(&segs[0], &x0p, &by0, &x1m, &by0, 101ULL);
                    brep_prof_seg_set_arc_rat (&segs[1], &x1m, &by0, &bx1, &y0p, &x1m, &y0p, true, 102ULL);
                    brep_prof_seg_set_line_rat(&segs[2], &bx1, &y0p, &bx1, &y1m, 103ULL);
                    brep_prof_seg_set_arc_rat (&segs[3], &bx1, &y1m, &x1m, &by1, &x1m, &y1m, true, 104ULL);
                    brep_prof_seg_set_line_rat(&segs[4], &x1m, &by1, &x0p, &by1, 105ULL);
                    brep_prof_seg_set_arc_rat (&segs[5], &x0p, &by1, &bx0, &y1m, &x0p, &y1m, true, 106ULL);
                    brep_prof_seg_set_line_rat(&segs[6], &bx0, &y1m, &bx0, &y0p, 107ULL);
                    brep_prof_seg_set_arc_rat (&segs[7], &bx0, &y0p, &x0p, &by0, &x0p, &y0p, true, 108ULL);
                    BrepProfLoop2D lp;
                    brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                    lp.n_segs = 8u; lp.segs = segs;
                    if (ok) rc = brep_make_extrude_profile_rat(&raw, o, uv, vv, nm, tb, tt, &lp, 1u, 900ULL, 901ULL, 0u, 0u);
                    brep_prof_loop_clear(&lp);
                    for (int i = 0; i < 8; i++) brep_prof_seg_clear(&segs[i]);
                    br_clear(&bx0); br_clear(&by0); br_clear(&bx1); br_clear(&by1); br_clear(&brr);
                    br_clear(&x0p); br_clear(&x1m); br_clear(&y0p); br_clear(&y1m);
                }
            } else if (sp->subkind == 1 || sp->subkind == 2) {
                /* Non-90 deg float-snapped circular arc (15..345 deg) via brep_prof_snap_arc_f64! */
                double cx = rv_dbl(sp->x0), cy = rv_dbl(sp->y0);
                double rad = rv_dbl(sp->r0);
                double deg = sp->arc_deg;
                if (deg < 15.0) deg = 15.0;
                if (deg > 345.0) deg = 345.0;
                if (rad < 0.5) rad = 2.0;
                double a0 = 0.25 * M_PI * (double)(sp->rot_deg15 % 8);
                double a1 = a0 + deg * (M_PI / 180.0);
                double p0x = cx + rad * cos(a0), p0y = cy + rad * sin(a0);
                double p1x = cx + rad * cos(a1), p1y = cy + rad * sin(a1);
                if (sp->subkind == 2) {
                    /* Convex pie/sector with non-90 deg float-snapped arc (15..345 deg) */
                    BrepProfSeg2D segs[3];
                    for (int i = 0; i < 3; i++) brep_prof_seg_init(&segs[i]);
                    bool sok = brep_prof_snap_arc_f64(&segs[1], p0x, p0y, p1x, p1y,
                                                      cx + sp->f64_eps, cy - sp->f64_eps,
                                                      true, 202ULL, 10000LL, 1e-6);
                    if (sok) {
                        BrepBigRat rcx = br_from_rv(sp->x0), rcy = br_from_rv(sp->y0);
                        brep_prof_seg_set_line_rat(&segs[0], &rcx, &rcy, &segs[1].u0, &segs[1].v0, 201ULL);
                        brep_prof_seg_set_line_rat(&segs[2], &segs[1].u1, &segs[1].v1, &rcx, &rcy, 203ULL);
                        BrepProfLoop2D lp;
                        brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                        lp.n_segs = 3u; lp.segs = segs;
                        rc = brep_make_extrude_profile_rat(&raw, o, uv, vv, nm, tb, tt, &lp, 1u, 910ULL, 911ULL, 0u, 0u);
                        brep_prof_loop_clear(&lp);
                        br_clear(&rcx); br_clear(&rcy);
                    }
                    for (int i = 0; i < 3; i++) brep_prof_seg_clear(&segs[i]);
                } else {
                    /* Plate with concave CW float-snapped scallop arc on top edge */
                    double bx0 = rv_dbl(sp->x0), by0 = rv_dbl(sp->y0);
                    double bx1 = rv_dbl(sp->x1), by1 = rv_dbl(sp->y1);
                    double midx = 0.5 * (bx0 + bx1);
                    double halfw = 0.25 * (bx1 - bx0);
                    if (halfw > 0.25 && (by1 - by0) > 1.0) {
                        double half_ang = 0.5 * fmin(fmax(deg, 20.0), 150.0) * (M_PI / 180.0);
                        double sc_r = halfw / sin(half_ang);
                        double sc_cy = by1 + sc_r * cos(half_ang);
                        BrepProfSeg2D segs[6];
                        for (int i = 0; i < 6; i++) brep_prof_seg_init(&segs[i]);
                        bool sok = brep_prof_snap_arc_f64(&segs[3],
                            midx + halfw, by1, midx - halfw, by1,
                            midx + sp->f64_eps, sc_cy, false, 304ULL, 10000LL, 1e-6);
                        if (sok) {
                            BrepBigRat rbx0 = br_from_rv(sp->x0), rby0 = br_from_rv(sp->y0);
                            BrepBigRat rbx1 = br_from_rv(sp->x1), rby1 = br_from_rv(sp->y1);
                            brep_prof_seg_set_line_rat(&segs[0], &rbx0, &rby0, &rbx1, &rby0, 301ULL);
                            brep_prof_seg_set_line_rat(&segs[1], &rbx1, &rby0, &rbx1, &rby1, 302ULL);
                            brep_prof_seg_set_line_rat(&segs[2], &rbx1, &rby1, &segs[3].u0, &segs[3].v0, 303ULL);
                            brep_prof_seg_set_line_rat(&segs[4], &segs[3].u1, &segs[3].v1, &rbx0, &rby1, 305ULL);
                            brep_prof_seg_set_line_rat(&segs[5], &rbx0, &rby1, &rbx0, &rby0, 306ULL);
                            BrepProfLoop2D lp;
                            brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                            lp.n_segs = 6u; lp.segs = segs;
                            rc = brep_make_extrude_profile_rat(&raw, o, uv, vv, nm, tb, tt, &lp, 1u, 920ULL, 921ULL, 0u, 0u);
                            brep_prof_loop_clear(&lp);
                            br_clear(&rbx0); br_clear(&rby0); br_clear(&rbx1); br_clear(&rby1);
                        }
                        for (int i = 0; i < 6; i++) brep_prof_seg_clear(&segs[i]);
                    }
                }
            } else {
                /* Subkind 3: Irrational Q(sqrt(2)) arc dome + optional circular hole */
                i64 cx = sp->x0.num / (sp->x0.den ? sp->x0.den : 1);
                i64 cy = sp->y0.num / (sp->y0.den ? sp->y0.den : 1);
                i64 s  = sp->r0.num / (sp->r0.den ? sp->r0.den : 1);
                if (s < 1) s = 2;
                BrepProfSeg2D segs[4];
                for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
                brep_prof_seg_set_line_i64(&segs[0], cx - s, cy,     cx + s, cy,     401ULL);
                brep_prof_seg_set_line_i64(&segs[1], cx + s, cy,     cx + s, cy + s, 402ULL);
                brep_prof_seg_set_arc_i64 (&segs[2], cx + s, cy + s, cx - s, cy + s, cx, cy, true, 403ULL);
                brep_prof_seg_set_line_i64(&segs[3], cx - s, cy + s, cx - s, cy,     404ULL);
                BrepProfLoop2D loops[2];
                brep_prof_loop_init(&loops[0], BREP_PROF_LOOP_SEGMENTS, false);
                loops[0].n_segs = 4u; loops[0].segs = segs;
                u32 nl = 1u;
                if (sp->r1.num > 0 && rv_dbl(sp->r1) < 0.45 * (double)s) {
                    brep_prof_loop_init(&loops[1], BREP_PROF_LOOP_CIRCLE, true);
                    br_set_i64(&loops[1].cu, cx, 1);
                    br_set_i64(&loops[1].cv, cy * 2 + s, 2);
                    br_set_i64(&loops[1].radius, sp->r1.num, sp->r1.den);
                    nl = 2u;
                }
                rc = brep_make_extrude_profile_rat(&raw, o, uv, vv, nm, tb, tt, loops, nl, 930ULL, 931ULL, 0u, 0u);
                for (u32 i = 0; i < nl; i++) brep_prof_loop_clear(&loops[i]);
                for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
            }
            clear_xy_extrude_frame(o, uv, vv, nm, tb, tt);
            break;
        }
        case SHAPE_REVOLVE: {
            BrepBigRat orig[3], rv[3], tv[3], av[3];
            for (int c = 0; c < 3; c++) { br_init(&orig[c]); br_init(&rv[c]); br_init(&tv[c]); br_init(&av[c]); }
            br_set_i64(&orig[0], sp->x0.num, sp->x0.den);
            br_set_i64(&orig[1], sp->y0.num, sp->y0.den);
            br_set_i64(&orig[2], sp->z0.num, sp->z0.den);
            br_set_i64(&rv[0], 1, 1);
            br_set_i64(&tv[1], 1, 1);
            br_set_i64(&av[2], 1, 1);

            BrepRevolveAngle ang;
            brep_revolve_angle_init(&ang);
            bool aok = true;
            if (sp->arc_deg >= 359.5) {
                ang.kind = BREP_REVOLVE_FULL_360;
            } else {
                aok = brep_revolve_angle_from_deg(&ang, sp->arc_deg, 10000LL, 1e-7);
            }

            if (aok && sp->subkind == 3) {
                /* Circular torus / partial elbow */
                BrepProfLoop2D lp;
                brep_prof_loop_init(&lp, BREP_PROF_LOOP_CIRCLE, false);
                br_set_i64(&lp.cu, sp->r0.num, sp->r0.den);
                br_set_i64(&lp.cv, 0, 1);
                br_set_i64(&lp.radius, sp->r1.num, sp->r1.den);
                rc = brep_make_revolve_profile_rat(&raw, orig, rv, tv, av, &lp, 1u, &ang, 1501ULL, 1502ULL, 0u, 0u);
                brep_prof_loop_clear(&lp);
            } else if (aok && sp->subkind == 1) {
                /* On-axis cone + cylinder + hemisphere capsule */
                i64 r = sp->r0.num / (sp->r0.den ? sp->r0.den : 1);
                if (r < 1) r = 2;
                BrepProfSeg2D segs[4];
                for (int i = 0; i < 4; i++) brep_prof_seg_init(&segs[i]);
                brep_prof_seg_set_line_i64(&segs[0], 0, 0,     r, r,     1201ULL);
                brep_prof_seg_set_line_i64(&segs[1], r, r,     r, r * 2, 1202ULL);
                brep_prof_seg_set_arc_i64 (&segs[2], r, r * 2, 0, r * 3, 0, r * 2, true, 1203ULL);
                brep_prof_seg_set_line_i64(&segs[3], 0, r * 3, 0, 0,     1204ULL);
                BrepProfLoop2D lp;
                brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                lp.n_segs = 4u; lp.segs = segs;
                rc = brep_make_revolve_profile_rat(&raw, orig, rv, tv, av, &lp, 1u, &ang, 1510ULL, 1511ULL, 0u, 0u);
                brep_prof_loop_clear(&lp);
                for (int i = 0; i < 4; i++) brep_prof_seg_clear(&segs[i]);
            } else if (aok && sp->subkind == 2) {
                /* Grooved pulley (off-axis concave toroidal groove) */
                i64 r = sp->r0.num / (sp->r0.den ? sp->r0.den : 1);
                if (r < 3) r = 5;
                BrepProfSeg2D segs[6];
                for (int i = 0; i < 6; i++) brep_prof_seg_init(&segs[i]);
                brep_prof_seg_set_line_i64(&segs[0], 1, 0, r, 0, 1301ULL);
                brep_prof_seg_set_line_i64(&segs[1], r, 0, r, 1, 1302ULL);
                brep_prof_seg_set_arc_i64 (&segs[2], r, 1, r, 3, r, 2, false, 1303ULL);
                brep_prof_seg_set_line_i64(&segs[3], r, 3, r, 4, 1304ULL);
                brep_prof_seg_set_line_i64(&segs[4], r, 4, 1, 4, 1305ULL);
                brep_prof_seg_set_line_i64(&segs[5], 1, 4, 1, 0, 1306ULL);
                BrepProfLoop2D lp;
                brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                lp.n_segs = 6u; lp.segs = segs;
                rc = brep_make_revolve_profile_rat(&raw, orig, rv, tv, av, &lp, 1u, &ang, 1520ULL, 1521ULL, 0u, 0u);
                brep_prof_loop_clear(&lp);
                for (int i = 0; i < 6; i++) brep_prof_seg_clear(&segs[i]);
            } else if (aok) {
                /* Stepped chamfered ring / frustum revolve */
                i64 r_out = sp->r0.num / (sp->r0.den ? sp->r0.den : 1);
                i64 r_in  = sp->r1.num / (sp->r1.den ? sp->r1.den : 1);
                if (r_out < 3) r_out = 4;
                if (r_in < 0 || r_in >= r_out - 1) r_in = 1;
                BrepProfSeg2D segs[5];
                for (int i = 0; i < 5; i++) brep_prof_seg_init(&segs[i]);
                brep_prof_seg_set_line_i64(&segs[0], r_in,  0, r_out,     0, 1101ULL);
                brep_prof_seg_set_line_i64(&segs[1], r_out, 0, r_out,     3, 1102ULL);
                brep_prof_seg_set_line_i64(&segs[2], r_out, 3, r_out - 1, 5, 1103ULL);
                brep_prof_seg_set_line_i64(&segs[3], r_out - 1, 5, r_in,  5, 1104ULL);
                brep_prof_seg_set_line_i64(&segs[4], r_in,  5, r_in,      0, 1105ULL);
                BrepProfLoop2D lp;
                brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
                lp.n_segs = 5u; lp.segs = segs;
                rc = brep_make_revolve_profile_rat(&raw, orig, rv, tv, av, &lp, 1u, &ang, 1530ULL, 1531ULL, 0u, 0u);
                brep_prof_loop_clear(&lp);
                for (int i = 0; i < 5; i++) brep_prof_seg_clear(&segs[i]);
            }
            brep_revolve_angle_clear(&ang);
            for (int c = 0; c < 3; c++) { br_clear(&orig[c]); br_clear(&rv[c]); br_clear(&tv[c]); br_clear(&av[c]); }
            break;
        }
        case SHAPE_ROUNDED_BOX: {
            BrepBigRat x0 = br_from_rv(sp->x0), y0 = br_from_rv(sp->y0), z0 = br_from_rv(sp->z0);
            BrepBigRat x1 = br_from_rv(sp->x1), y1 = br_from_rv(sp->y1), z1 = br_from_rv(sp->z1);
            BrepBigRat r  = br_from_rv(sp->r0);
            rc = brep_minkowski_make_rounded_box_rat(&raw, x0, y0, z0, x1, y1, z1, r);
            br_clear(&x0); br_clear(&y0); br_clear(&z0);
            br_clear(&x1); br_clear(&y1); br_clear(&z1); br_clear(&r);
            break;
        }
        case SHAPE_CAPSULE: {
            BrepBigRat p0[3] = { br_from_rv(sp->x0), br_from_rv(sp->y0), br_from_rv(sp->z0) };
            BrepBigRat p1[3] = { br_from_rv(sp->x1), br_from_rv(sp->y1), br_from_rv(sp->z1) };
            BrepBigRat r = br_from_rv(sp->r0);
            rc = brep_minkowski_make_capsule_rat(&raw, p0, p1, r);
            for (int c = 0; c < 3; c++) { br_clear(&p0[c]); br_clear(&p1[c]); }
            br_clear(&r);
            break;
        }
        default:
            break;
    }

    if (rc != BREP_OK) {
        brep_shell_free(&raw);
        return rc;
    }
    if ((sp->rot_axis > 0 && sp->rot_mode > 0) ||
        (sp->field != FT_Q && raw.nf.kind == BREP_NF_Q)) {
        RatVal ztr[3] = { rv_mk(0, 1), rv_mk(0, 1), rv_mk(0, 1) };
        rc = apply_rigid_xform(out, &raw, sp->rot_axis, sp->rot_mode, sp->rot_deg15,
                               sp->cayley_t, ztr, sp->field);
        brep_shell_free(&raw);
        if (rc != BREP_OK) brep_shell_free(out);
        return rc;
    }
    *out = raw;
    return BREP_OK;
}


static inline void init_shape_defaults(ShapeSpec *sp) {
    memset(sp, 0, sizeof(*sp));
    sp->x0 = rv_mk(0, 1); sp->y0 = rv_mk(0, 1); sp->z0 = rv_mk(0, 1);
    sp->x1 = rv_mk(10, 1); sp->y1 = rv_mk(10, 1); sp->z1 = rv_mk(10, 1);
    sp->r0 = rv_mk(4, 1); sp->r1 = rv_mk(1, 1);
    sp->arc_deg = 360.0;
    sp->cayley_t = rv_mk(0, 1);
}

/* ============================================================================
 * 7. JSON Trace Serializer & Parser (for --replay and delta-minimizer)
 * ============================================================================ */
static inline void fprint_json_str(FILE *fp, const char *s) {
    fputc('"', fp);
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '\\' || *p == '"') { fputc('\\', fp); fputc(*p, fp); }
        else if (*p == '\n') fputs("\\n", fp);
        else if (*p == '\r') fputs("\\r", fp);
        else if (*p == '\t') fputs("\\t", fp);
        else if (*p < 0x20u) fprintf(fp, "\\u%04x", (unsigned)*p);
        else fputc(*p, fp);
    }
    fputc('"', fp);
}

static inline double json_safe_dbl(double v) {
    return isfinite(v) ? v : 0.0;
}

static inline void fprint_json_opt_dbl(FILE *fp, double v, const char *fmt) {
    if (isfinite(v)) fprintf(fp, fmt, v);
    else fputs("null", fp);
}

static inline void fprint_rv(FILE *fp, RatVal v) {
    fprintf(fp, "[%lld,%lld]", (long long)v.num, (long long)(v.den ? v.den : 1));
}

static inline bool write_trace_json(const char *path, const FuzzProgram *prog, const SeedResult *res) {
    FILE *fp = fopen(path, "w");
    if (!fp) return false;
    fprintf(fp, "{\n  \"seed\": %llu,\n", (unsigned long long)prog->seed);
    if (res) {
        fprintf(fp, "  \"classification\": "); fprint_json_str(fp, class_name(res->cls)); fprintf(fp, ",\n");
        fprintf(fp, "  \"fail_step\": %d,\n", res->fail_step);
        fprintf(fp, "  \"fail_reason\": "); fprint_json_str(fp, res->fail_reason); fprintf(fp, ",\n");
    }
    fprintf(fp, "  \"steps\": [\n");
    for (u32 i = 0; i < prog->n_steps; i++) {
        const FuzzStep *st = &prog->steps[i];
        const ShapeSpec *sp = &st->shape;
        fprintf(fp, "    {\n");
        fprintf(fp, "      \"op\": \"%s\", \"bias\": \"%s\",\n", op_name(st->op), bias_name(st->bias));
        fprintf(fp, "      \"shape\": {\"kind\": \"%s\", \"field\": \"%s\", \"subkind\": %d, ",
                shape_name(sp->kind), field_name(sp->field), sp->subkind);
        fprintf(fp, "\"x0\": "); fprint_rv(fp, sp->x0);
        fprintf(fp, ", \"y0\": "); fprint_rv(fp, sp->y0);
        fprintf(fp, ", \"z0\": "); fprint_rv(fp, sp->z0);
        fprintf(fp, ", \"x1\": "); fprint_rv(fp, sp->x1);
        fprintf(fp, ", \"y1\": "); fprint_rv(fp, sp->y1);
        fprintf(fp, ", \"z1\": "); fprint_rv(fp, sp->z1);
        fprintf(fp, ", \"r0\": "); fprint_rv(fp, sp->r0);
        fprintf(fp, ", \"r1\": "); fprint_rv(fp, sp->r1);
        fprintf(fp, ", \"arc_deg\": %.12g, \"f64_eps\": %.12g, \"use_f64\": %s, "
                    "\"rot_axis\": %d, \"rot_mode\": %d, \"rot_deg15\": %d, \"cayley_t\": ",
                json_safe_dbl(sp->arc_deg), json_safe_dbl(sp->f64_eps), sp->use_f64 ? "true" : "false",
                sp->rot_axis, sp->rot_mode, sp->rot_deg15);
        fprint_rv(fp, sp->cayley_t);
        fprintf(fp, "},\n");
        fprintf(fp, "      \"p\": [");
        fprint_rv(fp, st->p[0]); fputc(',', fp); fprint_rv(fp, st->p[1]); fputc(',', fp); fprint_rv(fp, st->p[2]);
        fprintf(fp, "], \"n\": [");
        fprint_rv(fp, st->n[0]); fputc(',', fp); fprint_rv(fp, st->n[1]); fputc(',', fp); fprint_rv(fp, st->n[2]);
        fprintf(fp, "], \"param\": "); fprint_rv(fp, st->param);
        fprintf(fp, ", \"count\": %u, \"flags\": %u, \"include_orig\": %s\n",
                st->count, st->flags, st->include_orig ? "true" : "false");
        fprintf(fp, "    }%s\n", (i + 1u < prog->n_steps) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    return true;
}

/* Minimal strict recursive-descent JSON parser for FuzzProgram traces */
typedef struct { const char *p; } JCur;

static inline void j_ws(JCur *c) { while (*c->p && isspace((unsigned char)*c->p)) c->p++; }

static inline bool j_eat(JCur *c, char ch) { j_ws(c); if (*c->p == ch) { c->p++; return true; } return false; }

static inline bool j_str(JCur *c, char *buf, size_t sz) {
    j_ws(c);
    if (*c->p != '"') return false;
    c->p++;
    size_t n = 0u;
    while (*c->p && *c->p != '"') {
        char ch = *c->p++;
        if (ch == '\\' && *c->p) {
            char e = *c->p++;
            if (e == 'n') ch = '\n';
            else if (e == 't') ch = '\t';
            else if (e == 'r') ch = '\r';
            else ch = e;
        }
        if (n + 1u < sz) buf[n++] = ch;
    }
    if (*c->p != '"') return false;
    c->p++;
    buf[n] = '\0';
    return true;
}

static inline bool j_num(JCur *c, double *out) {
    j_ws(c);
    char *end = NULL;
    double v = strtod(c->p, &end);
    if (end == c->p) return false;
    c->p = end;
    *out = v;
    return true;
}

static inline bool j_i64(JCur *c, i64 *out) {
    j_ws(c);
    char *end = NULL;
    long long v = strtoll(c->p, &end, 10);
    if (end == c->p) return false;
    c->p = end;
    *out = (i64)v;
    return true;
}

static inline bool j_u64(JCur *c, u64 *out) {
    j_ws(c);
    if (*c->p == '-' || *c->p == '\0') return false;
    char *end = NULL;
    errno = 0;
    unsigned long long v = strtoull(c->p, &end, 10);
    if (end == c->p || errno == ERANGE) return false;
    c->p = end;
    *out = (u64)v;
    return true;
}

static inline bool j_bool(JCur *c, bool *out) {
    j_ws(c);
    if (strncmp(c->p, "true", 4) == 0) { c->p += 4; *out = true; return true; }
    if (strncmp(c->p, "false", 5) == 0) { c->p += 5; *out = false; return true; }
    return false;
}

#define FUZZ_JSON_MAX_DEPTH 64u

static inline bool j_skip_d(JCur *c, u32 depth);

static inline bool j_skip_arr_d(JCur *c, u32 depth) {
    if (depth >= FUZZ_JSON_MAX_DEPTH) return false;
    if (!j_eat(c, '[')) return false;
    if (j_eat(c, ']')) return true;
    for (;;) {
        if (!j_skip_d(c, depth + 1u)) return false;
        if (j_eat(c, ']')) return true;
        if (!j_eat(c, ',')) return false;
    }
}

static inline bool j_skip_obj_d(JCur *c, u32 depth) {
    if (depth >= FUZZ_JSON_MAX_DEPTH) return false;
    if (!j_eat(c, '{')) return false;
    if (j_eat(c, '}')) return true;
    char key[128];
    for (;;) {
        if (!j_str(c, key, sizeof(key)) || !j_eat(c, ':') || !j_skip_d(c, depth + 1u)) return false;
        if (j_eat(c, '}')) return true;
        if (!j_eat(c, ',')) return false;
    }
}

static inline bool j_skip_d(JCur *c, u32 depth) {
    if (depth > FUZZ_JSON_MAX_DEPTH) return false;
    j_ws(c);
    if (*c->p == '"') { char tmp[256]; return j_str(c, tmp, sizeof(tmp)); }
    if (*c->p == '{') return j_skip_obj_d(c, depth);
    if (*c->p == '[') return j_skip_arr_d(c, depth);
    if (strncmp(c->p, "true", 4) == 0) { c->p += 4; return true; }
    if (strncmp(c->p, "false", 5) == 0) { c->p += 5; return true; }
    if (strncmp(c->p, "null", 4) == 0) { c->p += 4; return true; }
    double d = 0.0;
    return j_num(c, &d);
}

static inline bool j_skip(JCur *c) {
    return j_skip_d(c, 0u);
}

static inline bool j_rv(JCur *c, RatVal *v) {
    if (!j_eat(c, '[')) return false;
    i64 n = 0, d = 1;
    if (!j_i64(c, &n) || !j_eat(c, ',') || !j_i64(c, &d) || !j_eat(c, ']')) return false;
    *v = rv_mk(n, d);
    return true;
}

static inline bool j_rv3(JCur *c, RatVal v[3]) {
    if (!j_eat(c, '[')) return false;
    for (int i = 0; i < 3; i++) {
        if (!j_rv(c, &v[i])) return false;
        if (i < 2 && !j_eat(c, ',')) return false;
    }
    return j_eat(c, ']');
}

static inline bool j_parse_shape(JCur *c, ShapeSpec *sp) {
    init_shape_defaults(sp);
    if (!j_eat(c, '{')) return false;
    if (j_eat(c, '}')) return true;
    char key[64], sval[64];
    for (;;) {
        if (!j_str(c, key, sizeof(key)) || !j_eat(c, ':')) return false;
        if (strcmp(key, "kind") == 0) { if (!j_str(c, sval, sizeof(sval))) return false; sp->kind = parse_shape_name(sval); }
        else if (strcmp(key, "field") == 0) { if (!j_str(c, sval, sizeof(sval))) return false; sp->field = parse_field_name(sval); }
        else if (strcmp(key, "subkind") == 0) { i64 v; if (!j_i64(c, &v)) return false; sp->subkind = (i32)v; }
        else if (strcmp(key, "x0") == 0) { if (!j_rv(c, &sp->x0)) return false; }
        else if (strcmp(key, "y0") == 0) { if (!j_rv(c, &sp->y0)) return false; }
        else if (strcmp(key, "z0") == 0) { if (!j_rv(c, &sp->z0)) return false; }
        else if (strcmp(key, "x1") == 0) { if (!j_rv(c, &sp->x1)) return false; }
        else if (strcmp(key, "y1") == 0) { if (!j_rv(c, &sp->y1)) return false; }
        else if (strcmp(key, "z1") == 0) { if (!j_rv(c, &sp->z1)) return false; }
        else if (strcmp(key, "r0") == 0) { if (!j_rv(c, &sp->r0)) return false; }
        else if (strcmp(key, "r1") == 0) { if (!j_rv(c, &sp->r1)) return false; }
        else if (strcmp(key, "arc_deg") == 0) { if (!j_num(c, &sp->arc_deg)) return false; }
        else if (strcmp(key, "f64_eps") == 0) { if (!j_num(c, &sp->f64_eps)) return false; }
        else if (strcmp(key, "use_f64") == 0) { if (!j_bool(c, &sp->use_f64)) return false; }
        else if (strcmp(key, "rot_axis") == 0) { i64 v; if (!j_i64(c, &v)) return false; sp->rot_axis = (i32)v; }
        else if (strcmp(key, "rot_mode") == 0) { i64 v; if (!j_i64(c, &v)) return false; sp->rot_mode = (i32)v; }
        else if (strcmp(key, "rot_deg15") == 0) { i64 v; if (!j_i64(c, &v)) return false; sp->rot_deg15 = (i32)v; }
        else if (strcmp(key, "cayley_t") == 0) { if (!j_rv(c, &sp->cayley_t)) return false; }
        else { if (!j_skip(c)) return false; }
        if (j_eat(c, '}')) return true;
        if (!j_eat(c, ',')) return false;
    }
}

static inline bool j_parse_step(JCur *c, FuzzStep *st) {
    memset(st, 0, sizeof(*st));
    init_shape_defaults(&st->shape);
    for (int i = 0; i < 3; i++) { st->p[i] = rv_mk(0, 1); st->n[i] = rv_mk(i == 0 ? 1 : 0, 1); }
    st->param = rv_mk(1, 2);
    st->count = 2u;
    if (!j_eat(c, '{')) return false;
    if (j_eat(c, '}')) return true;
    char key[64], sval[64];
    for (;;) {
        if (!j_str(c, key, sizeof(key)) || !j_eat(c, ':')) return false;
        if (strcmp(key, "op") == 0) { if (!j_str(c, sval, sizeof(sval))) return false; st->op = parse_op_name(sval); }
        else if (strcmp(key, "bias") == 0) { if (!j_str(c, sval, sizeof(sval))) return false; st->bias = parse_bias_name(sval); }
        else if (strcmp(key, "shape") == 0) { if (!j_parse_shape(c, &st->shape)) return false; }
        else if (strcmp(key, "p") == 0) { if (!j_rv3(c, st->p)) return false; }
        else if (strcmp(key, "n") == 0) { if (!j_rv3(c, st->n)) return false; }
        else if (strcmp(key, "param") == 0) { if (!j_rv(c, &st->param)) return false; }
        else if (strcmp(key, "count") == 0) { i64 v; if (!j_i64(c, &v)) return false; st->count = (u32)v; }
        else if (strcmp(key, "flags") == 0) { i64 v; if (!j_i64(c, &v)) return false; st->flags = (u32)v; }
        else if (strcmp(key, "include_orig") == 0) { if (!j_bool(c, &st->include_orig)) return false; }
        else { if (!j_skip(c)) return false; }
        if (j_eat(c, '}')) return true;
        if (!j_eat(c, ',')) return false;
    }
}

static inline bool load_trace_json(const char *path, FuzzProgram *prog) {
    FILE *fp = fopen(path, "r");
    if (!fp) return false;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return false; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 2 * 1024 * 1024 || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return false; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return false; }
    size_t nr = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[nr] = '\0';

    memset(prog, 0, sizeof(*prog));
    JCur cur = { buf };
    bool ok = j_eat(&cur, '{');
    char key[64];
    while (ok && !j_eat(&cur, '}')) {
        ok = j_str(&cur, key, sizeof(key)) && j_eat(&cur, ':');
        if (!ok) break;
        if (strcmp(key, "seed") == 0) {
            u64 v = 0ULL; ok = j_u64(&cur, &v); prog->seed = v;
        } else if (strcmp(key, "steps") == 0) {
            ok = j_eat(&cur, '[');
            if (ok && !j_eat(&cur, ']')) {
                while (ok) {
                    if (prog->n_steps >= FUZZ_MAX_STEPS) { ok = false; break; }
                    ok = j_parse_step(&cur, &prog->steps[prog->n_steps++]);
                    if (!ok) break;
                    if (j_eat(&cur, ']')) break;
                    ok = j_eat(&cur, ',');
                }
            }
        } else {
            ok = j_skip(&cur);
        }
        if (ok && !j_eat(&cur, ',')) {
            ok = j_eat(&cur, '}');
            break;
        }
    }
    free(buf);
    return ok && prog->n_steps > 0u;
}


#endif /* BREP_STATEFUL_FUZZER_IR_H */
