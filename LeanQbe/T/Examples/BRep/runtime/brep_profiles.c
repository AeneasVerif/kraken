/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Algebraic 2D Mixed Line+Arc Profiles, Lathe/Revolve, Linear Array,
 * Householder Plane Mirror (det = -1), and AP214 STEP Export.
 *
 * Forward-compatible with BREP_NF_PRIMITIVE (deg <= 16): NEVER directly indexes
 * BrepNfElem::c[i]; uses exclusively nfe_* / nf_* / brep_shell_*_field APIs.
 */
#include "brep_profiles.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. Memory, Rational, BigInt, & Exact Square-Root Helpers
 * ============================================================================ */

static void *prof_xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) abort();
    return p;
}

static void *prof_xrealloc(void *p, size_t sz) {
    void *q = realloc(p, sz ? sz : 1u);
    if (!q) abort();
    return q;
}

static void prof_br_neg(BrepBigRat *out, const BrepBigRat *a) {
    BrepBigRat z;
    br_init(&z);
    br_set_i64(&z, 0, 1);
    br_sub(out, &z, a);
    br_clear(&z);
}

static i32 prof_br_sgn(const BrepBigRat *a) {
    BrepBigRat z;
    br_init(&z);
    br_set_i64(&z, 0, 1);
    i32 c = br_cmp(a, &z);
    br_clear(&z);
    return c;
}

static void prof_br_abs(BrepBigRat *out, const BrepBigRat *a) {
    if (prof_br_sgn(a) < 0) prof_br_neg(out, a);
    else br_copy(out, a);
}

static void prof_br_set_u64(BrepBigRat *out, u64 v) {
    if (v <= (u64)INT64_MAX) {
        br_set_i64(out, (i64)v, 1);
        return;
    }
    BrepBigRat hi, lo, sc;
    br_init(&hi); br_init(&lo); br_init(&sc);
    br_set_i64(&hi, (i64)(v >> 32), 1);
    br_set_i64(&lo, (i64)(v & 0xFFFFFFFFULL), 1);
    br_set_i64(&sc, (i64)(1ULL << 32), 1);
    br_mul(out, &hi, &sc);
    br_add(out, out, &lo);
    br_clear(&hi); br_clear(&lo); br_clear(&sc);
}

static void prof_br_vec3_dot(BrepBigRat *out, const BrepBigRat a[3], const BrepBigRat b[3]) {
    BrepBigRat t;
    br_init(&t);
    br_set_i64(out, 0, 1);
    for (int c = 0; c < 3; c++) {
        br_mul(&t, &a[c], &b[c]);
        br_add(out, out, &t);
    }
    br_clear(&t);
}

static void prof_br_vec3_cross(BrepBigRat out[3], const BrepBigRat a[3], const BrepBigRat b[3]) {
    BrepBigRat t1, t2, r[3];
    br_init(&t1); br_init(&t2);
    for (int c = 0; c < 3; c++) br_init(&r[c]);
    br_mul(&t1, &a[1], &b[2]); br_mul(&t2, &a[2], &b[1]); br_sub(&r[0], &t1, &t2);
    br_mul(&t1, &a[2], &b[0]); br_mul(&t2, &a[0], &b[2]); br_sub(&r[1], &t1, &t2);
    br_mul(&t1, &a[0], &b[1]); br_mul(&t2, &a[1], &b[0]); br_sub(&r[2], &t1, &t2);
    for (int c = 0; c < 3; c++) {
        br_copy(&out[c], &r[c]);
        br_clear(&r[c]);
    }
    br_clear(&t1); br_clear(&t2);
}

static bool prof_bi_to_u64(const BrepBigInt *a, u64 *out) {
    if (a->sign < 0 || a->len > 2u) return false;
    if (a->sign == 0 || a->len == 0u) {
        *out = 0ULL;
        return true;
    }
    const u32 *d = (a->cap > 0u) ? a->limbs : a->inline_limbs;
    u64 v = (u64)d[0];
    if (a->len == 2u) v |= ((u64)d[1]) << 32;
    *out = v;
    return true;
}

/* Decompose sqrt(r2) = coeff_out * sqrt(sqfree_d_out) for strictly positive r2 = P/Q. */
static bool prof_rat_sqrt_decompose(const BrepBigRat *r2, BrepBigRat *coeff_out, u64 *sqfree_d_out) {
    if (prof_br_sgn(r2) <= 0) return false;
    u64 p = 0ULL, q = 0ULL;
    if (!prof_bi_to_u64(&r2->num, &p) || !prof_bi_to_u64(&r2->den, &q) || p == 0ULL || q == 0ULL) {
        return false;
    }
    u64 sq_p = 1ULL, sq_q = 1ULL;
    u64 sf_p = brep_squarefree_part(p, &sq_p);
    u64 sf_q = brep_squarefree_part(q, &sq_q);
    if (sf_q != 0ULL && sf_p > UINT64_MAX / sf_q) return false;
    u64 sf_d = sf_p * sf_q;

    /* coeff = sq_p / (sq_q * sf_q) */
    BrepBigRat bp, bq1, bq2, bden;
    br_init(&bp); br_init(&bq1); br_init(&bq2); br_init(&bden);
    prof_br_set_u64(&bp, sq_p);
    prof_br_set_u64(&bq1, sq_q);
    prof_br_set_u64(&bq2, sf_q);
    br_mul(&bden, &bq1, &bq2);
    br_div(coeff_out, &bp, &bden);
    br_clear(&bp); br_clear(&bq1); br_clear(&bq2); br_clear(&bden);

    *sqfree_d_out = sf_d;
    return true;
}

/* Certified exact rational upper bound out > 0 with out^2 >= r2. */
static bool prof_rat_sqrt_upper_bound(BrepBigRat *out, const BrepBigRat *r2) {
    if (prof_br_sgn(r2) <= 0) {
        br_set_i64(out, 0, 1);
        return true;
    }
    BrepBigRat c;
    u64 sf_d = 1ULL;
    br_init(&c);
    if (prof_rat_sqrt_decompose(r2, &c, &sf_d) && sf_d == 1ULL) {
        br_copy(out, &c);
        br_clear(&c);
        return true;
    }
    br_clear(&c);

    double approx = sqrt(br_to_double(r2));
    if (!isfinite(approx) || approx <= 0.0) approx = 1.0;
    double hi_d = approx * (1.0 + 1e-6) + 1e-6;
    br_snap_from_double(out, hi_d, 1000000LL, 1e-9);
    if (prof_br_sgn(out) <= 0) br_set_i64(out, 1, 1);

    BrepBigRat sq, step;
    br_init(&sq); br_init(&step);
    br_set_i64(&step, 1, 1024);
    for (int it = 0; it < 64; it++) {
        br_mul(&sq, out, out);
        if (br_cmp(&sq, r2) >= 0) break;
        br_add(out, out, &step);
        br_add(&step, &step, &step);
    }
    br_mul(&sq, out, out);
    bool ok = (br_cmp(&sq, r2) >= 0);
    br_clear(&sq); br_clear(&step);
    return ok;
}

/* ============================================================================
 * 2. Number Field & Vector Helpers (Zero direct BrepNfElem::c[i] indexing!)
 * ============================================================================ */

static i32 prof_nfe_cmp(const BrepNumField *nf, const BrepNfElem *a, const BrepNfElem *b) {
    BrepNfElem diff;
    nfe_init(&diff, nf->deg);
    nfe_sub(&diff, nf, a, b);
    i32 s = nfe_sgn(nf, &diff);
    nfe_clear(&diff);
    return s;
}

static bool prof_nf_join_in_place(BrepNumField *acc, const BrepNumField *add) {
    BrepNumField tmp;
    if (!nf_join_fields(&tmp, acc, add)) return false;
    nf_clear_field(acc);
    nf_copy_field(acc, &tmp);
    nf_clear_field(&tmp);
    return true;
}

static bool prof_nf_join_quad_d(BrepNumField *acc, u64 d) {
    u64 sf = brep_squarefree_part(d, NULL);
    if (sf <= 1ULL) return true;
    BrepNumField qf;
    nf_init_quad_d(&qf, sf);
    bool ok = prof_nf_join_in_place(acc, &qf);
    nf_clear_field(&qf);
    return ok;
}

static bool prof_nfe_set_sqrt_rat(BrepNfElem *out, const BrepNumField *nf, const BrepBigRat *r2) {
    BrepBigRat coeff;
    u64 sf_d = 1ULL;
    br_init(&coeff);
    if (!prof_rat_sqrt_decompose(r2, &coeff, &sf_d)) {
        br_clear(&coeff);
        return false;
    }
    BrepNfElem cn, rn;
    nfe_init(&cn, nf->deg);
    nfe_init(&rn, nf->deg);
    nfe_set_rat(&cn, nf->deg, &coeff);
    if (sf_d == 1ULL) {
        nfe_copy(out, &cn);
    } else {
        nfe_set_sqrt_d(&rn, nf, sf_d);
        if (nfe_is_zero(&rn)) {
            nfe_clear(&cn); nfe_clear(&rn); br_clear(&coeff);
            return false;
        }
        nfe_mul(out, nf, &cn, &rn);
    }
    nfe_clear(&cn); nfe_clear(&rn); br_clear(&coeff);
    return true;
}

static void prof_v3_init(BrepVec3Nf *v, u32 deg) {
    nfe_init(&v->x, deg);
    nfe_init(&v->y, deg);
    nfe_init(&v->z, deg);
}

static void prof_v3_clear(BrepVec3Nf *v) {
    nfe_clear(&v->x);
    nfe_clear(&v->y);
    nfe_clear(&v->z);
}

static void prof_v3_copy(BrepVec3Nf *dst, const BrepVec3Nf *src) {
    nfe_copy(&dst->x, &src->x);
    nfe_copy(&dst->y, &src->y);
    nfe_copy(&dst->z, &src->z);
}

static void prof_v3_set_rat(BrepVec3Nf *dst, u32 deg, const BrepBigRat r[3]) {
    nfe_set_rat(&dst->x, deg, &r[0]);
    nfe_set_rat(&dst->y, deg, &r[1]);
    nfe_set_rat(&dst->z, deg, &r[2]);
}

static void prof_v3_neg(BrepVec3Nf *dst, const BrepVec3Nf *src) {
    nfe_neg(&dst->x, &src->x);
    nfe_neg(&dst->y, &src->y);
    nfe_neg(&dst->z, &src->z);
}

static void prof_v3_add(BrepVec3Nf *o, const BrepNumField *nf, const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_add(&o->x, nf, &a->x, &b->x);
    nfe_add(&o->y, nf, &a->y, &b->y);
    nfe_add(&o->z, nf, &a->z, &b->z);
}

static void prof_v3_scale(BrepVec3Nf *o, const BrepNumField *nf, const BrepVec3Nf *a, const BrepNfElem *s) {
    nfe_mul(&o->x, nf, &a->x, s);
    nfe_mul(&o->y, nf, &a->y, s);
    nfe_mul(&o->z, nf, &a->z, s);
}

static void prof_v3_dot(BrepNfElem *o, const BrepNumField *nf, const BrepVec3Nf *a, const BrepVec3Nf *b) {
    BrepNfElem p1, p2, p3, s;
    nfe_init(&p1, nf->deg); nfe_init(&p2, nf->deg);
    nfe_init(&p3, nf->deg); nfe_init(&s, nf->deg);
    nfe_mul(&p1, nf, &a->x, &b->x);
    nfe_mul(&p2, nf, &a->y, &b->y);
    nfe_mul(&p3, nf, &a->z, &b->z);
    nfe_add(&s, nf, &p1, &p2);
    nfe_add(o, nf, &s, &p3);
    nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&p3); nfe_clear(&s);
}

static void prof_mat3_mul_v3(BrepVec3Nf *out, const BrepNumField *nf,
                             const BrepNfElem M[3][3], const BrepVec3Nf *v) {
    u32 d = nf->deg;
    BrepVec3Nf res;
    prof_v3_init(&res, d);
    BrepNfElem t;
    nfe_init(&t, d);
    const BrepNfElem *vc[3] = { &v->x, &v->y, &v->z };
    BrepNfElem *rc[3] = { &res.x, &res.y, &res.z };
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_mul(&t, nf, &M[i][j], vc[j]);
            nfe_add(rc[i], nf, rc[i], &t);
        }
    }
    prof_v3_copy(out, &res);
    nfe_clear(&t);
    prof_v3_clear(&res);
}

/* Find a clean exact rational q strictly inside (lo, hi) for lo < hi in nf! */
static bool prof_nf_rat_between(BrepBigRat *out, const BrepNumField *nf,
                                const BrepNfElem *lo, const BrepNfElem *hi) {
    if (prof_nfe_cmp(nf, lo, hi) >= 0) return false;
    u32 d = nf->deg;
    BrepNfElem qn;
    nfe_init(&qn, d);

    double ld = nfe_to_double(nf, lo);
    double hd = nfe_to_double(nf, hi);
    double md = 0.5 * (ld + hd);
    double span = fabs(hd - ld);
    static const i64 dens[6] = { 16LL, 256LL, 4096LL, 65536LL, 1048576LL, 16777216LL };
    for (int k = 0; k < 6; k++) {
        double tol = (span > 0.0) ? (0.125 * span) : 1e-9;
        br_snap_from_double(out, md, dens[k], tol);
        nfe_set_rat(&qn, d, out);
        if (prof_nfe_cmp(nf, lo, &qn) < 0 && prof_nfe_cmp(nf, &qn, hi) < 0) {
            nfe_clear(&qn);
            return true;
        }
    }
    /* Exact double-precision midpoint fallback + binary search */
    BrepBigRat a, b, mid, half, step;
    br_init(&a); br_init(&b); br_init(&mid); br_init(&half); br_init(&step);
    br_set_i64(&half, 1, 2);
    br_set_double_exact(&a, ld);
    br_set_double_exact(&b, hd);
    br_set_i64(&step, 1, 1048576);
    for (int it = 0; it < 64; it++) {
        nfe_set_rat(&qn, d, &a);
        if (prof_nfe_cmp(nf, &qn, lo) <= 0) break;
        br_sub(&a, &a, &step);
        br_add(&step, &step, &step);
    }
    br_set_i64(&step, 1, 1048576);
    for (int it = 0; it < 64; it++) {
        nfe_set_rat(&qn, d, &b);
        if (prof_nfe_cmp(nf, &qn, hi) >= 0) break;
        br_add(&b, &b, &step);
        br_add(&step, &step, &step);
    }
    bool found = false;
    for (int it = 0; it < 200; it++) {
        br_add(&mid, &a, &b);
        br_mul(&mid, &mid, &half);
        nfe_set_rat(&qn, d, &mid);
        i32 cl = prof_nfe_cmp(nf, lo, &qn);
        i32 ch = prof_nfe_cmp(nf, &qn, hi);
        if (cl < 0 && ch < 0) {
            br_copy(out, &mid);
            found = true;
            break;
        }
        if (cl >= 0) br_copy(&a, &mid);
        else br_copy(&b, &mid);
    }
    br_clear(&a); br_clear(&b); br_clear(&mid); br_clear(&half); br_clear(&step);
    nfe_clear(&qn);
    return found;
}

/* ============================================================================
 * 3. BrepPoly1, BrepPoly2, & BrepRealAlg Exact Helpers (Core-Compatible Layout)
 * ============================================================================ */

static void prof_p1_init(BrepPoly1 *p) {
    p->deg = -1;
    p->alloc_deg = -1;
}

static void prof_p1_ensure(BrepPoly1 *p, i32 max_d, u32 nf_deg) {
    if (max_d > BREP_POLY1_MAX_DEG) max_d = BREP_POLY1_MAX_DEG;
    if (max_d <= p->alloc_deg) return;
    for (i32 i = p->alloc_deg + 1; i <= max_d; i++) {
        nfe_init(&p->c[i], nf_deg);
    }
    p->alloc_deg = max_d;
}

static void prof_p1_clear(BrepPoly1 *p) {
    for (i32 i = 0; i <= p->alloc_deg && i <= BREP_POLY1_MAX_DEG; i++) {
        nfe_clear(&p->c[i]);
    }
    p->deg = -1;
    p->alloc_deg = -1;
}

static void prof_p1_norm(BrepPoly1 *p) {
    if (p->deg > p->alloc_deg) p->deg = p->alloc_deg;
    while (p->deg >= 0 && nfe_is_zero(&p->c[p->deg])) p->deg--;
}

static void prof_p1_copy(BrepPoly1 *dst, const BrepPoly1 *src, u32 nf_deg) {
    if (dst == src) return;
    if (src->deg >= 0) prof_p1_ensure(dst, src->deg, nf_deg);
    dst->deg = src->deg;
    for (i32 i = 0; i <= src->deg; i++) nfe_copy(&dst->c[i], &src->c[i]);
    for (i32 i = (src->deg < 0 ? 0 : src->deg + 1); i <= dst->alloc_deg; i++) {
        nfe_set_i64(&dst->c[i], nf_deg, 0, 1);
    }
}

static void prof_p1_mul(BrepPoly1 *out, const BrepNumField *nf, const BrepPoly1 *a, const BrepPoly1 *b) {
    u32 d = nf->deg;
    BrepPoly1 r;
    prof_p1_init(&r);
    if (a->deg < 0 || b->deg < 0) {
        prof_p1_copy(out, &r, d);
        prof_p1_clear(&r);
        return;
    }
    i32 nd = a->deg + b->deg;
    if (nd > BREP_POLY1_MAX_DEG) nd = BREP_POLY1_MAX_DEG;
    prof_p1_ensure(&r, nd, d);
    r.deg = nd;
    BrepNfElem t;
    nfe_init(&t, d);
    for (i32 i = 0; i <= a->deg; i++) {
        if (nfe_is_zero(&a->c[i])) continue;
        for (i32 j = 0; j <= b->deg; j++) {
            if (i + j > BREP_POLY1_MAX_DEG || nfe_is_zero(&b->c[j])) continue;
            nfe_mul(&t, nf, &a->c[i], &b->c[j]);
            nfe_add(&r.c[i + j], nf, &r.c[i + j], &t);
        }
    }
    prof_p1_norm(&r);
    prof_p1_copy(out, &r, d);
    nfe_clear(&t);
    prof_p1_clear(&r);
}

static i32 prof_p1_eval_rat_sgn(const BrepNumField *nf, const BrepPoly1 *p, const BrepBigRat *x) {
    if (p->deg < 0) return 0;
    u32 d = nf->deg;
    BrepNfElem xn, acc;
    nfe_init(&xn, d);
    nfe_init(&acc, d);
    nfe_set_rat(&xn, d, x);
    nfe_copy(&acc, &p->c[p->deg]);
    for (i32 i = p->deg - 1; i >= 0; i--) {
        nfe_mul(&acc, nf, &acc, &xn);
        nfe_add(&acc, nf, &acc, &p->c[i]);
    }
    i32 s = nfe_sgn(nf, &acc);
    nfe_clear(&xn);
    nfe_clear(&acc);
    return s;
}

static double prof_p1_eval_double(const BrepNumField *nf, const BrepPoly1 *p, double x) {
    if (p->deg < 0) return 0.0;
    double acc = nfe_to_double(nf, &p->c[p->deg]);
    for (i32 i = p->deg - 1; i >= 0; i--) {
        acc = acc * x + nfe_to_double(nf, &p->c[i]);
    }
    return acc;
}

static void prof_p2_init(BrepPoly2 *p) {
    p->deg_u = -1;
    p->deg_v = -1;
    p->alloc_u = -1;
    p->alloc_v = -1;
}

static void prof_p2_ensure(BrepPoly2 *p, i32 mu, i32 mv, u32 nf_deg) {
    if (mu < 1) mu = 1;
    if (mv < 1) mv = 1;
    if (mu > BREP_POLY2_MAX_U) mu = BREP_POLY2_MAX_U;
    if (mv > BREP_POLY2_MAX_V) mv = BREP_POLY2_MAX_V;
    if (mu <= p->alloc_u && mv <= p->alloc_v) return;
    i32 old_u = p->alloc_u, old_v = p->alloc_v;
    i32 nu = (mu > old_u) ? mu : old_u;
    i32 nv = (mv > old_v) ? mv : old_v;
    for (i32 i = 0; i <= nu; i++) {
        i32 j0 = (i <= old_u) ? (old_v + 1) : 0;
        for (i32 j = j0; j <= nv; j++) {
            nfe_init(&p->c[i][j], nf_deg);
        }
    }
    p->alloc_u = nu;
    p->alloc_v = nv;
}

static void prof_p2_clear(BrepPoly2 *p) {
    if (p->alloc_u >= 0 && p->alloc_v >= 0) {
        for (i32 i = 0; i <= p->alloc_u && i <= BREP_POLY2_MAX_U; i++) {
            for (i32 j = 0; j <= p->alloc_v && j <= BREP_POLY2_MAX_V; j++) {
                nfe_clear(&p->c[i][j]);
            }
        }
    }
    p->deg_u = -1; p->deg_v = -1;
    p->alloc_u = -1; p->alloc_v = -1;
}

static void prof_p2_norm(BrepPoly2 *p) {
    i32 mu = -1, mv = -1;
    if (p->alloc_u >= 0 && p->alloc_v >= 0) {
        for (i32 i = 0; i <= p->alloc_u; i++) {
            for (i32 j = 0; j <= p->alloc_v; j++) {
                if (!nfe_is_zero(&p->c[i][j])) {
                    if (i > mu) mu = i;
                    if (j > mv) mv = j;
                }
            }
        }
    }
    p->deg_u = mu;
    p->deg_v = mv;
}

static void prof_p2_copy(BrepPoly2 *dst, const BrepPoly2 *src, u32 nf_deg) {
    if (dst == src) return;
    if (src->deg_u < 0 || src->deg_v < 0) {
        if (dst->alloc_u >= 0 && dst->alloc_v >= 0) {
            for (i32 i = 0; i <= dst->alloc_u; i++)
                for (i32 j = 0; j <= dst->alloc_v; j++)
                    nfe_set_i64(&dst->c[i][j], nf_deg, 0, 1);
        }
        dst->deg_u = -1;
        dst->deg_v = -1;
        return;
    }
    prof_p2_ensure(dst, src->deg_u, src->deg_v, nf_deg);
    for (i32 i = 0; i <= dst->alloc_u; i++) {
        for (i32 j = 0; j <= dst->alloc_v; j++) {
            if (i <= src->deg_u && j <= src->deg_v) nfe_copy(&dst->c[i][j], &src->c[i][j]);
            else nfe_set_i64(&dst->c[i][j], nf_deg, 0, 1);
        }
    }
    dst->deg_u = src->deg_u;
    dst->deg_v = src->deg_v;
}

static void prof_p2_eval_u_rat(BrepPoly1 *out, const BrepNumField *nf,
                               const BrepPoly2 *g, const BrepBigRat *u_q) {
    u32 d = nf->deg;
    prof_p1_init(out);
    if (g->deg_u < 0 || g->deg_v < 0) return;
    prof_p1_ensure(out, g->deg_v, d);
    out->deg = g->deg_v;
    BrepNfElem un;
    nfe_init(&un, d);
    nfe_set_rat(&un, d, u_q);
    for (i32 j = 0; j <= g->deg_v; j++) {
        BrepNfElem acc;
        nfe_init(&acc, d);
        nfe_copy(&acc, &g->c[g->deg_u][j]);
        for (i32 i = g->deg_u - 1; i >= 0; i--) {
            nfe_mul(&acc, nf, &acc, &un);
            nfe_add(&acc, nf, &acc, &g->c[i][j]);
        }
        nfe_copy(&out->c[j], &acc);
        nfe_clear(&acc);
    }
    nfe_clear(&un);
    prof_p1_norm(out);
}

static void prof_ra_init(BrepRealAlg *r, u32 deg) {
    r->is_nf = true;
    nfe_init(&r->val, deg);
    r->poly = NULL;
    br_init(&r->lo);
    br_init(&r->hi);
    r->sgn_lo = 0;
    r->sgn_hi = 0;
}

static void prof_ra_set_nf(BrepRealAlg *r, const BrepNfElem *v) {
    r->is_nf = true;
    nfe_copy(&r->val, v);
    if (r->poly) {
        prof_p1_clear(r->poly);
        free(r->poly);
        r->poly = NULL;
    }
    r->sgn_lo = 0;
    r->sgn_hi = 0;
}

static void prof_ra_set_rat(BrepRealAlg *r, u32 deg, const BrepBigRat *q) {
    BrepNfElem e;
    nfe_init(&e, deg);
    nfe_set_rat(&e, deg, q);
    prof_ra_set_nf(r, &e);
    br_copy(&r->lo, q);
    br_copy(&r->hi, q);
    nfe_clear(&e);
}

static void prof_ra_copy(BrepRealAlg *dst, const BrepRealAlg *src, u32 deg) {
    if (dst == src) return;
    dst->is_nf = src->is_nf;
    nfe_copy(&dst->val, &src->val);
    if (!src->is_nf && src->poly) {
        if (!dst->poly) {
            dst->poly = (BrepPoly1 *)prof_xcalloc(1, sizeof(BrepPoly1));
            prof_p1_init(dst->poly);
        }
        prof_p1_copy(dst->poly, src->poly, deg);
    } else if (dst->poly) {
        prof_p1_clear(dst->poly);
        free(dst->poly);
        dst->poly = NULL;
    }
    br_copy(&dst->lo, &src->lo);
    br_copy(&dst->hi, &src->hi);
    dst->sgn_lo = src->sgn_lo;
    dst->sgn_hi = src->sgn_hi;
}

static double prof_ra_to_double(const BrepNumField *nf, const BrepRealAlg *r) {
    if (r->is_nf) return nfe_to_double(nf, &r->val);
    return 0.5 * (br_to_double(&r->lo) + br_to_double(&r->hi));
}

/* Isolate & refine a simple root of squarefree P on [a_lo, a_hi] to >= 56-bit precision! */
static bool prof_ra_isolate_root(BrepRealAlg *out, const BrepNumField *nf,
                                 const BrepPoly1 *p,
                                 const BrepBigRat *a_lo, const BrepBigRat *a_hi) {
    i32 slo = prof_p1_eval_rat_sgn(nf, p, a_lo);
    if (slo == 0) {
        prof_ra_set_rat(out, nf->deg, a_lo);
        return true;
    }
    i32 shi = prof_p1_eval_rat_sgn(nf, p, a_hi);
    if (shi == 0) {
        prof_ra_set_rat(out, nf->deg, a_hi);
        return true;
    }
    if (slo * shi >= 0) return false;

    out->is_nf = false;
    if (!out->poly) {
        out->poly = (BrepPoly1 *)prof_xcalloc(1, sizeof(BrepPoly1));
        prof_p1_init(out->poly);
    }
    prof_p1_copy(out->poly, p, nf->deg);
    br_copy(&out->lo, a_lo);
    br_copy(&out->hi, a_hi);
    out->sgn_lo = slo;
    out->sgn_hi = shi;

    /* Fast certified double-bracket jump (2 exact evals!) */
    double ld = br_to_double(a_lo), hd = br_to_double(a_hi);
    if (isfinite(ld) && isfinite(hd) && hd > ld) {
        double a = ld, b = hd;
        for (int it = 0; it < 54; it++) {
            double m = 0.5 * (a + b);
            if (m == a || m == b) break;
            double vm = prof_p1_eval_double(nf, p, m);
            if ((vm > 0.0 && slo > 0) || (vm < 0.0 && slo < 0)) a = m;
            else b = m;
        }
        double eps = 1e-13 * (fabs(a) + fabs(b) + 1.0);
        double qa = a - eps, qb = b + eps;
        if (qa > ld && qb < hd && qa < qb) {
            BrepBigRat rqa, rqb;
            br_init(&rqa); br_init(&rqb);
            br_set_double_exact(&rqa, qa);
            br_set_double_exact(&rqb, qb);
            if (br_cmp(&rqa, &out->lo) > 0 && br_cmp(&rqb, &out->hi) < 0 && br_cmp(&rqa, &rqb) < 0) {
                i32 sqa = prof_p1_eval_rat_sgn(nf, p, &rqa);
                i32 sqb = prof_p1_eval_rat_sgn(nf, p, &rqb);
                if (sqa == 0) {
                    prof_ra_set_rat(out, nf->deg, &rqa);
                    br_clear(&rqa); br_clear(&rqb);
                    return true;
                }
                if (sqb == 0) {
                    prof_ra_set_rat(out, nf->deg, &rqb);
                    br_clear(&rqa); br_clear(&rqb);
                    return true;
                }
                if (sqa == slo && sqb == shi) {
                    br_copy(&out->lo, &rqa);
                    br_copy(&out->hi, &rqb);
                }
            }
            br_clear(&rqa); br_clear(&rqb);
        }
    }

    /* Guarantee width < 2^-56 by exact bisection */
    BrepBigRat diff, thresh, mid, half;
    br_init(&diff); br_init(&thresh); br_init(&mid); br_init(&half);
    br_set_i64(&half, 1, 2);
    br_set_i64(&thresh, 1, 1LL << 56);
    for (int it = 0; it < 64 && !out->is_nf; it++) {
        br_sub(&diff, &out->hi, &out->lo);
        if (br_cmp(&diff, &thresh) <= 0) break;
        br_add(&mid, &out->lo, &out->hi);
        br_mul(&mid, &mid, &half);
        i32 sm = prof_p1_eval_rat_sgn(nf, p, &mid);
        if (sm == 0) {
            prof_ra_set_rat(out, nf->deg, &mid);
            break;
        } else if (sm == out->sgn_lo) {
            br_copy(&out->lo, &mid);
        } else {
            br_copy(&out->hi, &mid);
        }
    }
    br_clear(&diff); br_clear(&thresh); br_clear(&mid); br_clear(&half);
    return true;
}

/* ============================================================================
 * 4. Raw Shell Construction & Certification Helpers
 * ============================================================================ */

static void prof_surf_init(BrepSurf *s, u32 deg) {
    memset(s, 0, sizeof(*s));
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    prof_v3_init(&s->origin, deg);
    prof_v3_init(&s->e1, deg);
    prof_v3_init(&s->e2, deg);
    prof_v3_init(&s->axis, deg);
    nfe_init(&s->r_major, deg);
    nfe_init(&s->r_minor, deg);
    nfe_init(&s->z0, deg);
    nfe_init(&s->z1, deg);
    for (int i = 0; i < 10; i++) nfe_init(&s->imp_q[i], deg);
}

static void prof_uvseg_init(BrepUvSeg *e, u32 deg) {
    memset(e, 0, sizeof(*e));
    e->kind = BREP_UV_SEG_LINE;
    prof_ra_init(&e->u0, deg); prof_ra_init(&e->v0, deg);
    prof_ra_init(&e->u1, deg); prof_ra_init(&e->v1, deg);
    e->curve_g = NULL;
    e->u_monotone = true;
    br_init(&e->mid_param);
    prof_ra_init(&e->mid_val, deg);
    br_init(&e->mid_lo); br_init(&e->mid_hi);
    e->alg_branch_rank = -1;
    e->geom_curve_id = UINT32_MAX;
    e->src_vert_id = UINT32_MAX;
    e->dst_vert_id = UINT32_MAX;
}

static void prof_uvseg_set_curve_g(BrepUvSeg *e, u32 deg, const BrepPoly2 *g) {
    if (!e->curve_g) {
        e->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
        prof_p2_init(e->curve_g);
    }
    prof_p2_copy(e->curve_g, g, deg);
}

static BrepUvSeg *prof_uvloop_push(BrepUvLoop *l, u32 deg) {
    if (l->n_segs == l->cap_segs) {
        u32 nc = (l->cap_segs == 0u) ? 8u : l->cap_segs * 2u;
        l->segs = (BrepUvSeg *)prof_xrealloc(l->segs, (size_t)nc * sizeof(BrepUvSeg));
        l->cap_segs = nc;
    }
    BrepUvSeg *e = &l->segs[l->n_segs++];
    prof_uvseg_init(e, deg);
    return e;
}

static BrepUvLoop *prof_face_push_loop(BrepFace *f, bool is_hole) {
    if (f->n_loops == f->cap_loops) {
        u32 nc = (f->cap_loops == 0u) ? 4u : f->cap_loops * 2u;
        f->loops = (BrepUvLoop *)prof_xrealloc(f->loops, (size_t)nc * sizeof(BrepUvLoop));
        f->cap_loops = nc;
    }
    BrepUvLoop *l = &f->loops[f->n_loops++];
    l->is_hole = is_hole;
    l->n_segs = 0u;
    l->cap_segs = 0u;
    l->segs = NULL;
    return l;
}

static u32 prof_shell_add_surf(BrepShell *sh, BrepSurf **out_ptr) {
    if (sh->n_surfs == sh->cap_surfs) {
        u32 nc = (sh->cap_surfs == 0u) ? 16u : sh->cap_surfs * 2u;
        sh->surfs = (BrepSurf *)prof_xrealloc(sh->surfs, (size_t)nc * sizeof(BrepSurf));
        sh->cap_surfs = nc;
    }
    u32 id = sh->n_surfs++;
    prof_surf_init(&sh->surfs[id], sh->nf.deg);
    if (out_ptr) *out_ptr = &sh->surfs[id];
    return id;
}

static u32 prof_shell_add_face(BrepShell *sh, BrepFace **out_ptr) {
    if (sh->n_faces == sh->cap_faces) {
        u32 nc = (sh->cap_faces == 0u) ? 16u : sh->cap_faces * 2u;
        sh->faces = (BrepFace *)prof_xrealloc(sh->faces, (size_t)nc * sizeof(BrepFace));
        sh->cap_faces = nc;
    }
    u32 id = sh->n_faces++;
    BrepFace *f = &sh->faces[id];
    memset(f, 0, sizeof(*f));
    f->orient = 1;
    br_init(&f->wit_u);
    br_init(&f->wit_v);
    prof_v3_init(&f->wit_pt3, sh->nf.deg);
    if (out_ptr) *out_ptr = f;
    return id;
}

/* Populate CCW rectangular UV loop [u_lo, u_hi] x [v_lo, v_hi] with exact pole tagging & rational witness! */
static bool prof_face_set_rect_loop(const BrepNumField *nf, BrepFace *f, const BrepSurf *s,
                                    const BrepNfElem *u_lo, const BrepNfElem *u_hi,
                                    const BrepNfElem *v_lo, const BrepNfElem *v_hi) {
    u32 d = nf->deg;
    BrepNfElem zero, one, diff;
    nfe_init(&zero, d); nfe_init(&one, d); nfe_init(&diff, d);
    nfe_set_i64(&zero, d, 0, 1);
    nfe_set_i64(&one, d, 1, 1);

    bool v_lo_is_0 = nfe_is_zero(v_lo);
    nfe_sub(&diff, nf, v_hi, &one);
    bool v_hi_is_1 = nfe_is_zero(&diff);

    bool torus_horn = false;
    if (s->kind == BREP_SURF_TORUS) {
        nfe_sub(&diff, nf, &s->r_major, &s->r_minor);
        torus_horn = nfe_is_zero(&diff);
    }

    const BrepNfElem *us[4][2] = { {u_lo, u_hi}, {u_hi, u_hi}, {u_hi, u_lo}, {u_lo, u_lo} };
    const BrepNfElem *vs[4][2] = { {v_lo, v_lo}, {v_lo, v_hi}, {v_hi, v_hi}, {v_hi, v_lo} };

    BrepUvLoop *lp = prof_face_push_loop(f, false);
    for (int i = 0; i < 4; i++) {
        BrepUvSeg *e = prof_uvloop_push(lp, d);
        e->kind = BREP_UV_SEG_LINE;
        if (s->kind == BREP_SURF_SPHERE) {
            if (s->hemi == 0 && i == 0 && v_lo_is_0) e->kind = BREP_UV_SEG_POLE;
            if (s->hemi == 1 && i == 2 && v_hi_is_1) e->kind = BREP_UV_SEG_POLE;
        } else if (s->kind == BREP_SURF_CONE && nfe_is_zero(&s->z0) && i == 0 && v_lo_is_0) {
            e->kind = BREP_UV_SEG_POLE;
        } else if (torus_horn) {
            if ((s->minor_quad & 3) == 1 && i == 2 && v_hi_is_1) e->kind = BREP_UV_SEG_POLE;
            if ((s->minor_quad & 3) == 2 && i == 0 && v_lo_is_0) e->kind = BREP_UV_SEG_POLE;
        }
        prof_ra_set_nf(&e->u0, us[i][0]);
        prof_ra_set_nf(&e->v0, vs[i][0]);
        prof_ra_set_nf(&e->u1, us[i][1]);
        prof_ra_set_nf(&e->v1, vs[i][1]);
    }

    bool ok = prof_nf_rat_between(&f->wit_u, nf, u_lo, u_hi) &&
              prof_nf_rat_between(&f->wit_v, nf, v_lo, v_hi);
    nfe_clear(&zero); nfe_clear(&one); nfe_clear(&diff);
    return ok;
}

/* Certify a raw BrepShell via brep_shell_transform_field (certifies F(S)===0, wit_pt3, BVH, topology)
 * and free raw cleanly! Pass rot == NULL for identity transform. */
static u64 prof_certify_raw_shell(BrepShell *out, BrepShell *raw,
                                  const BrepNfElem (*rot)[3], const BrepVec3Nf *trans) {
    u32 d = raw->nf.deg;
    BrepNfElem id_rot[3][3];
    BrepVec3Nf z_tr;
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&id_rot[i][j], d);
            nfe_set_i64(&id_rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    }
    prof_v3_init(&z_tr, d);

    u64 rc = brep_shell_transform_field(out, raw, &raw->nf,
                                        rot ? rot : id_rot,
                                        trans ? trans : &z_tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&id_rot[i][j]);
    prof_v3_clear(&z_tr);
    brep_shell_free(raw);

    if (rc != BREP_OK) {
        brep_shell_free(out);
        return rc;
    }
    for (u32 i = 0; i < out->n_surfs; i++) {
        if (!out->surfs[i].certified) {
            brep_shell_free(out);
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

/* ============================================================================
 * 5. Exact 2D Arc Quadrant Splitter & Cap Algebraic Curve / Witness Helpers
 * ============================================================================ */

typedef struct {
    int        quad;    /* 0..3: 0=[+X,+Y], 1=[+Y,-X], 2=[-X,-Y], 3=[-Y,+X] */
    BrepNfElem u_start; /* in [0, 1] */
    BrepNfElem u_end;   /* in [0, 1], u_start != u_end */
} ProfSubArc;

/* Map point (dx, dy) != (0,0) on circle of radius R into unique (quad in 0..3, u_st in [0, 1)). */
static bool prof_circle_pt_to_quad_u(int *quad_out, BrepNfElem *u_out,
                                     const BrepNumField *nf,
                                     const BrepNfElem *dx, const BrepNfElem *dy,
                                     const BrepNfElem *R) {
    i32 sx = nfe_sgn(nf, dx);
    i32 sy = nfe_sgn(nf, dy);
    if (sx == 0 && sy == 0) return false;

    BrepNfElem xq, yq, den;
    nfe_init(&xq, nf->deg); nfe_init(&yq, nf->deg); nfe_init(&den, nf->deg);
    int q = 0;
    if (sx > 0 && sy >= 0) {
        q = 0; nfe_copy(&xq, dx); nfe_copy(&yq, dy);
    } else if (sx <= 0 && sy > 0) {
        q = 1; nfe_copy(&xq, dy); nfe_neg(&yq, dx);
    } else if (sx < 0 && sy <= 0) {
        q = 2; nfe_neg(&xq, dx); nfe_neg(&yq, dy);
    } else {
        q = 3; nfe_neg(&xq, dy); nfe_copy(&yq, dx);
    }
    nfe_add(&den, nf, R, &xq);
    if (nfe_sgn(nf, &den) <= 0) {
        nfe_clear(&xq); nfe_clear(&yq); nfe_clear(&den);
        return false;
    }
    nfe_div(u_out, nf, &yq, &den);
    *quad_out = q;
    nfe_clear(&xq); nfe_clear(&yq); nfe_clear(&den);
    return true;
}

/* Evaluate exact 2D circle point (u, v) = (cu, cv) + R * (c(u_st)*b[q] + s(u_st)*b[(q+1)&3]). */
static void prof_circle_quad_pt(BrepNfElem *u_out, BrepNfElem *v_out,
                                const BrepNumField *nf,
                                const BrepNfElem *cu, const BrepNfElem *cv,
                                const BrepNfElem *R, int quad, const BrepNfElem *u_st) {
    u32 d = nf->deg;
    BrepNfElem one, two, u2, w, c, s, rc, rs, dx, dy;
    nfe_init(&one, d); nfe_init(&two, d); nfe_init(&u2, d); nfe_init(&w, d);
    nfe_init(&c, d); nfe_init(&s, d); nfe_init(&rc, d); nfe_init(&rs, d);
    nfe_init(&dx, d); nfe_init(&dy, d);
    nfe_set_i64(&one, d, 1, 1);
    nfe_set_i64(&two, d, 2, 1);
    nfe_mul(&u2, nf, u_st, u_st);
    nfe_add(&w, nf, &one, &u2);
    nfe_sub(&c, nf, &one, &u2); nfe_div(&c, nf, &c, &w);
    nfe_mul(&s, nf, &two, u_st); nfe_div(&s, nf, &s, &w);
    nfe_mul(&rc, nf, R, &c);
    nfe_mul(&rs, nf, R, &s);

    int q = quad & 3;
    if (q == 0)      { nfe_copy(&dx, &rc); nfe_copy(&dy, &rs); }
    else if (q == 1) { nfe_neg(&dx, &rs);  nfe_copy(&dy, &rc); }
    else if (q == 2) { nfe_neg(&dx, &rc);  nfe_neg(&dy, &rs);  }
    else             { nfe_copy(&dx, &rs); nfe_neg(&dy, &rc);  }

    nfe_add(u_out, nf, cu, &dx);
    nfe_add(v_out, nf, cv, &dy);

    nfe_clear(&one); nfe_clear(&two); nfe_clear(&u2); nfe_clear(&w);
    nfe_clear(&c); nfe_clear(&s); nfe_clear(&rc); nfe_clear(&rs);
    nfe_clear(&dx); nfe_clear(&dy);
}

/* Split a circular arc from (dx0, dy0) to (dx1, dy1) on circle of radius R into 1..5 quadrant sub-arcs.
 * Caller initializes subs[0..4] (nfe_init) before calling and clears after! */
static u32 prof_split_arc_quads(ProfSubArc subs[5], const BrepNumField *nf,
                                const BrepNfElem *dx0, const BrepNfElem *dy0,
                                const BrepNfElem *dx1, const BrepNfElem *dy1,
                                const BrepNfElem *R, bool ccw) {
    u32 d = nf->deg;
    const BrepNfElem *a_dx = ccw ? dx0 : dx1;
    const BrepNfElem *a_dy = ccw ? dy0 : dy1;
    const BrepNfElem *b_dx = ccw ? dx1 : dx0;
    const BrepNfElem *b_dy = ccw ? dy1 : dy0;

    int q0 = 0, q1 = 0;
    BrepNfElem u0, u1, zero, one;
    nfe_init(&u0, d); nfe_init(&u1, d);
    nfe_init(&zero, d); nfe_init(&one, d);
    nfe_set_i64(&zero, d, 0, 1);
    nfe_set_i64(&one, d, 1, 1);

    if (!prof_circle_pt_to_quad_u(&q0, &u0, nf, a_dx, a_dy, R) ||
        !prof_circle_pt_to_quad_u(&q1, &u1, nf, b_dx, b_dy, R)) {
        nfe_clear(&u0); nfe_clear(&u1); nfe_clear(&zero); nfe_clear(&one);
        return 0u;
    }

    u32 n_out = 0u;
    bool same_pt = (q0 == q1 && prof_nfe_cmp(nf, &u0, &u1) == 0);
    if (same_pt) {
        /* Full 360-deg arc starting at (q0, u0) */
        int cq = q0;
        if (nfe_is_zero(&u0)) {
            for (int k = 0; k < 4; k++) {
                subs[n_out].quad = (cq + k) & 3;
                nfe_copy(&subs[n_out].u_start, &zero);
                nfe_copy(&subs[n_out].u_end, &one);
                n_out++;
            }
        } else {
            subs[n_out].quad = cq;
            nfe_copy(&subs[n_out].u_start, &u0);
            nfe_copy(&subs[n_out].u_end, &one);
            n_out++;
            for (int k = 1; k < 4; k++) {
                subs[n_out].quad = (cq + k) & 3;
                nfe_copy(&subs[n_out].u_start, &zero);
                nfe_copy(&subs[n_out].u_end, &one);
                n_out++;
            }
            subs[n_out].quad = cq;
            nfe_copy(&subs[n_out].u_start, &zero);
            nfe_copy(&subs[n_out].u_end, &u0);
            n_out++;
        }
    } else {
        int cq = q0;
        BrepNfElem cu;
        nfe_init(&cu, d);
        nfe_copy(&cu, &u0);
        for (int guard = 0; guard < 5; guard++) {
            if (cq == q1 && prof_nfe_cmp(nf, &cu, &u1) < 0) {
                subs[n_out].quad = cq;
                nfe_copy(&subs[n_out].u_start, &cu);
                nfe_copy(&subs[n_out].u_end, &u1);
                n_out++;
                break;
            }
            subs[n_out].quad = cq;
            nfe_copy(&subs[n_out].u_start, &cu);
            nfe_copy(&subs[n_out].u_end, &one);
            n_out++;
            cq = (cq + 1) & 3;
            nfe_copy(&cu, &zero);
            if (cq == q1 && nfe_is_zero(&u1)) break;
        }
        nfe_clear(&cu);
    }

    if (!ccw && n_out > 0u) {
        /* Reverse order and swap u_start <-> u_end */
        for (u32 i = 0; i < n_out / 2u; i++) {
            u32 j = n_out - 1u - i;
            int tq = subs[i].quad; subs[i].quad = subs[j].quad; subs[j].quad = tq;
            BrepNfElem ts, te;
            nfe_init(&ts, d); nfe_init(&te, d);
            nfe_copy(&ts, &subs[i].u_start); nfe_copy(&te, &subs[i].u_end);
            nfe_copy(&subs[i].u_start, &subs[j].u_start); nfe_copy(&subs[i].u_end, &subs[j].u_end);
            nfe_copy(&subs[j].u_start, &ts); nfe_copy(&subs[j].u_end, &te);
            nfe_clear(&ts); nfe_clear(&te);
        }
        for (u32 i = 0; i < n_out; i++) {
            BrepNfElem tmp;
            nfe_init(&tmp, d);
            nfe_copy(&tmp, &subs[i].u_start);
            nfe_copy(&subs[i].u_start, &subs[i].u_end);
            nfe_copy(&subs[i].u_end, &tmp);
            nfe_clear(&tmp);
        }
    }

    nfe_clear(&u0); nfe_clear(&u1); nfe_clear(&zero); nfe_clear(&one);
    return n_out;
}

/* Build circle implicit polynomial G(u,v) = du^2*(u - cu_n)^2 + dv^2*(v - cv_n)^2 - R^2 = 0
 * in normalized planar cap UV [0,1]^2. Note: R^2 is pure rational! */
static void prof_build_cap_circle_poly2(BrepPoly2 *out, const BrepNumField *nf,
                                        const BrepBigRat *cu_n, const BrepBigRat *cv_n,
                                        const BrepBigRat *du, const BrepBigRat *dv,
                                        const BrepBigRat *r_sq) {
    u32 d = nf->deg;
    BrepBigRat du2, dv2, cu2, cv2, neg2, c10, c01, c00, t1, t2;
    br_init(&du2); br_init(&dv2); br_init(&cu2); br_init(&cv2);
    br_init(&neg2); br_init(&c10); br_init(&c01); br_init(&c00);
    br_init(&t1); br_init(&t2);
    br_set_i64(&neg2, -2, 1);
    br_mul(&du2, du, du);
    br_mul(&dv2, dv, dv);
    br_mul(&cu2, cu_n, cu_n);
    br_mul(&cv2, cv_n, cv_n);
    br_mul(&t1, &neg2, &du2); br_mul(&c10, &t1, cu_n);
    br_mul(&t1, &neg2, &dv2); br_mul(&c01, &t1, cv_n);
    br_mul(&t1, &du2, &cu2); br_mul(&t2, &dv2, &cv2);
    br_add(&c00, &t1, &t2); br_sub(&c00, &c00, r_sq);

    prof_p2_init(out);
    prof_p2_ensure(out, 2, 2, d);
    nfe_set_rat(&out->c[2][0], d, &du2);
    nfe_set_rat(&out->c[1][0], d, &c10);
    nfe_set_rat(&out->c[0][2], d, &dv2);
    nfe_set_rat(&out->c[0][1], d, &c01);
    nfe_set_rat(&out->c[0][0], d, &c00);
    prof_p2_norm(out);

    br_clear(&du2); br_clear(&dv2); br_clear(&cu2); br_clear(&cv2);
    br_clear(&neg2); br_clear(&c10); br_clear(&c01); br_clear(&c00);
    br_clear(&t1); br_clear(&t2);
}

/* Push a strictly u-monotone circular-arc BREP_UV_SEG_ALG onto a planar cap loop!
 * The full circle MUST lie inside [0,1]^2 so lower branch is in [0, cv_n] and upper in [cv_n, 1]. */
static bool prof_push_cap_arc_seg(const BrepNumField *nf, BrepUvLoop *lp,
                                  const BrepNfElem *u0_cap, const BrepNfElem *v0_cap,
                                  const BrepNfElem *u1_cap, const BrepNfElem *v1_cap,
                                  const BrepPoly2 *circ_g, const BrepBigRat *cv_n,
                                  bool upper_branch) {
    u32 d = nf->deg;
    i32 ucmp = prof_nfe_cmp(nf, u0_cap, u1_cap);
    if (ucmp == 0) return false;
    const BrepNfElem *u_lo = (ucmp < 0) ? u0_cap : u1_cap;
    const BrepNfElem *u_hi = (ucmp < 0) ? u1_cap : u0_cap;

    BrepBigRat mu, r0, r1;
    br_init(&mu); br_init(&r0); br_init(&r1);
    br_set_i64(&r0, 0, 1);
    br_set_i64(&r1, 1, 1);

    if (!prof_nf_rat_between(&mu, nf, u_lo, u_hi)) {
        br_clear(&mu); br_clear(&r0); br_clear(&r1);
        return false;
    }

    BrepPoly1 fv;
    prof_p2_eval_u_rat(&fv, nf, circ_g, &mu);
    const BrepBigRat *b_lo = upper_branch ? cv_n : &r0;
    const BrepBigRat *b_hi = upper_branch ? &r1  : cv_n;

    BrepUvSeg *e = prof_uvloop_push(lp, d);
    e->kind = BREP_UV_SEG_ALG;
    prof_ra_set_nf(&e->u0, u0_cap);
    prof_ra_set_nf(&e->v0, v0_cap);
    prof_ra_set_nf(&e->u1, u1_cap);
    prof_ra_set_nf(&e->v1, v1_cap);
    prof_uvseg_set_curve_g(e, d, circ_g);
    e->u_monotone = true;
    br_copy(&e->mid_param, &mu);
    e->alg_branch_rank = -1;

    bool ok = prof_ra_isolate_root(&e->mid_val, nf, &fv, b_lo, b_hi);
    if (ok) {
        br_copy(&e->mid_lo, &e->mid_val.lo);
        br_copy(&e->mid_hi, &e->mid_val.hi);
    }

    prof_p1_clear(&fv);
    br_clear(&mu); br_clear(&r0); br_clear(&r1);
    return ok;
}

/* Exact upward-ray 2D UV point-in-face test at rational (u_q, v_q) for planar caps
 * containing LINE/POLE and quadratic-in-v circular-arc ALG segments (ZERO square roots!).
 * Returns: +1 strictly inside, 0 on boundary, -1 strictly outside. */
static i32 prof_uv_point_in_face_rat(const BrepNumField *nf, const BrepFace *f,
                                     const BrepBigRat *u_q, const BrepBigRat *v_q) {
    u32 d = nf->deg;
    BrepNfElem un, vn;
    nfe_init(&un, d); nfe_init(&vn, d);
    nfe_set_rat(&un, d, u_q);
    nfe_set_rat(&vn, d, v_q);

    i32 winding = 0;
    bool on_bnd = false;

    for (u32 l = 0; l < f->n_loops && !on_bnd; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        for (u32 i = 0; i < lp->n_segs && !on_bnd; i++) {
            const BrepUvSeg *e = &lp->segs[i];
            if (!e->u0.is_nf || !e->v0.is_nf || !e->u1.is_nf || !e->v1.is_nf) continue;

            i32 c0 = prof_nfe_cmp(nf, &un, &e->u0.val);
            i32 c1 = prof_nfe_cmp(nf, &un, &e->u1.val);
            if ((c0 < 0 && c1 < 0) || (c0 > 0 && c1 > 0)) continue;
            if (c0 == 0 && c1 == 0) {
                i32 cv0 = prof_nfe_cmp(nf, &vn, &e->v0.val);
                i32 cv1 = prof_nfe_cmp(nf, &vn, &e->v1.val);
                if ((cv0 >= 0 && cv1 <= 0) || (cv0 <= 0 && cv1 >= 0)) on_bnd = true;
                continue;
            }
            bool goes_right;
            if (c0 != 0 && c1 != 0) {
                goes_right = (c0 > 0);
            } else if (c0 == 0) {
                goes_right = (c1 < 0);
                i32 cv = prof_nfe_cmp(nf, &vn, &e->v0.val);
                if (cv == 0) { on_bnd = true; break; }
                if (goes_right && cv < 0) winding += 1;
                continue;
            } else {
                goes_right = (c0 > 0);
                i32 cv = prof_nfe_cmp(nf, &vn, &e->v1.val);
                if (cv == 0) { on_bnd = true; break; }
                if (!goes_right && cv < 0) winding -= 1;
                continue;
            }

            if (e->kind == BREP_UV_SEG_LINE || e->kind == BREP_UV_SEG_POLE) {
                BrepNfElem du, dv, duq, dvq, p1, p2, det;
                nfe_init(&du, d); nfe_init(&dv, d); nfe_init(&duq, d); nfe_init(&dvq, d);
                nfe_init(&p1, d); nfe_init(&p2, d); nfe_init(&det, d);
                nfe_sub(&du, nf, &e->u1.val, &e->u0.val);
                nfe_sub(&dv, nf, &e->v1.val, &e->v0.val);
                nfe_sub(&duq, nf, &un, &e->u0.val);
                nfe_sub(&dvq, nf, &vn, &e->v0.val);
                nfe_mul(&p1, nf, &du, &dvq);
                nfe_mul(&p2, nf, &dv, &duq);
                nfe_sub(&det, nf, &p1, &p2);
                i32 s = nfe_sgn(nf, &det);
                if (s == 0) on_bnd = true;
                else if (goes_right && s < 0) winding += 1;
                else if (!goes_right && s > 0) winding -= 1;
                nfe_clear(&du); nfe_clear(&dv); nfe_clear(&duq); nfe_clear(&dvq);
                nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&det);
            } else if (e->curve_g && e->curve_g->deg_v == 2) {
                /* Exact zero-sqrt comparison of v_q against lower or upper root of A*v^2 + B*v + C = 0! */
                BrepPoly1 fq;
                prof_p2_eval_u_rat(&fq, nf, e->curve_g, u_q);
                if (fq.deg == 2) {
                    BrepNfElem two, twoA, v_vert, val;
                    nfe_init(&two, d); nfe_init(&twoA, d);
                    nfe_init(&v_vert, d); nfe_init(&val, d);
                    nfe_set_i64(&two, d, 2, 1);
                    nfe_mul(&twoA, nf, &two, &fq.c[2]);
                    nfe_div(&v_vert, nf, &fq.c[1], &twoA);
                    nfe_neg(&v_vert, &v_vert); /* -B / (2A) */

                    /* Determine if segment is upper or lower branch using mid_val vs v_vert */
                    double mv_d = prof_ra_to_double(nf, &e->mid_val);
                    double vv_d = nfe_to_double(nf, &v_vert);
                    bool is_upper = (mv_d > vv_d);

                    /* Evaluate A*v^2 + B*v + C at vn */
                    nfe_mul(&val, nf, &fq.c[2], &vn);
                    nfe_add(&val, nf, &val, &fq.c[1]);
                    nfe_mul(&val, nf, &val, &vn);
                    nfe_add(&val, nf, &val, &fq.c[0]);

                    i32 sA = nfe_sgn(nf, &fq.c[2]);
                    i32 sval = nfe_sgn(nf, &val) * sA; /* normalized so A > 0 */
                    i32 svv = prof_nfe_cmp(nf, &vn, &v_vert);

                    i32 cmp_v = 0; /* sign(v_q - v_root): -1 if v_q < v_root, 0 if on, +1 if above */
                    if (!is_upper) {
                        if (svv >= 0) cmp_v = 1;
                        else cmp_v = (sval > 0) ? -1 : ((sval == 0) ? 0 : 1);
                    } else {
                        if (svv <= 0) cmp_v = -1;
                        else cmp_v = (sval < 0) ? -1 : ((sval == 0) ? 0 : 1);
                    }
                    if (cmp_v == 0) on_bnd = true;
                    else if (cmp_v < 0) winding += (goes_right ? 1 : -1);

                    nfe_clear(&two); nfe_clear(&twoA);
                    nfe_clear(&v_vert); nfe_clear(&val);
                }
                prof_p1_clear(&fq);
            }
        }
    }

    nfe_clear(&un); nfe_clear(&vn);
    if (on_bnd) return 0;
    return (winding != 0) ? 1 : -1;
}

static bool prof_pick_face_witness_rat(const BrepNumField *nf, const BrepFace *f,
                                       BrepBigRat *wu_out, BrepBigRat *wv_out) {
    static const i64 grids[5] = { 4, 8, 16, 32, 64 };
    BrepBigRat cu, cv;
    br_init(&cu); br_init(&cv);
    for (int g = 0; g < 5; g++) {
        i64 N = grids[g];
        for (i64 j = 0; j < N; j++) {
            br_set_i64(&cv, 2 * j + 1, 2 * N);
            for (i64 i = 0; i < N; i++) {
                br_set_i64(&cu, 2 * i + 1, 2 * N);
                if (prof_uv_point_in_face_rat(nf, f, &cu, &cv) == 1) {
                    br_copy(wu_out, &cu);
                    br_copy(wv_out, &cv);
                    br_clear(&cu); br_clear(&cv);
                    return true;
                }
            }
        }
    }
    /* Inward-step fallback near outer segments (handles ultra-thin walls or tiny sectors!) */
    if (f->n_loops > 0u && f->loops[0].n_segs > 0u) {
        const BrepUvLoop *outer = &f->loops[0];
        for (u32 si = 0; si < outer->n_segs; si++) {
            const BrepUvSeg *e = &outer->segs[si];
            double u0 = prof_ra_to_double(nf, &e->u0), v0 = prof_ra_to_double(nf, &e->v0);
            double u1 = prof_ra_to_double(nf, &e->u1), v1 = prof_ra_to_double(nf, &e->v1);
            double mu, mv, du, dv;
            if (e->kind == BREP_UV_SEG_ALG) {
                mu = br_to_double(&e->mid_param);
                mv = prof_ra_to_double(nf, &e->mid_val);
                du = u1 - u0;
                dv = v1 - v0;
            } else {
                mu = 0.5 * (u0 + u1);
                mv = 0.5 * (v0 + v1);
                du = u1 - u0;
                dv = v1 - v0;
            }
            double len = sqrt(du * du + dv * dv);
            if (len < 1e-12) continue;
            double nx = -dv / len, ny = du / len;
            for (int k = 5; k <= 20; k++) {
                double eps = ldexp(1.0, -k);
                double pu = mu + eps * nx, pv = mv + eps * ny;
                if (pu <= 0.0 || pu >= 1.0 || pv <= 0.0 || pv >= 1.0) continue;
                br_snap_from_double(&cu, pu, 1LL << 22, 1e-9);
                br_snap_from_double(&cv, pv, 1LL << 22, 1e-9);
                if (prof_uv_point_in_face_rat(nf, f, &cu, &cv) == 1) {
                    br_copy(wu_out, &cu);
                    br_copy(wv_out, &cv);
                    br_clear(&cu); br_clear(&cv);
                    return true;
                }
            }
        }
    }
    br_clear(&cu); br_clear(&cv);
    return false;
}

/* Compute signed area sign (+1 CCW, -1 CW, 0 degenerate) of a closed 2D segment loop (lines + arcs). */
static i32 prof_seg_loop_area_sgn(const BrepProfSeg2D *segs, u32 n_segs) {
    if (!segs || n_segs == 0u) return 0;
    bool all_lines = true;
    for (u32 i = 0; i < n_segs; i++) {
        if (segs[i].kind != BREP_PROF_SEG_LINE) { all_lines = false; break; }
    }
    if (all_lines) {
        BrepBigRat area, t1, t2, diff;
        br_init(&area); br_init(&t1); br_init(&t2); br_init(&diff);
        br_set_i64(&area, 0, 1);
        for (u32 i = 0; i < n_segs; i++) {
            br_mul(&t1, &segs[i].u0, &segs[i].v1);
            br_mul(&t2, &segs[i].u1, &segs[i].v0);
            br_sub(&diff, &t1, &t2);
            br_add(&area, &area, &diff);
        }
        i32 s = prof_br_sgn(&area);
        br_clear(&area); br_clear(&t1); br_clear(&t2); br_clear(&diff);
        return s;
    }

    const double two_pi = 6.28318530717958647692;
    double area2 = 0.0;
    for (u32 i = 0; i < n_segs; i++) {
        double u0 = br_to_double(&segs[i].u0), v0 = br_to_double(&segs[i].v0);
        double u1 = br_to_double(&segs[i].u1), v1 = br_to_double(&segs[i].v1);
        area2 += (u0 * v1 - u1 * v0);
        if (segs[i].kind == BREP_PROF_SEG_ARC) {
            double cu = br_to_double(&segs[i].cu), cv = br_to_double(&segs[i].cv);
            double dx0 = u0 - cu, dy0 = v0 - cv;
            double dx1 = u1 - cu, dy1 = v1 - cv;
            double r2 = dx0 * dx0 + dy0 * dy0;
            double a0 = atan2(dy0, dx0);
            double a1 = atan2(dy1, dx1);
            double dth;
            if (segs[i].ccw) {
                dth = a1 - a0;
                while (dth <= 1e-12) dth += two_pi;
            } else {
                dth = a0 - a1;
                while (dth <= 1e-12) dth += two_pi;
            }
            double seg_a2 = r2 * (dth - sin(dth));
            area2 += segs[i].ccw ? seg_a2 : -seg_a2;
        }
    }
    if (area2 > 1e-14) return 1;
    if (area2 < -1e-14) return -1;
    return 0;
}

/* ============================================================================
 * 6. Modular Component Implementations (.inc)
 * ============================================================================ */

#include "brep_profiles_extrude.inc"
#include "brep_profiles_revolve.inc"
#include "brep_profiles_xform.inc"
#include "brep_profiles_polar.inc"
#include "brep_xform_prod_live.inc"
