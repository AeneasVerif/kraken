/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Arbitrary-n `GroupPolarArray` over Canonical Cyclotomic Real Fields
 * Q(tan(pi / q)) via `BREP_NF_PRIMITIVE` (deg <= 16) + Exact Rodrigues SO(3)
 * Rotations around Arbitrary Rational Axes (included by brep_profiles.c).
 */

/* Forward declaration for live NativeBRepXformProd polar-array fast-path */
static bool xform_try_live_polar_array(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                       const BrepNumField *work_nf,
                                       const BrepVec3Nf *p0_nf, const BrepVec3Nf *a_hat,
                                       u32 count, i32 off_red, i32 stp_red, u32 q,
                                       const BrepNfElem *cos_1, const BrepNfElem *sin_1,
                                       u64 flags, u64 *rc_out);

/* ============================================================================
 * 1. Exact Univariate Q[t] Polynomial Arithmetic for Cyclotomic Minpolys
 * ============================================================================ */

#define PROF_CYC_POLY_MAX 64

typedef struct {
    i32        deg; /* -1 for zero polynomial */
    BrepBigRat c[PROF_CYC_POLY_MAX + 1];
} ProfPolyQ;

static void prof_pq_init(ProfPolyQ *p) {
    p->deg = -1;
    for (int i = 0; i <= PROF_CYC_POLY_MAX; i++) br_init(&p->c[i]);
}

static void prof_pq_clear(ProfPolyQ *p) {
    for (int i = 0; i <= PROF_CYC_POLY_MAX; i++) br_clear(&p->c[i]);
    p->deg = -1;
}

static void prof_pq_norm(ProfPolyQ *p) {
    while (p->deg >= 0 && br_is_zero(&p->c[p->deg])) p->deg--;
}

static void prof_pq_zero(ProfPolyQ *p) {
    for (int i = 0; i <= p->deg; i++) br_set_i64(&p->c[i], 0, 1);
    p->deg = -1;
}

static void prof_pq_copy(ProfPolyQ *dst, const ProfPolyQ *src) {
    if (dst == src) return;
    prof_pq_zero(dst);
    for (i32 i = 0; i <= src->deg; i++) br_copy(&dst->c[i], &src->c[i]);
    dst->deg = src->deg;
}

static void prof_pq_set_i64(ProfPolyQ *p, i64 v) {
    prof_pq_zero(p);
    if (v != 0) {
        br_set_i64(&p->c[0], v, 1);
        p->deg = 0;
    }
}

static bool prof_pq_mul(ProfPolyQ *out, const ProfPolyQ *a, const ProfPolyQ *b) {
    if (a->deg < 0 || b->deg < 0) {
        prof_pq_zero(out);
        return true;
    }
    if (a->deg + b->deg > PROF_CYC_POLY_MAX) return false;
    ProfPolyQ r;
    prof_pq_init(&r);
    BrepBigRat t;
    br_init(&t);
    for (i32 i = 0; i <= a->deg; i++) {
        if (br_is_zero(&a->c[i])) continue;
        for (i32 j = 0; j <= b->deg; j++) {
            if (br_is_zero(&b->c[j])) continue;
            br_mul(&t, &a->c[i], &b->c[j]);
            br_add(&r.c[i + j], &r.c[i + j], &t);
        }
    }
    r.deg = a->deg + b->deg;
    prof_pq_norm(&r);
    prof_pq_copy(out, &r);
    br_clear(&t);
    prof_pq_clear(&r);
    return true;
}

/* Exact Euclidean division in Q[t]: returns true iff b divides a with ZERO remainder! */
static bool prof_pq_div_exact(ProfPolyQ *q_out, const ProfPolyQ *a, const ProfPolyQ *b) {
    if (b->deg < 0) return false;
    if (a->deg < 0) {
        prof_pq_zero(q_out);
        return true;
    }
    if (a->deg < b->deg) return false;

    ProfPolyQ rem, quo;
    prof_pq_init(&rem);
    prof_pq_init(&quo);
    prof_pq_copy(&rem, a);

    BrepBigRat factor, prod;
    br_init(&factor);
    br_init(&prod);

    i32 qdeg = a->deg - b->deg;
    quo.deg = qdeg;
    for (i32 k = qdeg; k >= 0; k--) {
        if (rem.deg < k + b->deg || br_is_zero(&rem.c[k + b->deg])) continue;
        br_div(&factor, &rem.c[k + b->deg], &b->c[b->deg]);
        br_copy(&quo.c[k], &factor);
        for (i32 j = 0; j <= b->deg; j++) {
            if (br_is_zero(&b->c[j])) continue;
            br_mul(&prod, &factor, &b->c[j]);
            br_sub(&rem.c[k + j], &rem.c[k + j], &prod);
        }
        prof_pq_norm(&rem);
    }

    bool exact = (rem.deg < 0);
    if (exact) {
        prof_pq_norm(&quo);
        prof_pq_copy(q_out, &quo);
    }
    br_clear(&factor);
    br_clear(&prod);
    prof_pq_clear(&rem);
    prof_pq_clear(&quo);
    return exact;
}

/* Evaluate sign of P(x) at exact rational x using Horner's rule */
static i32 prof_pq_eval_sgn(const ProfPolyQ *p, const BrepBigRat *x) {
    if (p->deg < 0) return 0;
    BrepBigRat acc;
    br_init(&acc);
    br_copy(&acc, &p->c[p->deg]);
    for (i32 i = p->deg - 1; i >= 0; i--) {
        br_mul(&acc, &acc, x);
        br_add(&acc, &acc, &p->c[i]);
    }
    i32 s = prof_br_sgn(&acc);
    br_clear(&acc);
    return s;
}

/* Compute (1 + i*t)^m = C_m(t) + i*S_m(t) exactly in Q[t] */
static bool prof_binom_cs_poly(u32 m, ProfPolyQ *c_out, ProfPolyQ *s_out) {
    if (m > (u32)PROF_CYC_POLY_MAX) return false;
    ProfPolyQ cur_c, cur_s, nxt_c, nxt_s;
    prof_pq_init(&cur_c); prof_pq_init(&cur_s);
    prof_pq_init(&nxt_c); prof_pq_init(&nxt_s);
    prof_pq_set_i64(&cur_c, 1);
    prof_pq_zero(&cur_s);

    for (u32 step = 0u; step < m; step++) {
        prof_pq_zero(&nxt_c);
        prof_pq_zero(&nxt_s);
        /* nxt_c = cur_c - t * cur_s; nxt_s = cur_s + t * cur_c */
        i32 mc = cur_c.deg;
        i32 ms = cur_s.deg;
        i32 nc_deg = mc;
        if (ms >= 0 && ms + 1 > nc_deg) nc_deg = ms + 1;
        i32 ns_deg = ms;
        if (mc >= 0 && mc + 1 > ns_deg) ns_deg = mc + 1;

        for (i32 i = 0; i <= mc; i++) br_copy(&nxt_c.c[i], &cur_c.c[i]);
        for (i32 i = 0; i <= ms; i++) br_sub(&nxt_c.c[i + 1], &nxt_c.c[i + 1], &cur_s.c[i]);
        nxt_c.deg = nc_deg;
        prof_pq_norm(&nxt_c);

        for (i32 i = 0; i <= ms; i++) br_copy(&nxt_s.c[i], &cur_s.c[i]);
        for (i32 i = 0; i <= mc; i++) br_add(&nxt_s.c[i + 1], &nxt_s.c[i + 1], &cur_c.c[i]);
        nxt_s.deg = ns_deg;
        prof_pq_norm(&nxt_s);

        prof_pq_copy(&cur_c, &nxt_c);
        prof_pq_copy(&cur_s, &nxt_s);
    }

    prof_pq_copy(c_out, &cur_c);
    prof_pq_copy(s_out, &cur_s);
    prof_pq_clear(&cur_c); prof_pq_clear(&cur_s);
    prof_pq_clear(&nxt_c); prof_pq_clear(&nxt_s);
    return true;
}

static u32 prof_gcd_u32(u32 a, u32 b) {
    while (b != 0u) {
        u32 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u32 prof_euler_phi_u32(u32 n) {
    u32 res = n, x = n;
    for (u32 p = 2u; p * p <= x; p++) {
        if (x % p == 0u) {
            while (x % p == 0u) x /= p;
            res -= res / p;
        }
    }
    if (x > 1u) res -= res / x;
    return res;
}

/* Exact algebraic degree [Q(tan(pi / q)) : Q] = phi(lcm(4, q)) / 2 for q >= 3 */
static u32 prof_cyclotomic_tan_deg(u32 q) {
    if (q <= 2u || q == 4u) return 1u;
    u32 g = prof_gcd_u32(4u, q);
    u64 lcm = ((u64)(4u / g)) * (u64)q;
    if (lcm > 1000000ULL) return BREP_NF_MAX_DEG + 1u;
    return prof_euler_phi_u32((u32)lcm) / 2u;
}

/* Negate variable: out(t) = in(-t) */
static void prof_pq_neg_var(ProfPolyQ *out, const ProfPolyQ *in) {
    ProfPolyQ r;
    prof_pq_init(&r);
    for (i32 i = 0; i <= in->deg; i++) {
        if ((i & 1) != 0) prof_br_neg(&r.c[i], &in->c[i]);
        else br_copy(&r.c[i], &in->c[i]);
    }
    r.deg = in->deg;
    prof_pq_norm(&r);
    prof_pq_copy(out, &r);
    prof_pq_clear(&r);
}

/* Half-angle doubling transform: out(t) = (1 - t^2)^d * in(2t / (1 - t^2)) */
static bool prof_pq_double_angle(ProfPolyQ *out, const ProfPolyQ *in) {
    if (in->deg < 0 || 2 * in->deg > PROF_CYC_POLY_MAX) return false;
    i32 d = in->deg;
    ProfPolyQ f_num, f_den, prod, acc;
    prof_pq_init(&f_num); prof_pq_init(&f_den);
    prof_pq_init(&prod); prof_pq_init(&acc);
    ProfPolyQ *p_num = (ProfPolyQ *)prof_xcalloc((size_t)(d + 1), sizeof(ProfPolyQ));
    ProfPolyQ *p_den = (ProfPolyQ *)prof_xcalloc((size_t)(d + 1), sizeof(ProfPolyQ));
    for (i32 k = 0; k <= d; k++) { prof_pq_init(&p_num[k]); prof_pq_init(&p_den[k]); }

    /* f_num = 2*t, f_den = 1 - t^2 */
    br_set_i64(&f_num.c[1], 2, 1); f_num.deg = 1;
    br_set_i64(&f_den.c[0], 1, 1); br_set_i64(&f_den.c[2], -1, 1); f_den.deg = 2;

    prof_pq_set_i64(&p_num[0], 1);
    prof_pq_set_i64(&p_den[0], 1);
    bool ok = true;
    for (i32 k = 1; k <= d && ok; k++) {
        ok = prof_pq_mul(&p_num[k], &p_num[k - 1], &f_num) &&
             prof_pq_mul(&p_den[k], &p_den[k - 1], &f_den);
    }
    BrepBigRat term;
    br_init(&term);
    for (i32 k = 0; k <= d && ok; k++) {
        if (br_is_zero(&in->c[k])) continue;
        ok = prof_pq_mul(&prod, &p_num[k], &p_den[d - k]);
        if (!ok) break;
        for (i32 j = 0; j <= prod.deg; j++) {
            if (br_is_zero(&prod.c[j])) continue;
            br_mul(&term, &in->c[k], &prod.c[j]);
            br_add(&acc.c[j], &acc.c[j], &term);
        }
        if (prod.deg > acc.deg) acc.deg = prod.deg;
    }
    prof_pq_norm(&acc);
    if (ok) prof_pq_copy(out, &acc);

    br_clear(&term);
    for (i32 k = 0; k <= d; k++) { prof_pq_clear(&p_num[k]); prof_pq_clear(&p_den[k]); }
    free(p_num); free(p_den);
    prof_pq_clear(&f_num); prof_pq_clear(&f_den);
    prof_pq_clear(&prod); prof_pq_clear(&acc);
    return ok;
}

/* Compute exact irreducible Q_m(t) = minpoly(tan(pi / m)) for ODD m >= 3 with phi(m) <= 16.
 * Q_1(t) = t; for every divisor d | m, S_d(t) = prod_{k | d} Q_k(t). */
static bool prof_odd_tan_minpoly(u32 m, ProfPolyQ *M_out) {
    if (m < 3u || (m & 1u) == 0u || m > (u32)PROF_CYC_POLY_MAX) return false;
    u32 divs[32], n_div = 0u;
    for (u32 d = 1u; d <= m; d++) {
        if (m % d == 0u) {
            if (n_div >= 32u) return false;
            divs[n_div++] = d;
        }
    }
    ProfPolyQ *qpolys = (ProfPolyQ *)prof_xcalloc((size_t)n_div, sizeof(ProfPolyQ));
    for (u32 i = 0u; i < n_div; i++) prof_pq_init(&qpolys[i]);

    /* divs[0] == 1 -> Q_1(t) = t */
    br_set_i64(&qpolys[0].c[1], 1, 1);
    qpolys[0].deg = 1;

    ProfPolyQ c_tmp, s_tmp;
    prof_pq_init(&c_tmp); prof_pq_init(&s_tmp);
    bool ok = true;

    for (u32 i = 1u; i < n_div && ok; i++) {
        u32 d = divs[i];
        if (!prof_binom_cs_poly(d, &c_tmp, &s_tmp)) { ok = false; break; }
        for (u32 j = 0u; j < i && ok; j++) {
            if (d % divs[j] == 0u) {
                if (!prof_pq_div_exact(&s_tmp, &s_tmp, &qpolys[j])) ok = false;
            }
        }
        if (ok && (u32)s_tmp.deg != prof_euler_phi_u32(d)) ok = false;
        if (ok) prof_pq_copy(&qpolys[i], &s_tmp);
    }

    if (ok) prof_pq_copy(M_out, &qpolys[n_div - 1u]);
    prof_pq_clear(&c_tmp); prof_pq_clear(&s_tmp);
    for (u32 i = 0u; i < n_div; i++) prof_pq_clear(&qpolys[i]);
    free(qpolys);
    return ok;
}

/* Compute exact irreducible M_{4m}(t) = minpoly(tan(pi / (4m))) for ODD m >= 1 with phi(m) <= 16.
 * F_d(t) = S_d(t) - C_d(t) vanishes at tan(pi/(4d)) and at +-tan(pi/(4k)) for k|d, k<d
 * with sign +1 if (d/k) == 1 mod 4 and -1 if (d/k) == 3 mod 4! */
static bool prof_quad_odd_tan_minpoly(u32 m, ProfPolyQ *M_out) {
    if (m == 0u || (m & 1u) == 0u || m > (u32)PROF_CYC_POLY_MAX) return false;
    u32 divs[32], n_div = 0u;
    for (u32 d = 1u; d <= m; d++) {
        if (m % d == 0u) {
            if (n_div >= 32u) return false;
            divs[n_div++] = d;
        }
    }
    ProfPolyQ *mpolys = (ProfPolyQ *)prof_xcalloc((size_t)n_div, sizeof(ProfPolyQ));
    for (u32 i = 0u; i < n_div; i++) prof_pq_init(&mpolys[i]);

    /* divs[0] == 1 -> M_4(t) = t - 1 */
    br_set_i64(&mpolys[0].c[0], -1, 1);
    br_set_i64(&mpolys[0].c[1], 1, 1);
    mpolys[0].deg = 1;

    ProfPolyQ c_tmp, s_tmp, f_tmp, div_tmp;
    prof_pq_init(&c_tmp); prof_pq_init(&s_tmp);
    prof_pq_init(&f_tmp); prof_pq_init(&div_tmp);
    bool ok = true;

    for (u32 i = 1u; i < n_div && ok; i++) {
        u32 d = divs[i];
        if (!prof_binom_cs_poly(d, &c_tmp, &s_tmp)) { ok = false; break; }
        /* f_tmp = S_d(t) - C_d(t) */
        prof_pq_zero(&f_tmp);
        i32 md = (s_tmp.deg > c_tmp.deg) ? s_tmp.deg : c_tmp.deg;
        for (i32 k = 0; k <= md; k++) {
            BrepBigRat sv, cv;
            br_init(&sv); br_init(&cv);
            if (k <= s_tmp.deg) br_copy(&sv, &s_tmp.c[k]);
            if (k <= c_tmp.deg) br_copy(&cv, &c_tmp.c[k]);
            br_sub(&f_tmp.c[k], &sv, &cv);
            br_clear(&sv); br_clear(&cv);
        }
        f_tmp.deg = md;
        prof_pq_norm(&f_tmp);

        for (u32 j = 0u; j < i && ok; j++) {
            u32 k = divs[j];
            if (d % k == 0u) {
                u32 qratio = d / k;
                if ((qratio & 3u) == 1u) {
                    if (!prof_pq_div_exact(&f_tmp, &f_tmp, &mpolys[j])) ok = false;
                } else {
                    prof_pq_neg_var(&div_tmp, &mpolys[j]);
                    if (!prof_pq_div_exact(&f_tmp, &f_tmp, &div_tmp)) ok = false;
                }
            }
        }
        if (ok && (u32)f_tmp.deg != prof_euler_phi_u32(d)) ok = false;
        if (ok) prof_pq_copy(&mpolys[i], &f_tmp);
    }

    if (ok) prof_pq_copy(M_out, &mpolys[n_div - 1u]);
    prof_pq_clear(&c_tmp); prof_pq_clear(&s_tmp);
    prof_pq_clear(&f_tmp); prof_pq_clear(&div_tmp);
    for (u32 i = 0u; i < n_div; i++) prof_pq_clear(&mpolys[i]);
    free(mpolys);
    return ok;
}

/* Compute exact irreducible M_q(t) = minpoly(tan(pi / q)) for ANY q >= 3 with deg <= BREP_NF_MAX_DEG! */
static bool prof_general_tan_minpoly(u32 q, ProfPolyQ *M_out) {
    u32 want_deg = prof_cyclotomic_tan_deg(q);
    if (q < 3u || want_deg == 0u || want_deg > BREP_NF_MAX_DEG) return false;

    u32 a = 0u, m = q;
    while ((m & 1u) == 0u) { m >>= 1; a++; }

    bool ok = false;
    if (a == 0u) {
        /* Case 1: q odd >= 3 */
        ok = prof_odd_tan_minpoly(m, M_out);
    } else if (a == 1u) {
        /* Case 2: q = 2*m (m odd >= 3): reciprocal of Q_m(t) */
        ProfPolyQ qm;
        prof_pq_init(&qm);
        ok = prof_odd_tan_minpoly(m, &qm);
        if (ok) {
            prof_pq_zero(M_out);
            for (i32 i = 0; i <= qm.deg; i++) br_copy(&M_out->c[i], &qm.c[qm.deg - i]);
            M_out->deg = qm.deg;
            prof_pq_norm(M_out);
        }
        prof_pq_clear(&qm);
    } else {
        /* Case 3 (a == 2) & Case 4 (a >= 3): seed from M_{4m}(t), double (a - 2) times! */
        ok = prof_quad_odd_tan_minpoly(m, M_out);
        for (u32 step = 2u; step < a && ok; step++) {
            ok = prof_pq_double_angle(M_out, M_out);
        }
    }

    if (!ok || (u32)M_out->deg != want_deg) return false;

    /* Clear denominators so every M_out->c[i] is an exact integer (den == 1), with lc > 0! */
    BrepBigInt bi_one;
    brep_bi_init(&bi_one);
    brep_bi_set_i64(&bi_one, 1);

    BrepBigRat den_r;
    br_init(&den_r);
    for (i32 i = 0; i <= M_out->deg; i++) {
        if (brep_bi_cmp(&M_out->c[i].den, &bi_one) != 0) {
            brep_bi_copy(&den_r.num, &M_out->c[i].den);
            brep_bi_set_i64(&den_r.den, 1);
            for (i32 j = 0; j <= M_out->deg; j++) {
                br_mul(&M_out->c[j], &M_out->c[j], &den_r);
            }
        }
    }
    if (prof_br_sgn(&M_out->c[M_out->deg]) < 0) {
        for (i32 i = 0; i <= M_out->deg; i++) prof_br_neg(&M_out->c[i], &M_out->c[i]);
    }
    br_clear(&den_r);
    brep_bi_clear(&bi_one);
    return true;
}

/* ============================================================================
 * 2. Public Cyclotomic Field Initializer & Exact Binary Trig Powering
 * ============================================================================ */

u64 brep_init_cyclotomic_field(BrepNumField *nf_out, u32 q,
                               BrepNfElem *cos_step_out, BrepNfElem *sin_step_out) {
    if (!nf_out || q == 0u) return BREP_ERR_DEGENERATE;
    memset(nf_out, 0, sizeof(*nf_out));

    /* Built-in fast paths for Q, Q(sqrt(2)), Q(sqrt(3)), Q(sqrt(2)+sqrt(3)) */
    if (q == 1u || q == 2u || q == 3u || q == 4u || q == 6u || q == 8u || q == 12u || q == 24u) {
        BrepNfKind kind = BREP_NF_Q;
        i32 deg_mul_15 = 0;
        if (q == 1u)       { kind = BREP_NF_Q;           deg_mul_15 = 0;  }
        else if (q == 2u)  { kind = BREP_NF_Q;           deg_mul_15 = 12; }
        else if (q == 4u)  { kind = BREP_NF_Q;           deg_mul_15 = 6;  }
        else if (q == 8u)  { kind = BREP_NF_SQRT2;       deg_mul_15 = 3;  }
        else if (q == 3u)  { kind = BREP_NF_SQRT3;       deg_mul_15 = 8;  }
        else if (q == 6u)  { kind = BREP_NF_SQRT3;       deg_mul_15 = 4;  }
        else if (q == 12u) { kind = BREP_NF_SQRT3;       deg_mul_15 = 2;  }
        else               { kind = BREP_NF_SQRT2_SQRT3; deg_mul_15 = 1;  }

        nf_init_field(nf_out, kind);
        if (cos_step_out && sin_step_out) {
            nfe_init(cos_step_out, nf_out->deg);
            nfe_init(sin_step_out, nf_out->deg);
            brep_exact_angle_trig(kind, deg_mul_15, cos_step_out, sin_step_out);
        }
        return BREP_OK;
    }

    /* General arbitrary-q real primitive field Q(tan(pi / q)) via BREP_NF_PRIMITIVE (deg <= 16) */
    u32 deg = prof_cyclotomic_tan_deg(q);
    if (deg == 0u || deg > BREP_NF_MAX_DEG) {
        return BREP_ERR_UNSUPPORTED;
    }

    ProfPolyQ mp;
    prof_pq_init(&mp);
    if (!prof_general_tan_minpoly(q, &mp)) {
        prof_pq_clear(&mp);
        return BREP_ERR_UNSUPPORTED;
    }

    /* Isolate unique smallest positive root theta = tan(pi / q) strictly inside (0, tan(1.5*pi/q))! */
    double t_approx = tan(3.14159265358979323846 / (double)q);
    double eps = 1e-6 * t_approx;
    if (eps < 1e-9) eps = 1e-9;

    BrepBigRat lo, hi, mid, half;
    br_init(&lo); br_init(&hi); br_init(&mid); br_init(&half);
    br_set_i64(&half, 1, 2);

    bool isolated = false;
    i32 slo = 0, shi = 0;
    for (int widen = 0; widen < 6 && !isolated; widen++) {
        double d_lo = t_approx - eps;
        double d_hi = t_approx + eps;
        if (d_lo <= 0.0) d_lo = 0.5 * t_approx;
        double scale = 1073741824.0; /* 2^30 */
        i64 ilo = (i64)floor(d_lo * scale);
        i64 ihi = (i64)ceil(d_hi * scale);
        if (ilo <= 0) ilo = 1;
        if (ihi <= ilo) ihi = ilo + 1;
        br_set_i64(&lo, ilo, 1073741824LL);
        br_set_i64(&hi, ihi, 1073741824LL);
        slo = prof_pq_eval_sgn(&mp, &lo);
        shi = prof_pq_eval_sgn(&mp, &hi);
        if (slo != 0 && shi != 0 && slo != shi) {
            isolated = true;
        } else {
            eps *= 10.0;
            if (eps >= 0.4 * t_approx) break;
        }
    }
    if (!isolated) {
        br_clear(&lo); br_clear(&hi); br_clear(&mid); br_clear(&half);
        prof_pq_clear(&mp);
        return BREP_ERR_CERT_FAIL;
    }

    /* Refine exact isolating bracket by 20 bisections -> width < 1e-12 for fast nfe_sgn! */
    for (int iter = 0; iter < 20; iter++) {
        br_add(&mid, &lo, &hi);
        br_mul(&mid, &mid, &half);
        i32 sm = prof_pq_eval_sgn(&mp, &mid);
        if (sm == 0) {
            br_copy(&lo, &mid);
            br_copy(&hi, &mid);
            break;
        } else if (sm == slo) {
            br_copy(&lo, &mid);
            slo = sm;
        } else {
            br_copy(&hi, &mid);
            shi = sm;
        }
    }

    BrepBigInt bi_coeffs[BREP_NF_MAX_DEG + 1];
    for (u32 i = 0u; i <= deg; i++) {
        brep_bi_init(&bi_coeffs[i]);
        brep_bi_copy(&bi_coeffs[i], &mp.c[i].num);
    }

    nf_init_primitive(nf_out, deg, bi_coeffs, &lo, &hi);

    for (u32 i = 0u; i <= deg; i++) brep_bi_clear(&bi_coeffs[i]);
    br_clear(&lo); br_clear(&hi); br_clear(&mid); br_clear(&half);
    prof_pq_clear(&mp);

    if (cos_step_out && sin_step_out) {
        u32 d = nf_out->deg;
        BrepNfElem th, th2, one, two, num_c, num_s, den, c2, s2, sum2;
        nfe_init(&th, d);    nfe_init(&th2, d);
        nfe_init(&one, d);   nfe_init(&two, d);
        nfe_init(&num_c, d); nfe_init(&num_s, d);
        nfe_init(&den, d);   nfe_init(&c2, d);
        nfe_init(&s2, d);    nfe_init(&sum2, d);

        nfe_set_i64(&one, d, 1, 1);
        nfe_set_i64(&two, d, 2, 1);
        /* Generator theta = 0 + 1*z */
        br_set_i64(nfe_at(&th, 1u), 1, 1);

        nfe_mul(&th2, nf_out, &th, &th);
        nfe_add(&den, nf_out, &one, &th2);
        nfe_sub(&num_c, nf_out, &one, &th2);
        nfe_mul(&num_s, nf_out, &two, &th);

        nfe_init(cos_step_out, d);
        nfe_init(sin_step_out, d);
        bool ok_c = nfe_div(cos_step_out, nf_out, &num_c, &den);
        bool ok_s = nfe_div(sin_step_out, nf_out, &num_s, &den);

        /* Self-certify exact unit circle identity cos^2 + sin^2 === 1 in Q(theta)! */
        nfe_mul(&c2, nf_out, cos_step_out, cos_step_out);
        nfe_mul(&s2, nf_out, sin_step_out, sin_step_out);
        nfe_add(&sum2, nf_out, &c2, &s2);
        nfe_sub(&sum2, nf_out, &sum2, &one);
        bool unit_ok = ok_c && ok_s && nfe_is_zero(&sum2);

        nfe_clear(&th);    nfe_clear(&th2);
        nfe_clear(&one);   nfe_clear(&two);
        nfe_clear(&num_c); nfe_clear(&num_s);
        nfe_clear(&den);   nfe_clear(&c2);
        nfe_clear(&s2);    nfe_clear(&sum2);

        if (!unit_ok) {
            nfe_clear(cos_step_out);
            nfe_clear(sin_step_out);
            nf_clear_field(nf_out);
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

void brep_cyclotomic_trig_pow(const BrepNumField *nf,
                              const BrepNfElem *cos_1, const BrepNfElem *sin_1,
                              i32 k,
                              BrepNfElem *cos_k_out, BrepNfElem *sin_k_out) {
    u32 d = nf->deg;
    if (k == 0) {
        nfe_set_i64(cos_k_out, d, 1, 1);
        nfe_set_i64(sin_k_out, d, 0, 1);
        return;
    }

    /* Read inputs into locals BEFORE writing outputs so aliasing (e.g. cos_k_out == cos_1) is 100% safe! */
    bool neg = (k < 0);
    u32 e = neg ? (u32)(-(i64)k) : (u32)k;

    BrepNfElem bc, bs, rc, rs, t1, t2, nc, ns;
    nfe_init(&bc, d); nfe_init(&bs, d);
    nfe_init(&rc, d); nfe_init(&rs, d);
    nfe_init(&t1, d); nfe_init(&t2, d);
    nfe_init(&nc, d); nfe_init(&ns, d);

    nfe_copy(&bc, cos_1);
    if (neg) nfe_neg(&bs, sin_1);
    else nfe_copy(&bs, sin_1);

    nfe_set_i64(&rc, d, 1, 1);
    nfe_set_i64(&rs, d, 0, 1);

    while (e > 0u) {
        if ((e & 1u) != 0u) {
            /* (rc + i*rs) * (bc + i*bs) */
            nfe_mul(&t1, nf, &rc, &bc); nfe_mul(&t2, nf, &rs, &bs); nfe_sub(&nc, nf, &t1, &t2);
            nfe_mul(&t1, nf, &rs, &bc); nfe_mul(&t2, nf, &rc, &bs); nfe_add(&ns, nf, &t1, &t2);
            nfe_copy(&rc, &nc);
            nfe_copy(&rs, &ns);
        }
        e >>= 1;
        if (e > 0u) {
            nfe_mul(&t1, nf, &bc, &bc); nfe_mul(&t2, nf, &bs, &bs); nfe_sub(&nc, nf, &t1, &t2);
            nfe_mul(&t1, nf, &bc, &bs); nfe_add(&ns, nf, &t1, &t1);
            nfe_copy(&bc, &nc);
            nfe_copy(&bs, &ns);
        }
    }

    nfe_copy(cos_k_out, &rc);
    nfe_copy(sin_k_out, &rs);

    nfe_clear(&bc); nfe_clear(&bs);
    nfe_clear(&rc); nfe_clear(&rs);
    nfe_clear(&t1); nfe_clear(&t2);
    nfe_clear(&nc); nfe_clear(&ns);
}

/* ============================================================================
 * 3. Native Arbitrary-n Exact `GroupPolarArray` (`brep_make_polar_array_*`)
 * ============================================================================ */

static void prof_v3_sub_polar(BrepVec3Nf *out, const BrepNumField *nf,
                              const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_sub(&out->x, nf, &a->x, &b->x);
    nfe_sub(&out->y, nf, &a->y, &b->y);
    nfe_sub(&out->z, nf, &a->z, &b->z);
}

u64 brep_make_polar_array_rat(BrepCtx *ctx,
                              BrepShell *out,
                              const BrepShell *src,
                              const BrepBigRat axis_origin[3],
                              const BrepBigRat axis_dir[3],
                              u32 count,
                              i32 offset_num,
                              i32 step_num,
                              u32 angle_den,
                              u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !axis_origin || !axis_dir ||
        count == 0u || angle_den == 0u || src->n_faces == 0u) {
        return BREP_ERR_DEGENERATE;
    }

    /* Validate axis length > 0 */
    BrepBigRat len2, len_coeff;
    br_init(&len2); br_init(&len_coeff);
    prof_br_vec3_dot(&len2, axis_dir, axis_dir);
    if (prof_br_sgn(&len2) <= 0) {
        br_clear(&len2); br_clear(&len_coeff);
        return BREP_ERR_DEGENERATE;
    }

    /* Normalize angles modulo angle_den and reduce by common divisor */
    i64 den64 = (i64)angle_den;
    i64 off_m = ((i64)offset_num % den64 + den64) % den64;
    i64 stp_m = ((i64)step_num % den64 + den64) % den64;
    if (count == 1u) stp_m = 0;
    if (count > 1u && stp_m == 0) {
        br_clear(&len2); br_clear(&len_coeff);
        return BREP_ERR_DEGENERATE;
    }

    u32 g = angle_den;
    if (off_m != 0) g = prof_gcd_u32(g, (u32)off_m);
    if (stp_m != 0) g = prof_gcd_u32(g, (u32)stp_m);
    u32 q = angle_den / g;
    i32 off_red = (i32)(off_m / (i64)g);
    i32 stp_red = (i32)(stp_m / (i64)g);

    /* Extract exact square-root decomposition of |axis_dir| */
    u64 axis_sf = 1ULL;
    if (!prof_rat_sqrt_decompose(&len2, &len_coeff, &axis_sf)) {
        br_clear(&len2); br_clear(&len_coeff);
        return BREP_ERR_UNSUPPORTED;
    }
    br_clear(&len2);

    /* Initialize canonical cyclotomic field Q(tan(pi / q)) + unit step (cos_1, sin_1) */
    BrepNumField rot_nf;
    BrepNfElem cos_1_r, sin_1_r;
    memset(&cos_1_r, 0, sizeof(cos_1_r));
    memset(&sin_1_r, 0, sizeof(sin_1_r));
    u64 rc = brep_init_cyclotomic_field(&rot_nf, q, &cos_1_r, &sin_1_r);
    if (rc != BREP_OK) {
        br_clear(&len_coeff);
        return rc;
    }

    /* Join axis normalization sqrt(axis_sf) if non-rational, then join with src->nf */
    BrepNumField work_nf;
    memset(&work_nf, 0, sizeof(work_nf));
    if (!nf_join_fields(&work_nf, &src->nf, &rot_nf)) {
        nfe_clear(&cos_1_r); nfe_clear(&sin_1_r);
        nf_clear_field(&rot_nf);
        br_clear(&len_coeff);
        return BREP_ERR_UNSUPPORTED;
    }
    if (axis_sf > 1ULL && !prof_nf_join_quad_d(&work_nf, axis_sf)) {
        nf_clear_field(&work_nf);
        nfe_clear(&cos_1_r); nfe_clear(&sin_1_r);
        nf_clear_field(&rot_nf);
        br_clear(&len_coeff);
        return BREP_ERR_UNSUPPORTED;
    }

    u32 d = work_nf.deg;
    BrepNfElem cos_1, sin_1;
    nfe_init(&cos_1, d);
    nfe_init(&sin_1, d);
    bool emb_ok = nfe_embed_field(&cos_1, &work_nf, &cos_1_r, &rot_nf) &&
                  nfe_embed_field(&sin_1, &work_nf, &sin_1_r, &rot_nf);
    nfe_clear(&cos_1_r);
    nfe_clear(&sin_1_r);
    nf_clear_field(&rot_nf);

    if (!emb_ok) {
        nfe_clear(&cos_1); nfe_clear(&sin_1);
        nf_clear_field(&work_nf);
        br_clear(&len_coeff);
        return BREP_ERR_UNSUPPORTED;
    }

    /* Compute exact unit axis a_hat in work_nf and axis_origin P0 in work_nf */
    BrepNfElem ax_len, sf_elem, c_elem, one;
    nfe_init(&ax_len, d); nfe_init(&sf_elem, d);
    nfe_init(&c_elem, d); nfe_init(&one, d);
    nfe_set_i64(&one, d, 1, 1);
    nfe_set_rat(&c_elem, d, &len_coeff);
    if (axis_sf == 1ULL) {
        nfe_copy(&ax_len, &c_elem);
    } else {
        nfe_set_sqrt_d(&sf_elem, &work_nf, axis_sf);
        nfe_mul(&ax_len, &work_nf, &c_elem, &sf_elem);
    }
    br_clear(&len_coeff);

    BrepVec3Nf a_hat, p0_nf;
    prof_v3_init(&a_hat, d);
    prof_v3_init(&p0_nf, d);
    prof_v3_set_rat(&p0_nf, d, axis_origin);

    BrepNfElem *ac[3] = { &a_hat.x, &a_hat.y, &a_hat.z };
    bool axis_ok = !nfe_is_zero(&ax_len);
    for (int i = 0; i < 3 && axis_ok; i++) {
        BrepNfElem raw_a;
        nfe_init(&raw_a, d);
        nfe_set_rat(&raw_a, d, &axis_dir[i]);
        if (!nfe_div(ac[i], &work_nf, &raw_a, &ax_len)) axis_ok = false;
        nfe_clear(&raw_a);
    }
    /* Verify a_hat . a_hat === 1 */
    if (axis_ok) {
        BrepNfElem a2, diff;
        nfe_init(&a2, d); nfe_init(&diff, d);
        prof_v3_dot(&a2, &work_nf, &a_hat, &a_hat);
        nfe_sub(&diff, &work_nf, &a2, &one);
        if (!nfe_is_zero(&diff)) axis_ok = false;
        nfe_clear(&a2); nfe_clear(&diff);
    }

    nfe_clear(&ax_len); nfe_clear(&sf_elem); nfe_clear(&c_elem);
    if (!axis_ok) {
        prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
        nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
        nf_clear_field(&work_nf);
        return BREP_ERR_CERT_FAIL;
    }

    {
        u64 live_rc = BREP_OK;
        if (xform_try_live_polar_array(ctx, out, src, &work_nf, &p0_nf, &a_hat,
                                       count, off_red, stp_red, q, &cos_1, &sin_1,
                                       flags, &live_rc)) {
            prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
            nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
            nf_clear_field(&work_nf);
            return live_rc;
        }
    }

    /* Precompute Rodrigues skew matrix K and K^2 = a_hat*a_hat^T - I */
    BrepNfElem K[3][3], K2[3][3], R[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&K[i][j], d);
            nfe_init(&K2[i][j], d);
            nfe_init(&R[i][j], d);
        }
    }
    nfe_neg(&K[0][1], &a_hat.z); nfe_copy(&K[0][2], &a_hat.y);
    nfe_copy(&K[1][0], &a_hat.z); nfe_neg(&K[1][2], &a_hat.x);
    nfe_neg(&K[2][0], &a_hat.y); nfe_copy(&K[2][1], &a_hat.x);

    const BrepNfElem *ah[3] = { &a_hat.x, &a_hat.y, &a_hat.z };
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_mul(&K2[i][j], &work_nf, ah[i], ah[j]);
            if (i == j) nfe_sub(&K2[i][j], &work_nf, &K2[i][j], &one);
        }
    }

    BrepNfElem cj, sj, one_m_c, t1, t2;
    nfe_init(&cj, d); nfe_init(&sj, d); nfe_init(&one_m_c, d);
    nfe_init(&t1, d); nfe_init(&t2, d);
    BrepVec3Nf rp0, tj;
    prof_v3_init(&rp0, d);
    prof_v3_init(&tj, d);

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool has_acc = false;
    rc = BREP_OK;

    for (u32 j = 0u; j < count && rc == BREP_OK; j++) {
        i32 mul_j = (i32)(((i64)off_red + (i64)j * (i64)stp_red) % (i64)q);
        brep_cyclotomic_trig_pow(&work_nf, &cos_1, &sin_1, mul_j, &cj, &sj);
        nfe_sub(&one_m_c, &work_nf, &one, &cj);

        for (int r = 0; r < 3; r++) {
            for (int c = 0; c < 3; c++) {
                nfe_set_i64(&R[r][c], d, (r == c) ? 1 : 0, 1);
                nfe_mul(&t1, &work_nf, &sj, &K[r][c]);
                nfe_mul(&t2, &work_nf, &one_m_c, &K2[r][c]);
                nfe_add(&R[r][c], &work_nf, &R[r][c], &t1);
                nfe_add(&R[r][c], &work_nf, &R[r][c], &t2);
            }
        }
        /* T_j = P0 - R_j * P0 */
        prof_mat3_mul_v3(&rp0, &work_nf, R, &p0_nf);
        prof_v3_sub_polar(&tj, &work_nf, &p0_nf, &rp0);

        BrepShell copy_j;
        memset(&copy_j, 0, sizeof(copy_j));
        rc = brep_shell_transform_field(&copy_j, src, &work_nf, R, &tj);
        if (rc != BREP_OK) {
            brep_shell_free(&copy_j);
            if (has_acc) {
                brep_shell_free(&acc);
                has_acc = false;
            }
            break;
        }
        for (u32 fi = 0u; fi < copy_j.n_faces; fi++) {
            copy_j.faces[fi].user_tag = prof_encode_array_tag(src->faces[fi].user_tag, j);
        }

        if (!has_acc) {
            acc = copy_j;
            has_acc = true;
        } else {
            BrepShell next;
            memset(&next, 0, sizeof(next));
            rc = prof_combine_shells(ctx, &next, &acc, &copy_j, flags);
            brep_shell_free(&copy_j);
            brep_shell_free(&acc);
            has_acc = false;
            if (rc == BREP_OK) {
                acc = next;
                has_acc = true;
            } else {
                brep_shell_free(&next);
            }
        }
    }

    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_clear(&K[i][j]);
            nfe_clear(&K2[i][j]);
            nfe_clear(&R[i][j]);
        }
    }
    nfe_clear(&cj); nfe_clear(&sj); nfe_clear(&one_m_c);
    nfe_clear(&t1); nfe_clear(&t2);
    prof_v3_clear(&rp0); prof_v3_clear(&tj);
    prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
    nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
    nf_clear_field(&work_nf);

    if (rc != BREP_OK || !has_acc) {
        if (has_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return BREP_OK;
}

u64 brep_make_polar_array_n_rat(BrepCtx *ctx,
                                BrepShell *out,
                                const BrepShell *src,
                                const BrepBigRat axis_origin[3],
                                const BrepBigRat axis_dir[3],
                                u32 n,
                                u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (n == 0u) return BREP_ERR_DEGENERATE;
    return brep_make_polar_array_rat(ctx, out, src, axis_origin, axis_dir,
                                     n, 0, 1, n, flags);
}

/* Exact polar array around a unit axis (axis_origin, axis_unit) already expressed in src->nf!
 * Validates exact axis_unit . axis_unit === 1 in work_nf before rotating. */
u64 brep_make_polar_array_nf(BrepCtx *ctx,
                             BrepShell *out,
                             const BrepShell *src,
                             const BrepVec3Nf *axis_origin,
                             const BrepVec3Nf *axis_unit,
                             u32 count,
                             i32 offset_num,
                             i32 step_num,
                             u32 angle_den,
                             u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !axis_origin || !axis_unit ||
        count == 0u || angle_den == 0u || src->n_faces == 0u ||
        axis_origin->x.deg != src->nf.deg || axis_origin->y.deg != src->nf.deg ||
        axis_origin->z.deg != src->nf.deg || axis_unit->x.deg != src->nf.deg ||
        axis_unit->y.deg != src->nf.deg || axis_unit->z.deg != src->nf.deg) {
        return BREP_ERR_DEGENERATE;
    }

    i64 den64 = (i64)angle_den;
    i64 off_m = ((i64)offset_num % den64 + den64) % den64;
    i64 stp_m = ((i64)step_num % den64 + den64) % den64;
    if (count == 1u) stp_m = 0;
    if (count > 1u && stp_m == 0) return BREP_ERR_DEGENERATE;

    u32 g = angle_den;
    if (off_m != 0) g = prof_gcd_u32(g, (u32)off_m);
    if (stp_m != 0) g = prof_gcd_u32(g, (u32)stp_m);
    u32 q = angle_den / g;
    i32 off_red = (i32)(off_m / (i64)g);
    i32 stp_red = (i32)(stp_m / (i64)g);

    BrepNumField rot_nf;
    BrepNfElem cos_1_r, sin_1_r;
    memset(&cos_1_r, 0, sizeof(cos_1_r));
    memset(&sin_1_r, 0, sizeof(sin_1_r));
    u64 rc = brep_init_cyclotomic_field(&rot_nf, q, &cos_1_r, &sin_1_r);
    if (rc != BREP_OK) return rc;

    BrepNumField work_nf;
    memset(&work_nf, 0, sizeof(work_nf));
    if (!nf_join_fields(&work_nf, &src->nf, &rot_nf)) {
        nfe_clear(&cos_1_r); nfe_clear(&sin_1_r);
        nf_clear_field(&rot_nf);
        return BREP_ERR_UNSUPPORTED;
    }

    u32 d = work_nf.deg;
    BrepNfElem cos_1, sin_1, one;
    nfe_init(&cos_1, d); nfe_init(&sin_1, d); nfe_init(&one, d);
    nfe_set_i64(&one, d, 1, 1);

    BrepVec3Nf a_hat, p0_nf;
    prof_v3_init(&a_hat, d);
    prof_v3_init(&p0_nf, d);

    bool emb_ok = nfe_embed_field(&cos_1, &work_nf, &cos_1_r, &rot_nf) &&
                  nfe_embed_field(&sin_1, &work_nf, &sin_1_r, &rot_nf) &&
                  nfe_embed_field(&a_hat.x, &work_nf, &axis_unit->x, &src->nf) &&
                  nfe_embed_field(&a_hat.y, &work_nf, &axis_unit->y, &src->nf) &&
                  nfe_embed_field(&a_hat.z, &work_nf, &axis_unit->z, &src->nf) &&
                  nfe_embed_field(&p0_nf.x, &work_nf, &axis_origin->x, &src->nf) &&
                  nfe_embed_field(&p0_nf.y, &work_nf, &axis_origin->y, &src->nf) &&
                  nfe_embed_field(&p0_nf.z, &work_nf, &axis_origin->z, &src->nf);
    nfe_clear(&cos_1_r); nfe_clear(&sin_1_r);
    nf_clear_field(&rot_nf);

    if (emb_ok) {
        BrepNfElem a2, diff;
        nfe_init(&a2, d); nfe_init(&diff, d);
        prof_v3_dot(&a2, &work_nf, &a_hat, &a_hat);
        nfe_sub(&diff, &work_nf, &a2, &one);
        if (!nfe_is_zero(&diff)) emb_ok = false;
        nfe_clear(&a2); nfe_clear(&diff);
    }
    if (!emb_ok) {
        prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
        nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
        nf_clear_field(&work_nf);
        return BREP_ERR_DEGENERATE;
    }

    {
        u64 live_rc = BREP_OK;
        if (xform_try_live_polar_array(ctx, out, src, &work_nf, &p0_nf, &a_hat,
                                       count, off_red, stp_red, q, &cos_1, &sin_1,
                                       flags, &live_rc)) {
            prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
            nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
            nf_clear_field(&work_nf);
            return live_rc;
        }
    }

    BrepNfElem K[3][3], K2[3][3], R[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&K[i][j], d); nfe_init(&K2[i][j], d); nfe_init(&R[i][j], d);
        }
    }
    nfe_neg(&K[0][1], &a_hat.z); nfe_copy(&K[0][2], &a_hat.y);
    nfe_copy(&K[1][0], &a_hat.z); nfe_neg(&K[1][2], &a_hat.x);
    nfe_neg(&K[2][0], &a_hat.y); nfe_copy(&K[2][1], &a_hat.x);

    const BrepNfElem *ah[3] = { &a_hat.x, &a_hat.y, &a_hat.z };
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_mul(&K2[i][j], &work_nf, ah[i], ah[j]);
            if (i == j) nfe_sub(&K2[i][j], &work_nf, &K2[i][j], &one);
        }
    }

    BrepNfElem cj, sj, one_m_c, t1, t2;
    nfe_init(&cj, d); nfe_init(&sj, d); nfe_init(&one_m_c, d);
    nfe_init(&t1, d); nfe_init(&t2, d);
    BrepVec3Nf rp0, tj;
    prof_v3_init(&rp0, d); prof_v3_init(&tj, d);

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool has_acc = false;
    rc = BREP_OK;

    for (u32 j = 0u; j < count && rc == BREP_OK; j++) {
        i32 mul_j = (i32)(((i64)off_red + (i64)j * (i64)stp_red) % (i64)q);
        brep_cyclotomic_trig_pow(&work_nf, &cos_1, &sin_1, mul_j, &cj, &sj);
        nfe_sub(&one_m_c, &work_nf, &one, &cj);

        for (int r = 0; r < 3; r++) {
            for (int c = 0; c < 3; c++) {
                nfe_set_i64(&R[r][c], d, (r == c) ? 1 : 0, 1);
                nfe_mul(&t1, &work_nf, &sj, &K[r][c]);
                nfe_mul(&t2, &work_nf, &one_m_c, &K2[r][c]);
                nfe_add(&R[r][c], &work_nf, &R[r][c], &t1);
                nfe_add(&R[r][c], &work_nf, &R[r][c], &t2);
            }
        }
        prof_mat3_mul_v3(&rp0, &work_nf, R, &p0_nf);
        prof_v3_sub_polar(&tj, &work_nf, &p0_nf, &rp0);

        BrepShell copy_j;
        memset(&copy_j, 0, sizeof(copy_j));
        rc = brep_shell_transform_field(&copy_j, src, &work_nf, R, &tj);
        if (rc != BREP_OK) {
            brep_shell_free(&copy_j);
            if (has_acc) {
                brep_shell_free(&acc);
                has_acc = false;
            }
            break;
        }
        for (u32 fi = 0u; fi < copy_j.n_faces; fi++) {
            copy_j.faces[fi].user_tag = prof_encode_array_tag(src->faces[fi].user_tag, j);
        }

        if (!has_acc) {
            acc = copy_j;
            has_acc = true;
        } else {
            BrepShell next;
            memset(&next, 0, sizeof(next));
            rc = prof_combine_shells(ctx, &next, &acc, &copy_j, flags);
            brep_shell_free(&copy_j);
            brep_shell_free(&acc);
            has_acc = false;
            if (rc == BREP_OK) {
                acc = next;
                has_acc = true;
            } else {
                brep_shell_free(&next);
            }
        }
    }

    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_clear(&K[i][j]); nfe_clear(&K2[i][j]); nfe_clear(&R[i][j]);
        }
    }
    nfe_clear(&cj); nfe_clear(&sj); nfe_clear(&one_m_c);
    nfe_clear(&t1); nfe_clear(&t2);
    prof_v3_clear(&rp0); prof_v3_clear(&tj);
    prof_v3_clear(&a_hat); prof_v3_clear(&p0_nf);
    nfe_clear(&one); nfe_clear(&cos_1); nfe_clear(&sin_1);
    nf_clear_field(&work_nf);

    if (rc != BREP_OK || !has_acc) {
        if (has_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return BREP_OK;
}
