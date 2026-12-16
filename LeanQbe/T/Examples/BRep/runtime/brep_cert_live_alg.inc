/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact Algebraic UV Certifier Primitives (`brep_cert_live_alg.inc`):
 *   Closes Audit R182 P1-1 & P1-2 with ZERO floating-point heuristics:
 *   - `lb_nfe_orient2d` / `lb_ra_orient2d`: exact 2D orientation sign in `Q(theta)`
 *     (arbitrary degree `nf->deg >= 1` & arbitrary denominators) and `BrepRealAlg`.
 *   - `lb_p1_cauchy_bound` & `lb_alg_eval_branch_all_R`: exact real-branch evaluation
 *     over ALL of `R` (not restricted to `[0, 1]`), validating `mid_val` incidence on
 *     `curve_g = 0` and tracking branch rank across any `disc(u) * lc_v(u)` roots.
 *   - `lb_alg_seg_certify_linear_ineq`: exact resultant + Sturm root isolation + IVT
 *     certification that `A*u + B*v + C <= 0` holds for EVERY real point on a
 *     `BREP_UV_SEG_ALG` arc (used for BOTH curved `[0, 1]^2` UV domain enclosure AND
 *     planar-face 6-plane `f->bbox` AABB enclosure — catches arbitrarily narrow bulges!).
 *   - `lb_alg_segs_cross_exact`: exact bivariate Sylvester resultant (`p2_resultant_v` /
 *     `p2_swap_uv`) + Sturm root isolation + open-subinterval sign & tangency verification
 *     (replaces 7-sample `double` & 2-chord heuristics completely!).
 *   - `lb_linear_segs_cross_exact` & `lb_loop_geom_orient_exact`: exact zero-epsilon
 *     linear crossing/T-junction/overlap detection and exact `nfe` shoelace orientation.
 */
#ifndef BREP_CERT_LIVE_ALG_INC
#define BREP_CERT_LIVE_ALG_INC

static void lb_br_abs(BrepBigRat *out, const BrepBigRat *a) {
    if (a->num.sign < 0) br_neg(out, a);
    else                 br_copy(out, a);
}

/* Exact 2D orientation sign in {-1, 0, +1} of (b - a) x (c - a) over Q(theta). */
static i32 lb_nfe_orient2d(const BrepNumField *nf,
                           const BrepNfElem *ax, const BrepNfElem *ay,
                           const BrepNfElem *bx, const BrepNfElem *by,
                           const BrepNfElem *cx, const BrepNfElem *cy) {
    u32 d = nf->deg;
    BrepNfElem dx1, dy1, dx2, dy2, p1, p2, det;
    nfe_init(&dx1, d); nfe_init(&dy1, d);
    nfe_init(&dx2, d); nfe_init(&dy2, d);
    nfe_init(&p1, d);  nfe_init(&p2, d); nfe_init(&det, d);
    nfe_sub(&dx1, nf, bx, ax); nfe_sub(&dy1, nf, by, ay);
    nfe_sub(&dx2, nf, cx, ax); nfe_sub(&dy2, nf, cy, ay);
    nfe_mul(&p1, nf, &dx1, &dy2);
    nfe_mul(&p2, nf, &dy1, &dx2);
    nfe_sub(&det, nf, &p1, &p2);
    i32 s = nfe_sgn(nf, &det);
    nfe_clear(&dx1); nfe_clear(&dy1);
    nfe_clear(&dx2); nfe_clear(&dy2);
    nfe_clear(&p1);  nfe_clear(&p2); nfe_clear(&det);
    return s;
}

/* Exact rational enclosing interval [lo_out, hi_out] for any BrepRealAlg. */
static void lb_ra_get_rat_bounds(const BrepNumField *nf, const BrepRealAlg *r,
                                 const BrepBigRat *th_lo, const BrepBigRat *th_hi,
                                 BrepBigRat *lo_out, BrepBigRat *hi_out) {
    if (!r->is_nf) {
        br_copy(lo_out, &r->lo);
        br_copy(hi_out, &r->hi);
        return;
    }
    if (nf->deg == 1u) {
        br_copy(lo_out, &r->val.c[0]);
        br_copy(hi_out, &r->val.c[0]);
        return;
    }
    nfe_eval_rat_iv(&r->val, th_lo, th_hi, lo_out, hi_out);
}

static void lb_rat_iv_sub(BrepBigRat *olo, BrepBigRat *ohi,
                          const BrepBigRat *alo, const BrepBigRat *ahi,
                          const BrepBigRat *blo, const BrepBigRat *bhi) {
    br_sub(olo, alo, bhi);
    br_sub(ohi, ahi, blo);
}

static void lb_rat_iv_mul(BrepBigRat *olo, BrepBigRat *ohi,
                          const BrepBigRat *alo, const BrepBigRat *ahi,
                          const BrepBigRat *blo, const BrepBigRat *bhi) {
    BrepBigRat p[4];
    for (int i = 0; i < 4; i++) br_init(&p[i]);
    br_mul(&p[0], alo, blo);
    br_mul(&p[1], alo, bhi);
    br_mul(&p[2], ahi, blo);
    br_mul(&p[3], ahi, bhi);
    int imin = 0, imax = 0;
    for (int i = 1; i < 4; i++) {
        if (br_cmp(&p[i], &p[imin]) < 0) imin = i;
        if (br_cmp(&p[i], &p[imax]) > 0) imax = i;
    }
    br_copy(olo, &p[imin]);
    br_copy(ohi, &p[imax]);
    for (int i = 0; i < 4; i++) br_clear(&p[i]);
}

/* Exact 2D orientation sign in {-1, 0, +1} for general BrepRealAlg points:
 *   - Uses exact lb_nfe_orient2d whenever all 6 coordinates are is_nf.
 *   - Otherwise refines isolating intervals via exact rational interval arithmetic + bisection. */
static i32 lb_ra_orient2d(const BrepNumField *nf,
                          const BrepRealAlg *ax, const BrepRealAlg *ay,
                          const BrepRealAlg *bx, const BrepRealAlg *by,
                          const BrepRealAlg *cx, const BrepRealAlg *cy,
                          bool *exact_zero_or_resolved) {
    if (exact_zero_or_resolved) *exact_zero_or_resolved = true;
    if (ax->is_nf && ay->is_nf && bx->is_nf && by->is_nf && cx->is_nf && cy->is_nf) {
        return lb_nfe_orient2d(nf, &ax->val, &ay->val, &bx->val, &by->val, &cx->val, &cy->val);
    }
    if ((ra_cmp(nf, ax, bx) == 0 && ra_cmp(nf, ay, by) == 0) ||
        (ra_cmp(nf, ax, cx) == 0 && ra_cmp(nf, ay, cy) == 0) ||
        (ra_cmp(nf, bx, cx) == 0 && ra_cmp(nf, by, cy) == 0)) {
        return 0;
    }
    if ((ra_cmp(nf, ax, bx) == 0 && ra_cmp(nf, ax, cx) == 0) ||
        (ra_cmp(nf, ay, by) == 0 && ra_cmp(nf, ay, cy) == 0)) {
        return 0;
    }

    u32 d = nf->deg;
    BrepRealAlg pts[6];
    const BrepRealAlg *src[6] = { ax, ay, bx, by, cx, cy };
    for (int i = 0; i < 6; i++) { ra_init(&pts[i], d); ra_copy(&pts[i], src[i]); }

    BrepBigRat th_lo, th_hi, th_mid;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;

    BrepBigRat lo[6], hi[6], dx1l, dx1h, dy1l, dy1h, dx2l, dx2h, dy2l, dy2h;
    BrepBigRat p1l, p1h, p2l, p2h, dl, dh, r0;
    for (int i = 0; i < 6; i++) { br_init(&lo[i]); br_init(&hi[i]); }
    br_init(&dx1l); br_init(&dx1h); br_init(&dy1l); br_init(&dy1h);
    br_init(&dx2l); br_init(&dx2h); br_init(&dy2l); br_init(&dy2h);
    br_init(&p1l);  br_init(&p1h);  br_init(&p2l);  br_init(&p2h);
    br_init(&dl);   br_init(&dh);   br_init(&r0);   br_set_i64(&r0, 0, 1);

    i32 res = 0;
    bool resolved = false;
    for (int it = 0; it < 96; it++) {
        for (int i = 0; i < 6; i++) lb_ra_get_rat_bounds(nf, &pts[i], &th_lo, &th_hi, &lo[i], &hi[i]);
        lb_rat_iv_sub(&dx1l, &dx1h, &lo[2], &hi[2], &lo[0], &hi[0]);
        lb_rat_iv_sub(&dy1l, &dy1h, &lo[3], &hi[3], &lo[1], &hi[1]);
        lb_rat_iv_sub(&dx2l, &dx2h, &lo[4], &hi[4], &lo[0], &hi[0]);
        lb_rat_iv_sub(&dy2l, &dy2h, &lo[5], &hi[5], &lo[1], &hi[1]);
        lb_rat_iv_mul(&p1l, &p1h, &dx1l, &dx1h, &dy2l, &dy2h);
        lb_rat_iv_mul(&p2l, &p2h, &dy1l, &dy1h, &dx2l, &dx2h);
        lb_rat_iv_sub(&dl, &dh, &p1l, &p1h, &p2l, &p2h);
        if (br_cmp(&dl, &r0) > 0) { res = 1;  resolved = true; break; }
        if (br_cmp(&dh, &r0) < 0) { res = -1; resolved = true; break; }
        if (br_cmp(&dl, &r0) == 0 && br_cmp(&dh, &r0) == 0) { res = 0; resolved = true; break; }
        for (int i = 0; i < 6; i++) {
            if (!pts[i].is_nf) ra_bisect_once(nf, &pts[i]);
        }
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }

    if (exact_zero_or_resolved) *exact_zero_or_resolved = resolved;
    for (int i = 0; i < 6; i++) { ra_clear(&pts[i]); br_clear(&lo[i]); br_clear(&hi[i]); }
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
    br_clear(&dx1l); br_clear(&dx1h); br_clear(&dy1l); br_clear(&dy1h);
    br_clear(&dx2l); br_clear(&dx2h); br_clear(&dy2l); br_clear(&dy2h);
    br_clear(&p1l);  br_clear(&p1h);  br_clear(&p2l);  br_clear(&p2h);
    br_clear(&dl);   br_clear(&dh);   br_clear(&r0);
    return res;
}

/* Exact positive rational Cauchy root bound R >= 1: every real root of p(x) = 0 lies in (-R, +R). */
static void lb_p1_cauchy_bound(BrepBigRat *bound_out, const BrepNumField *nf, const BrepPoly1 *p) {
    u32 d = nf->deg;
    i32 deg = p->deg;
    while (deg >= 0 && nfe_is_zero(&p->c[deg])) deg--;
    br_set_i64(bound_out, 1, 1);
    if (deg <= 0) return;

    BrepNfElem q; nfe_init(&q, d);
    BrepBigRat qlo, qhi, alo, ahi, cur, one;
    br_init(&qlo); br_init(&qhi); br_init(&alo); br_init(&ahi); br_init(&cur); br_init(&one);
    br_set_i64(&one, 1, 1);
    br_set_i64(&cur, 0, 1);

    for (i32 i = 0; i < deg; i++) {
        if (nfe_is_zero(&p->c[i])) continue;
        if (!nfe_div(&q, nf, &p->c[i], &p->c[deg])) continue;
        if (d == 1u) {
            lb_br_abs(&alo, &q.c[0]);
            if (br_cmp(&alo, &cur) > 0) br_copy(&cur, &alo);
        } else {
            nfe_eval_rat_iv(&q, &nf->theta_lo, &nf->theta_hi, &qlo, &qhi);
            lb_br_abs(&alo, &qlo);
            lb_br_abs(&ahi, &qhi);
            if (br_cmp(&alo, &cur) > 0) br_copy(&cur, &alo);
            if (br_cmp(&ahi, &cur) > 0) br_copy(&cur, &ahi);
        }
    }
    /* bound_out = 1 + cur + 1 (strictly greater than Cauchy bound 1 + max|c_i/c_d|!) */
    br_add(bound_out, &cur, &one);
    br_add(bound_out, bound_out, &one);

    nfe_clear(&q);
    br_clear(&qlo); br_clear(&qhi); br_clear(&alo); br_clear(&ahi); br_clear(&cur); br_clear(&one);
}

/* Isolate ALL real roots of univariate polynomial p(x) = 0 over ALL of R (sorted ascending). */
static int lb_p1_all_real_roots(const BrepNumField *nf, const BrepPoly1 *p,
                                BrepRealAlg *roots_out, int max_roots) {
    BrepBigRat R, negR;
    br_init(&R); br_init(&negR);
    lb_p1_cauchy_bound(&R, nf, p);
    br_neg(&negR, &R);
    int nr = p1_real_roots_in_range(nf, p, &negR, &R, roots_out, max_roots);
    br_clear(&R); br_clear(&negR);
    return nr;
}

/* Insert an algebraic root into a sorted deduplicated array (bounded by max_n).
 * [P1-4] Returns false on capacity overflow so callers always fail closed! */
static bool lb_ra_insert_sorted_uniq(const BrepNumField *nf, BrepRealAlg *arr, int *n, int max_n,
                                     const BrepRealAlg *val) {
    for (int i = 0; i < *n; i++) {
        i32 c = ra_cmp(nf, &arr[i], val);
        if (c == 0) return true;
        if (c > 0) {
            if (*n >= max_n) return false;
            for (int j = *n; j > i; j--) ra_copy(&arr[j], &arr[j - 1]);
            ra_copy(&arr[i], val);
            (*n)++;
            return true;
        }
    }
    if (*n >= max_n) return false;
    ra_copy(&arr[*n], val);
    (*n)++;
    return true;
}

/* Compute exact partial derivative dF/du of a bivariate polynomial F(u, v). */
static void lb_p2_deriv_u(BrepPoly2 *out, const BrepNumField *nf, const BrepPoly2 *F) {
    u32 d = nf->deg;
    p2_zero(out, d);
    if (!F || F->deg_u <= 0 || F->deg_v < 0) return;
    p2_ensure(out, F->deg_u - 1, F->deg_v, d);
    out->deg_u = F->deg_u - 1;
    out->deg_v = F->deg_v;
    BrepNfElem k_nf; nfe_init(&k_nf, d);
    for (i32 i = 1; i <= F->deg_u; i++) {
        nfe_set_i64(&k_nf, d, (i64)i, 1);
        for (i32 j = 0; j <= F->deg_v; j++) {
            if (!nfe_is_zero(&F->c[i][j])) {
                nfe_mul(&out->c[i - 1][j], nf, &F->c[i][j], &k_nf);
            }
        }
    }
    nfe_clear(&k_nf);
    p2_norm(out);
}

/* Exact check whether P(x) has ANY real root on closed rational interval [a, b] (or P === 0). */
static bool lb_p1_has_root_in_closed_rat(const BrepNumField *nf, const BrepPoly1 *P,
                                         const BrepBigRat *a, const BrepBigRat *b) {
    if (!P || P->deg < 0) return true; /* Identically zero polynomial -> fail closed! */
    if (P->deg == 0) return nfe_is_zero(&P->c[0]);
    u32 d = nf->deg;
    BrepRealAlg rts[BREP_POLY1_MAX_DEG];
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
    int nr = p1_real_roots_in_range(nf, P, a, b, rts, BREP_POLY1_MAX_DEG);
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
    return (nr > 0);
}

/* Exact check whether P(x) has ANY real root strictly inside open interval (xmin, xmax) (or P === 0). */
static bool lb_p1_has_root_in_open_ra(const BrepNumField *nf, const BrepPoly1 *P,
                                      const BrepRealAlg *xmin, const BrepRealAlg *xmax) {
    if (!P || P->deg < 0) return true;
    if (P->deg == 0) return nfe_is_zero(&P->c[0]);
    u32 d = nf->deg;
    BrepBigRat rlo, rhi, tlo, thi;
    br_init(&rlo); br_init(&rhi); br_init(&tlo); br_init(&thi);
    lb_ra_get_rat_bounds(nf, xmin, &nf->theta_lo, &nf->theta_hi, &rlo, &thi);
    lb_ra_get_rat_bounds(nf, xmax, &nf->theta_lo, &nf->theta_hi, &tlo, &rhi);
    br_clear(&tlo); br_clear(&thi);
    BrepRealAlg rts[BREP_POLY1_MAX_DEG];
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
    int nr = p1_real_roots_in_range(nf, P, &rlo, &rhi, rts, BREP_POLY1_MAX_DEG);
    bool has = false;
    for (int i = 0; i < nr; i++) {
        if (ra_cmp(nf, &rts[i], xmin) > 0 && ra_cmp(nf, &rts[i], xmax) < 0) {
            has = true;
            break;
        }
    }
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
    br_clear(&rlo); br_clear(&rhi);
    return has;
}

/* [P0-1] Exact Implicit-Function-Theorem horizontal-slab box tracker across ONE isolated
 * critical fiber `crit` of disc_v(F) = 0 strictly inside (u_start, u_end) (or (u_end, u_start)).
 * Preconditions:
 *   - lc_v(u) != 0 on [min(u_start, u_end), max(u_start, u_end)]
 *   - `crit` is the ONLY root of disc_v(F) on [min(u_start, u_end), max(u_start, u_end)]
 *   - `rank_in` is the exact real root rank of our smooth branch at `u_start`.
 * Proves via exact horizontal walls v = v_lo, v = v_hi + singular-fiber GCD gv(crit, v) = 0
 * that our branch stays smooth and strictly inside (v_lo, v_hi) across `crit`, landing on a
 * UNIQUE root `rank_out` at `u_end`. Fails closed (returns false) if our branch hits a turning
 * point/singularity or cannot be box-isolated cleanly! Zero `double` heuristics. */
static bool lb_alg_track_across_crit_box(int *rank_out, int *n_end_out,
                                         const BrepNumField *nf, const BrepPoly2 *F,
                                         const BrepPoly2 *Fv,
                                         const BrepBigRat *u_start, int rank_in,
                                         const BrepRealAlg *crit,
                                         const BrepBigRat *u_end) {
    u32 d = nf->deg;
    bool forward = (br_cmp(u_start, u_end) < 0);

    /* Exact polynomial gv(v) vanishing at every singular point (crit, v*) where F = Fv = 0 */
    BrepPoly1 pva, pvb, gv;
    p1_init(&pva, d); p1_init(&pvb, d); p1_init(&gv, d);
    bool have_gv = false;
    if (crit->is_nf) {
        p2_eval_u_nf(&pva, nf, F, &crit->val);
        p2_eval_u_nf(&pvb, nf, Fv, &crit->val);
        p1_gcd(&gv, nf, &pva, &pvb);
        have_gv = true;
    } else if (crit->poly && crit->poly->deg > 0) {
        p2_resultant_u_poly1(&pva, nf, crit->poly, F);
        p2_resultant_u_poly1(&pvb, nf, crit->poly, Fv);
        p1_gcd(&gv, nf, &pva, &pvb);
        have_gv = true;
    }
    p1_clear(&pva); p1_clear(&pvb);
    if (!have_gv || gv.deg < 0) { p1_clear(&gv); return false; }

    /* Shrink an isolating rational bracket [uL, uR] tightly around `crit` inside [u_start, u_end].
     * Because `crit` is the ONLY critical fiber in [u_start, u_end], branch rank is 100% invariant
     * on [u_start, u_near_start] and on [u_near_end, u_end]! */
    BrepBigRat uL, uR, mid_r;
    br_init(&uL); br_init(&uR); br_init(&mid_r);
    if (forward) { br_copy(&uL, u_start); br_copy(&uR, u_end); }
    else         { br_copy(&uL, u_end);   br_copy(&uR, u_start); }

    BrepRealAlg cr_copy; ra_init(&cr_copy, d); ra_copy(&cr_copy, crit);
    bool tracked = false;
    int final_rank = -1, final_n = 0;

    for (int shrink = 0; shrink < 20 && !tracked; shrink++) {
        if (shrink > 0) {
            /* Pull uL and uR halfway closer to crit (staying strictly on their respective sides) */
            BrepRealAlg uL_ra, uR_ra; ra_init(&uL_ra, d); ra_init(&uR_ra, d);
            ra_set_rat(&uL_ra, nf, &uL); ra_set_rat(&uR_ra, nf, &uR);
            if (ra_cmp(nf, &uL_ra, &cr_copy) < 0) {
                ra_rational_between(&mid_r, nf, &uL_ra, &cr_copy);
                br_copy(&uL, &mid_r);
            }
            if (ra_cmp(nf, &cr_copy, &uR_ra) < 0) {
                ra_rational_between(&mid_r, nf, &cr_copy, &uR_ra);
                br_copy(&uR, &mid_r);
            }
            ra_clear(&uL_ra); ra_clear(&uR_ra);
        }
        const BrepBigRat *u_in  = forward ? &uL : &uR;
        const BrepBigRat *u_out = forward ? &uR : &uL;

        BrepPoly1 f_in, f_out;
        p2_eval_u_rat(&f_in, nf, F, u_in);
        p2_eval_u_rat(&f_out, nf, F, u_out);
        BrepRealAlg r_in[BREP_POLY1_MAX_DEG], r_out[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_init(&r_in[i], d); ra_init(&r_out[i], d); }
        int nin  = lb_p1_all_real_roots(nf, &f_in, r_in, BREP_POLY1_MAX_DEG);
        int nout = lb_p1_all_real_roots(nf, &f_out, r_out, BREP_POLY1_MAX_DEG);
        p1_clear(&f_in); p1_clear(&f_out);

        if (rank_in >= 0 && rank_in < nin && nout > 0) {
            /* Pick exact rational horizontal slab [v_lo, v_hi] strictly isolating r_in[rank_in] */
            BrepBigRat v_lo, v_hi, one, tmp_lo, tmp_hi;
            br_init(&v_lo); br_init(&v_hi); br_init(&one); br_init(&tmp_lo); br_init(&tmp_hi);
            br_set_i64(&one, 1, 1);
            if (rank_in > 0) {
                ra_rational_between(&v_lo, nf, &r_in[rank_in - 1], &r_in[rank_in]);
            } else {
                lb_ra_get_rat_bounds(nf, &r_in[0], &nf->theta_lo, &nf->theta_hi, &tmp_lo, &tmp_hi);
                br_sub(&v_lo, &tmp_lo, &one);
            }
            if (rank_in + 1 < nin) {
                ra_rational_between(&v_hi, nf, &r_in[rank_in], &r_in[rank_in + 1]);
            } else {
                lb_ra_get_rat_bounds(nf, &r_in[nin - 1], &nf->theta_lo, &nf->theta_hi, &tmp_lo, &tmp_hi);
                br_add(&v_hi, &tmp_hi, &one);
            }

            /* Verify ALL 4 IFT box conditions:
             * (1) F(u, v_lo) != 0 on [uL, uR]
             * (2) F(u, v_hi) != 0 on [uL, uR]
             * (3) gv(v) = gcd(F, Fv) at crit has 0 roots on [v_lo, v_hi]
             * (4) F(u_out, v) = 0 has EXACTLY 1 real root strictly inside (v_lo, v_hi) */
            BrepPoly1 fw_lo, fw_hi;
            p2_eval_v_rat(&fw_lo, nf, F, &v_lo);
            p2_eval_v_rat(&fw_hi, nf, F, &v_hi);
            bool wall_lo_ok = !lb_p1_has_root_in_closed_rat(nf, &fw_lo, &uL, &uR);
            bool wall_hi_ok = wall_lo_ok && !lb_p1_has_root_in_closed_rat(nf, &fw_hi, &uL, &uR);
            bool no_sing_in_box = wall_hi_ok &&
                                  (gv.deg == 0 || !lb_p1_has_root_in_closed_rat(nf, &gv, &v_lo, &v_hi));
            p1_clear(&fw_lo); p1_clear(&fw_hi);

            if (no_sing_in_box) {
                BrepRealAlg vlo_ra, vhi_ra; ra_init(&vlo_ra, d); ra_init(&vhi_ra, d);
                ra_set_rat(&vlo_ra, nf, &v_lo); ra_set_rat(&vhi_ra, nf, &v_hi);
                int cnt = 0, match_idx = -1;
                for (int k = 0; k < nout; k++) {
                    if (ra_cmp(nf, &r_out[k], &vlo_ra) > 0 && ra_cmp(nf, &r_out[k], &vhi_ra) < 0) {
                        cnt++;
                        match_idx = k;
                    }
                }
                ra_clear(&vlo_ra); ra_clear(&vhi_ra);
                if (cnt == 1) {
                    final_rank = match_idx;
                    final_n = nout;
                    tracked = true;
                }
            }
            br_clear(&v_lo); br_clear(&v_hi); br_clear(&one); br_clear(&tmp_lo); br_clear(&tmp_hi);
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_clear(&r_in[i]); ra_clear(&r_out[i]); }
    }

    ra_clear(&cr_copy);
    br_clear(&uL); br_clear(&uR); br_clear(&mid_r);
    p1_clear(&gv);
    if (tracked) {
        *rank_out = final_rank;
        if (n_end_out) *n_end_out = final_n;
    }
    return tracked;
}

/* Core exact branch evaluator on a smooth u-monotone curve F(u, v) = 0 over ALL of R!
 *   - Validates mid_val is an exact root of F(mid_u, v) = 0 (fail-closed on forged mid_val!).
 *   - [P0-1] Rejects ANY vertical pole lc_v(u) = 0 on [min(mid_u,u_q), max(mid_u,u_q)] fail-closed!
 *   - Tracks exact real root rank across ALL real roots of F(u, v) = 0 in (-inf, +inf) (NEVER
 *     clamped to [0,1]!). Across any critical fiber disc_v(u) = 0 strictly between mid_u and u_q,
 *     uses exact IFT horizontal-slab box isolation (`lb_alg_track_across_crit_box`, ZERO `double`
 *     sheet-jumping!), failing closed if our branch hits a turning point / singularity! */
static bool lb_alg_eval_v_on_poly_all_R(BrepRealAlg *v_out, const BrepNumField *nf,
                                        const BrepPoly2 *F_in,
                                        const BrepRealAlg *u_min, const BrepRealAlg *v_at_umin,
                                        const BrepRealAlg *u_max, const BrepRealAlg *v_at_umax,
                                        const BrepBigRat *mid_u, const BrepRealAlg *mid_v,
                                        const BrepBigRat *u_q) {
    if (!F_in || F_in->deg_u < 0 || F_in->deg_v <= 0) return false;
    u32 d = nf->deg;

    BrepRealAlg uq_ra, mid_ra;
    ra_init(&uq_ra, d); ra_init(&mid_ra, d);
    ra_set_rat(&uq_ra, nf, u_q);
    ra_set_rat(&mid_ra, nf, mid_u);

    i32 clo = ra_cmp(nf, &uq_ra, u_min);
    if (clo < 0) { ra_clear(&uq_ra); ra_clear(&mid_ra); return false; }
    if (clo == 0) { ra_copy(v_out, v_at_umin); ra_clear(&uq_ra); ra_clear(&mid_ra); return true; }
    i32 chi = ra_cmp(nf, &uq_ra, u_max);
    if (chi > 0) { ra_clear(&uq_ra); ra_clear(&mid_ra); return false; }
    if (chi == 0) { ra_copy(v_out, v_at_umax); ra_clear(&uq_ra); ra_clear(&mid_ra); return true; }

    /* Verify mid_u lies strictly inside (u_min, u_max) */
    if (ra_cmp(nf, &mid_ra, u_min) <= 0 || ra_cmp(nf, &mid_ra, u_max) >= 0) {
        ra_clear(&uq_ra); ra_clear(&mid_ra);
        return false;
    }

    /* Strip any repeated v-factors so disc_v(F) is never identically zero on a valid smooth curve */
    BrepPoly2 F_sf;
    const BrepPoly2 *F = F_in;
    bool have_sf = false;
    if (F_in->deg_v >= 2) {
        p2_init(&F_sf, d);
        p2_make_v_squarefree(&F_sf, nf, F_in);
        if (F_sf.deg_v <= 0) { p2_clear(&F_sf); ra_clear(&uq_ra); ra_clear(&mid_ra); return false; }
        F = &F_sf;
        have_sf = true;
    }

    /* [P0-1] Reject any vertical pole lc_v(u) = 0 on the segment between mid_u and u_q! */
    const BrepBigRat *seg_lo = (br_cmp(mid_u, u_q) < 0) ? mid_u : u_q;
    const BrepBigRat *seg_hi = (br_cmp(mid_u, u_q) < 0) ? u_q   : mid_u;
    {
        BrepPoly1 lc_v;
        p2_coeff_v(&lc_v, nf, F, F->deg_v);
        bool has_pole = lb_p1_has_root_in_closed_rat(nf, &lc_v, seg_lo, seg_hi);
        p1_clear(&lc_v);
        if (has_pole) {
            if (have_sf) p2_clear(&F_sf);
            ra_clear(&uq_ra); ra_clear(&mid_ra);
            return false;
        }
    }

    /* 1. Compute exact real root rank of mid_v among ALL real roots of F(mid_u, v) = 0 */
    BrepPoly1 fm;
    p2_eval_u_rat(&fm, nf, F, mid_u);
    if (fm.deg <= 0) {
        p1_clear(&fm);
        if (have_sf) p2_clear(&F_sf);
        ra_clear(&uq_ra); ra_clear(&mid_ra);
        return false;
    }
    BrepRealAlg mrts[BREP_POLY1_MAX_DEG];
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&mrts[i], d);
    int nm = lb_p1_all_real_roots(nf, &fm, mrts, BREP_POLY1_MAX_DEG);
    int rank = -1;
    for (int i = 0; i < nm; i++) {
        if (ra_cmp(nf, &mrts[i], mid_v) == 0) { rank = i; break; }
    }
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&mrts[i]);
    p1_clear(&fm);
    if (rank < 0) {
        if (have_sf) p2_clear(&F_sf);
        ra_clear(&uq_ra); ra_clear(&mid_ra);
        return false;
    }
    if (br_cmp(u_q, mid_u) == 0) {
        ra_copy(v_out, mid_v);
        if (have_sf) p2_clear(&F_sf);
        ra_clear(&uq_ra); ra_clear(&mid_ra);
        return true;
    }

    /* 2. Collect all critical fibers of disc_v(u) = Res_v(F, dF/dv) on [seg_lo, seg_hi] */
    BrepPoly2 Fv;
    p2_init(&Fv, d);
    BrepPoly1 disc;
    if (F->deg_v >= 2) {
        p2_deriv_v(&Fv, nf, F);
        p2_resultant_v(&disc, nf, F, &Fv);
    } else {
        p1_init(&disc, d);
    }

    BrepRealAlg crits[BREP_POLY1_MAX_DEG + 2];
    for (int i = 0; i < BREP_POLY1_MAX_DEG + 2; i++) ra_init(&crits[i], d);
    int n_crits = 0;
    bool crits_ok = true;
    if (F->deg_v >= 2) {
        if (disc.deg < 0) {
            crits_ok = false; /* Non-squarefree / degenerate in v -> fail closed! */
        } else if (disc.deg > 0) {
            BrepRealAlg tmp[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&tmp[i], d);
            int nd = p1_real_roots_in_range(nf, &disc, seg_lo, seg_hi, tmp, BREP_POLY1_MAX_DEG);
            for (int i = 0; i < nd && crits_ok; i++) {
                if (!lb_ra_insert_sorted_uniq(nf, crits, &n_crits, BREP_POLY1_MAX_DEG + 2, &tmp[i]))
                    crits_ok = false;
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&tmp[i]);
        }
    }
    p1_clear(&disc);

    bool ok = false;
    if (crits_ok && n_crits == 0) {
        /* Zero critical fibers between mid_u and u_q => global real root rank is 100% invariant! */
        BrepPoly1 fq;
        p2_eval_u_rat(&fq, nf, F, u_q);
        BrepRealAlg qrts[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&qrts[i], d);
        int nq = lb_p1_all_real_roots(nf, &fq, qrts, BREP_POLY1_MAX_DEG);
        if (nq == nm && rank < nq) {
            ra_copy(v_out, &qrts[rank]);
            ok = true;
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&qrts[i]);
        p1_clear(&fq);
    } else if (crits_ok) {
        /* Exact IFT horizontal-slab box tracking across each isolated critical fiber! */
        bool forward = (br_cmp(mid_u, u_q) < 0);
        int cur_rank = rank;
        int cur_n = nm;
        bool step_ok = true;

        /* Reject if mid_u itself is a critical fiber (cannot start at a singularity) */
        for (int ci = 0; ci < n_crits; ci++) {
            if (ra_cmp(nf, &crits[ci], &mid_ra) == 0) { step_ok = false; break; }
        }
        bool uq_is_crit = false;
        int uq_crit_idx = -1;
        for (int ci = 0; ci < n_crits; ci++) {
            if (ra_cmp(nf, &crits[ci], &uq_ra) == 0) { uq_is_crit = true; uq_crit_idx = ci; break; }
        }

        BrepBigRat cur_u, nxt_u;
        br_init(&cur_u); br_init(&nxt_u);
        br_copy(&cur_u, mid_u);

        if (forward) {
            for (int ci = 0; ci < n_crits && step_ok; ci++) {
                if (ci == uq_crit_idx) break;
                if (ci + 1 < n_crits) {
                    ra_rational_between(&nxt_u, nf, &crits[ci], &crits[ci + 1]);
                } else {
                    br_copy(&nxt_u, u_q);
                }
                step_ok = lb_alg_track_across_crit_box(&cur_rank, &cur_n, nf, F, &Fv,
                                                       &cur_u, cur_rank, &crits[ci], &nxt_u);
                br_copy(&cur_u, &nxt_u);
            }
        } else {
            for (int ci = n_crits - 1; ci >= 0 && step_ok; ci--) {
                if (ci == uq_crit_idx) break;
                if (ci > 0) {
                    ra_rational_between(&nxt_u, nf, &crits[ci - 1], &crits[ci]);
                } else {
                    br_copy(&nxt_u, u_q);
                }
                step_ok = lb_alg_track_across_crit_box(&cur_rank, &cur_n, nf, F, &Fv,
                                                       &cur_u, cur_rank, &crits[ci], &nxt_u);
                br_copy(&cur_u, &nxt_u);
            }
        }

        if (step_ok && !uq_is_crit) {
            BrepPoly1 fq;
            p2_eval_u_rat(&fq, nf, F, u_q);
            BrepRealAlg qrts[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&qrts[i], d);
            int nq = lb_p1_all_real_roots(nf, &fq, qrts, BREP_POLY1_MAX_DEG);
            if (nq == cur_n && cur_rank >= 0 && cur_rank < nq) {
                ra_copy(v_out, &qrts[cur_rank]);
                ok = true;
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&qrts[i]);
            p1_clear(&fq);
        } else if (step_ok && uq_is_crit) {
            /* u_q itself lies on disc_v = 0: check our branch is smooth at u_q by isolating it
             * in a rational slab across u_q using a past-u_q rational probe (or fail closed!). */
            BrepBigRat u_past; br_init(&u_past);
            BrepRealAlg u_past_ra; ra_init(&u_past_ra, d);
            BrepPoly1 fq, fv_q, gv_q;
            p2_eval_u_rat(&fq, nf, F, u_q);
            p2_eval_u_rat(&fv_q, nf, &Fv, u_q);
            p1_init(&gv_q, d);
            p1_gcd(&gv_q, nf, &fq, &fv_q);
            BrepPoly1 f_cur;
            p2_eval_u_rat(&f_cur, nf, F, &cur_u);
            BrepRealAlg r_cur[BREP_POLY1_MAX_DEG], r_q[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_init(&r_cur[i], d); ra_init(&r_q[i], d); }
            int n_cur = lb_p1_all_real_roots(nf, &f_cur, r_cur, BREP_POLY1_MAX_DEG);
            int n_q   = lb_p1_all_real_roots(nf, &fq, r_q, BREP_POLY1_MAX_DEG);
            if (cur_rank >= 0 && cur_rank < n_cur && n_q > 0 && gv_q.deg >= 0) {
                BrepBigRat v_lo, v_hi, one, tlo, thi;
                br_init(&v_lo); br_init(&v_hi); br_init(&one); br_init(&tlo); br_init(&thi);
                br_set_i64(&one, 1, 1);
                if (cur_rank > 0) ra_rational_between(&v_lo, nf, &r_cur[cur_rank - 1], &r_cur[cur_rank]);
                else { lb_ra_get_rat_bounds(nf, &r_cur[0], &nf->theta_lo, &nf->theta_hi, &tlo, &thi); br_sub(&v_lo, &tlo, &one); }
                if (cur_rank + 1 < n_cur) ra_rational_between(&v_hi, nf, &r_cur[cur_rank], &r_cur[cur_rank + 1]);
                else { lb_ra_get_rat_bounds(nf, &r_cur[n_cur - 1], &nf->theta_lo, &nf->theta_hi, &tlo, &thi); br_add(&v_hi, &thi, &one); }
                const BrepBigRat *bL = forward ? &cur_u : u_q;
                const BrepBigRat *bR = forward ? u_q : &cur_u;
                BrepPoly1 fw_lo, fw_hi;
                p2_eval_v_rat(&fw_lo, nf, F, &v_lo);
                p2_eval_v_rat(&fw_hi, nf, F, &v_hi);
                bool w_ok = !lb_p1_has_root_in_closed_rat(nf, &fw_lo, bL, bR) &&
                            !lb_p1_has_root_in_closed_rat(nf, &fw_hi, bL, bR) &&
                            (gv_q.deg == 0 || !lb_p1_has_root_in_closed_rat(nf, &gv_q, &v_lo, &v_hi));
                p1_clear(&fw_lo); p1_clear(&fw_hi);
                if (w_ok) {
                    BrepRealAlg vlo_ra, vhi_ra; ra_init(&vlo_ra, d); ra_init(&vhi_ra, d);
                    ra_set_rat(&vlo_ra, nf, &v_lo); ra_set_rat(&vhi_ra, nf, &v_hi);
                    int cnt = 0, midx = -1;
                    for (int k = 0; k < n_q; k++) {
                        if (ra_cmp(nf, &r_q[k], &vlo_ra) > 0 && ra_cmp(nf, &r_q[k], &vhi_ra) < 0) {
                            cnt++; midx = k;
                        }
                    }
                    ra_clear(&vlo_ra); ra_clear(&vhi_ra);
                    if (cnt == 1) { ra_copy(v_out, &r_q[midx]); ok = true; }
                }
                br_clear(&v_lo); br_clear(&v_hi); br_clear(&one); br_clear(&tlo); br_clear(&thi);
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_clear(&r_cur[i]); ra_clear(&r_q[i]); }
            p1_clear(&f_cur); p1_clear(&fq); p1_clear(&fv_q); p1_clear(&gv_q);
            br_clear(&u_past); ra_clear(&u_past_ra);
        }
        br_clear(&cur_u); br_clear(&nxt_u);
    }

    p2_clear(&Fv);
    if (have_sf) p2_clear(&F_sf);
    for (int i = 0; i < BREP_POLY1_MAX_DEG + 2; i++) ra_clear(&crits[i]);
    ra_clear(&uq_ra); ra_clear(&mid_ra);
    return ok;
}

/* Exact branch evaluation for any BREP_UV_SEG_ALG (u-monotone -> v(u_q); !u_monotone -> u(v_q)). */
static bool lb_alg_eval_seg_monotone_all_R(BrepRealAlg *dep_out, const BrepNumField *nf,
                                           const BrepUvSeg *seg, const BrepBigRat *indep_q) {
    if (!seg || seg->kind != BREP_UV_SEG_ALG || !seg->curve_g) return false;
    if (seg->u_monotone) {
        bool right = (ra_cmp(nf, &seg->u0, &seg->u1) <= 0);
        const BrepRealAlg *umin = right ? &seg->u0 : &seg->u1;
        const BrepRealAlg *vmin = right ? &seg->v0 : &seg->v1;
        const BrepRealAlg *umax = right ? &seg->u1 : &seg->u0;
        const BrepRealAlg *vmax = right ? &seg->v1 : &seg->v0;
        return lb_alg_eval_v_on_poly_all_R(dep_out, nf, seg->curve_g,
                                           umin, vmin, umax, vmax,
                                           &seg->mid_param, &seg->mid_val, indep_q);
    } else {
        BrepPoly2 sw;
        p2_init(&sw, nf->deg);
        p2_swap_uv(&sw, nf, seg->curve_g);
        bool up = (ra_cmp(nf, &seg->v0, &seg->v1) <= 0);
        const BrepRealAlg *vmin = up ? &seg->v0 : &seg->v1;
        const BrepRealAlg *umin = up ? &seg->u0 : &seg->u1;
        const BrepRealAlg *vmax = up ? &seg->v1 : &seg->v0;
        const BrepRealAlg *umax = up ? &seg->u1 : &seg->u0;
        bool ok = lb_alg_eval_v_on_poly_all_R(dep_out, nf, &sw,
                                              vmin, umin, vmax, umax,
                                              &seg->mid_param, &seg->mid_val, indep_q);
        p2_clear(&sw);
        return ok;
    }
}

/* Exact check that A*u + B*v + C <= 0 at a single point (u, v) in BrepRealAlg^2. */
static bool lb_point_satisfies_lin_le0(const BrepNumField *nf,
                                       const BrepNfElem *A, const BrepNfElem *B,
                                       const BrepNfElem *C,
                                       const BrepRealAlg *u, const BrepRealAlg *v) {
    u32 d = nf->deg;
    if (u->is_nf && v->is_nf) {
        BrepNfElem au, bv, sum;
        nfe_init(&au, d); nfe_init(&bv, d); nfe_init(&sum, d);
        nfe_mul(&au, nf, A, &u->val);
        nfe_mul(&bv, nf, B, &v->val);
        nfe_add(&sum, nf, &au, &bv);
        nfe_add(&sum, nf, &sum, C);
        i32 s = nfe_sgn(nf, &sum);
        nfe_clear(&au); nfe_clear(&bv); nfe_clear(&sum);
        return (s <= 0);
    }
    /* One coordinate is exact is_nf and the other is BrepRealAlg -> exact ra_cmp! */
    if (u->is_nf && !nfe_is_zero(B)) {
        BrepNfElem au, rhs, vt;
        nfe_init(&au, d); nfe_init(&rhs, d); nfe_init(&vt, d);
        nfe_mul(&au, nf, A, &u->val);
        nfe_add(&rhs, nf, &au, C);
        nfe_neg(&rhs, &rhs);
        nfe_div(&vt, nf, &rhs, B);
        BrepRealAlg vt_ra; ra_init(&vt_ra, d); ra_set_nf(&vt_ra, nf, &vt);
        i32 cmp = ra_cmp(nf, v, &vt_ra);
        i32 sb = nfe_sgn(nf, B);
        ra_clear(&vt_ra); nfe_clear(&au); nfe_clear(&rhs); nfe_clear(&vt);
        return (sb * cmp <= 0);
    }
    if (v->is_nf && !nfe_is_zero(A)) {
        BrepNfElem bv, rhs, ut;
        nfe_init(&bv, d); nfe_init(&rhs, d); nfe_init(&ut, d);
        nfe_mul(&bv, nf, B, &v->val);
        nfe_add(&rhs, nf, &bv, C);
        nfe_neg(&rhs, &rhs);
        nfe_div(&ut, nf, &rhs, A);
        BrepRealAlg ut_ra; ra_init(&ut_ra, d); ra_set_nf(&ut_ra, nf, &ut);
        i32 cmp = ra_cmp(nf, u, &ut_ra);
        i32 sa = nfe_sgn(nf, A);
        ra_clear(&ut_ra); nfe_clear(&bv); nfe_clear(&rhs); nfe_clear(&ut);
        return (sa * cmp <= 0);
    }
    if (nfe_is_zero(A) && nfe_is_zero(B)) return (nfe_sgn(nf, C) <= 0);
    if (nfe_is_zero(B)) {
        BrepNfElem negC, ut; nfe_init(&negC, d); nfe_init(&ut, d);
        nfe_neg(&negC, C); nfe_div(&ut, nf, &negC, A);
        BrepRealAlg ut_ra; ra_init(&ut_ra, d); ra_set_nf(&ut_ra, nf, &ut);
        i32 cmp = ra_cmp(nf, u, &ut_ra);
        i32 sa = nfe_sgn(nf, A);
        ra_clear(&ut_ra); nfe_clear(&negC); nfe_clear(&ut);
        return (sa * cmp <= 0);
    }
    if (nfe_is_zero(A)) {
        BrepNfElem negC, vt; nfe_init(&negC, d); nfe_init(&vt, d);
        nfe_neg(&negC, C); nfe_div(&vt, nf, &negC, B);
        BrepRealAlg vt_ra; ra_init(&vt_ra, d); ra_set_nf(&vt_ra, nf, &vt);
        i32 cmp = ra_cmp(nf, v, &vt_ra);
        i32 sb = nfe_sgn(nf, B);
        ra_clear(&vt_ra); nfe_clear(&negC); nfe_clear(&vt);
        return (sb * cmp <= 0);
    }
    /* Both u and v are irrational (!is_nf): exact rational interval bisection */
    BrepRealAlg uc, vc; ra_init(&uc, d); ra_init(&vc, d);
    ra_copy(&uc, u); ra_copy(&vc, v);
    BrepBigRat th_lo, th_hi, th_mid;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
    BrepBigRat al, ah, bl, bh, cl, ch, ul, uh, vl, vh, t1l, t1h, t2l, t2h, sl, sh, r0;
    br_init(&al); br_init(&ah); br_init(&bl); br_init(&bh); br_init(&cl); br_init(&ch);
    br_init(&ul); br_init(&uh); br_init(&vl); br_init(&vh);
    br_init(&t1l); br_init(&t1h); br_init(&t2l); br_init(&t2h);
    br_init(&sl); br_init(&sh); br_init(&r0); br_set_i64(&r0, 0, 1);

    bool ok = false;
    for (int it = 0; it < 96; it++) {
        if (d == 1u) {
            br_copy(&al, &A->c[0]); br_copy(&ah, &A->c[0]);
            br_copy(&bl, &B->c[0]); br_copy(&bh, &B->c[0]);
            br_copy(&cl, &C->c[0]); br_copy(&ch, &C->c[0]);
        } else {
            nfe_eval_rat_iv(A, &th_lo, &th_hi, &al, &ah);
            nfe_eval_rat_iv(B, &th_lo, &th_hi, &bl, &bh);
            nfe_eval_rat_iv(C, &th_lo, &th_hi, &cl, &ch);
        }
        lb_ra_get_rat_bounds(nf, &uc, &th_lo, &th_hi, &ul, &uh);
        lb_ra_get_rat_bounds(nf, &vc, &th_lo, &th_hi, &vl, &vh);
        lb_rat_iv_mul(&t1l, &t1h, &al, &ah, &ul, &uh);
        lb_rat_iv_mul(&t2l, &t2h, &bl, &bh, &vl, &vh);
        br_add(&sl, &t1l, &t2l); br_add(&sl, &sl, &cl);
        br_add(&sh, &t1h, &t2h); br_add(&sh, &sh, &ch);
        if (br_cmp(&sh, &r0) <= 0) { ok = true; break; }
        if (br_cmp(&sl, &r0) > 0)  { ok = false; break; }
        ra_bisect_once(nf, &uc);
        ra_bisect_once(nf, &vc);
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }
    ra_clear(&uc); ra_clear(&vc);
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
    br_clear(&al); br_clear(&ah); br_clear(&bl); br_clear(&bh); br_clear(&cl); br_clear(&ch);
    br_clear(&ul); br_clear(&uh); br_clear(&vl); br_clear(&vh);
    br_clear(&t1l); br_clear(&t1h); br_clear(&t2l); br_clear(&t2h);
    br_clear(&sl); br_clear(&sh); br_clear(&r0);
    return ok;
}

/* [R182-P1-1] Exact algebraic certification that A*u + B*v + C <= 0 holds for EVERY real point
 * (u, v) along a BREP_UV_SEG_ALG arc!
 *   Theorem (IVT + Exact Resultant + Sturm):
 *     Let v = phi(u) be a continuous branch of F(u, v) = 0 on [u_min, u_max], and let
 *     R(u) = Res_v(F(u, v), A*u + B*v + C).
 *     If u_min = r_0 < r_1 < ... < r_m = u_max includes ALL real roots of R(u) = 0 in (u_min, u_max),
 *     then A*u + B*phi(u) + C has strictly constant sign on each open sub-interval (r_i, r_{i+1}).
 *     Sampling ONE exact rational q_i in EVERY (r_i, r_{i+1}) and checking A*q_i + B*phi(q_i) + C <= 0
 *     certifies A*u + B*phi(u) + C <= 0 for ALL real u in [u_min, u_max] with ZERO double heuristics! */
static bool lb_alg_seg_certify_linear_ineq(const BrepNumField *nf, const BrepUvSeg *seg,
                                           const BrepNfElem *A_in, const BrepNfElem *B_in,
                                           const BrepNfElem *C_in) {
    if (!seg || seg->kind != BREP_UV_SEG_ALG || !seg->curve_g) return false;
    if (!lb_point_satisfies_lin_le0(nf, A_in, B_in, C_in, &seg->u0, &seg->v0) ||
        !lb_point_satisfies_lin_le0(nf, A_in, B_in, C_in, &seg->u1, &seg->v1)) {
        return false;
    }

    u32 d = nf->deg;
    BrepPoly2 F_work;
    const BrepPoly2 *F = seg->curve_g;
    const BrepNfElem *A = A_in, *B = B_in, *C = C_in;
    const BrepRealAlg *x0 = &seg->u0, *y0 = &seg->v0, *x1 = &seg->u1, *y1 = &seg->v1;
    bool swapped = false;
    if (!seg->u_monotone) {
        p2_init(&F_work, d);
        p2_swap_uv(&F_work, nf, seg->curve_g);
        F = &F_work;
        A = B_in; B = A_in;
        x0 = &seg->v0; y0 = &seg->u0; x1 = &seg->v1; y1 = &seg->u1;
        swapped = true;
    }

    bool ok = true;
    BrepPoly2 F_sf;
    bool have_sf = false;
    /* Check endpoints order along monotone axis */
    bool inc = (ra_cmp(nf, x0, x1) <= 0);
    const BrepRealAlg *xmin = inc ? x0 : x1;
    const BrepRealAlg *ymin = inc ? y0 : y1;
    const BrepRealAlg *xmax = inc ? x1 : x0;
    const BrepRealAlg *ymax = inc ? y1 : y0;

    if (ra_cmp(nf, xmin, xmax) == 0) {
        ok = false; /* Degenerate zero-span monotone ALG segment */
        goto done;
    }

    /* Strip repeated v-factors so disc_v(F) is non-degenerate on valid smooth curves */
    if (F->deg_v >= 2) {
        p2_init(&F_sf, d);
        p2_make_v_squarefree(&F_sf, nf, F);
        if (F_sf.deg_v <= 0) { p2_clear(&F_sf); ok = false; goto done; }
        F = &F_sf;
        have_sf = true;
    }

    /* [P0-1] Reject ANY vertical pole lc_v(x) = 0 strictly inside (xmin, xmax) fail-closed!
     * A bounded smooth UV arc cannot cross an asymptotic pole lc_v(x) = 0. */
    {
        BrepPoly1 lc_v;
        p2_coeff_v(&lc_v, nf, F, F->deg_v);
        bool has_pole = lb_p1_has_root_in_open_ra(nf, &lc_v, xmin, xmax);
        p1_clear(&lc_v);
        if (has_pole) { ok = false; goto done; }
    }

    /* Validate mid_param lies strictly inside (xmin, xmax) AND mid_val lies on F = 0 AND <= 0 */
    {
        BrepRealAlg mid_x; ra_init(&mid_x, d); ra_set_rat(&mid_x, nf, &seg->mid_param);
        BrepRealAlg mid_chk; ra_init(&mid_chk, d);
        bool mid_on_curve = lb_alg_eval_v_on_poly_all_R(&mid_chk, nf, F,
                                                        xmin, ymin, xmax, ymax,
                                                        &seg->mid_param, &seg->mid_val,
                                                        &seg->mid_param);
        bool mid_le0 = mid_on_curve &&
                       lb_point_satisfies_lin_le0(nf, A, B, C, &mid_x, &seg->mid_val);
        ra_clear(&mid_x); ra_clear(&mid_chk);
        if (!mid_le0) { ok = false; goto done; }
    }

    /* If B == 0: constraint A*x + C <= 0 depends ONLY on monotone coordinate x in [xmin, xmax]! */
    if (nfe_is_zero(B)) {
        ok = true;
        goto done;
    }

    /* Build linear bivariate polynomial L(x, y) = A*x + B*y + C and compute exact Res_y(F, L) */
    {
        BrepPoly2 L;
        p2_init(&L, d);
        p2_ensure(&L, 1, 1, d);
        L.deg_u = 1; L.deg_v = 1;
        nfe_copy(&L.c[0][0], C);
        nfe_copy(&L.c[1][0], A);
        nfe_copy(&L.c[0][1], B);
        p2_norm(&L);

        BrepPoly1 R;
        p2_resultant_v(&R, nf, F, &L);
        p2_clear(&L);

        /* Enclosing rational interval [rx_lo, rx_hi] covering [xmin, xmax] */
        BrepBigRat rx_lo, rx_hi, tmp_lo, tmp_hi;
        br_init(&rx_lo); br_init(&rx_hi); br_init(&tmp_lo); br_init(&tmp_hi);
        lb_ra_get_rat_bounds(nf, xmin, &nf->theta_lo, &nf->theta_hi, &rx_lo, &tmp_hi);
        lb_ra_get_rat_bounds(nf, xmax, &nf->theta_lo, &nf->theta_hi, &tmp_lo, &rx_hi);
        br_clear(&tmp_lo); br_clear(&tmp_hi);

        const int PART_CAP = BREP_POLY1_MAX_DEG * 3 + 4;
        BrepRealAlg part[BREP_POLY1_MAX_DEG * 3 + 4];
        for (int i = 0; i < PART_CAP; i++) ra_init(&part[i], d);
        int n_part = 0;
        if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, xmin) ||
            !lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, xmax)) {
            ok = false;
        }

        /* [P0-1] Always include ALL interior critical fibers disc_y(F) = Res_y(F, dF/dy) = 0 in
         * part[] so every open sub-interval (part[i], part[i+1]) is branch-smooth and finite! */
        if (ok && F->deg_v >= 2) {
            BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, F);
            BrepPoly1 disc; p2_resultant_v(&disc, nf, F, &dv);
            p2_clear(&dv);
            if (disc.deg < 0) {
                ok = false;
            } else if (disc.deg > 0) {
                BrepRealAlg rts[BREP_POLY1_MAX_DEG];
                for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
                int nr = p1_real_roots_in_range(nf, &disc, &rx_lo, &rx_hi, rts, BREP_POLY1_MAX_DEG);
                for (int i = 0; i < nr && ok; i++) {
                    if (ra_cmp(nf, &rts[i], xmin) > 0 && ra_cmp(nf, &rts[i], xmax) < 0) {
                        if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, &rts[i]))
                            ok = false;
                    }
                }
                for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
            }
            p1_clear(&disc);
        }

        if (ok && R.deg > 0) {
            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
            int nr = p1_real_roots_in_range(nf, &R, &rx_lo, &rx_hi, rts, BREP_POLY1_MAX_DEG);
            for (int i = 0; i < nr && ok; i++) {
                if (ra_cmp(nf, &rts[i], xmin) > 0 && ra_cmp(nf, &rts[i], xmax) < 0) {
                    if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, &rts[i]))
                        ok = false;
                }
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
        }

        /* Sample ONE exact rational q_i strictly inside EVERY open sub-interval (part[i], part[i+1]).
         * Fast exact bypass: when n_part == 2 (zero interior roots of lc_v, disc_v, AND R(x)=0 in
         * (xmin, xmax)), (mid_param, mid_val) was ALREADY verified strictly inside (xmin, xmax), on
         * F=0, and <= 0, certifying the entire smooth arc! */
        if (ok && n_part > 2) {
            BrepBigRat qi; br_init(&qi);
            BrepRealAlg qi_ra, yi;
            ra_init(&qi_ra, d); ra_init(&yi, d);
            for (int i = 0; i + 1 < n_part && ok; i++) {
                ra_rational_between(&qi, nf, &part[i], &part[i + 1]);
                if (!lb_alg_eval_v_on_poly_all_R(&yi, nf, F, xmin, ymin, xmax, ymax,
                                                 &seg->mid_param, &seg->mid_val, &qi)) {
                    ok = false;
                    break;
                }
                ra_set_rat(&qi_ra, nf, &qi);
                if (!lb_point_satisfies_lin_le0(nf, A, B, C, &qi_ra, &yi)) {
                    ok = false;
                    break;
                }
            }
            br_clear(&qi); ra_clear(&qi_ra); ra_clear(&yi);
        }
        for (int i = 0; i < PART_CAP; i++) ra_clear(&part[i]);
        br_clear(&rx_lo); br_clear(&rx_hi);
        p1_clear(&R);
    }

done:
    if (have_sf) p2_clear(&F_sf);
    if (swapped) p2_clear(&F_work);
    return ok;
}

/* Convert a BrepRealAlg to an exact BrepNfElem when it is either is_nf OR an exact rational
 * (poly == NULL or lo == hi). Returns false only for genuinely irrational roots. */
static bool lb_ra_as_exact_nfe(BrepNfElem *out, u32 d, const BrepRealAlg *a) {
    if (a->is_nf) { nfe_copy(out, &a->val); return true; }
    if (!a->poly || br_cmp(&a->lo, &a->hi) == 0) { nfe_set_rat(out, d, &a->lo); return true; }
    return false;
}

/* Evaluate a LINE or u-monotone ALG segment at exact rational u_q (over ALL of R). */
static bool lb_seg_eval_v_exact_rat(BrepRealAlg *v_out, const BrepNumField *nf,
                                    const BrepUvSeg *seg, const BrepBigRat *u_q) {
    u32 d = nf->deg;
    BrepRealAlg uq_ra; ra_init(&uq_ra, d); ra_set_rat(&uq_ra, nf, u_q);
    if (ra_cmp(nf, &uq_ra, &seg->u0) == 0) { ra_copy(v_out, &seg->v0); ra_clear(&uq_ra); return true; }
    if (ra_cmp(nf, &uq_ra, &seg->u1) == 0) { ra_copy(v_out, &seg->v1); ra_clear(&uq_ra); return true; }
    ra_clear(&uq_ra);

    if (seg->kind == BREP_UV_SEG_ALG) {
        if (!seg->u_monotone) return false;
        return lb_alg_eval_seg_monotone_all_R(v_out, nf, seg, u_q);
    }
    /* LINE / POLE segment */
    if (ra_cmp(nf, &seg->u0, &seg->u1) == 0) return false;
    if (ra_cmp(nf, &seg->v0, &seg->v1) == 0) {
        ra_copy(v_out, &seg->v0);
        return true;
    }
    if (seg->curve_g && seg->curve_g->deg_u == 0 && seg->curve_g->deg_v >= 1) {
        /* Exact horizontal algebraic line (e.g. v = 2 - sqrt(3) over Q(sqrt(2)) where one split
         * endpoint may hold a rational isolate without poly while the other holds poly != NULL). */
        const BrepRealAlg *v_src = (seg->v0.is_nf || seg->v0.poly) ? &seg->v0
                                 : ((seg->v1.is_nf || seg->v1.poly) ? &seg->v1 : &seg->v0);
        ra_copy(v_out, v_src);
        return true;
    }
    {
        BrepNfElem u0n, v0n, u1n, v1n;
        nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
        if (lb_ra_as_exact_nfe(&u0n, d, &seg->u0) && lb_ra_as_exact_nfe(&v0n, d, &seg->v0) &&
            lb_ra_as_exact_nfe(&u1n, d, &seg->u1) && lb_ra_as_exact_nfe(&v1n, d, &seg->v1)) {
            BrepNfElem uq_n, du, dv, num, t, val;
            nfe_init(&uq_n, d); nfe_init(&du, d); nfe_init(&dv, d);
            nfe_init(&num, d);  nfe_init(&t, d);  nfe_init(&val, d);
            nfe_set_rat(&uq_n, d, u_q);
            nfe_sub(&du, nf, &u1n, &u0n);
            nfe_sub(&dv, nf, &v1n, &v0n);
            nfe_sub(&num, nf, &uq_n, &u0n);
            nfe_mul(&t, nf, &dv, &num);
            nfe_div(&t, nf, &t, &du);
            nfe_add(&val, nf, &v0n, &t);
            ra_set_nf(v_out, nf, &val);
            nfe_clear(&uq_n); nfe_clear(&du); nfe_clear(&dv);
            nfe_clear(&num);  nfe_clear(&t);  nfe_clear(&val);
            nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
            return true;
        }
        nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
    }
    if (seg->curve_g && seg->curve_g->deg_v == 1) {
        BrepPoly1 fv; p2_eval_u_rat(&fv, nf, seg->curve_g, u_q);
        bool ok = false;
        if (fv.deg == 1) {
            BrepNfElem neg0, root; nfe_init(&neg0, d); nfe_init(&root, d);
            nfe_neg(&neg0, &fv.c[0]);
            if (nfe_div(&root, nf, &neg0, &fv.c[1])) {
                ra_set_nf(v_out, nf, &root);
                ok = true;
            }
            nfe_clear(&neg0); nfe_clear(&root);
        }
        p1_clear(&fv);
        return ok;
    }
    if (seg->curve_g && seg->curve_g->deg_v >= 2) {
        BrepPoly1 fv; p2_eval_u_rat(&fv, nf, seg->curve_g, u_q);
        bool ok = false;
        if (fv.deg >= 1) {
            const BrepRealAlg *vmin = (ra_cmp(nf, &seg->v0, &seg->v1) <= 0) ? &seg->v0 : &seg->v1;
            const BrepRealAlg *vmax = (ra_cmp(nf, &seg->v0, &seg->v1) <= 0) ? &seg->v1 : &seg->v0;
            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
            for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_init(&rts[k], d);
            int nr = lb_p1_all_real_roots(nf, &fv, rts, BREP_POLY1_MAX_DEG);
            int best = -1, n_in = 0;
            for (int k = 0; k < nr; k++) {
                if (ra_cmp(nf, &rts[k], vmin) >= 0 && ra_cmp(nf, &rts[k], vmax) <= 0) {
                    n_in++;
                    best = k;
                }
            }
            /* [P1-3] Exact uniqueness only (no double 1e-4 fallback; fail closed if ambiguous)! */
            if (n_in == 1 && best >= 0) {
                ra_copy(v_out, &rts[best]);
                ok = true;
            }
            for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_clear(&rts[k]);
        }
        p1_clear(&fv);
        return ok;
    }
    return false;
}

/* Build defining BrepPoly2 for a LINE segment with is_nf endpoints (or copy curve_g). */
static bool lb_seg_build_poly2(BrepPoly2 *out, const BrepNumField *nf, const BrepUvSeg *seg) {
    u32 d = nf->deg;
    p2_init(out, d);
    if (seg->kind == BREP_UV_SEG_ALG) {
        if (!seg->curve_g) return false;
        p2_copy(out, seg->curve_g);
        return true;
    }
    {
        BrepNfElem u0n, v0n, u1n, v1n;
        nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
        if (lb_ra_as_exact_nfe(&u0n, d, &seg->u0) && lb_ra_as_exact_nfe(&v0n, d, &seg->v0) &&
            lb_ra_as_exact_nfe(&u1n, d, &seg->u1) && lb_ra_as_exact_nfe(&v1n, d, &seg->v1)) {
            /* (v1 - v0)*u - (u1 - u0)*v + (u1*v0 - u0*v1) = 0 */
            BrepNfElem du, dv, p1, p2, c00;
            nfe_init(&du, d); nfe_init(&dv, d);
            nfe_init(&p1, d); nfe_init(&p2, d); nfe_init(&c00, d);
            nfe_sub(&du, nf, &u1n, &u0n);
            nfe_sub(&dv, nf, &v1n, &v0n);
            nfe_mul(&p1, nf, &u1n, &v0n);
            nfe_mul(&p2, nf, &u0n, &v1n);
            nfe_sub(&c00, nf, &p1, &p2);
            p2_ensure(out, 1, 1, d);
            out->deg_u = 1; out->deg_v = 1;
            nfe_copy(&out->c[1][0], &dv);
            nfe_neg(&out->c[0][1], &du);
            nfe_copy(&out->c[0][0], &c00);
            p2_norm(out);
            nfe_clear(&du); nfe_clear(&dv); nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&c00);
            nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
            return (out->deg_u >= 0);
        }
        nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
    }
    if (seg->curve_g && seg->curve_g->deg_u >= 0) {
        p2_copy(out, seg->curve_g);
        return true;
    }
    /* Horizontal/vertical line with rational, is_nf, or algebraic constant coordinate */
    if (ra_cmp(nf, &seg->u0, &seg->u1) == 0) {
        const BrepRealAlg *u_c = seg->u0.is_nf ? &seg->u0 : (seg->u1.is_nf ? &seg->u1 : &seg->u0);
        if (u_c->is_nf) {
            p2_ensure(out, 1, 0, d); out->deg_u = 1; out->deg_v = 0;
            nfe_set_i64(&out->c[1][0], d, 1, 1);
            nfe_neg(&out->c[0][0], &u_c->val);
            p2_norm(out);
            return true;
        }
        if (br_cmp(&u_c->lo, &u_c->hi) == 0) {
            BrepNfElem uq; nfe_init(&uq, d);
            nfe_set_i64(&uq, d, 0, 1); br_copy(&uq.c[0], &u_c->lo);
            p2_ensure(out, 1, 0, d); out->deg_u = 1; out->deg_v = 0;
            nfe_set_i64(&out->c[1][0], d, 1, 1);
            nfe_neg(&out->c[0][0], &uq);
            p2_norm(out);
            nfe_clear(&uq);
            return true;
        }
        if (u_c->poly && u_c->poly->deg > 0) {
            p2_ensure(out, u_c->poly->deg, 0, d);
            out->deg_u = u_c->poly->deg; out->deg_v = 0;
            for (i32 k = 0; k <= u_c->poly->deg; k++) nfe_copy(&out->c[k][0], &u_c->poly->c[k]);
            p2_norm(out);
            return (out->deg_u > 0);
        }
    }
    if (ra_cmp(nf, &seg->v0, &seg->v1) == 0) {
        const BrepRealAlg *v_c = seg->v0.is_nf ? &seg->v0 : (seg->v1.is_nf ? &seg->v1 : &seg->v0);
        if (v_c->is_nf) {
            p2_ensure(out, 0, 1, d); out->deg_u = 0; out->deg_v = 1;
            nfe_set_i64(&out->c[0][1], d, 1, 1);
            nfe_neg(&out->c[0][0], &v_c->val);
            p2_norm(out);
            return true;
        }
        if (br_cmp(&v_c->lo, &v_c->hi) == 0) {
            BrepNfElem vq; nfe_init(&vq, d);
            nfe_set_i64(&vq, d, 0, 1); br_copy(&vq.c[0], &v_c->lo);
            p2_ensure(out, 0, 1, d); out->deg_u = 0; out->deg_v = 1;
            nfe_set_i64(&out->c[0][1], d, 1, 1);
            nfe_neg(&out->c[0][0], &vq);
            p2_norm(out);
            nfe_clear(&vq);
            return true;
        }
        if (v_c->poly && v_c->poly->deg > 0) {
            p2_ensure(out, 0, v_c->poly->deg, d);
            out->deg_u = 0; out->deg_v = v_c->poly->deg;
            for (i32 k = 0; k <= v_c->poly->deg; k++) nfe_copy(&out->c[0][k], &v_c->poly->c[k]);
            p2_norm(out);
            return (out->deg_v > 0);
        }
    }
    return false;
}

static bool lb_ra_pt_eq(const BrepNumField *nf,
                        const BrepRealAlg *u1, const BrepRealAlg *v1,
                        const BrepRealAlg *u2, const BrepRealAlg *v2) {
    return (ra_cmp(nf, u1, u2) == 0 && ra_cmp(nf, v1, v2) == 0);
}

static bool lb_is_shared_endpoint_u(const BrepNumField *nf,
                                    const BrepUvSeg *a, const BrepUvSeg *b,
                                    const BrepRealAlg *uq, const BrepRealAlg *vq) {
    bool on_a = lb_ra_pt_eq(nf, uq, vq, &a->u0, &a->v0) ||
                lb_ra_pt_eq(nf, uq, vq, &a->u1, &a->v1);
    bool on_b = lb_ra_pt_eq(nf, uq, vq, &b->u0, &b->v0) ||
                lb_ra_pt_eq(nf, uq, vq, &b->u1, &b->v1);
    return on_a && on_b;
}

/* [P0-3 / P0-4] Exact branch evaluation at ANY Q(theta) element u_nfe (arbitrary nf->deg >= 1)!
 * Uses exact rational fiber rank tracking up to a critical-free neighborhood [ulo, uhi] around
 * u_nfe, then evaluates F(u_nfe, v) directly in Q(theta)[v] via p2_eval_u_nf! Zero `double`! */
static bool lb_alg_eval_v_at_nfe_exact(BrepRealAlg *v_out, const BrepNumField *nf,
                                       const BrepUvSeg *seg, const BrepNfElem *u_nfe) {
    if (!seg || seg->kind != BREP_UV_SEG_ALG || !seg->u_monotone || !seg->curve_g) return false;
    u32 d = nf->deg;
    if (d == 1u) {
        return lb_alg_eval_seg_monotone_all_R(v_out, nf, seg, &u_nfe->c[0]);
    }
    BrepRealAlg u_ra; ra_init(&u_ra, d); ra_set_nf(&u_ra, nf, u_nfe);
    if (ra_cmp(nf, &u_ra, &seg->u0) == 0) { ra_copy(v_out, &seg->v0); ra_clear(&u_ra); return true; }
    if (ra_cmp(nf, &u_ra, &seg->u1) == 0) { ra_copy(v_out, &seg->v1); ra_clear(&u_ra); return true; }
    const BrepRealAlg *umin = (ra_cmp(nf, &seg->u0, &seg->u1) <= 0) ? &seg->u0 : &seg->u1;
    const BrepRealAlg *umax = (ra_cmp(nf, &seg->u0, &seg->u1) <= 0) ? &seg->u1 : &seg->u0;
    if (ra_cmp(nf, &u_ra, umin) < 0 || ra_cmp(nf, &u_ra, umax) > 0) {
        ra_clear(&u_ra);
        return false;
    }

    BrepPoly2 F_sf;
    const BrepPoly2 *F = seg->curve_g;
    bool have_sf = false;
    if (F->deg_v >= 2) {
        p2_init(&F_sf, d);
        p2_make_v_squarefree(&F_sf, nf, F);
        if (F_sf.deg_v <= 0) { p2_clear(&F_sf); ra_clear(&u_ra); return false; }
        F = &F_sf;
        have_sf = true;
    }

    BrepPoly1 lc_v, disc;
    p2_coeff_v(&lc_v, nf, F, F->deg_v);
    BrepPoly2 Fv; p2_init(&Fv, d);
    if (F->deg_v >= 2) {
        p2_deriv_v(&Fv, nf, F);
        p2_resultant_v(&disc, nf, F, &Fv);
    } else {
        p1_init(&disc, d);
    }

    /* Check lc_v(u_nfe) != 0 (reject pole at u_nfe) */
    BrepNfElem lc_val; nfe_init(&lc_val, d);
    p1_eval_nf(&lc_val, nf, &lc_v, u_nfe);
    bool pole_at_u = nfe_is_zero(&lc_val);
    nfe_clear(&lc_val);
    if (pole_at_u || (F->deg_v >= 2 && disc.deg < 0)) {
        p1_clear(&lc_v); p1_clear(&disc); p2_clear(&Fv);
        if (have_sf) p2_clear(&F_sf);
        ra_clear(&u_ra);
        return false;
    }

    /* Refine theta bracket until [ulo, uhi] fits strictly in (umin, umax) and avoids lc_v & disc
     * (unless u_nfe itself is a root of disc_v, handled via exact IFT slab below!). */
    BrepNfElem disc_val; nfe_init(&disc_val, d);
    bool u_is_disc_root = false;
    if (F->deg_v >= 2 && disc.deg >= 0) {
        p1_eval_nf(&disc_val, nf, &disc, u_nfe);
        u_is_disc_root = nfe_is_zero(&disc_val);
    }
    nfe_clear(&disc_val);

    BrepBigRat th_lo, th_hi, th_mid, ulo, uhi;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&ulo); br_init(&uhi);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = nf_eval_minpoly_sgn(nf, &th_lo);
    bool bracket_ok = false;
    for (int it = 0; it < 96; it++) {
        lb_ra_get_rat_bounds(nf, &u_ra, &th_lo, &th_hi, &ulo, &uhi);
        BrepRealAlg rl, rh; ra_init(&rl, d); ra_init(&rh, d);
        ra_set_rat(&rl, nf, &ulo); ra_set_rat(&rh, nf, &uhi);
        bool in_ok = (ra_cmp(nf, &rl, umin) > 0 && ra_cmp(nf, &rh, umax) < 0);
        ra_clear(&rl); ra_clear(&rh);
        if (in_ok && !lb_p1_has_root_in_closed_rat(nf, &lc_v, &ulo, &uhi)) {
            if (!u_is_disc_root) {
                if (F->deg_v < 2 || !lb_p1_has_root_in_closed_rat(nf, &disc, &ulo, &uhi)) {
                    bracket_ok = true;
                    break;
                }
            } else {
                /* u_nfe is the only disc root inside [ulo, uhi]: verify disc has <= 1 root on [ulo, uhi] */
                BrepRealAlg drts[BREP_POLY1_MAX_DEG];
                for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_init(&drts[k], d);
                int nd = p1_real_roots_in_range(nf, &disc, &ulo, &uhi, drts, BREP_POLY1_MAX_DEG);
                for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_clear(&drts[k]);
                if (nd == 1) { bracket_ok = true; break; }
            }
        }
        if (br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        } else {
            break;
        }
    }

    bool ok = false;
    if (bracket_ok) {
        BrepRealAlg v_lo_br; ra_init(&v_lo_br, d);
        if (lb_alg_eval_v_on_poly_all_R(&v_lo_br, nf, F,
                                        umin, (ra_cmp(nf, &seg->u0, &seg->u1) <= 0) ? &seg->v0 : &seg->v1,
                                        umax, (ra_cmp(nf, &seg->u0, &seg->u1) <= 0) ? &seg->v1 : &seg->v0,
                                        &seg->mid_param, &seg->mid_val, &ulo)) {
            BrepPoly1 f_lo, f_u;
            p2_eval_u_rat(&f_lo, nf, F, &ulo);
            p2_eval_u_nf(&f_u, nf, F, u_nfe);
            BrepRealAlg r_lo[BREP_POLY1_MAX_DEG], r_u[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_init(&r_lo[i], d); ra_init(&r_u[i], d); }
            int n_lo = lb_p1_all_real_roots(nf, &f_lo, r_lo, BREP_POLY1_MAX_DEG);
            int n_u  = lb_p1_all_real_roots(nf, &f_u,  r_u,  BREP_POLY1_MAX_DEG);
            int rnk = -1;
            for (int i = 0; i < n_lo; i++) {
                if (ra_cmp(nf, &r_lo[i], &v_lo_br) == 0) { rnk = i; break; }
            }
            if (!u_is_disc_root) {
                if (rnk >= 0 && n_u == n_lo && rnk < n_u) {
                    ra_copy(v_out, &r_u[rnk]);
                    ok = true;
                }
            } else if (rnk >= 0 && n_u > 0) {
                /* u_nfe lies on disc_v = 0: check our branch is smooth at u_nfe via IFT box [ulo, uhi] */
                BrepPoly1 fv_u, gv_u;
                p2_eval_u_nf(&fv_u, nf, &Fv, u_nfe);
                p1_init(&gv_u, d);
                p1_gcd(&gv_u, nf, &f_u, &fv_u);
                BrepBigRat v_lo_s, v_hi_s, one, tlo, thi;
                br_init(&v_lo_s); br_init(&v_hi_s); br_init(&one); br_init(&tlo); br_init(&thi);
                br_set_i64(&one, 1, 1);
                if (rnk > 0) ra_rational_between(&v_lo_s, nf, &r_lo[rnk - 1], &r_lo[rnk]);
                else { lb_ra_get_rat_bounds(nf, &r_lo[0], &th_lo, &th_hi, &tlo, &thi); br_sub(&v_lo_s, &tlo, &one); }
                if (rnk + 1 < n_lo) ra_rational_between(&v_hi_s, nf, &r_lo[rnk], &r_lo[rnk + 1]);
                else { lb_ra_get_rat_bounds(nf, &r_lo[n_lo - 1], &th_lo, &th_hi, &tlo, &thi); br_add(&v_hi_s, &thi, &one); }
                BrepPoly1 fw_lo, fw_hi;
                p2_eval_v_rat(&fw_lo, nf, F, &v_lo_s);
                p2_eval_v_rat(&fw_hi, nf, F, &v_hi_s);
                bool w_ok = !lb_p1_has_root_in_closed_rat(nf, &fw_lo, &ulo, &uhi) &&
                            !lb_p1_has_root_in_closed_rat(nf, &fw_hi, &ulo, &uhi) &&
                            gv_u.deg >= 0 &&
                            (gv_u.deg == 0 || !lb_p1_has_root_in_closed_rat(nf, &gv_u, &v_lo_s, &v_hi_s));
                p1_clear(&fw_lo); p1_clear(&fw_hi);
                if (w_ok) {
                    BrepRealAlg vlo_ra, vhi_ra; ra_init(&vlo_ra, d); ra_init(&vhi_ra, d);
                    ra_set_rat(&vlo_ra, nf, &v_lo_s); ra_set_rat(&vhi_ra, nf, &v_hi_s);
                    int cnt = 0, midx = -1;
                    for (int k = 0; k < n_u; k++) {
                        if (ra_cmp(nf, &r_u[k], &vlo_ra) > 0 && ra_cmp(nf, &r_u[k], &vhi_ra) < 0) {
                            cnt++; midx = k;
                        }
                    }
                    ra_clear(&vlo_ra); ra_clear(&vhi_ra);
                    if (cnt == 1) { ra_copy(v_out, &r_u[midx]); ok = true; }
                }
                br_clear(&v_lo_s); br_clear(&v_hi_s); br_clear(&one); br_clear(&tlo); br_clear(&thi);
                p1_clear(&fv_u); p1_clear(&gv_u);
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) { ra_clear(&r_lo[i]); ra_clear(&r_u[i]); }
            p1_clear(&f_lo); p1_clear(&f_u);
        }
        ra_clear(&v_lo_br);
    }

    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid); br_clear(&ulo); br_clear(&uhi);
    p1_clear(&lc_v); p1_clear(&disc); p2_clear(&Fv);
    if (have_sf) p2_clear(&F_sf);
    ra_clear(&u_ra);
    return ok;
}

/* [P0-3 / P0-4] Evaluate ANY u-monotone segment (LINE or ALG) at exact Q(theta) element u_nfe! */
static bool lb_seg_eval_v_at_nfe_exact(BrepRealAlg *v_out, const BrepNumField *nf,
                                       const BrepUvSeg *seg, const BrepNfElem *u_nfe) {
    u32 d = nf->deg;
    if (d == 1u) return lb_seg_eval_v_exact_rat(v_out, nf, seg, &u_nfe->c[0]);
    BrepRealAlg u_ra; ra_init(&u_ra, d); ra_set_nf(&u_ra, nf, u_nfe);
    if (ra_cmp(nf, &u_ra, &seg->u0) == 0) { ra_copy(v_out, &seg->v0); ra_clear(&u_ra); return true; }
    if (ra_cmp(nf, &u_ra, &seg->u1) == 0) { ra_copy(v_out, &seg->v1); ra_clear(&u_ra); return true; }
    ra_clear(&u_ra);

    if (seg->kind == BREP_UV_SEG_ALG) {
        return lb_alg_eval_v_at_nfe_exact(v_out, nf, seg, u_nfe);
    }
    if (ra_cmp(nf, &seg->u0, &seg->u1) == 0) return false;
    if (ra_cmp(nf, &seg->v0, &seg->v1) == 0) { ra_copy(v_out, &seg->v0); return true; }
    if (seg->curve_g && seg->curve_g->deg_u == 0 && seg->curve_g->deg_v >= 1) {
        const BrepRealAlg *v_src = (seg->v0.is_nf || seg->v0.poly) ? &seg->v0
                                 : ((seg->v1.is_nf || seg->v1.poly) ? &seg->v1 : &seg->v0);
        ra_copy(v_out, v_src);
        return true;
    }
    BrepNfElem u0n, v0n, u1n, v1n;
    nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
    if (lb_ra_as_exact_nfe(&u0n, d, &seg->u0) && lb_ra_as_exact_nfe(&v0n, d, &seg->v0) &&
        lb_ra_as_exact_nfe(&u1n, d, &seg->u1) && lb_ra_as_exact_nfe(&v1n, d, &seg->v1)) {
        BrepNfElem du, dv, num, t, val;
        nfe_init(&du, d); nfe_init(&dv, d); nfe_init(&num, d); nfe_init(&t, d); nfe_init(&val, d);
        nfe_sub(&du, nf, &u1n, &u0n);
        nfe_sub(&dv, nf, &v1n, &v0n);
        nfe_sub(&num, nf, u_nfe, &u0n);
        nfe_mul(&t, nf, &dv, &num);
        bool ok = nfe_div(&t, nf, &t, &du);
        if (ok) {
            nfe_add(&val, nf, &v0n, &t);
            ra_set_nf(v_out, nf, &val);
        }
        nfe_clear(&du); nfe_clear(&dv); nfe_clear(&num); nfe_clear(&t); nfe_clear(&val);
        nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
        return ok;
    }
    nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
    if (seg->curve_g && seg->curve_g->deg_v == 1) {
        BrepPoly1 fv; p2_eval_u_nf(&fv, nf, seg->curve_g, u_nfe);
        bool ok = false;
        if (fv.deg == 1) {
            BrepNfElem neg0, root; nfe_init(&neg0, d); nfe_init(&root, d);
            nfe_neg(&neg0, &fv.c[0]);
            if (nfe_div(&root, nf, &neg0, &fv.c[1])) { ra_set_nf(v_out, nf, &root); ok = true; }
            nfe_clear(&neg0); nfe_clear(&root);
        }
        p1_clear(&fv);
        return ok;
    }
    return false;
}

/* [P0-3 / P0-4] Exact non-incidence certificate over rational interval [ulo, uhi]:
 * Certifies that a u-monotone segment `seg` (LINE or ALG) stays STRICTLY `< v_target` (returns -1)
 * or STRICTLY `> v_target` (returns +1) for EVERY real u in [ulo, uhi]!
 * Returns 0 if NOT certified separated (fail-closed!).
 * Soundness:
 *   - For LINE: monotone in u => comparing seg(ulo) and seg(uhi) vs v_target is exact.
 *   - For ALG: requires lc_v != 0 AND disc_v != 0 on [ulo, uhi], AND EITHER:
 *       (a) ext_u = Res_v(F, dF/du) has 0 real roots on [ulo, uhi] (so v(u) is strictly monotone
 *           on [ulo, uhi] -> extrema occur ONLY at ulo and uhi!), OR
 *       (b) P_hit(u) = Res_v(F, v - v_target) (or Res_v(F, v_target.poly)) has 0 real roots on
 *           [ulo, uhi] (so v(u) NEVER equals v_target anywhere on [ulo, uhi] even at a local max!). */
static i32 lb_seg_certified_side_of_val_on_iv(const BrepNumField *nf,
                                              const BrepUvSeg *seg, const BrepPoly2 *F_seg_opt,
                                              const BrepBigRat *ulo, const BrepBigRat *uhi,
                                              const BrepRealAlg *v_target) {
    u32 d = nf->deg;
    BrepRealAlg vl, vh; ra_init(&vl, d); ra_init(&vh, d);
    bool e1 = lb_seg_eval_v_exact_rat(&vl, nf, seg, ulo);
    bool e2 = lb_seg_eval_v_exact_rat(&vh, nf, seg, uhi);
    if (!e1 || !e2) { ra_clear(&vl); ra_clear(&vh); return 0; }
    i32 s1 = ra_cmp(nf, &vl, v_target);
    i32 s2 = ra_cmp(nf, &vh, v_target);
    ra_clear(&vl); ra_clear(&vh);
    if (s1 == 0 || s2 == 0 || s1 != s2) return 0;

    if (seg->kind != BREP_UV_SEG_ALG) {
        return s1; /* Straight LINE is globally monotone in u! */
    }
    const BrepPoly2 *F_in = F_seg_opt ? F_seg_opt : seg->curve_g;
    if (!F_in || F_in->deg_v <= 0) return 0;

    BrepPoly2 F_sf;
    const BrepPoly2 *F = F_in;
    bool have_sf = false;
    if (F_in->deg_v >= 2) {
        p2_init(&F_sf, d);
        p2_make_v_squarefree(&F_sf, nf, F_in);
        if (F_sf.deg_v <= 0) { p2_clear(&F_sf); return 0; }
        F = &F_sf;
        have_sf = true;
    }

    /* Require lc_v != 0 and disc_v != 0 on [ulo, uhi] */
    bool smooth = true;
    {
        BrepPoly1 lc_v; p2_coeff_v(&lc_v, nf, F, F->deg_v);
        if (lb_p1_has_root_in_closed_rat(nf, &lc_v, ulo, uhi)) smooth = false;
        p1_clear(&lc_v);
    }
    if (smooth && F->deg_v >= 2) {
        BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, F);
        BrepPoly1 disc; p2_resultant_v(&disc, nf, F, &dv);
        p2_clear(&dv);
        if (lb_p1_has_root_in_closed_rat(nf, &disc, ulo, uhi)) smooth = false;
        p1_clear(&disc);
    }
    if (!smooth) {
        if (have_sf) p2_clear(&F_sf);
        return 0;
    }

    /* Condition (b) FIRST (fast & handles local extrema cleanly!): does F(u, v_target) = 0 have
     * ZERO real roots on [ulo, uhi]? */
    bool certified = false;
    BrepNfElem vn; nfe_init(&vn, d);
    if (lb_ra_as_exact_nfe(&vn, d, v_target)) {
        BrepPoly2 Lv; p2_init(&Lv, d);
        p2_ensure(&Lv, 0, 1, d); Lv.deg_u = 0; Lv.deg_v = 1;
        nfe_set_i64(&Lv.c[0][1], d, 1, 1);
        nfe_neg(&Lv.c[0][0], &vn);
        p2_norm(&Lv);
        BrepPoly1 phit; p2_resultant_v(&phit, nf, F, &Lv);
        p2_clear(&Lv);
        if (phit.deg >= 0 && !lb_p1_has_root_in_closed_rat(nf, &phit, ulo, uhi)) certified = true;
        p1_clear(&phit);
    } else if (v_target->poly && v_target->poly->deg > 0) {
        BrepPoly2 Pv; p2_init(&Pv, d);
        p2_ensure(&Pv, 0, v_target->poly->deg, d);
        Pv.deg_u = 0; Pv.deg_v = v_target->poly->deg;
        for (i32 k = 0; k <= v_target->poly->deg; k++) nfe_copy(&Pv.c[0][k], &v_target->poly->c[k]);
        p2_norm(&Pv);
        BrepPoly1 phit; p2_resultant_v(&phit, nf, F, &Pv);
        p2_clear(&Pv);
        if (phit.deg >= 0 && !lb_p1_has_root_in_closed_rat(nf, &phit, ulo, uhi)) certified = true;
        p1_clear(&phit);
    }
    nfe_clear(&vn);

    /* Condition (a) fallback: check if v(u) has ZERO local extrema (dF/du != 0) on [ulo, uhi]! */
    if (!certified && F->deg_u >= 1) {
        BrepPoly2 du; p2_init(&du, d); lb_p2_deriv_u(&du, nf, F);
        BrepPoly1 ext_u; p2_resultant_v(&ext_u, nf, F, &du);
        p2_clear(&du);
        if (ext_u.deg >= 0 && !lb_p1_has_root_in_closed_rat(nf, &ext_u, ulo, uhi)) certified = true;
        p1_clear(&ext_u);
    } else if (!certified && F->deg_u == 0) {
        certified = true; /* Constant in u -> trivially monotone! */
    }

    if (have_sf) p2_clear(&F_sf);
    return certified ? s1 : 0;
}

/* [P0-4] Exact tangency / coincidence check of two u-monotone segments at an isolated root u* of
 * R(u) = 0 (ZERO `double` / `1e-7` heuristics!):
 *   - If u* is in Q(theta) (`u_star->is_nf`, ANY nf->deg >= 1!): evaluate va = a(u*) and vb = b(u*)
 *     directly in Q(theta)[v] via `lb_seg_eval_v_at_nfe_exact` and compare exact `ra_cmp(va, vb) == 0`.
 *   - If u* is irrational (!is_nf): compute exact `gv = gcd(Res_u(u*.poly, Fa), Res_u(u*.poly, Fb))`.
 *     If `gv` has 0 real roots -> provably disjoint! Otherwise refine [ulo, uhi] around u* inside
 *     (uL_opt, uR_opt) and return `false` ONLY if EVERY real root v* of `gv` is certified strictly
 *     separated from `a` OR from `b` on [ulo, uhi] via `lb_seg_certified_side_of_val_on_iv`! */
static bool lb_alg_touch_at_root_u(const BrepNumField *nf,
                                   const BrepUvSeg *a, const BrepUvSeg *b,
                                   const BrepPoly2 *Fa, const BrepPoly2 *Fb,
                                   const BrepRealAlg *u_star,
                                   const BrepRealAlg *uL_opt, const BrepRealAlg *uR_opt) {
    u32 d = nf->deg;
    if (u_star->is_nf) {
        BrepRealAlg va, vb;
        ra_init(&va, d); ra_init(&vb, d);
        bool oka = lb_seg_eval_v_at_nfe_exact(&va, nf, a, &u_star->val);
        bool okb = lb_seg_eval_v_at_nfe_exact(&vb, nf, b, &u_star->val);
        bool touch = (!oka || !okb) ? true : (ra_cmp(nf, &va, &vb) == 0);
        ra_clear(&va); ra_clear(&vb);
        return touch;
    }

    /* Irrational u_star: check if Fa(u*, v) and Fb(u*, v) share any common real root v* via GCD */
    BrepPoly1 pv_a, pv_b, gv;
    p1_init(&pv_a, d); p1_init(&pv_b, d); p1_init(&gv, d);
    bool have_gcd = false;
    if (u_star->poly && u_star->poly->deg > 0) {
        p2_resultant_u_poly1(&pv_a, nf, u_star->poly, Fa);
        p2_resultant_u_poly1(&pv_b, nf, u_star->poly, Fb);
        p1_gcd(&gv, nf, &pv_a, &pv_b);
        have_gcd = true;
    }

    bool touch = false;
    if (have_gcd && gv.deg > 0) {
        BrepRealAlg grts[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&grts[i], d);
        int ng = lb_p1_all_real_roots(nf, &gv, grts, BREP_POLY1_MAX_DEG);
        if (ng > 0) {
            BrepRealAlg ur; ra_init(&ur, d); ra_copy(&ur, u_star);
            ra_refine_bits(nf, &ur, 40);
            BrepBigRat th_lo, th_hi, th_mid, ulo, uhi;
            br_init(&th_lo); br_init(&th_hi); br_init(&th_mid);
            br_init(&ulo); br_init(&uhi);
            br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
            i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;

            bool all_sep = false;
            for (int it = 0; it < 48; it++) {
                lb_ra_get_rat_bounds(nf, &ur, &th_lo, &th_hi, &ulo, &uhi);
                bool in_ok = true;
                if (uL_opt) {
                    BrepRealAlg tmp; ra_init(&tmp, d); ra_set_rat(&tmp, nf, &ulo);
                    if (ra_cmp(nf, &tmp, uL_opt) <= 0) in_ok = false;
                    ra_clear(&tmp);
                }
                if (in_ok && uR_opt) {
                    BrepRealAlg tmp; ra_init(&tmp, d); ra_set_rat(&tmp, nf, &uhi);
                    if (ra_cmp(nf, &tmp, uR_opt) >= 0) in_ok = false;
                    ra_clear(&tmp);
                }
                if (in_ok) {
                    bool sep_this = true;
                    for (int k = 0; k < ng; k++) {
                        i32 sa = lb_seg_certified_side_of_val_on_iv(nf, a, Fa, &ulo, &uhi, &grts[k]);
                        if (sa != 0) continue; /* Certified off branch a! */
                        i32 sb = lb_seg_certified_side_of_val_on_iv(nf, b, Fb, &ulo, &uhi, &grts[k]);
                        if (sb != 0) continue; /* Certified off branch b! */
                        sep_this = false;
                        break;
                    }
                    if (sep_this) { all_sep = true; break; }
                }
                if (!ur.is_nf && ur.poly) ra_bisect_once(nf, &ur);
                if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
                    br_mid(&th_mid, &th_lo, &th_hi);
                    i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
                    if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
                    else if (sm == slo) br_copy(&th_lo, &th_mid);
                    else                br_copy(&th_hi, &th_mid);
                }
            }
            if (!all_sep) touch = true;
            br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
            br_clear(&ulo); br_clear(&uhi); ra_clear(&ur);
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&grts[i]);
    } else if (!have_gcd || gv.deg < 0) {
        touch = true;
    }
    p1_clear(&pv_a); p1_clear(&pv_b); p1_clear(&gv);
    return touch;
}

/* Swap u <-> v on a shallow BrepUvSeg copy (with caller-owned swapped curve_g!). */
static void lb_seg_make_swapped(BrepUvSeg *dst, BrepPoly2 *sw_poly,
                                const BrepNumField *nf, const BrepUvSeg *src) {
    u32 d = nf->deg;
    memset(dst, 0, sizeof(*dst));
    dst->kind = src->kind;
    ra_init(&dst->u0, d); ra_init(&dst->v0, d);
    ra_init(&dst->u1, d); ra_init(&dst->v1, d);
    ra_copy(&dst->u0, &src->v0); ra_copy(&dst->v0, &src->u0);
    ra_copy(&dst->u1, &src->v1); ra_copy(&dst->v1, &src->u1);
    br_init(&dst->mid_param); br_copy(&dst->mid_param, &src->mid_param);
    ra_init(&dst->mid_val, d); ra_copy(&dst->mid_val, &src->mid_val);
    br_init(&dst->mid_lo); br_init(&dst->mid_hi);
    dst->u_monotone = !src->u_monotone;
    dst->alg_branch_rank = -1;
    if (src->curve_g) {
        p2_init(sw_poly, d);
        p2_swap_uv(sw_poly, nf, src->curve_g);
        dst->curve_g = sw_poly;
    } else {
        p2_init(sw_poly, d);
        dst->curve_g = NULL;
    }
}

static void lb_seg_clear_swapped(BrepUvSeg *dst, BrepPoly2 *sw_poly) {
    ra_clear(&dst->u0); ra_clear(&dst->v0);
    ra_clear(&dst->u1); ra_clear(&dst->v1);
    br_clear(&dst->mid_param); ra_clear(&dst->mid_val);
    br_clear(&dst->mid_lo); br_clear(&dst->mid_hi);
    p2_clear(sw_poly);
}

#endif /* BREP_CERT_LIVE_ALG_INC */
