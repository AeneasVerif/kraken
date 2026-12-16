/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact algebraic/linear UV segment crossing, separating-line / shared-vertex wedge
 * certificates, and exact nfe loop orientation (R182-P1-2).
 * Included directly from brep_cert_live_bridge.inc right after brep_cert_live_alg.inc.
 */
#ifndef BREP_CERT_LIVE_ALG_CROSS_INC
#define BREP_CERT_LIVE_ALG_CROSS_INC

/* [R2-P0-1] Ensure a bivariate polynomial is squarefree in v (second variable) before computing
 * Res_v(F, dF/dv) or Res_v(F, dF/du) so squared curves like (2u - 2v^2 + 2v - 1)^2 = 0 never make
 * the resultant vanish identically! Returns false if dst collapses to deg_v <= 0. */
static bool lb_p2_make_v_sf(BrepPoly2 *dst, const BrepNumField *nf, const BrepPoly2 *src) {
    u32 d = nf->deg;
    p2_init(dst, d);
    if (!src || src->deg_u < 0 || src->deg_v <= 0) return false;
    if (src->deg_v >= 2) p2_make_v_squarefree(dst, nf, src);
    else                 p2_copy(dst, src);
    return (dst->deg_u >= 0 && dst->deg_v > 0);
}

/* Verify a candidate root (u*, v*) of Fu = Fv = 0 actually lies on the selected monotone
 * branch of segment `s` (rejecting ghost branches of the same algebraic curve!). */
static bool lb_point_on_monotone_seg_branch(const BrepNumField *nf, const BrepUvSeg *s,
                                            const BrepRealAlg *u_star, const BrepRealAlg *v_star) {
    u32 d = nf->deg;
    if (s->kind != BREP_UV_SEG_ALG) {
        const BrepRealAlg *u0 = (ra_cmp(nf, &s->u0, &s->u1) <= 0) ? &s->u0 : &s->u1;
        const BrepRealAlg *u1 = (ra_cmp(nf, &s->u0, &s->u1) <= 0) ? &s->u1 : &s->u0;
        const BrepRealAlg *v0 = (ra_cmp(nf, &s->v0, &s->v1) <= 0) ? &s->v0 : &s->v1;
        const BrepRealAlg *v1 = (ra_cmp(nf, &s->v0, &s->v1) <= 0) ? &s->v1 : &s->v0;
        return (ra_cmp(nf, u_star, u0) >= 0 && ra_cmp(nf, u_star, u1) <= 0 &&
                ra_cmp(nf, v_star, v0) >= 0 && ra_cmp(nf, v_star, v1) <= 0);
    }
    const BrepRealAlg *ind = s->u_monotone ? u_star : v_star;
    const BrepRealAlg *dep = s->u_monotone ? v_star : u_star;
    const BrepRealAlg *i0_raw = s->u_monotone ? &s->u0 : &s->v0;
    const BrepRealAlg *d0_raw = s->u_monotone ? &s->v0 : &s->u0;
    const BrepRealAlg *i1_raw = s->u_monotone ? &s->u1 : &s->v1;
    const BrepRealAlg *d1_raw = s->u_monotone ? &s->v1 : &s->u1;
    bool inc = (ra_cmp(nf, i0_raw, i1_raw) <= 0);
    const BrepRealAlg *imin = inc ? i0_raw : i1_raw;
    const BrepRealAlg *dmin = inc ? d0_raw : d1_raw;
    const BrepRealAlg *imax = inc ? i1_raw : i0_raw;
    const BrepRealAlg *dmax = inc ? d1_raw : d0_raw;
    i32 c0 = ra_cmp(nf, ind, imin);
    i32 c1 = ra_cmp(nf, ind, imax);
    if (c0 < 0 || c1 > 0) return false;
    if (c0 == 0) return (ra_cmp(nf, dep, dmin) == 0);
    if (c1 == 0) return (ra_cmp(nf, dep, dmax) == 0);
    if (ind->is_nf) {
        if (s->u_monotone) {
            BrepRealAlg dv; ra_init(&dv, d);
            bool ok = lb_alg_eval_v_at_nfe_exact(&dv, nf, s, &ind->val);
            bool on = (!ok) || (ra_cmp(nf, &dv, dep) == 0);
            ra_clear(&dv);
            return on;
        } else {
            BrepUvSeg sw; BrepPoly2 swp;
            lb_seg_make_swapped(&sw, &swp, nf, s);
            BrepRealAlg dv; ra_init(&dv, d);
            bool ok = lb_alg_eval_v_at_nfe_exact(&dv, nf, &sw, &ind->val);
            bool on = (!ok) || (ra_cmp(nf, &dv, dep) == 0);
            ra_clear(&dv);
            lb_seg_clear_swapped(&sw, &swp);
            return on;
        }
    }
    /* [P0-3] Genuinely irrational ind strictly inside (imin, imax):
     * NEVER infer non-incidence from endpoint comparison alone (which misses local extrema!).
     * Return false ONLY when `lb_seg_certified_side_of_val_on_iv` certifies strict separation
     * over ALL of [ilo, ihi] (via root-free F(u, dep) OR root-free dF/du + smooth lc_v/disc_v)! */
    BrepUvSeg sw_s; BrepPoly2 sw_p;
    const BrepUvSeg *s_u = s;
    if (!s->u_monotone) {
        lb_seg_make_swapped(&sw_s, &sw_p, nf, s);
        s_u = &sw_s;
    }
    BrepRealAlg ir; ra_init(&ir, d); ra_copy(&ir, ind);
    ra_refine_bits(nf, &ir, 40);
    BrepBigRat th_lo, th_hi, th_mid, ilo, ihi;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&ilo); br_init(&ihi);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
    bool on = true;
    for (int it = 0; it < 48; it++) {
        lb_ra_get_rat_bounds(nf, &ir, &th_lo, &th_hi, &ilo, &ihi);
        BrepRealAlg rl, rh; ra_init(&rl, d); ra_init(&rh, d);
        ra_set_rat(&rl, nf, &ilo); ra_set_rat(&rh, nf, &ihi);
        bool inside = (ra_cmp(nf, &rl, imin) > 0 && ra_cmp(nf, &rh, imax) < 0);
        ra_clear(&rl); ra_clear(&rh);
        if (inside) {
            i32 side = lb_seg_certified_side_of_val_on_iv(nf, s_u, s_u->curve_g, &ilo, &ihi, dep);
            if (side != 0) {
                on = false;
                break;
            }
        }
        if (!ir.is_nf && ir.poly) ra_bisect_once(nf, &ir);
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
    br_clear(&ilo); br_clear(&ihi); ra_clear(&ir);
    if (!s->u_monotone) lb_seg_clear_swapped(&sw_s, &sw_p);
    return on;
}

/* Exact rational separating-line certificate between a LINE segment `ln` (possibly with
 * genuinely irrational endpoints and g == NULL) and an ALG arc `alg`:
 *   Proves STRICT disjointness over ALL of R^2 when there exist (A, B, C, delta) in Q^4, delta > 0,
 *   such that A*u + B*v + C + delta <= 0 at BOTH endpoints of `ln` (hence on all of `ln` by
 *   convexity!) AND -A*u - B*v - C <= 0 on EVERY real point of `alg` (certified by exact
 *   Resultant + Sturm + IVT via `lb_alg_seg_certify_linear_ineq`)! Zero tolerance trust. */
static bool lb_test_rat_sep_line(const BrepNumField *nf, const BrepUvSeg *ln, const BrepUvSeg *alg,
                                 double a_d, double b_d, double c_d, double delta_d) {
    if (!isfinite(a_d) || !isfinite(b_d) || !isfinite(c_d) || !isfinite(delta_d) || delta_d <= 0.0)
        return false;
    u32 d = nf->deg;
    BrepBigRat ra, rb, rc, rdel, rc_pos;
    br_init(&ra); br_init(&rb); br_init(&rc); br_init(&rdel); br_init(&rc_pos);
    br_set_double_exact(&ra, a_d);
    br_set_double_exact(&rb, b_d);
    br_set_double_exact(&rc, c_d);
    br_set_double_exact(&rdel, delta_d);
    br_add(&rc_pos, &rc, &rdel);
    BrepNfElem A, B, C_ln, nA, nB, nC;
    nfe_init(&A, d); nfe_init(&B, d); nfe_init(&C_ln, d);
    nfe_init(&nA, d); nfe_init(&nB, d); nfe_init(&nC, d);
    nfe_set_rat(&A, d, &ra); nfe_set_rat(&B, d, &rb); nfe_set_rat(&C_ln, d, &rc_pos);
    nfe_neg(&nA, &A); nfe_neg(&nB, &B);
    BrepNfElem C_alg; nfe_init(&C_alg, d); nfe_set_rat(&C_alg, d, &rc); nfe_neg(&nC, &C_alg);

    bool sep = lb_point_satisfies_lin_le0(nf, &A, &B, &C_ln, &ln->u0, &ln->v0) &&
               lb_point_satisfies_lin_le0(nf, &A, &B, &C_ln, &ln->u1, &ln->v1) &&
               lb_alg_seg_certify_linear_ineq(nf, alg, &nA, &nB, &nC);

    nfe_clear(&A); nfe_clear(&B); nfe_clear(&C_ln);
    nfe_clear(&nA); nfe_clear(&nB); nfe_clear(&nC); nfe_clear(&C_alg);
    br_clear(&ra); br_clear(&rb); br_clear(&rc); br_clear(&rdel); br_clear(&rc_pos);
    return sep;
}

static bool lb_line_alg_separated_by_rat_line(const BrepNumField *nf,
                                              const BrepUvSeg *ln, const BrepUvSeg *alg) {
    if (!ln || !alg || ln->kind == BREP_UV_SEG_ALG || alg->kind != BREP_UV_SEG_ALG) return false;
    double lu0 = ra_to_double(nf, &ln->u0), lv0 = ra_to_double(nf, &ln->v0);
    double lu1 = ra_to_double(nf, &ln->u1), lv1 = ra_to_double(nf, &ln->v1);
    double au0 = ra_to_double(nf, &alg->u0), av0 = ra_to_double(nf, &alg->v0);
    double au1 = ra_to_double(nf, &alg->u1), av1 = ra_to_double(nf, &alg->v1);
    double amu = alg->u_monotone ? br_to_double(&alg->mid_param) : ra_to_double(nf, &alg->mid_val);
    double amv = alg->u_monotone ? ra_to_double(nf, &alg->mid_val) : br_to_double(&alg->mid_param);

    /* Candidate 1: Horizontal separator v = v_mid */
    double l_vmin = fmin(lv0, lv1), l_vmax = fmax(lv0, lv1);
    double a_vmin = fmin(fmin(av0, av1), amv), a_vmax = fmax(fmax(av0, av1), amv);
    if (l_vmax < a_vmin) {
        double gap = a_vmin - l_vmax;
        if (lb_test_rat_sep_line(nf, ln, alg, 0.0, 1.0, -(l_vmax + 0.5 * gap), 0.25 * gap)) return true;
    }
    if (a_vmax < l_vmin) {
        double gap = l_vmin - a_vmax;
        if (lb_test_rat_sep_line(nf, ln, alg, 0.0, -1.0, (a_vmax + 0.5 * gap), 0.25 * gap)) return true;
    }
    /* Candidate 2: Vertical separator u = u_mid */
    double l_umin = fmin(lu0, lu1), l_umax = fmax(lu0, lu1);
    double a_umin = fmin(fmin(au0, au1), amu), a_umax = fmax(fmax(au0, au1), amu);
    if (l_umax < a_umin) {
        double gap = a_umin - l_umax;
        if (lb_test_rat_sep_line(nf, ln, alg, 1.0, 0.0, -(l_umax + 0.5 * gap), 0.25 * gap)) return true;
    }
    if (a_umax < l_umin) {
        double gap = l_umin - a_umax;
        if (lb_test_rat_sep_line(nf, ln, alg, -1.0, 0.0, (a_umax + 0.5 * gap), 0.25 * gap)) return true;
    }
    /* Candidate 3: Parallel to LINE segment shifted halfway into gap toward ALG */
    double du = lu1 - lu0, dv = lv1 - lv0;
    double len = hypot(du, dv);
    if (len > 1e-15) {
        double nx = -dv / len, ny = du / len;
        double dL = fmax(nx * lu0 + ny * lv0, nx * lu1 + ny * lv1);
        double dL_min = fmin(nx * lu0 + ny * lv0, nx * lu1 + ny * lv1);
        double dA0 = nx * au0 + ny * av0, dA1 = nx * au1 + ny * av1, dAm = nx * amu + ny * amv;
        double dA_min = fmin(fmin(dA0, dA1), dAm), dA_max = fmax(fmax(dA0, dA1), dAm);
        if (dL < dA_min) {
            double gap = dA_min - dL;
            if (lb_test_rat_sep_line(nf, ln, alg, nx, ny, -(dL + 0.5 * gap), 0.25 * gap)) return true;
        }
        if (dA_max < dL_min) {
            double gap = dL_min - dA_max;
            if (lb_test_rat_sep_line(nf, ln, alg, -nx, -ny, (dA_max + 0.5 * gap), 0.25 * gap)) return true;
        }
    }
    return false;
}

/* Exact sign of A*(u - uV) + B*(v - vV) for integer (A, B) and arbitrary BrepRealAlg points,
 * returning +1 or -1 ONLY when strictly certified by exact rational interval bisection (0 otherwise). */
static i32 lb_lin_diff_sgn_i64(const BrepNumField *nf, i64 A, i64 B,
                               const BrepRealAlg *u, const BrepRealAlg *v,
                               const BrepRealAlg *uV, const BrepRealAlg *vV) {
    if (B == 0) {
        if (A == 0) return 0;
        i32 c = ra_cmp(nf, u, uV);
        return (A > 0) ? c : -c;
    }
    if (A == 0) {
        i32 c = ra_cmp(nf, v, vV);
        return (B > 0) ? c : -c;
    }
    u32 d = nf->deg;
    BrepRealAlg uc, vc, uVc, vVc;
    ra_init(&uc, d); ra_init(&vc, d); ra_init(&uVc, d); ra_init(&vVc, d);
    ra_copy(&uc, u); ra_copy(&vc, v); ra_copy(&uVc, uV); ra_copy(&vVc, vV);
    BrepBigRat th_lo, th_hi, th_mid;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
    BrepBigRat rA, rB, r0, ul, uh, vl, vh, uVl, uVh, vVl, vVh;
    BrepBigRat dul, duh, dvl, dvh, t1l, t1h, t2l, t2h, sl, sh;
    br_init(&rA); br_init(&rB); br_init(&r0);
    br_set_i64(&rA, A, 1); br_set_i64(&rB, B, 1); br_set_i64(&r0, 0, 1);
    br_init(&ul); br_init(&uh); br_init(&vl); br_init(&vh);
    br_init(&uVl); br_init(&uVh); br_init(&vVl); br_init(&vVh);
    br_init(&dul); br_init(&duh); br_init(&dvl); br_init(&dvh);
    br_init(&t1l); br_init(&t1h); br_init(&t2l); br_init(&t2h);
    br_init(&sl); br_init(&sh);
    i32 sgn = 0;
    for (int it = 0; it < 96; it++) {
        lb_ra_get_rat_bounds(nf, &uc, &th_lo, &th_hi, &ul, &uh);
        lb_ra_get_rat_bounds(nf, &vc, &th_lo, &th_hi, &vl, &vh);
        lb_ra_get_rat_bounds(nf, &uVc, &th_lo, &th_hi, &uVl, &uVh);
        lb_ra_get_rat_bounds(nf, &vVc, &th_lo, &th_hi, &vVl, &vVh);
        br_sub(&dul, &ul, &uVh); br_sub(&duh, &uh, &uVl);
        br_sub(&dvl, &vl, &vVh); br_sub(&dvh, &vh, &vVl);
        lb_rat_iv_mul(&t1l, &t1h, &rA, &rA, &dul, &duh);
        lb_rat_iv_mul(&t2l, &t2h, &rB, &rB, &dvl, &dvh);
        br_add(&sl, &t1l, &t2l); br_add(&sh, &t1h, &t2h);
        if (br_cmp(&sl, &r0) > 0) { sgn = 1; break; }
        if (br_cmp(&sh, &r0) < 0) { sgn = -1; break; }
        if (!uc.is_nf && uc.poly) ra_bisect_once(nf, &uc);
        if (!vc.is_nf && vc.poly) ra_bisect_once(nf, &vc);
        if (!uVc.is_nf && uVc.poly) ra_bisect_once(nf, &uVc);
        if (!vVc.is_nf && vVc.poly) ra_bisect_once(nf, &vVc);
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }
    ra_clear(&uc); ra_clear(&vc); ra_clear(&uVc); ra_clear(&vVc);
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
    br_clear(&rA); br_clear(&rB); br_clear(&r0);
    br_clear(&ul); br_clear(&uh); br_clear(&vl); br_clear(&vh);
    br_clear(&uVl); br_clear(&uVh); br_clear(&vVl); br_clear(&vVh);
    br_clear(&dul); br_clear(&duh); br_clear(&dvl); br_clear(&dvh);
    br_clear(&t1l); br_clear(&t1h); br_clear(&t2l); br_clear(&t2h);
    br_clear(&sl); br_clear(&sh);
    return sgn;
}

/* Build BrepPoly2 G(u,v) vanishing on A*(u - uV) + B*(v - vV) = 0 (requires B != 0, and
 * either A == 0 or uV is exact is_nf/rational!). Returns false if unrepresentable. */
static bool lb_build_wedge_line_poly2(BrepPoly2 *G_out, const BrepNumField *nf,
                                      i64 A, i64 B,
                                      const BrepRealAlg *uV, const BrepRealAlg *vV) {
    if (B == 0) return false;
    u32 d = nf->deg;
    p2_init(G_out, d);
    BrepNfElem uVn, vVn;
    nfe_init(&uVn, d); nfe_init(&vVn, d);
    bool have_u = (A == 0) ? true : lb_ra_as_exact_nfe(&uVn, d, uV);
    bool have_v = lb_ra_as_exact_nfe(&vVn, d, vV);
    if (!have_u) { nfe_clear(&uVn); nfe_clear(&vVn); return false; }

    /* Linear form L(u, v) = v + (A/B)*(u - uV) = (A/B)*u + v - (A/B)*uV */
    BrepPoly2 L; p2_init(&L, d);
    p2_ensure(&L, (A != 0) ? 1 : 0, 1, d);
    L.deg_u = (A != 0) ? 1 : 0; L.deg_v = 1;
    nfe_set_i64(&L.c[0][1], d, 1, 1);
    if (A != 0) {
        BrepNfElem slope, c00;
        nfe_init(&slope, d); nfe_init(&c00, d);
        nfe_set_i64(&slope, d, A, B);
        nfe_copy(&L.c[1][0], &slope);
        nfe_mul(&c00, nf, &slope, &uVn);
        nfe_neg(&L.c[0][0], &c00);
        nfe_clear(&slope); nfe_clear(&c00);
    }
    p2_norm(&L);

    bool ok = false;
    if (have_v) {
        p2_copy(G_out, &L);
        nfe_sub(&G_out->c[0][0], nf, &G_out->c[0][0], &vVn);
        p2_norm(G_out);
        ok = (G_out->deg_u >= 0);
    } else if (vV->poly && vV->poly->deg > 0 && vV->poly->deg <= 6) {
        /* Horner evaluation of vV->poly(L(u, v)) in BrepPoly2 */
        i32 kp = vV->poly->deg;
        BrepPoly2 acc, prod, term;
        p2_init(&acc, d); p2_init(&prod, d); p2_init(&term, d);
        p2_ensure(&acc, 0, 0, d); acc.deg_u = 0; acc.deg_v = 0;
        nfe_copy(&acc.c[0][0], &vV->poly->c[kp]);
        p2_norm(&acc);
        for (i32 k = kp - 1; k >= 0; k--) {
            p2_mul(&prod, nf, &acc, &L);
            p2_copy(&acc, &prod);
            p2_ensure(&acc, acc.deg_u < 0 ? 0 : acc.deg_u, acc.deg_v < 0 ? 0 : acc.deg_v, d);
            if (acc.deg_u < 0) { acc.deg_u = 0; acc.deg_v = 0; }
            nfe_add(&acc.c[0][0], nf, &acc.c[0][0], &vV->poly->c[k]);
            p2_norm(&acc);
        }
        p2_copy(G_out, &acc);
        ok = (G_out->deg_u >= 0);
        p2_clear(&acc); p2_clear(&prod); p2_clear(&term);
    }
    p2_clear(&L);
    nfe_clear(&uVn); nfe_clear(&vVn);
    return ok;
}

/* Exact shared-vertex wedge separator for an ADJACENT (LINE, ALG) pair sharing vertex V = (uV, vV)
 * when the LINE has genuinely irrational endpoints and curve_g == NULL.
 * Certifies via exact Resultant + Sturm + IVT that A*(u - uV) + B*(v - vV) has opposite strict
 * signs on (ln \ {V}) and (alg \ {V}), proving (ln \ {V}) cap alg = empty with zero tolerance trust! */
static bool lb_test_adj_wedge_dir(const BrepNumField *nf,
                                  const BrepUvSeg *ln, const BrepUvSeg *alg,
                                  const BrepRealAlg *uV, const BrepRealAlg *vV,
                                  const BrepRealAlg *uO, const BrepRealAlg *vO,
                                  i64 A, i64 B) {
    i32 s_ln = lb_lin_diff_sgn_i64(nf, A, B, uO, vO, uV, vV);
    if (s_ln == 0) return false;
    /* Vertical separator (B == 0) on a u-monotone ALG is instant in O(1)! */
    if (B == 0 && alg->u_monotone) {
        const BrepRealAlg *alg_uO = (ra_cmp(nf, &alg->u0, uV) == 0 && ra_cmp(nf, &alg->v0, vV) == 0)
                                    ? &alg->u1 : &alg->u0;
        i32 s_alg = lb_lin_diff_sgn_i64(nf, A, 0, alg_uO, vV, uV, vV);
        return (s_alg == -s_ln);
    }
    /* If alg is !u_monotone, swap (u,v) -> (v,u) and (A,B) -> (B,A) */
    if (!alg->u_monotone) {
        BrepUvSeg sln, salg; BrepPoly2 pln, palg;
        lb_seg_make_swapped(&sln, &pln, nf, ln);
        lb_seg_make_swapped(&salg, &palg, nf, alg);
        bool ok = lb_test_adj_wedge_dir(nf, &sln, &salg, vV, uV, vO, uO, B, A);
        lb_seg_clear_swapped(&sln, &pln);
        lb_seg_clear_swapped(&salg, &palg);
        return ok;
    }
    /* Now alg IS u-monotone and B != 0 */
    if (B == 0 || !alg->curve_g) return false;
    BrepPoly2 G;
    if (!lb_build_wedge_line_poly2(&G, nf, A, B, uV, vV)) {
        p2_clear(&G);
        return false;
    }
    BrepPoly1 R;
    p2_resultant_v(&R, nf, alg->curve_g, &G);
    p2_clear(&G);
    if (R.deg < 0) { p1_clear(&R); return false; }

    u32 d = nf->deg;
    const BrepRealAlg *umin = (ra_cmp(nf, &alg->u0, &alg->u1) <= 0) ? &alg->u0 : &alg->u1;
    const BrepRealAlg *umax = (ra_cmp(nf, &alg->u0, &alg->u1) <= 0) ? &alg->u1 : &alg->u0;
    BrepRealAlg part[BREP_POLY1_MAX_DEG + 4];
    for (int i = 0; i < BREP_POLY1_MAX_DEG + 4; i++) ra_init(&part[i], d);
    int n_part = 0;
    bool sep = lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, umin) &&
               lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, umax);

    if (sep && R.deg > 0) {
        BrepBigRat ruL, ruR, tlo, thi;
        br_init(&ruL); br_init(&ruR); br_init(&tlo); br_init(&thi);
        lb_ra_get_rat_bounds(nf, umin, &nf->theta_lo, &nf->theta_hi, &ruL, &thi);
        lb_ra_get_rat_bounds(nf, umax, &nf->theta_lo, &nf->theta_hi, &tlo, &ruR);
        br_clear(&tlo); br_clear(&thi);
        BrepRealAlg rts[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
        int nr = p1_real_roots_in_range(nf, &R, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
        for (int i = 0; i < nr && sep; i++) {
            if (ra_cmp(nf, &rts[i], umin) > 0 && ra_cmp(nf, &rts[i], umax) < 0) {
                if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, &rts[i]))
                    sep = false;
            }
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
        br_clear(&ruL); br_clear(&ruR);
    }
    p1_clear(&R);

    sep = sep && (n_part >= 2);
    BrepBigRat qi; br_init(&qi);
    BrepRealAlg qi_ra, vi; ra_init(&qi_ra, d); ra_init(&vi, d);
    for (int i = 0; i + 1 < n_part && sep; i++) {
        ra_rational_between(&qi, nf, &part[i], &part[i + 1]);
        ra_set_rat(&qi_ra, nf, &qi);
        if (!lb_alg_eval_seg_monotone_all_R(&vi, nf, alg, &qi) ||
            lb_lin_diff_sgn_i64(nf, A, B, &qi_ra, &vi, uV, vV) != -s_ln) {
            sep = false;
        }
    }
    br_clear(&qi); ra_clear(&qi_ra); ra_clear(&vi);
    for (int i = 0; i < BREP_POLY1_MAX_DEG + 4; i++) ra_clear(&part[i]);
    return sep;
}

static bool lb_adj_line_alg_separated(const BrepNumField *nf,
                                      const BrepUvSeg *ln, const BrepUvSeg *alg) {
    if (!ln || !alg || ln->kind == BREP_UV_SEG_ALG || alg->kind != BREP_UV_SEG_ALG) return false;
    const BrepRealAlg *uV = NULL, *vV = NULL, *uO = NULL, *vO = NULL;
    if (lb_ra_pt_eq(nf, &ln->u0, &ln->v0, &alg->u0, &alg->v0) ||
        lb_ra_pt_eq(nf, &ln->u0, &ln->v0, &alg->u1, &alg->v1)) {
        uV = &ln->u0; vV = &ln->v0; uO = &ln->u1; vO = &ln->v1;
    } else if (lb_ra_pt_eq(nf, &ln->u1, &ln->v1, &alg->u0, &alg->v0) ||
               lb_ra_pt_eq(nf, &ln->u1, &ln->v1, &alg->u1, &alg->v1)) {
        uV = &ln->u1; vV = &ln->v1; uO = &ln->u0; vO = &ln->v0;
    } else {
        return false;
    }
    static const i64 dirs[8][2] = {
        {1, 0}, {0, 1}, {1, 1}, {1, -1}, {2, 1}, {2, -1}, {1, 2}, {1, -2}
    };
    for (int k = 0; k < 8; k++) {
        if (lb_test_adj_wedge_dir(nf, ln, alg, uV, vV, uO, vO, dirs[k][0], dirs[k][1]))
            return true;
    }
    return false;
}

/* [R182-P1-2] Exact resultant + Sturm + open-subinterval crossing/overlap/tangency detector
 * for ANY pair of segments where at least one is BREP_UV_SEG_ALG (ZERO 7-sample double heuristic!). */
static bool lb_alg_segs_cross_exact(const BrepNumField *nf,
                                    const BrepUvSeg *a, const BrepUvSeg *b,
                                    bool adjacent_in_loop) {
    if ((a->kind == BREP_UV_SEG_ALG && !a->curve_g) ||
        (b->kind == BREP_UV_SEG_ALG && !b->curve_g)) {
        return true; /* Missing defining algebraic curve_g -> fail closed! */
    }
    u32 d = nf->deg;

    /* Exact duplicate / reversed segment with same midpoint check */
    bool same_ep = lb_ra_pt_eq(nf, &a->u0, &a->v0, &b->u0, &b->v0) &&
                   lb_ra_pt_eq(nf, &a->u1, &a->v1, &b->u1, &b->v1);
    bool rev_ep  = lb_ra_pt_eq(nf, &a->u0, &a->v0, &b->u1, &b->v1) &&
                   lb_ra_pt_eq(nf, &a->u1, &a->v1, &b->u0, &b->v0);
    if ((same_ep || rev_ep) && a->kind == BREP_UV_SEG_ALG && b->kind == BREP_UV_SEG_ALG &&
        a->u_monotone == b->u_monotone && p2_proportional(nf, a->curve_g, b->curve_g)) {
        if (br_cmp(&a->mid_param, &b->mid_param) == 0 && ra_cmp(nf, &a->mid_val, &b->mid_val) == 0) {
            return true;
        }
    }

    bool a_vert_line = (a->kind != BREP_UV_SEG_ALG &&
                        (ra_cmp(nf, &a->u0, &a->u1) == 0 ||
                         (a->curve_g && a->curve_g->deg_v == 0 && a->curve_g->deg_u >= 1)));
    bool b_vert_line = (b->kind != BREP_UV_SEG_ALG &&
                        (ra_cmp(nf, &b->u0, &b->u1) == 0 ||
                         (b->curve_g && b->curve_g->deg_v == 0 && b->curve_g->deg_u >= 1)));
    bool a_horz_line = (a->kind != BREP_UV_SEG_ALG &&
                        (ra_cmp(nf, &a->v0, &a->v1) == 0 ||
                         (a->curve_g && a->curve_g->deg_u == 0 && a->curve_g->deg_v >= 1)));
    bool b_horz_line = (b->kind != BREP_UV_SEG_ALG &&
                        (ra_cmp(nf, &b->v0, &b->v1) == 0 ||
                         (b->curve_g && b->curve_g->deg_u == 0 && b->curve_g->deg_v >= 1)));

    /* Case 1: Vertical LINE vs u-monotone ALG -> exact fiber evaluation at x = const! */
    if ((a_vert_line && b->kind == BREP_UV_SEG_ALG && b->u_monotone) ||
        (b_vert_line && a->kind == BREP_UV_SEG_ALG && a->u_monotone)) {
        const BrepUvSeg *vl = a_vert_line ? a : b;
        const BrepUvSeg *al = a_vert_line ? b : a;
        const BrepRealAlg *au0 = (ra_cmp(nf, &al->u0, &al->u1) <= 0) ? &al->u0 : &al->u1;
        const BrepRealAlg *au1 = (ra_cmp(nf, &al->u0, &al->u1) <= 0) ? &al->u1 : &al->u0;
        const BrepRealAlg *vl_vmin = (ra_cmp(nf, &vl->v0, &vl->v1) <= 0) ? &vl->v0 : &vl->v1;
        const BrepRealAlg *vl_vmax = (ra_cmp(nf, &vl->v0, &vl->v1) <= 0) ? &vl->v1 : &vl->v0;
        i32 c0 = ra_cmp(nf, &vl->u0, au0);
        i32 c1 = ra_cmp(nf, &vl->u0, au1);
        if (c0 < 0 || c1 > 0) return false;
        if (c0 == 0 || c1 == 0) {
            const BrepRealAlg *av = (ra_cmp(nf, &vl->u0, &al->u0) == 0) ? &al->v0 : &al->v1;
            if (ra_cmp(nf, av, vl_vmin) >= 0 && ra_cmp(nf, av, vl_vmax) <= 0) {
                if (lb_is_shared_endpoint_u(nf, a, b, &vl->u0, av)) return false;
                return true;
            }
            return false;
        }
        /* [P0-3] Strictly interior u = vl->u0 inside (au0, au1):
         * If vl->u0 is in Q(theta) (ANY nf->deg >= 1!), evaluate directly in Q(theta)[v]! */
        if (vl->u0.is_nf) {
            BrepRealAlg val; ra_init(&val, d);
            bool ok = lb_alg_eval_v_at_nfe_exact(&val, nf, al, &vl->u0.val);
            bool hit = (!ok) || (ra_cmp(nf, &val, vl_vmin) >= 0 && ra_cmp(nf, &val, vl_vmax) <= 0);
            ra_clear(&val);
            return hit;
        }
        /* Genuinely irrational vertical line u = vl->u0: return false (no hit) ONLY when
         * `lb_seg_certified_side_of_val_on_iv` certifies al(u) stays strictly < vl_vmin OR
         * strictly > vl_vmax over ALL of [ulo, uhi] (handles local extrema safely)! */
        BrepRealAlg ur; ra_init(&ur, d); ra_copy(&ur, &vl->u0);
        ra_refine_bits(nf, &ur, 40);
        BrepBigRat th_lo, th_hi, th_mid, ulo, uhi;
        br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&ulo); br_init(&uhi);
        br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
        i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
        bool hit = true;
        for (int it = 0; it < 48; it++) {
            lb_ra_get_rat_bounds(nf, &ur, &th_lo, &th_hi, &ulo, &uhi);
            BrepRealAlg tlo_r, thi_r; ra_init(&tlo_r, d); ra_init(&thi_r, d);
            ra_set_rat(&tlo_r, nf, &ulo); ra_set_rat(&thi_r, nf, &uhi);
            bool inside = (ra_cmp(nf, &tlo_r, au0) > 0 && ra_cmp(nf, &thi_r, au1) < 0);
            ra_clear(&tlo_r); ra_clear(&thi_r);
            if (inside) {
                if (lb_seg_certified_side_of_val_on_iv(nf, al, al->curve_g, &ulo, &uhi, vl_vmin) < 0 ||
                    lb_seg_certified_side_of_val_on_iv(nf, al, al->curve_g, &ulo, &uhi, vl_vmax) > 0) {
                    hit = false;
                    break;
                }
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
        br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
        br_clear(&ulo); br_clear(&uhi); ra_clear(&ur);
        return hit;
    }

    /* Case 1b: Horizontal LINE vs v-monotone ALG -> swap (u,v) and run Case 1 directly! */
    if ((a_horz_line && b->kind == BREP_UV_SEG_ALG && !b->u_monotone) ||
        (b_horz_line && a->kind == BREP_UV_SEG_ALG && !a->u_monotone)) {
        BrepUvSeg sa, sb;
        BrepPoly2 pa, pb;
        lb_seg_make_swapped(&sa, &pa, nf, a);
        lb_seg_make_swapped(&sb, &pb, nf, b);
        bool r = lb_alg_segs_cross_exact(nf, &sa, &sb, adjacent_in_loop);
        lb_seg_clear_swapped(&sa, &pa);
        lb_seg_clear_swapped(&sb, &pb);
        return r;
    }

    /* Case 2: Both are v-monotone (or horizontal line vs v-monotone): swap (u,v) and run u-monotone! */
    bool a_is_u = (a->kind == BREP_UV_SEG_ALG) ? a->u_monotone : (!a_vert_line);
    bool b_is_u = (b->kind == BREP_UV_SEG_ALG) ? b->u_monotone : (!b_vert_line);
    bool a_is_v = (a->kind == BREP_UV_SEG_ALG) ? (!a->u_monotone) : (!a_horz_line);
    bool b_is_v = (b->kind == BREP_UV_SEG_ALG) ? (!b->u_monotone) : (!b_horz_line);
    if ((!a_is_u || !b_is_u) && a_is_v && b_is_v) {
        BrepUvSeg sa, sb;
        BrepPoly2 pa, pb;
        lb_seg_make_swapped(&sa, &pa, nf, a);
        lb_seg_make_swapped(&sb, &pb, nf, b);
        bool r = lb_alg_segs_cross_exact(nf, &sa, &sb, adjacent_in_loop);
        lb_seg_clear_swapped(&sa, &pa);
        lb_seg_clear_swapped(&sb, &pb);
        return r;
    }

    const BrepRealAlg *a_umin = (ra_cmp(nf, &a->u0, &a->u1) <= 0) ? &a->u0 : &a->u1;
    const BrepRealAlg *a_umax = (ra_cmp(nf, &a->u0, &a->u1) <= 0) ? &a->u1 : &a->u0;
    const BrepRealAlg *b_umin = (ra_cmp(nf, &b->u0, &b->u1) <= 0) ? &b->u0 : &b->u1;
    const BrepRealAlg *b_umax = (ra_cmp(nf, &b->u0, &b->u1) <= 0) ? &b->u1 : &b->u0;

    if (a_is_u && b_is_u) {
        const BrepRealAlg *uL = (ra_cmp(nf, a_umin, b_umin) >= 0) ? a_umin : b_umin;
        const BrepRealAlg *uR = (ra_cmp(nf, a_umax, b_umax) <= 0) ? a_umax : b_umax;
        i32 cmpLR = ra_cmp(nf, uL, uR);
        if (cmpLR >= 0) {
            /* Strictly disjoint u-intervals (cmpLR > 0), or two u-monotone segments meeting ONLY
             * at uL = uR (which can only touch at a shared endpoint, handled by vertex-star). */
            return false;
        }
    }

    /* Case 3: General exact Sylvester resultant R(u) = Res_v(Fa, Fb) (handles BOTH u-monotone AND mixed u/v!) */
    BrepPoly2 Fa, Fb;
    bool ok_fa = lb_seg_build_poly2(&Fa, nf, a);
    bool ok_fb = lb_seg_build_poly2(&Fb, nf, b);
    if (!ok_fa || !ok_fb) {
        p2_clear(&Fa); p2_clear(&Fb);
        /* If one segment is a LINE with genuinely irrational endpoints and curve_g == NULL,
         * try an exact rational separating-line certificate over ALL real points of the ALG arc! */
        if (a->kind != BREP_UV_SEG_ALG && b->kind == BREP_UV_SEG_ALG &&
            (lb_line_alg_separated_by_rat_line(nf, a, b) ||
             (adjacent_in_loop && lb_adj_line_alg_separated(nf, a, b)))) {
            return false;
        }
        if (b->kind != BREP_UV_SEG_ALG && a->kind == BREP_UV_SEG_ALG &&
            (lb_line_alg_separated_by_rat_line(nf, b, a) ||
             (adjacent_in_loop && lb_adj_line_alg_separated(nf, b, a)))) {
            return false;
        }
        return true; /* Unrepresentable / unseparated segment -> fail closed! */
    }

    if (a_is_u && b_is_u) {
        const BrepRealAlg *uL = (ra_cmp(nf, a_umin, b_umin) >= 0) ? a_umin : b_umin;
        const BrepRealAlg *uR = (ra_cmp(nf, a_umax, b_umax) <= 0) ? a_umax : b_umax;

        /* Non-empty open overlap (uL, uR): compute exact Res_v(Fa, Fb) */
        BrepPoly1 R;
        p2_resultant_v(&R, nf, &Fa, &Fb);

        BrepBigRat ruL, ruR, tlo, thi;
        br_init(&ruL); br_init(&ruR); br_init(&tlo); br_init(&thi);
        lb_ra_get_rat_bounds(nf, uL, &nf->theta_lo, &nf->theta_hi, &ruL, &thi);
        lb_ra_get_rat_bounds(nf, uR, &nf->theta_lo, &nf->theta_hi, &tlo, &ruR);
        br_clear(&tlo); br_clear(&thi);

        const int PART_CAP = BREP_POLY1_MAX_DEG * 3 + 4;
        BrepRealAlg part[BREP_POLY1_MAX_DEG * 3 + 4];
        for (int i = 0; i < PART_CAP; i++) ra_init(&part[i], d);
        int n_part = 0;
        bool crosses = !(lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, uL) &&
                         lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, uR));

        bool shared_comp = (R.deg < 0);
        if (!crosses && shared_comp) {
            /* Fa and Fb share a component: isolate roots of disc_v(Fa) & disc_v(Fb) in (uL, uR) */
            const BrepPoly2 *Fs[2] = { &Fa, &Fb };
            for (int fi = 0; fi < 2 && !crosses; fi++) {
                if (Fs[fi]->deg_v < 2) continue;
                BrepPoly2 fsf;
                if (!lb_p2_make_v_sf(&fsf, nf, Fs[fi])) { p2_clear(&fsf); crosses = true; break; }
                if (fsf.deg_v >= 2) {
                    BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, &fsf);
                    BrepPoly1 disc; p2_resultant_v(&disc, nf, &fsf, &dv);
                    p2_clear(&dv);
                    if (disc.deg < 0) {
                        crosses = true;
                    } else if (disc.deg > 0) {
                        BrepRealAlg rts[BREP_POLY1_MAX_DEG];
                        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
                        int nr = p1_real_roots_in_range(nf, &disc, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
                        for (int i = 0; i < nr && !crosses; i++) {
                            if (ra_cmp(nf, &rts[i], uL) > 0 && ra_cmp(nf, &rts[i], uR) < 0) {
                                if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, &rts[i]))
                                    crosses = true;
                            }
                        }
                        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
                    }
                    p1_clear(&disc);
                }
                p2_clear(&fsf);
            }
        } else if (!crosses && R.deg > 0) {
            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
            int nr = p1_real_roots_in_range(nf, &R, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
            for (int i = 0; i < nr && !crosses; i++) {
                if (ra_cmp(nf, &rts[i], uL) > 0 && ra_cmp(nf, &rts[i], uR) < 0) {
                    if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, PART_CAP, &rts[i]))
                        crosses = true;
                }
            }
            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
        }
        /* 1. Check exact open sub-interval signs (catches ALL crossings & shared-branch overlaps!) */
        i32 prev_s = 0;
        BrepBigRat qi; br_init(&qi);
        BrepRealAlg va, vb; ra_init(&va, d); ra_init(&vb, d);
        for (int i = 0; i + 1 < n_part && !crosses; i++) {
            ra_rational_between(&qi, nf, &part[i], &part[i + 1]);
            if (!lb_seg_eval_v_exact_rat(&va, nf, a, &qi) ||
                !lb_seg_eval_v_exact_rat(&vb, nf, b, &qi)) {
                crosses = true; /* Un-evaluatable branch -> fail closed! */
                break;
            }
            i32 s = ra_cmp(nf, &va, &vb);
            if (s == 0) { crosses = true; break; }
            if (prev_s != 0 && s != prev_s) { crosses = true; break; }
            prev_s = s;
        }
        /* 2. Check tangential touches at EVERY strictly interior root part[1..n_part-2] */
        for (int i = 1; i + 1 < n_part && !crosses; i++) {
            if (lb_alg_touch_at_root_u(nf, a, b, &Fa, &Fb, &part[i], uL, uR)) {
                crosses = true;
            }
        }
        /* 3. Check T-intersection at boundary uL and uR (skipping legally shared endpoints!) */
        if (!crosses && !adjacent_in_loop) {
            const BrepRealAlg *ends[2] = { uL, uR };
            for (int ei = 0; ei < 2 && !crosses; ei++) {
                const BrepRealAlg *ue = ends[ei];
                bool a_has_0 = (ra_cmp(nf, ue, &a->u0) == 0);
                bool a_has_1 = (ra_cmp(nf, ue, &a->u1) == 0);
                bool b_has_0 = (ra_cmp(nf, ue, &b->u0) == 0);
                bool b_has_1 = (ra_cmp(nf, ue, &b->u1) == 0);
                bool a_is_ep = a_has_0 || a_has_1;
                bool b_is_ep = b_has_0 || b_has_1;
                if (a_is_ep && b_is_ep) {
                    const BrepRealAlg *va_e = a_has_0 ? &a->v0 : &a->v1;
                    const BrepRealAlg *vb_e = b_has_0 ? &b->v0 : &b->v1;
                    /* Both segments have ue as an endpoint: touch iff va_e == vb_e, which is
                     * already a shared endpoint (never a T-intersection)! */
                    (void)va_e; (void)vb_e;
                    continue;
                }
                /* Otherwise ue is an endpoint of one segment (ep_seg) and strictly interior to other! */
                const BrepUvSeg *ep_seg = a_is_ep ? a : b;
                const BrepUvSeg *in_seg = a_is_ep ? b : a;
                const BrepRealAlg *ep_v = a_is_ep ? (a_has_0 ? &a->v0 : &a->v1)
                                                  : (b_has_0 ? &b->v0 : &b->v1);
                const BrepRealAlg *in_umin = a_is_ep ? b_umin : a_umin;
                const BrepRealAlg *in_umax = a_is_ep ? b_umax : a_umax;
                (void)ep_seg;
                const BrepPoly2 *in_F = a_is_ep ? &Fb : &Fa;
                if (ue->is_nf) {
                    BrepRealAlg vi; ra_init(&vi, d);
                    bool oki = lb_seg_eval_v_at_nfe_exact(&vi, nf, in_seg, &ue->val);
                    if (!oki || ra_cmp(nf, &vi, ep_v) == 0) crosses = true;
                    ra_clear(&vi);
                } else {
                    /* [P0-3] Irrational endpoint ue: certify strict separation via
                     * `lb_seg_certified_side_of_val_on_iv` (catches local extrema!), fail closed! */
                    BrepRealAlg ur; ra_init(&ur, d); ra_copy(&ur, ue);
                    ra_refine_bits(nf, &ur, 40);
                    BrepBigRat th_lo, th_hi, th_mid, ulo, uhi;
                    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&ulo); br_init(&uhi);
                    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
                    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
                    bool sep_ep = false;
                    for (int it = 0; it < 48; it++) {
                        lb_ra_get_rat_bounds(nf, &ur, &th_lo, &th_hi, &ulo, &uhi);
                        BrepRealAlg rl, rh; ra_init(&rl, d); ra_init(&rh, d);
                        ra_set_rat(&rl, nf, &ulo); ra_set_rat(&rh, nf, &uhi);
                        bool ok_in = (ra_cmp(nf, &rl, in_umin) > 0 && ra_cmp(nf, &rh, in_umax) < 0);
                        ra_clear(&rl); ra_clear(&rh);
                        if (ok_in && lb_seg_certified_side_of_val_on_iv(nf, in_seg, in_F, &ulo, &uhi, ep_v) != 0) {
                            sep_ep = true;
                            break;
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
                    if (!sep_ep) crosses = true;
                    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
                    br_clear(&ulo); br_clear(&uhi); ra_clear(&ur);
                }
            }
        }

        br_clear(&qi); ra_clear(&va); ra_clear(&vb);
        for (int i = 0; i < PART_CAP; i++) ra_clear(&part[i]);
        br_clear(&ruL); br_clear(&ruR);
        p1_clear(&R);
        p2_clear(&Fa); p2_clear(&Fb);
        return crosses;
    }

    /* Case 4: Mixed orientation (one u-monotone ALG, one v-monotone ALG):
     * Eliminate v via R(u) = Res_v(Fa, Fb) over the u-monotone segment's u-interval! */
    const BrepUvSeg *su = a_is_u ? a : b;
    const BrepUvSeg *sv = a_is_u ? b : a;
    const BrepPoly2 *Fu = a_is_u ? &Fa : &Fb;
    const BrepPoly2 *Fv = a_is_u ? &Fb : &Fa;
    const BrepRealAlg *su_umin = (ra_cmp(nf, &su->u0, &su->u1) <= 0) ? &su->u0 : &su->u1;
    const BrepRealAlg *su_umax = (ra_cmp(nf, &su->u0, &su->u1) <= 0) ? &su->u1 : &su->u0;
    const BrepRealAlg *sv_vmin = (ra_cmp(nf, &sv->v0, &sv->v1) <= 0) ? &sv->v0 : &sv->v1;
    const BrepRealAlg *sv_vmax = (ra_cmp(nf, &sv->v0, &sv->v1) <= 0) ? &sv->v1 : &sv->v0;

    BrepPoly1 R;
    p2_resultant_v(&R, nf, Fu, Fv);
    bool crosses = false;
    if (R.deg < 0) {
        /* [P0-2] Shared algebraic curve between u-monotone `su` and v-monotone `sv`!
         * Check ALL of:
         *   (a) sv's midpoint on su (interior or non-shared endpoint)
         *   (b) su's midpoint on sv (interior or non-shared endpoint)
         *   (c) any endpoint of su lying on sv (not a legally shared endpoint) OR vice versa
         *   (d) full exact partition of (su_umin, su_umax) by disc_v(Fu), dFu/du, and Fu(u, sv_vmin/vmax)
         *       sampling one exact rational q_i in EVERY open sub-interval -> catches EVERY overlap! */
        if (sv->kind == BREP_UV_SEG_ALG) {
            BrepRealAlg sv_u, sv_v_mid; ra_init(&sv_u, d); ra_init(&sv_v_mid, d);
            ra_set_rat(&sv_v_mid, nf, &sv->mid_param);
            if (!lb_alg_eval_seg_monotone_all_R(&sv_u, nf, sv, &sv->mid_param)) {
                crosses = true;
            } else if (lb_point_on_monotone_seg_branch(nf, su, &sv_u, &sv_v_mid)) {
                crosses = true;
            }
            ra_clear(&sv_u); ra_clear(&sv_v_mid);
        }
        if (!crosses && su->kind == BREP_UV_SEG_ALG) {
            BrepRealAlg su_v, su_u_mid; ra_init(&su_v, d); ra_init(&su_u_mid, d);
            ra_set_rat(&su_u_mid, nf, &su->mid_param);
            if (!lb_alg_eval_seg_monotone_all_R(&su_v, nf, su, &su->mid_param)) {
                crosses = true;
            } else if (lb_point_on_monotone_seg_branch(nf, sv, &su_u_mid, &su_v)) {
                crosses = true;
            }
            ra_clear(&su_v); ra_clear(&su_u_mid);
        }
        if (!crosses) {
            /* Non-shared endpoint incidence in either direction */
            if ((!lb_is_shared_endpoint_u(nf, a, b, &su->u0, &su->v0) &&
                 lb_point_on_monotone_seg_branch(nf, sv, &su->u0, &su->v0)) ||
                (!lb_is_shared_endpoint_u(nf, a, b, &su->u1, &su->v1) &&
                 lb_point_on_monotone_seg_branch(nf, sv, &su->u1, &su->v1)) ||
                (!lb_is_shared_endpoint_u(nf, a, b, &sv->u0, &sv->v0) &&
                 lb_point_on_monotone_seg_branch(nf, su, &sv->u0, &sv->v0)) ||
                (!lb_is_shared_endpoint_u(nf, a, b, &sv->u1, &sv->v1) &&
                 lb_point_on_monotone_seg_branch(nf, su, &sv->u1, &sv->v1))) {
                crosses = true;
            }
        }
        if (!crosses) {
            /* Exhaustive exact partition of (su_umin, su_umax) by critical fibers & sv v-bounds */
            BrepBigRat ruL, ruR, tlo, thi;
            br_init(&ruL); br_init(&ruR); br_init(&tlo); br_init(&thi);
            lb_ra_get_rat_bounds(nf, su_umin, &nf->theta_lo, &nf->theta_hi, &ruL, &thi);
            lb_ra_get_rat_bounds(nf, su_umax, &nf->theta_lo, &nf->theta_hi, &tlo, &ruR);
            br_clear(&tlo); br_clear(&thi);
            const int PCAP = BREP_POLY1_MAX_DEG * 4 + 6;
            BrepRealAlg pt[BREP_POLY1_MAX_DEG * 4 + 6];
            for (int i = 0; i < PCAP; i++) ra_init(&pt[i], d);
            int np = 0;
            if (!lb_ra_insert_sorted_uniq(nf, pt, &np, PCAP, su_umin) ||
                !lb_ra_insert_sorted_uniq(nf, pt, &np, PCAP, su_umax)) {
                crosses = true;
            }
            /* [R2-P0-1] Insert disc_v(Fu_sf) and ext_u(Fu_sf) roots (fail-closed if resultant vanishes!) */
            BrepPoly2 Fu_sf;
            if (!crosses) {
                if (!lb_p2_make_v_sf(&Fu_sf, nf, Fu)) {
                    crosses = true;
                } else {
                    if (Fu_sf.deg_v >= 2) {
                        BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, &Fu_sf);
                        BrepPoly1 dc; p2_resultant_v(&dc, nf, &Fu_sf, &dv); p2_clear(&dv);
                        if (dc.deg < 0) {
                            crosses = true;
                        } else if (dc.deg > 0) {
                            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
                            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
                            int nr = p1_real_roots_in_range(nf, &dc, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
                            for (int i = 0; i < nr && !crosses; i++) {
                                if (ra_cmp(nf, &rts[i], su_umin) > 0 && ra_cmp(nf, &rts[i], su_umax) < 0)
                                    if (!lb_ra_insert_sorted_uniq(nf, pt, &np, PCAP, &rts[i])) crosses = true;
                            }
                            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
                        }
                        p1_clear(&dc);
                    }
                    if (!crosses && Fu_sf.deg_u >= 1) {
                        BrepPoly2 du; p2_init(&du, d); lb_p2_deriv_u(&du, nf, &Fu_sf);
                        BrepPoly1 eu; p2_resultant_v(&eu, nf, &Fu_sf, &du); p2_clear(&du);
                        if (eu.deg < 0) {
                            crosses = true;
                        } else if (eu.deg > 0) {
                            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
                            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
                            int nr = p1_real_roots_in_range(nf, &eu, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
                            for (int i = 0; i < nr && !crosses; i++) {
                                if (ra_cmp(nf, &rts[i], su_umin) > 0 && ra_cmp(nf, &rts[i], su_umax) < 0)
                                    if (!lb_ra_insert_sorted_uniq(nf, pt, &np, PCAP, &rts[i])) crosses = true;
                            }
                            for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
                        }
                        p1_clear(&eu);
                    }
                }
                p2_clear(&Fu_sf);
            }
            /* Insert u-roots where Fu(u, sv_vmin) = 0 or Fu(u, sv_vmax) = 0 */
            const BrepRealAlg *sv_vs[2] = { sv_vmin, sv_vmax };
            for (int vi = 0; vi < 2 && !crosses; vi++) {
                BrepNfElem vn; nfe_init(&vn, d);
                BrepPoly1 pu; p1_init(&pu, d);
                bool have_pu = false;
                if (lb_ra_as_exact_nfe(&vn, d, sv_vs[vi])) {
                    BrepPoly2 Lv; p2_init(&Lv, d);
                    p2_ensure(&Lv, 0, 1, d); Lv.deg_u = 0; Lv.deg_v = 1;
                    nfe_set_i64(&Lv.c[0][1], d, 1, 1); nfe_neg(&Lv.c[0][0], &vn); p2_norm(&Lv);
                    p2_resultant_v(&pu, nf, Fu, &Lv); p2_clear(&Lv); have_pu = true;
                } else if (sv_vs[vi]->poly && sv_vs[vi]->poly->deg > 0) {
                    BrepPoly2 Pv; p2_init(&Pv, d);
                    p2_ensure(&Pv, 0, sv_vs[vi]->poly->deg, d);
                    Pv.deg_u = 0; Pv.deg_v = sv_vs[vi]->poly->deg;
                    for (i32 k = 0; k <= sv_vs[vi]->poly->deg; k++) nfe_copy(&Pv.c[0][k], &sv_vs[vi]->poly->c[k]);
                    p2_norm(&Pv); p2_resultant_v(&pu, nf, Fu, &Pv); p2_clear(&Pv); have_pu = true;
                }
                nfe_clear(&vn);
                if (have_pu && pu.deg > 0) {
                    BrepRealAlg rts[BREP_POLY1_MAX_DEG];
                    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
                    int nr = p1_real_roots_in_range(nf, &pu, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
                    for (int i = 0; i < nr && !crosses; i++) {
                        if (ra_cmp(nf, &rts[i], su_umin) > 0 && ra_cmp(nf, &rts[i], su_umax) < 0)
                            if (!lb_ra_insert_sorted_uniq(nf, pt, &np, PCAP, &rts[i])) crosses = true;
                    }
                    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
                }
                p1_clear(&pu);
            }
            /* Check ONE exact rational fiber strictly inside EVERY open sub-interval (pt[i], pt[i+1]) */
            BrepBigRat qi; br_init(&qi);
            BrepRealAlg qi_ra, vi_ra; ra_init(&qi_ra, d); ra_init(&vi_ra, d);
            for (int i = 0; i + 1 < np && !crosses; i++) {
                ra_rational_between(&qi, nf, &pt[i], &pt[i + 1]);
                ra_set_rat(&qi_ra, nf, &qi);
                if (!lb_seg_eval_v_exact_rat(&vi_ra, nf, su, &qi)) {
                    crosses = true;
                    break;
                }
                if (ra_cmp(nf, &vi_ra, sv_vmin) >= 0 && ra_cmp(nf, &vi_ra, sv_vmax) <= 0 &&
                    lb_point_on_monotone_seg_branch(nf, sv, &qi_ra, &vi_ra)) {
                    crosses = true;
                    break;
                }
            }
            br_clear(&qi); ra_clear(&qi_ra); ra_clear(&vi_ra);
            for (int i = 0; i < PCAP; i++) ra_clear(&pt[i]);
            br_clear(&ruL); br_clear(&ruR);
        }
    } else if (R.deg > 0) {
        BrepBigRat ruL, ruR, tlo, thi;
        br_init(&ruL); br_init(&ruR); br_init(&tlo); br_init(&thi);
        lb_ra_get_rat_bounds(nf, su_umin, &nf->theta_lo, &nf->theta_hi, &ruL, &thi);
        lb_ra_get_rat_bounds(nf, su_umax, &nf->theta_lo, &nf->theta_hi, &tlo, &ruR);
        br_clear(&tlo); br_clear(&thi);

        BrepRealAlg rts[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
        int nr = p1_real_roots_in_range(nf, &R, &ruL, &ruR, rts, BREP_POLY1_MAX_DEG);
        for (int i = 0; i < nr && !crosses; i++) {
            if (ra_cmp(nf, &rts[i], su_umin) < 0 || ra_cmp(nf, &rts[i], su_umax) > 0) continue;
            /* Skip legally shared endpoint */
            bool sh_u0 = (ra_cmp(nf, &rts[i], &su->u0) == 0 && lb_is_shared_endpoint_u(nf, a, b, &su->u0, &su->v0));
            bool sh_u1 = (ra_cmp(nf, &rts[i], &su->u1) == 0 && lb_is_shared_endpoint_u(nf, a, b, &su->u1, &su->v1));
            if (sh_u0 || sh_u1) continue;
            /* Check if Fv(rts[i], v) = 0 has a real root v* in [sv_vmin, sv_vmax] on BOTH branches */
            BrepPoly1 pva, pvb, gv;
            p1_init(&pva, d); p1_init(&pvb, d); p1_init(&gv, d);
            if (rts[i].is_nf) {
                p2_eval_u_nf(&pva, nf, Fu, &rts[i].val);
                p2_eval_u_nf(&pvb, nf, Fv, &rts[i].val);
                p1_gcd(&gv, nf, &pva, &pvb);
            } else if (rts[i].poly && rts[i].poly->deg > 0) {
                p2_resultant_u_poly1(&pva, nf, rts[i].poly, Fu);
                p2_resultant_u_poly1(&pvb, nf, rts[i].poly, Fv);
                p1_gcd(&gv, nf, &pva, &pvb);
            }
            if (gv.deg > 0) {
                BrepRealAlg vrts[BREP_POLY1_MAX_DEG];
                for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_init(&vrts[k], d);
                int nv = lb_p1_all_real_roots(nf, &gv, vrts, BREP_POLY1_MAX_DEG);
                for (int k = 0; k < nv; k++) {
                    if (ra_cmp(nf, &vrts[k], sv_vmin) >= 0 && ra_cmp(nf, &vrts[k], sv_vmax) <= 0) {
                        if (lb_is_shared_endpoint_u(nf, a, b, &rts[i], &vrts[k])) continue;
                        if (lb_point_on_monotone_seg_branch(nf, su, &rts[i], &vrts[k]) &&
                            lb_point_on_monotone_seg_branch(nf, sv, &rts[i], &vrts[k])) {
                            crosses = true;
                            break;
                        }
                    }
                }
                for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_clear(&vrts[k]);
            }
            p1_clear(&pva); p1_clear(&pvb); p1_clear(&gv);
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
        br_clear(&ruL); br_clear(&ruR);
    }
    p1_clear(&R);
    p2_clear(&Fa); p2_clear(&Fb);
    return crosses;
}

static bool lb_ra_in_bbox(const BrepNumField *nf,
                          const BrepRealAlg *px, const BrepRealAlg *py,
                          const BrepRealAlg *minx, const BrepRealAlg *maxx,
                          const BrepRealAlg *miny, const BrepRealAlg *maxy) {
    return (ra_cmp(nf, px, minx) >= 0 && ra_cmp(nf, px, maxx) <= 0 &&
            ra_cmp(nf, py, miny) >= 0 && ra_cmp(nf, py, maxy) <= 0);
}

/* Exact side sign {-1, 0, +1} of point (qx, qy) relative to LINE segment seg (up to overall +-1):
 * uses seg->curve_g directly over Q(theta) when seg has !is_nf endpoints & (qx, qy) are is_nf,
 * resolving exact collinearity (0) symbolically in O(1) without ever failing interval bisection! */
static i32 lb_line_seg_side_sgn(const BrepNumField *nf, const BrepUvSeg *seg,
                                const BrepRealAlg *qx, const BrepRealAlg *qy,
                                bool *resolved_out) {
    if (resolved_out) *resolved_out = true;
    if (qx->is_nf && qy->is_nf && seg->curve_g &&
        seg->curve_g->deg_u <= 1 && seg->curve_g->deg_v <= 1 &&
        (seg->curve_g->deg_u < 1 || seg->curve_g->deg_v < 1 ||
         nfe_is_zero(&seg->curve_g->c[1][1]))) {
        u32 d = nf->deg;
        BrepNfElem val, t; nfe_init(&val, d); nfe_init(&t, d);
        nfe_copy(&val, &seg->curve_g->c[0][0]);
        if (seg->curve_g->deg_u >= 1) {
            nfe_mul(&t, nf, &seg->curve_g->c[1][0], &qx->val);
            nfe_add(&val, nf, &val, &t);
        }
        if (seg->curve_g->deg_v >= 1) {
            nfe_mul(&t, nf, &seg->curve_g->c[0][1], &qy->val);
            nfe_add(&val, nf, &val, &t);
        }
        i32 s = nfe_sgn(nf, &val);
        nfe_clear(&val); nfe_clear(&t);
        return s;
    }
    return lb_ra_orient2d(nf, &seg->u0, &seg->v0, &seg->u1, &seg->v1, qx, qy, resolved_out);
}

/* [R182-P1-2] Exact zero-epsilon 2D linear segment crossing, T-intersection, & overlap detector!
 *   - Uses verified x86-64 leanqbe_brep_orient2d_i128 when nf->deg == 1 and LCM fits 2^59.
 *   - Uses exact lb_nfe_orient2d + exact nfe_cmp for ALL nf->deg > 1 & large-LCM rational segments.
 *   - Uses exact seg->curve_g / lb_ra_orient2d for irrational BrepRealAlg endpoints. ZERO 1e-12! */
static bool lb_linear_segs_cross_exact(BrepCtx *ctx, const BrepNumField *nf,
                                       const BrepUvSeg *a, const BrepUvSeg *b,
                                       bool adjacent_in_loop) {
    const BrepRealAlg *aminx = (ra_cmp(nf, &a->u0, &a->u1) <= 0) ? &a->u0 : &a->u1;
    const BrepRealAlg *amaxx = (ra_cmp(nf, &a->u0, &a->u1) <= 0) ? &a->u1 : &a->u0;
    const BrepRealAlg *aminy = (ra_cmp(nf, &a->v0, &a->v1) <= 0) ? &a->v0 : &a->v1;
    const BrepRealAlg *amaxy = (ra_cmp(nf, &a->v0, &a->v1) <= 0) ? &a->v1 : &a->v0;
    const BrepRealAlg *bminx = (ra_cmp(nf, &b->u0, &b->u1) <= 0) ? &b->u0 : &b->u1;
    const BrepRealAlg *bmaxx = (ra_cmp(nf, &b->u0, &b->u1) <= 0) ? &b->u1 : &b->u0;
    const BrepRealAlg *bminy = (ra_cmp(nf, &b->v0, &b->v1) <= 0) ? &b->v0 : &b->v1;
    const BrepRealAlg *bmaxy = (ra_cmp(nf, &b->v0, &b->v1) <= 0) ? &b->v1 : &b->v0;

    i32 cx_ab = ra_cmp(nf, amaxx, bminx);
    i32 cx_ba = ra_cmp(nf, bmaxx, aminx);
    i32 cy_ab = ra_cmp(nf, amaxy, bminy);
    i32 cy_ba = ra_cmp(nf, bmaxy, aminy);
    if (cx_ab < 0 || cx_ba < 0 || cy_ab < 0 || cy_ba < 0) {
        return false;
    }

    bool sh00 = lb_ra_pt_eq(nf, &a->u0, &a->v0, &b->u0, &b->v0);
    bool sh01 = lb_ra_pt_eq(nf, &a->u0, &a->v0, &b->u1, &b->v1);
    bool sh10 = lb_ra_pt_eq(nf, &a->u1, &a->v1, &b->u0, &b->v0);
    bool sh11 = lb_ra_pt_eq(nf, &a->u1, &a->v1, &b->u1, &b->v1);
    if ((sh00 && sh11) || (sh01 && sh10)) return true;

    /* Exact separating vertical/horizontal line check when AABBs touch ONLY along one line */
    if (!sh00 && !sh01 && !sh10 && !sh11) {
        bool a_vert = (ra_cmp(nf, &a->u0, &a->u1) == 0);
        bool b_vert = (ra_cmp(nf, &b->u0, &b->u1) == 0);
        if ((cx_ab == 0 || cx_ba == 0) && !a_vert && !b_vert) return false;
        bool a_horz = (ra_cmp(nf, &a->v0, &a->v1) == 0);
        bool b_horz = (ra_cmp(nf, &b->v0, &b->v1) == 0);
        if ((cy_ab == 0 || cy_ba == 0) && !a_horz && !b_horz) return false;
    }

    if (adjacent_in_loop || sh00 || sh01 || sh10 || sh11) {
        /* Shared endpoint V: segments can ONLY overlap if (p - v) and (q - v) point in the EXACT
         * same quadrant/axis direction (cx1 == cx2 && cy1 == cy2) AND are collinear (orient2d == 0)! */
        const BrepRealAlg *vx = (sh00 || sh01) ? &a->u0 : &a->u1;
        const BrepRealAlg *vy = (sh00 || sh01) ? &a->v0 : &a->v1;
        const BrepRealAlg *px = (sh00 || sh01) ? &a->u1 : &a->u0;
        const BrepRealAlg *py = (sh00 || sh01) ? &a->v1 : &a->v0;
        const BrepRealAlg *qx = (sh00 || sh10) ? &b->u1 : &b->u0;
        const BrepRealAlg *qy = (sh00 || sh10) ? &b->v1 : &b->v0;
        i32 cx1 = ra_cmp(nf, px, vx), cx2 = ra_cmp(nf, qx, vx);
        i32 cy1 = ra_cmp(nf, py, vy), cy2 = ra_cmp(nf, qy, vy);
        if (cx1 != cx2 || cy1 != cy2) return false;
        bool res_ok = true;
        i32 ori = lb_line_seg_side_sgn(nf, a, qx, qy, &res_ok);
        if (!res_ok) ori = lb_line_seg_side_sgn(nf, b, px, py, &res_ok);
        if (!res_ok) return true; /* Fail closed on unresolved same-ray overlap */
        return (ori == 0);
    }

    i32 o1 = 0, o2 = 0, o3 = 0, o4 = 0;
    bool used_i128 = false;
    if (nf->deg == 1u && a->u0.is_nf && a->v0.is_nf && a->u1.is_nf && a->v1.is_nf &&
        b->u0.is_nf && b->v0.is_nf && b->u1.is_nf && b->v1.is_nf) {
        const BrepBigRat *rs[8] = {
            &a->u0.val.c[0], &a->v0.val.c[0], &a->u1.val.c[0], &a->v1.val.c[0],
            &b->u0.val.c[0], &b->v0.val.c[0], &b->u1.val.c[0], &b->v1.val.c[0]
        };
        u64 lcm = 1ULL;
        bool fit = true;
        for (int k = 0; k < 8 && fit; k++) {
            u64 dk = 0ULL, nk = 0ULL;
            if (!bi_fits_u64(&rs[k]->den, &dk) || !bi_fits_u64(&rs[k]->num, &nk)) { fit = false; break; }
            u64 g = u64_gcd(lcm, dk);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)dk;
            if (nl > (1ULL << 40)) { fit = false; break; }
            lcm = (u64)nl;
        }
        if (fit) {
            i64 sc[8];
            for (int k = 0; k < 8 && fit; k++) {
                u64 dk = 0ULL, nk = 0ULL;
                bi_fits_u64(&rs[k]->den, &dk); bi_fits_u64(&rs[k]->num, &nk);
                __uint128_t sv = (__uint128_t)nk * (__uint128_t)(lcm / dk);
                if (sv >= (1ULL << 59)) { fit = false; break; }
                sc[k] = (rs[k]->num.sign < 0) ? -(i64)sv : (i64)sv;
            }
            if (fit) {
#ifdef BREP_LINK_VERIFIED_X64
                o1 = (i32)leanqbe_brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[4], sc[5]);
                o2 = (i32)leanqbe_brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[6], sc[7]);
                o3 = (i32)leanqbe_brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[0], sc[1]);
                o4 = (i32)leanqbe_brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[2], sc[3]);
                brep_x64_stats_record(ctx, BREP_X64_FN_ORIENT2D_I128, BREP_X64_MOD_TIER0);
#else
                (void)ctx;
                o1 = brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[4], sc[5]);
                o2 = brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[6], sc[7]);
                o3 = brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[0], sc[1]);
                o4 = brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[2], sc[3]);
#endif
                used_i128 = true;
            }
        }
    }
    if (!used_i128) {
        bool r1 = true, r2 = true, r3 = true, r4 = true;
        o1 = lb_line_seg_side_sgn(nf, a, &b->u0, &b->v0, &r1);
        o2 = lb_line_seg_side_sgn(nf, a, &b->u1, &b->v1, &r2);
        o3 = lb_line_seg_side_sgn(nf, b, &a->u0, &a->v0, &r3);
        o4 = lb_line_seg_side_sgn(nf, b, &a->u1, &a->v1, &r4);
        if (!r1 || !r2 || !r3 || !r4) return true; /* Fail closed */
    }

    if ((o1 * o2 < 0) && (o3 * o4 < 0)) return true;
    /* Exact zero-tolerance T-intersection & collinear overlap checks via ra_cmp! */
    if (o1 == 0 && lb_ra_in_bbox(nf, &b->u0, &b->v0, aminx, amaxx, aminy, amaxy)) return true;
    if (o2 == 0 && lb_ra_in_bbox(nf, &b->u1, &b->v1, aminx, amaxx, aminy, amaxy)) return true;
    if (o3 == 0 && lb_ra_in_bbox(nf, &a->u0, &a->v0, bminx, bmaxx, bminy, bmaxy)) return true;
    if (o4 == 0 && lb_ra_in_bbox(nf, &a->u1, &a->v1, bminx, bmaxx, bminy, bmaxy)) return true;
    return false;
}

/* Exact sign of (v_line(u_q) - v_cmp) for a non-vertical LINE segment `ln` (arbitrary BrepRealAlg
 * endpoints, even when curve_g == NULL!), via exact rational interval bisection. Returns 0 if
 * unresolved/equal. */
static i32 lb_line_eval_vs_ra_sgn(const BrepNumField *nf, const BrepUvSeg *ln,
                                  const BrepBigRat *u_q, const BrepRealAlg *v_cmp) {
    u32 d = nf->deg;
    BrepRealAlg vl; ra_init(&vl, d);
    if (lb_seg_eval_v_exact_rat(&vl, nf, ln, u_q)) {
        i32 s = ra_cmp(nf, &vl, v_cmp);
        ra_clear(&vl);
        return s;
    }
    ra_clear(&vl);
    i32 sdu = ra_cmp(nf, &ln->u1, &ln->u0);
    if (sdu == 0) return 0;
    BrepRealAlg u0c, v0c, u1c, v1c, vcc;
    ra_init(&u0c, d); ra_init(&v0c, d); ra_init(&u1c, d); ra_init(&v1c, d); ra_init(&vcc, d);
    ra_copy(&u0c, &ln->u0); ra_copy(&v0c, &ln->v0);
    ra_copy(&u1c, &ln->u1); ra_copy(&v1c, &ln->v1); ra_copy(&vcc, v_cmp);
    BrepBigRat th_lo, th_hi, th_mid, r0;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&r0); br_set_i64(&r0, 0, 1);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
    BrepBigRat u0l, u0h, v0l, v0h, u1l, u1h, v1l, v1h, vcl, vch;
    BrepBigRat d1l, d1h, d2l, d2h, dul, duh, t1l, t1h, t2l, t2h, t3l, t3h, sl, sh;
    br_init(&u0l); br_init(&u0h); br_init(&v0l); br_init(&v0h);
    br_init(&u1l); br_init(&u1h); br_init(&v1l); br_init(&v1h);
    br_init(&vcl); br_init(&vch);
    br_init(&d1l); br_init(&d1h); br_init(&d2l); br_init(&d2h); br_init(&dul); br_init(&duh);
    br_init(&t1l); br_init(&t1h); br_init(&t2l); br_init(&t2h); br_init(&t3l); br_init(&t3h);
    br_init(&sl); br_init(&sh);
    i32 res = 0;
    for (int it = 0; it < 96; it++) {
        lb_ra_get_rat_bounds(nf, &u0c, &th_lo, &th_hi, &u0l, &u0h);
        lb_ra_get_rat_bounds(nf, &v0c, &th_lo, &th_hi, &v0l, &v0h);
        lb_ra_get_rat_bounds(nf, &u1c, &th_lo, &th_hi, &u1l, &u1h);
        lb_ra_get_rat_bounds(nf, &v1c, &th_lo, &th_hi, &v1l, &v1h);
        lb_ra_get_rat_bounds(nf, &vcc, &th_lo, &th_hi, &vcl, &vch);
        br_sub(&d1l, &u1l, u_q); br_sub(&d1h, &u1h, u_q);
        br_sub(&d2l, u_q, &u0h); br_sub(&d2h, u_q, &u0l);
        br_sub(&dul, &u1l, &u0h); br_sub(&duh, &u1h, &u0l);
        lb_rat_iv_mul(&t1l, &t1h, &v0l, &v0h, &d1l, &d1h);
        lb_rat_iv_mul(&t2l, &t2h, &v1l, &v1h, &d2l, &d2h);
        lb_rat_iv_mul(&t3l, &t3h, &vcl, &vch, &dul, &duh);
        br_add(&sl, &t1l, &t2l); br_sub(&sl, &sl, &t3h);
        br_add(&sh, &t1h, &t2h); br_sub(&sh, &sh, &t3l);
        if (br_cmp(&sl, &r0) > 0) { res = sdu; break; }
        if (br_cmp(&sh, &r0) < 0) { res = -sdu; break; }
        if (!u0c.is_nf && u0c.poly) ra_bisect_once(nf, &u0c);
        if (!v0c.is_nf && v0c.poly) ra_bisect_once(nf, &v0c);
        if (!u1c.is_nf && u1c.poly) ra_bisect_once(nf, &u1c);
        if (!v1c.is_nf && v1c.poly) ra_bisect_once(nf, &v1c);
        if (!vcc.is_nf && vcc.poly) ra_bisect_once(nf, &vcc);
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }
    ra_clear(&u0c); ra_clear(&v0c); ra_clear(&u1c); ra_clear(&v1c); ra_clear(&vcc);
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid); br_clear(&r0);
    br_clear(&u0l); br_clear(&u0h); br_clear(&v0l); br_clear(&v0h);
    br_clear(&u1l); br_clear(&u1h); br_clear(&v1l); br_clear(&v1h);
    br_clear(&vcl); br_clear(&vch);
    br_clear(&d1l); br_clear(&d1h); br_clear(&d2l); br_clear(&d2h); br_clear(&dul); br_clear(&duh);
    br_clear(&t1l); br_clear(&t1h); br_clear(&t2l); br_clear(&t2h); br_clear(&t3l); br_clear(&t3h);
    br_clear(&sl); br_clear(&sh);
    return res;
}

/* Shrink `lim` closer to `anchor` strictly before any real root of `P` in the open interval
 * between `anchor` and `lim` (direction: `anchor_is_min` => `anchor < lim`, else `lim < anchor`). */
static void lb_shrink_lim_by_poly(const BrepNumField *nf, const BrepPoly1 *P,
                                  const BrepRealAlg *anchor, BrepRealAlg *lim, bool anchor_is_min) {
    if (!P || P->deg <= 0) return;
    u32 d = nf->deg;
    const BrepRealAlg *lo_r = anchor_is_min ? anchor : lim;
    const BrepRealAlg *hi_r = anchor_is_min ? lim    : anchor;
    if (ra_cmp(nf, lo_r, hi_r) >= 0) return;
    BrepBigRat rlo, rhi, tlo, thi;
    br_init(&rlo); br_init(&rhi); br_init(&tlo); br_init(&thi);
    lb_ra_get_rat_bounds(nf, lo_r, &nf->theta_lo, &nf->theta_hi, &rlo, &thi);
    lb_ra_get_rat_bounds(nf, hi_r, &nf->theta_lo, &nf->theta_hi, &tlo, &rhi);
    br_clear(&tlo); br_clear(&thi);
    BrepRealAlg rts[BREP_POLY1_MAX_DEG];
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&rts[i], d);
    int nr = p1_real_roots_in_range(nf, P, &rlo, &rhi, rts, BREP_POLY1_MAX_DEG);
    for (int i = 0; i < nr; i++) {
        if (anchor_is_min) {
            if (ra_cmp(nf, &rts[i], anchor) > 0 && ra_cmp(nf, &rts[i], lim) < 0)
                ra_copy(lim, &rts[i]);
        } else {
            if (ra_cmp(nf, &rts[i], anchor) < 0 && ra_cmp(nf, &rts[i], lim) > 0)
                ra_copy(lim, &rts[i]);
        }
    }
    for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&rts[i]);
    br_clear(&rlo); br_clear(&rhi);
}

/* [P1-3] Exact orientation at a global extreme vertex V = (e_out->u0, e_out->v0) of a simple loop!
 *   - `is_leftmost == true`:  V achieves global min u (tie-broken by min v), so interior is to +u.
 *   - `is_leftmost == false`: V achieves global max u (tie-broken by max v), so interior is to -u.
 * Returns 1 (CCW), 0 (CW), or -1 (degenerate/unresolved). ZERO `double` approximations! */
static i32 lb_orient_at_extreme_vertex(const BrepNumField *nf,
                                       const BrepUvSeg *e_in, const BrepUvSeg *e_out,
                                       bool is_leftmost) {
    u32 d = nf->deg;
    const BrepRealAlg *uV = &e_out->u0;
    const BrepRealAlg *vV = &e_out->v0;
    const BrepRealAlg *u_in_o  = &e_in->u0;
    const BrepRealAlg *v_in_o  = &e_in->v0;
    const BrepRealAlg *u_out_o = &e_out->u1;
    const BrepRealAlg *v_out_o = &e_out->v1;

    bool in_vert  = (e_in->kind  != BREP_UV_SEG_ALG && ra_cmp(nf, &e_in->u0,  &e_in->u1)  == 0);
    bool out_vert = (e_out->kind != BREP_UV_SEG_ALG && ra_cmp(nf, &e_out->u0, &e_out->u1) == 0);
    if (in_vert && out_vert) return -1;
    if (in_vert)  return 1;
    if (out_vert) return 0;

    if (e_in->kind != BREP_UV_SEG_ALG && e_out->kind != BREP_UV_SEG_ALG) {
        bool rok = true;
        i32 s = lb_ra_orient2d(nf, u_in_o, v_in_o, uV, vV, u_out_o, v_out_o, &rok);
        return (rok && s > 0) ? 1 : ((rok && s < 0) ? 0 : -1);
    }

    bool in_is_u  = (e_in->kind  == BREP_UV_SEG_ALG) ? e_in->u_monotone  : true;
    bool out_is_u = (e_out->kind == BREP_UV_SEG_ALG) ? e_out->u_monotone : true;

    /* Case A: BOTH e_in and e_out are u-monotone (or non-vertical LINE)! */
    if (in_is_u && out_is_u) {
        if (is_leftmost && (ra_cmp(nf, u_in_o, uV) <= 0 || ra_cmp(nf, u_out_o, uV) <= 0)) return -1;
        if (!is_leftmost && (ra_cmp(nf, u_in_o, uV) >= 0 || ra_cmp(nf, u_out_o, uV) >= 0)) return -1;

        BrepRealAlg u_lim; ra_init(&u_lim, d);
        if (is_leftmost) {
            ra_copy(&u_lim, (ra_cmp(nf, u_in_o, u_out_o) <= 0) ? u_in_o : u_out_o);
        } else {
            ra_copy(&u_lim, (ra_cmp(nf, u_in_o, u_out_o) >= 0) ? u_in_o : u_out_o);
        }

        BrepPoly2 Fin, Fout;
        bool ok_in  = lb_seg_build_poly2(&Fin,  nf, e_in);
        bool ok_out = lb_seg_build_poly2(&Fout, nf, e_out);
        if (ok_in && ok_out) {
            BrepPoly1 R; p2_resultant_v(&R, nf, &Fin, &Fout);
            if (R.deg > 0) lb_shrink_lim_by_poly(nf, &R, uV, &u_lim, is_leftmost);
            p1_clear(&R);
        }
        bool lim_ok = true;
        const BrepPoly2 *Fs[2] = { ok_in ? &Fin : NULL, ok_out ? &Fout : NULL };
        for (int k = 0; k < 2 && lim_ok; k++) {
            if (!Fs[k]) continue;
            BrepPoly2 fsf;
            if (!lb_p2_make_v_sf(&fsf, nf, Fs[k])) { p2_clear(&fsf); lim_ok = false; break; }
            BrepPoly1 lc; p2_coeff_v(&lc, nf, &fsf, fsf.deg_v);
            lb_shrink_lim_by_poly(nf, &lc, uV, &u_lim, is_leftmost);
            p1_clear(&lc);
            if (fsf.deg_v >= 2) {
                BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, &fsf);
                BrepPoly1 dc; p2_resultant_v(&dc, nf, &fsf, &dv);
                p2_clear(&dv);
                if (dc.deg < 0) lim_ok = false;
                else lb_shrink_lim_by_poly(nf, &dc, uV, &u_lim, is_leftmost);
                p1_clear(&dc);
            }
            p2_clear(&fsf);
        }
        p2_clear(&Fin); p2_clear(&Fout);
        if (!lim_ok) { ra_clear(&u_lim); return -1; }

        BrepBigRat q; br_init(&q);
        if (is_leftmost) ra_rational_between(&q, nf, uV, &u_lim);
        else             ra_rational_between(&q, nf, &u_lim, uV);
        ra_clear(&u_lim);

        BrepRealAlg vin, vout; ra_init(&vin, d); ra_init(&vout, d);
        bool ev_in  = lb_seg_eval_v_exact_rat(&vin,  nf, e_in,  &q);
        bool ev_out = lb_seg_eval_v_exact_rat(&vout, nf, e_out, &q);
        i32 cmp = 0;
        if (ev_in && ev_out) {
            cmp = ra_cmp(nf, &vin, &vout);
        } else if (!ev_in && ev_out && e_in->kind != BREP_UV_SEG_ALG) {
            cmp = lb_line_eval_vs_ra_sgn(nf, e_in, &q, &vout);
        } else if (ev_in && !ev_out && e_out->kind != BREP_UV_SEG_ALG) {
            cmp = -lb_line_eval_vs_ra_sgn(nf, e_out, &q, &vin);
        }
        br_clear(&q); ra_clear(&vin); ra_clear(&vout);
        if (cmp == 0) return -1;
        return is_leftmost ? ((cmp > 0) ? 1 : 0) : ((cmp < 0) ? 1 : 0);
    }

    /* Case B: At least one of e_in, e_out is v-monotone ALG! */
    i32 s_in = 0, s_out = 0;
    const BrepUvSeg *segs[2] = { e_in, e_out };
    const BrepRealAlg *u_os[2] = { u_in_o, u_out_o };
    const BrepRealAlg *v_os[2] = { v_in_o, v_out_o };
    i32 *s_ptrs[2] = { &s_in, &s_out };
    BrepRealAlg u_mono_lim[2];
    ra_init(&u_mono_lim[0], d); ra_init(&u_mono_lim[1], d);
    for (int k = 0; k < 2; k++) {
        bool is_v_seg = (segs[k]->kind == BREP_UV_SEG_ALG && !segs[k]->u_monotone);
        if (is_v_seg || segs[k]->kind != BREP_UV_SEG_ALG) {
            *(s_ptrs[k]) = ra_cmp(nf, v_os[k], vV);
        } else {
            ra_copy(&u_mono_lim[k], u_os[k]);
            if (segs[k]->curve_g) {
                BrepPoly2 gsf;
                if (!lb_p2_make_v_sf(&gsf, nf, segs[k]->curve_g)) {
                    p2_clear(&gsf);
                    ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
                    return -1;
                }
                BrepPoly1 lc; p2_coeff_v(&lc, nf, &gsf, gsf.deg_v);
                lb_shrink_lim_by_poly(nf, &lc, uV, &u_mono_lim[k], is_leftmost);
                p1_clear(&lc);
                bool g_ok = true;
                if (gsf.deg_v >= 2) {
                    BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, &gsf);
                    BrepPoly1 dc; p2_resultant_v(&dc, nf, &gsf, &dv);
                    p2_clear(&dv);
                    if (dc.deg < 0) g_ok = false;
                    else lb_shrink_lim_by_poly(nf, &dc, uV, &u_mono_lim[k], is_leftmost);
                    p1_clear(&dc);
                }
                if (g_ok && gsf.deg_u >= 1) {
                    BrepPoly2 du; p2_init(&du, d); lb_p2_deriv_u(&du, nf, &gsf);
                    BrepPoly1 eu; p2_resultant_v(&eu, nf, &gsf, &du);
                    p2_clear(&du);
                    if (eu.deg < 0) g_ok = false;
                    else lb_shrink_lim_by_poly(nf, &eu, uV, &u_mono_lim[k], is_leftmost);
                    p1_clear(&eu);
                }
                if (!g_ok) {
                    p2_clear(&gsf);
                    ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
                    return -1;
                }
                BrepNfElem vn; nfe_init(&vn, d);
                if (lb_ra_as_exact_nfe(&vn, d, vV)) {
                    BrepPoly2 Lv; p2_init(&Lv, d); p2_ensure(&Lv, 0, 1, d); Lv.deg_u = 0; Lv.deg_v = 1;
                    nfe_set_i64(&Lv.c[0][1], d, 1, 1); nfe_neg(&Lv.c[0][0], &vn); p2_norm(&Lv);
                    BrepPoly1 pu; p2_resultant_v(&pu, nf, &gsf, &Lv); p2_clear(&Lv);
                    lb_shrink_lim_by_poly(nf, &pu, uV, &u_mono_lim[k], is_leftmost); p1_clear(&pu);
                } else if (vV->poly && vV->poly->deg > 0) {
                    BrepPoly2 Pv; p2_init(&Pv, d); p2_ensure(&Pv, 0, vV->poly->deg, d);
                    Pv.deg_u = 0; Pv.deg_v = vV->poly->deg;
                    for (i32 j = 0; j <= vV->poly->deg; j++) nfe_copy(&Pv.c[0][j], &vV->poly->c[j]);
                    p2_norm(&Pv);
                    BrepPoly1 pu; p2_resultant_v(&pu, nf, &gsf, &Pv); p2_clear(&Pv);
                    lb_shrink_lim_by_poly(nf, &pu, uV, &u_mono_lim[k], is_leftmost); p1_clear(&pu);
                }
                nfe_clear(&vn);
                p2_clear(&gsf);
            }
            BrepBigRat q; br_init(&q);
            if (is_leftmost) ra_rational_between(&q, nf, uV, &u_mono_lim[k]);
            else             ra_rational_between(&q, nf, &u_mono_lim[k], uV);
            BrepRealAlg vq; ra_init(&vq, d);
            if (lb_seg_eval_v_exact_rat(&vq, nf, segs[k], &q)) *(s_ptrs[k]) = ra_cmp(nf, &vq, vV);
            br_clear(&q); ra_clear(&vq);
        }
    }

    if (s_in != s_out) {
        ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
        return is_leftmost ? ((s_in > s_out) ? 1 : 0) : ((s_in < s_out) ? 1 : 0);
    }
    if (s_in == 0) {
        ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
        return -1;
    }

    bool v_inc = (s_in > 0);
    BrepRealAlg v_lim; ra_init(&v_lim, d);
    bool have_vlim = false;
    for (int k = 0; k < 2; k++) {
        BrepRealAlg cand; ra_init(&cand, d);
        bool got_c = false;
        if (segs[k]->kind == BREP_UV_SEG_ALG && segs[k]->u_monotone) {
            BrepBigRat qm; br_init(&qm);
            if (is_leftmost) ra_rational_between(&qm, nf, uV, &u_mono_lim[k]);
            else             ra_rational_between(&qm, nf, &u_mono_lim[k], uV);
            got_c = lb_seg_eval_v_exact_rat(&cand, nf, segs[k], &qm);
            br_clear(&qm);
        } else {
            ra_copy(&cand, v_os[k]);
            got_c = true;
        }
        if (got_c && ((v_inc && ra_cmp(nf, &cand, vV) > 0) || (!v_inc && ra_cmp(nf, &cand, vV) < 0))) {
            if (!have_vlim) { ra_copy(&v_lim, &cand); have_vlim = true; }
            else if ((v_inc && ra_cmp(nf, &cand, &v_lim) < 0) || (!v_inc && ra_cmp(nf, &cand, &v_lim) > 0)) {
                ra_copy(&v_lim, &cand);
            }
        }
        ra_clear(&cand);
    }
    if (!have_vlim) {
        ra_clear(&v_lim); ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
        return -1;
    }

    BrepUvSeg sw_in, sw_out; BrepPoly2 swp_in, swp_out;
    lb_seg_make_swapped(&sw_in, &swp_in, nf, e_in);
    lb_seg_make_swapped(&sw_out, &swp_out, nf, e_out);
    BrepPoly2 Fin_s, Fout_s;
    bool ok_is = lb_seg_build_poly2(&Fin_s, nf, &sw_in);
    bool ok_os = lb_seg_build_poly2(&Fout_s, nf, &sw_out);
    if (ok_is && ok_os) {
        BrepPoly1 R; p2_resultant_v(&R, nf, &Fin_s, &Fout_s);
        if (R.deg > 0) lb_shrink_lim_by_poly(nf, &R, vV, &v_lim, v_inc);
        p1_clear(&R);
    }
    bool sw_lim_ok = true;
    const BrepPoly2 *Fsw[2] = { ok_is ? &Fin_s : NULL, ok_os ? &Fout_s : NULL };
    for (int k = 0; k < 2 && sw_lim_ok; k++) {
        if (!Fsw[k]) continue;
        BrepPoly2 fsf;
        if (!lb_p2_make_v_sf(&fsf, nf, Fsw[k])) { p2_clear(&fsf); sw_lim_ok = false; break; }
        BrepPoly1 lc; p2_coeff_v(&lc, nf, &fsf, fsf.deg_v);
        lb_shrink_lim_by_poly(nf, &lc, vV, &v_lim, v_inc); p1_clear(&lc);
        if (fsf.deg_v >= 2) {
            BrepPoly2 dv; p2_init(&dv, d); p2_deriv_v(&dv, nf, &fsf);
            BrepPoly1 dc; p2_resultant_v(&dc, nf, &fsf, &dv); p2_clear(&dv);
            if (dc.deg < 0) sw_lim_ok = false;
            else lb_shrink_lim_by_poly(nf, &dc, vV, &v_lim, v_inc);
            p1_clear(&dc);
        }
        p2_clear(&fsf);
    }
    p2_clear(&Fin_s); p2_clear(&Fout_s);
    if (!sw_lim_ok) {
        ra_clear(&v_lim);
        lb_seg_clear_swapped(&sw_in, &swp_in);
        lb_seg_clear_swapped(&sw_out, &swp_out);
        ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
        return -1;
    }

    BrepBigRat vq; br_init(&vq);
    if (v_inc) ra_rational_between(&vq, nf, vV, &v_lim);
    else       ra_rational_between(&vq, nf, &v_lim, vV);
    ra_clear(&v_lim);

    BrepRealAlg u_eval[2]; ra_init(&u_eval[0], d); ra_init(&u_eval[1], d);
    bool ev_ok[2] = { false, false };
    const BrepUvSeg *sws[2] = { &sw_in, &sw_out };
    for (int k = 0; k < 2; k++) {
        if (segs[k]->kind == BREP_UV_SEG_ALG && segs[k]->u_monotone && segs[k]->curve_g) {
            BrepPoly1 fu; p2_eval_v_rat(&fu, nf, segs[k]->curve_g, &vq);
            BrepRealAlg rts[BREP_POLY1_MAX_DEG];
            for (int j = 0; j < BREP_POLY1_MAX_DEG; j++) ra_init(&rts[j], d);
            int nr = lb_p1_all_real_roots(nf, &fu, rts, BREP_POLY1_MAX_DEG);
            int cnt = 0, idx = -1;
            const BrepRealAlg *lo_u = is_leftmost ? uV : &u_mono_lim[k];
            const BrepRealAlg *hi_u = is_leftmost ? &u_mono_lim[k] : uV;
            for (int j = 0; j < nr; j++) {
                if (ra_cmp(nf, &rts[j], lo_u) > 0 && ra_cmp(nf, &rts[j], hi_u) < 0) {
                    cnt++; idx = j;
                }
            }
            if (cnt == 1) { ra_copy(&u_eval[k], &rts[idx]); ev_ok[k] = true; }
            for (int j = 0; j < BREP_POLY1_MAX_DEG; j++) ra_clear(&rts[j]);
            p1_clear(&fu);
        } else {
            ev_ok[k] = lb_seg_eval_v_exact_rat(&u_eval[k], nf, sws[k], &vq);
        }
    }

    i32 cmp_u = 0;
    if (ev_ok[0] && ev_ok[1]) {
        cmp_u = ra_cmp(nf, &u_eval[0], &u_eval[1]);
    } else if (!ev_ok[0] && ev_ok[1] && e_in->kind != BREP_UV_SEG_ALG) {
        cmp_u = lb_line_eval_vs_ra_sgn(nf, &sw_in, &vq, &u_eval[1]);
    } else if (ev_ok[0] && !ev_ok[1] && e_out->kind != BREP_UV_SEG_ALG) {
        cmp_u = -lb_line_eval_vs_ra_sgn(nf, &sw_out, &vq, &u_eval[0]);
    }

    br_clear(&vq); ra_clear(&u_eval[0]); ra_clear(&u_eval[1]);
    lb_seg_clear_swapped(&sw_in, &swp_in);
    lb_seg_clear_swapped(&sw_out, &swp_out);
    ra_clear(&u_mono_lim[0]); ra_clear(&u_mono_lim[1]);
    if (cmp_u == 0) return -1;
    return (s_in * cmp_u < 0) ? 1 : 0;
}

/* [P1-3] Exact extreme-point orientation for ANY simple closed piecewise-algebraic UV loop
 * (ZERO 4-chord / double shoelace heuristic!). */
static i32 lb_loop_geom_orient_alg_exact(const BrepNumField *nf, const BrepUvLoop *lp,
                                         bool find_leftmost) {
    u32 d = nf->deg;
    u32 m = lp->n_segs;
    BrepRealAlg best_u, best_v;
    ra_init(&best_u, d); ra_init(&best_v, d);
    ra_copy(&best_u, &lp->segs[0].u0);
    ra_copy(&best_v, &lp->segs[0].v0);
    bool best_is_interior = false;
    u32 best_idx = 0u;

    for (u32 i = 1u; i < m; i++) {
        i32 cu = ra_cmp(nf, &lp->segs[i].u0, &best_u);
        i32 cv = (cu == 0) ? ra_cmp(nf, &lp->segs[i].v0, &best_v) : 0;
        bool better = find_leftmost ? (cu < 0 || (cu == 0 && cv < 0))
                                    : (cu > 0 || (cu == 0 && cv > 0));
        if (better) {
            ra_copy(&best_u, &lp->segs[i].u0);
            ra_copy(&best_v, &lp->segs[i].v0);
            best_idx = i;
        }
    }

    for (u32 i = 0u; i < m; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        if (e->kind != BREP_UV_SEG_ALG || e->u_monotone || !e->curve_g) continue;
        BrepUvSeg sw; BrepPoly2 swp, swp_sf;
        lb_seg_make_swapped(&sw, &swp, nf, e);
        if (!lb_p2_make_v_sf(&swp_sf, nf, &swp)) {
            p2_clear(&swp_sf); lb_seg_clear_swapped(&sw, &swp);
            ra_clear(&best_u); ra_clear(&best_v);
            return -1;
        }
        BrepPoly2 dx; p2_init(&dx, d); lb_p2_deriv_u(&dx, nf, &swp_sf);
        BrepPoly1 ext_v; p2_resultant_v(&ext_v, nf, &swp_sf, &dx);
        p2_clear(&dx);
        if (ext_v.deg < 0 && swp_sf.deg_u >= 1) {
            /* [R2-P0-1] Resultant still vanished after v-squarefree -> fail closed! */
            p1_clear(&ext_v); p2_clear(&swp_sf); lb_seg_clear_swapped(&sw, &swp);
            ra_clear(&best_u); ra_clear(&best_v);
            return -1;
        }
        if (ext_v.deg > 0) {
            const BrepRealAlg *vmin = (ra_cmp(nf, &e->v0, &e->v1) <= 0) ? &e->v0 : &e->v1;
            const BrepRealAlg *vmax = (ra_cmp(nf, &e->v0, &e->v1) <= 0) ? &e->v1 : &e->v0;
            BrepBigRat rlo, rhi, tlo, thi;
            br_init(&rlo); br_init(&rhi); br_init(&tlo); br_init(&thi);
            lb_ra_get_rat_bounds(nf, vmin, &nf->theta_lo, &nf->theta_hi, &rlo, &thi);
            lb_ra_get_rat_bounds(nf, vmax, &nf->theta_lo, &nf->theta_hi, &tlo, &rhi);
            br_clear(&tlo); br_clear(&thi);
            BrepRealAlg vrts[BREP_POLY1_MAX_DEG];
            for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_init(&vrts[k], d);
            int nv = p1_real_roots_in_range(nf, &ext_v, &rlo, &rhi, vrts, BREP_POLY1_MAX_DEG);
            for (int k = 0; k < nv; k++) {
                if (ra_cmp(nf, &vrts[k], vmin) <= 0 || ra_cmp(nf, &vrts[k], vmax) >= 0) continue;
                BrepRealAlg u_cand; ra_init(&u_cand, d);
                bool got_u = false;
                if (vrts[k].is_nf) {
                    got_u = lb_alg_eval_v_at_nfe_exact(&u_cand, nf, &sw, &vrts[k].val);
                } else if (vrts[k].poly && vrts[k].poly->deg > 0) {
                    BrepPoly1 pu; p2_resultant_u_poly1(&pu, nf, vrts[k].poly, &swp_sf);
                    if (pu.deg > 0) {
                        BrepRealAlg urts[BREP_POLY1_MAX_DEG];
                        for (int j = 0; j < BREP_POLY1_MAX_DEG; j++) ra_init(&urts[j], d);
                        int nu = lb_p1_all_real_roots(nf, &pu, urts, BREP_POLY1_MAX_DEG);
                        int cnt = 0, idx = -1;
                        for (int j = 0; j < nu; j++) {
                            if (lb_point_on_monotone_seg_branch(nf, e, &urts[j], &vrts[k])) {
                                cnt++; idx = j;
                            }
                        }
                        if (cnt == 1) { ra_copy(&u_cand, &urts[idx]); got_u = true; }
                        for (int j = 0; j < BREP_POLY1_MAX_DEG; j++) ra_clear(&urts[j]);
                    }
                    p1_clear(&pu);
                }
                if (got_u) {
                    i32 cu = ra_cmp(nf, &u_cand, &best_u);
                    i32 cv = (cu == 0) ? ra_cmp(nf, &vrts[k], &best_v) : 0;
                    bool better = find_leftmost ? (cu < 0 || (cu == 0 && cv < 0))
                                                : (cu > 0 || (cu == 0 && cv > 0));
                    if (better) {
                        ra_copy(&best_u, &u_cand);
                        ra_copy(&best_v, &vrts[k]);
                        best_is_interior = true;
                        best_idx = i;
                    }
                }
                ra_clear(&u_cand);
            }
            for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_clear(&vrts[k]);
            br_clear(&rlo); br_clear(&rhi);
        }
        p1_clear(&ext_v);
        p2_clear(&swp_sf);
        lb_seg_clear_swapped(&sw, &swp);
    }

    i32 res = -1;
    if (best_is_interior) {
        i32 sv = ra_cmp(nf, &lp->segs[best_idx].v1, &lp->segs[best_idx].v0);
        if (sv != 0) res = find_leftmost ? ((sv < 0) ? 1 : 0) : ((sv > 0) ? 1 : 0);
    } else {
        u32 visits = 0u;
        for (u32 i = 0u; i < m; i++) {
            if (lb_ra_pt_eq(nf, &lp->segs[i].u0, &lp->segs[i].v0, &best_u, &best_v)) visits++;
        }
        if (visits == 1u) {
            const BrepUvSeg *e_in  = &lp->segs[(best_idx + m - 1u) % m];
            const BrepUvSeg *e_out = &lp->segs[best_idx];
            res = lb_orient_at_extreme_vertex(nf, e_in, e_out, find_leftmost);
        }
    }
    ra_clear(&best_u); ra_clear(&best_v);
    return res;
}

/* [R182-P1-2 / P1-3] Exact loop orientation (1 = CCW, 0 = CW, -1 = degenerate):
 *   - All-LINE is_nf loops (ANY nf->deg >= 1): exact shoelace in Q(theta) via nfe_sgn (0 double!).
 *   - Loops with BREP_UV_SEG_ALG or !is_nf: exact extreme-point orientation (0 double chords!). */
static i32 lb_loop_geom_orient_exact(const BrepNumField *nf, const BrepUvLoop *lp) {
    u32 m = lp->n_segs;
    if (m < 2u || !lp->segs) return -1;
    bool all_nf_line = (m >= 3u);
    for (u32 i = 0; i < m && all_nf_line; i++) {
        if (lp->segs[i].kind == BREP_UV_SEG_ALG ||
            !lp->segs[i].u0.is_nf || !lp->segs[i].v0.is_nf ||
            !lp->segs[i].u1.is_nf || !lp->segs[i].v1.is_nf) {
            all_nf_line = false;
        }
    }
    if (all_nf_line) {
        if (nf->deg == 1u) {
            BrepBigRat stk_u[32], stk_v[32];
            BrepBigRat *us = (m <= 32u) ? stk_u : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
            BrepBigRat *vs = (m <= 32u) ? stk_v : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
            if (!us || !vs) {
                if (us != stk_u) free(us);
                if (vs != stk_v) free(vs);
                return -1;
            }
            for (u32 i = 0; i < m; i++) {
                br_init(&us[i]); br_init(&vs[i]);
                br_copy(&us[i], &lp->segs[i].u0.val.c[0]);
                br_copy(&vs[i], &lp->segs[i].v0.val.c[0]);
            }
            i32 sgn = poly2d_signed_area_sgn_rat(us, vs, m);
            for (u32 i = 0; i < m; i++) { br_clear(&us[i]); br_clear(&vs[i]); }
            if (us != stk_u) free(us);
            if (vs != stk_v) free(vs);
            return (sgn > 0) ? 1 : ((sgn < 0) ? 0 : -1);
        }
        /* Exact Q(theta) shoelace for arbitrary nf->deg > 1 (ZERO double fallback!) */
        u32 d = nf->deg;
        BrepNfElem area2, p1, p2, term;
        nfe_init(&area2, d); nfe_init(&p1, d); nfe_init(&p2, d); nfe_init(&term, d);
        nfe_set_i64(&area2, d, 0, 1);
        for (u32 i = 0; i < m; i++) {
            const BrepUvSeg *e = &lp->segs[i];
            nfe_mul(&p1, nf, &e->u0.val, &e->v1.val);
            nfe_mul(&p2, nf, &e->u1.val, &e->v0.val);
            nfe_sub(&term, nf, &p1, &p2);
            nfe_add(&area2, nf, &area2, &term);
        }
        i32 sgn = nfe_sgn(nf, &area2);
        nfe_clear(&area2); nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&term);
        return (sgn > 0) ? 1 : ((sgn < 0) ? 0 : -1);
    }

    i32 r = lb_loop_geom_orient_alg_exact(nf, lp, true);
    if (r >= 0) return r;
    return lb_loop_geom_orient_alg_exact(nf, lp, false);
}

#endif /* BREP_CERT_LIVE_ALG_CROSS_INC */
