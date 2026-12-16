/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact 2D Mixed Line + Circular-Arc Profile Helpers & Planar Extrusion
 * (included by brep_profiles.c).
 */

/* ============================================================================
 * Public 2D Profile Segment & Loop Helpers
 * ============================================================================ */

void brep_prof_seg_init(BrepProfSeg2D *seg) {
    memset(seg, 0, sizeof(*seg));
    seg->kind = BREP_PROF_SEG_LINE;
    br_init(&seg->u0); br_init(&seg->v0);
    br_init(&seg->u1); br_init(&seg->v1);
    br_init(&seg->cu); br_init(&seg->cv);
    seg->ccw = true;
    seg->face_entity = 0ULL;
}

void brep_prof_seg_clear(BrepProfSeg2D *seg) {
    br_clear(&seg->u0); br_clear(&seg->v0);
    br_clear(&seg->u1); br_clear(&seg->v1);
    br_clear(&seg->cu); br_clear(&seg->cv);
}

void brep_prof_seg_set_line_i64(BrepProfSeg2D *seg,
                                i64 u0, i64 v0, i64 u1, i64 v1,
                                u64 face_entity) {
    seg->kind = BREP_PROF_SEG_LINE;
    br_set_i64(&seg->u0, u0, 1); br_set_i64(&seg->v0, v0, 1);
    br_set_i64(&seg->u1, u1, 1); br_set_i64(&seg->v1, v1, 1);
    br_set_i64(&seg->cu, 0, 1);  br_set_i64(&seg->cv, 0, 1);
    seg->ccw = true;
    seg->face_entity = face_entity;
}

void brep_prof_seg_set_arc_i64(BrepProfSeg2D *seg,
                               i64 u0, i64 v0, i64 u1, i64 v1,
                               i64 cu, i64 cv, bool ccw,
                               u64 face_entity) {
    seg->kind = BREP_PROF_SEG_ARC;
    br_set_i64(&seg->u0, u0, 1); br_set_i64(&seg->v0, v0, 1);
    br_set_i64(&seg->u1, u1, 1); br_set_i64(&seg->v1, v1, 1);
    br_set_i64(&seg->cu, cu, 1); br_set_i64(&seg->cv, cv, 1);
    seg->ccw = ccw;
    seg->face_entity = face_entity;
}

void brep_prof_seg_set_line_rat(BrepProfSeg2D *seg,
                                const BrepBigRat *u0, const BrepBigRat *v0,
                                const BrepBigRat *u1, const BrepBigRat *v1,
                                u64 face_entity) {
    seg->kind = BREP_PROF_SEG_LINE;
    br_copy(&seg->u0, u0); br_copy(&seg->v0, v0);
    br_copy(&seg->u1, u1); br_copy(&seg->v1, v1);
    br_set_i64(&seg->cu, 0, 1); br_set_i64(&seg->cv, 0, 1);
    seg->ccw = true;
    seg->face_entity = face_entity;
}

void brep_prof_seg_set_arc_rat(BrepProfSeg2D *seg,
                               const BrepBigRat *u0, const BrepBigRat *v0,
                               const BrepBigRat *u1, const BrepBigRat *v1,
                               const BrepBigRat *cu, const BrepBigRat *cv,
                               bool ccw, u64 face_entity) {
    seg->kind = BREP_PROF_SEG_ARC;
    br_copy(&seg->u0, u0); br_copy(&seg->v0, v0);
    br_copy(&seg->u1, u1); br_copy(&seg->v1, v1);
    br_copy(&seg->cu, cu); br_copy(&seg->cv, cv);
    seg->ccw = ccw;
    seg->face_entity = face_entity;
}

/* Exact bounded continued-fraction rational approximant: returns best rational p/q
 * with 1 <= q <= max_den without ever falling through to 53-bit IEEE-754 dyadic blowup! */
static void prof_snap_cf_bounded(BrepBigRat *r, double d, i64 max_den) {
    if (!isfinite(d) || fabs(d) <= 1e-15) {
        br_set_i64(r, 0, 1);
        return;
    }
    double ad = fabs(d);
    bool neg = (d < 0.0);
    i64 md = (max_den > 0) ? max_den : 1LL;
    i64 p0 = 0, q0 = 1, p1 = 1, q1 = 0;
    double x = ad;
    i64 best_p = 0, best_q = 1;
    double best_err = ad;
    for (int iter = 0; iter < 64; iter++) {
        double fl = floor(x);
        if (fl > 4.5e18) break;
        i64 a = (i64)fl;
        __int128 p2_128 = (__int128)a * (__int128)p1 + (__int128)p0;
        __int128 q2_128 = (__int128)a * (__int128)q1 + (__int128)q0;
        if (q2_128 > (__int128)md || p2_128 > (__int128)4500000000000000000LL) {
            if (q1 > 0 && q0 <= md) {
                i64 a_max = (md - q0) / q1;
                if (a_max > 0) {
                    __int128 ps = (__int128)a_max * (__int128)p1 + (__int128)p0;
                    __int128 qs = (__int128)a_max * (__int128)q1 + (__int128)q0;
                    if (qs <= (__int128)md && ps <= (__int128)4500000000000000000LL) {
                        double err = fabs(ad - (double)ps / (double)qs);
                        if (err < best_err) { best_err = err; best_p = (i64)ps; best_q = (i64)qs; }
                    }
                }
            }
            break;
        }
        i64 p2 = (i64)p2_128, q2 = (i64)q2_128;
        double err = fabs(ad - (double)p2 / (double)q2);
        if (err < best_err) { best_err = err; best_p = p2; best_q = q2; }
        if (best_err <= 1e-13) break;
        p0 = p1; q0 = q1; p1 = p2; q1 = q2;
        double rem = x - fl;
        if (rem <= 1e-15) break;
        x = 1.0 / rem;
    }
    br_set_i64(r, neg ? -best_p : best_p, best_q);
}

/* Exact pole-free Cayley / rational stereographic unit vector snap:
 * Maps nonzero 2D direction (dx, dy) to an exact rational point (c, s) in Q^2
 * satisfying c^2 + s^2 === 1 identically, with half-angle tangent |t| <= 1
 * (reflecting across the origin when dx < 0 to avoid the 180-deg pole!).
 * Cap md_t <= 2048 keeps 1 + t^2 <= 2*2048^2 = 8.39e6 so quadratic SSI polynomials
 * stay strictly below 2^53 double-precision cancellation thresholds! */
static bool prof_cayley_unit_vec_f64(BrepBigRat *cos_out, BrepBigRat *sin_out,
                                     double dx, double dy, i64 max_den_t, double tol) {
    double r = hypot(dx, dy);
    if (!isfinite(r) || r <= 1e-15) return false;
    double eps = (tol > 0.0) ? tol : 1e-9;

    /* Exact cardinal-axis fast path (0, 90, 180, 270 deg) */
    if (fabs(dy) <= eps * r) {
        br_set_i64(cos_out, (dx >= 0.0) ? 1 : -1, 1);
        br_set_i64(sin_out, 0, 1);
        return true;
    }
    if (fabs(dx) <= eps * r) {
        br_set_i64(cos_out, 0, 1);
        br_set_i64(sin_out, (dy >= 0.0) ? 1 : -1, 1);
        return true;
    }

    i64 md_t = (max_den_t > 0 && max_den_t < 2048LL) ? max_den_t : 2048LL;
    bool flip = (dx < 0.0);
    double ax = flip ? -dx : dx;
    double ay = flip ? -dy : dy;
    /* ax >= 0 => half-angle tangent t = ay / (r + ax) lies strictly in [-1, 1]! */
    double tf = ay / (r + ax);

    BrepBigRat tq, t2, one, two, num_c, num_s, den;
    br_init(&tq); br_init(&t2); br_init(&one); br_init(&two);
    br_init(&num_c); br_init(&num_s); br_init(&den);
    br_set_i64(&one, 1, 1);
    br_set_i64(&two, 2, 1);
    prof_snap_cf_bounded(&tq, tf, md_t);

    br_mul(&t2, &tq, &tq);
    br_add(&den, &one, &t2);
    br_sub(&num_c, &one, &t2);
    br_mul(&num_s, &two, &tq);
    br_div(cos_out, &num_c, &den);
    br_div(sin_out, &num_s, &den);
    if (flip) {
        prof_br_neg(cos_out, cos_out);
        prof_br_neg(sin_out, sin_out);
    }

    br_clear(&tq); br_clear(&t2); br_clear(&one); br_clear(&two);
    br_clear(&num_c); br_clear(&num_s); br_clear(&den);
    return true;
}

static i64 prof_safe_radius_max_den(double r_approx, i64 max_den) {
    i64 cap = (max_den > 0 && max_den < 100000LL) ? max_den : 100000LL;
    if (r_approx > 1.0) {
        double lim = 2000000000.0 / (r_approx + 1.0);
        if (lim < (double)cap) cap = (i64)lim;
    }
    if (cap < 1LL) cap = 1LL;
    return cap;
}

bool brep_prof_snap_arc_cayley_f64(BrepProfSeg2D *seg,
                                   double u0, double v0,
                                   double u1, double v1,
                                   double cu, double cv,
                                   bool ccw, u64 face_entity,
                                   i64 max_den, double tol) {
    if (!seg || !isfinite(u0) || !isfinite(v0) || !isfinite(u1) || !isfinite(v1) ||
        !isfinite(cu) || !isfinite(cv)) {
        return false;
    }
    double r0 = hypot(u0 - cu, v0 - cv);
    double r1 = hypot(u1 - cu, v1 - cv);
    double r_avg = 0.5 * (r0 + r1);
    if (!isfinite(r_avg) || r_avg <= 1e-12) return false;
    if (hypot(u1 - u0, v1 - v0) <= 1e-12 * fmax(1.0, r_avg)) return false;

    double eps = (tol > 0.0) ? tol : 1e-9;
    if (fabs(r0 - r1) > eps * fmax(1.0, r_avg)) return false;

    i64 md_c = (max_den > 0 && max_den < 100000LL) ? max_den : 100000LL;
    i64 md_r = prof_safe_radius_max_den(r_avg, max_den);
    i64 md_t = (max_den > 0 && max_den < 2048LL) ? max_den : 2048LL;

    BrepBigRat cu_q, cv_q, u0_q, v0_q, u1_q, v1_q, r_rat, c0, s0, c1, s1, tmp;
    br_init(&cu_q); br_init(&cv_q); br_init(&u0_q); br_init(&v0_q); br_init(&u1_q); br_init(&v1_q);
    br_init(&r_rat); br_init(&c0); br_init(&s0); br_init(&c1); br_init(&s1); br_init(&tmp);

    br_snap_from_double(&cu_q, cu, md_c, eps);
    br_snap_from_double(&cv_q, cv, md_c, eps);
    br_snap_from_double(&r_rat, r_avg, md_r, eps);

    bool ok = (prof_br_sgn(&r_rat) > 0) &&
              prof_cayley_unit_vec_f64(&c0, &s0, u0 - cu, v0 - cv, md_t, eps) &&
              prof_cayley_unit_vec_f64(&c1, &s1, u1 - cu, v1 - cv, md_t, eps);
    if (ok && br_cmp(&c0, &c1) == 0 && br_cmp(&s0, &s1) == 0) {
        ok = false; /* reject collapsed snapped arc */
    }
    if (ok) {
        br_mul(&tmp, &r_rat, &c0); br_add(&u0_q, &cu_q, &tmp);
        br_mul(&tmp, &r_rat, &s0); br_add(&v0_q, &cv_q, &tmp);
        br_mul(&tmp, &r_rat, &c1); br_add(&u1_q, &cu_q, &tmp);
        br_mul(&tmp, &r_rat, &s1); br_add(&v1_q, &cv_q, &tmp);
        if (br_cmp(&u0_q, &u1_q) == 0 && br_cmp(&v0_q, &v1_q) == 0) {
            ok = false;
        }
    }
    if (ok) {
        double d0 = hypot(br_to_double(&u0_q) - u0, br_to_double(&v0_q) - v0);
        double d1 = hypot(br_to_double(&u1_q) - u1, br_to_double(&v1_q) - v1);
        double dc = hypot(br_to_double(&cu_q) - cu, br_to_double(&cv_q) - cv);
        double snap_tol = fmax(eps, 6e-4) * fmax(1.0, r_avg);
        if (!isfinite(d0) || !isfinite(d1) || !isfinite(dc) ||
            d0 > snap_tol || d1 > snap_tol || dc > snap_tol) {
            ok = false;
        }
    }
    if (ok) {
        seg->kind = BREP_PROF_SEG_ARC;
        seg->ccw = ccw;
        seg->face_entity = face_entity;
        br_copy(&seg->cu, &cu_q); br_copy(&seg->cv, &cv_q);
        br_copy(&seg->u0, &u0_q); br_copy(&seg->v0, &v0_q);
        br_copy(&seg->u1, &u1_q); br_copy(&seg->v1, &v1_q);
    }

    br_clear(&cu_q); br_clear(&cv_q); br_clear(&u0_q); br_clear(&v0_q); br_clear(&u1_q); br_clear(&v1_q);
    br_clear(&r_rat); br_clear(&c0); br_clear(&s0); br_clear(&c1); br_clear(&s1); br_clear(&tmp);
    return ok;
}

bool brep_prof_snap_arc_anchored_start_f64(BrepProfSeg2D *seg,
                                           const BrepBigRat *u0_exact,
                                           const BrepBigRat *v0_exact,
                                           double u1, double v1,
                                           double cu, double cv,
                                           bool ccw, u64 face_entity,
                                           i64 max_den, double tol) {
    if (!seg || !u0_exact || !v0_exact ||
        !isfinite(u1) || !isfinite(v1) || !isfinite(cu) || !isfinite(cv)) {
        return false;
    }
    double u0_d = br_to_double(u0_exact);
    double v0_d = br_to_double(v0_exact);
    if (!isfinite(u0_d) || !isfinite(v0_d)) return false;
    double r0 = hypot(u0_d - cu, v0_d - cv);
    double r1 = hypot(u1 - cu, v1 - cv);
    double r_avg = 0.5 * (r0 + r1);
    if (!isfinite(r_avg) || r_avg <= 1e-12) return false;
    if (hypot(u1 - u0_d, v1 - v0_d) <= 1e-12 * fmax(1.0, r_avg)) return false;

    double eps = (tol > 0.0) ? tol : 1e-9;
    if (fabs(r0 - r1) > eps * fmax(1.0, r_avg)) return false;

    i64 md_r = prof_safe_radius_max_den(r_avg, max_den);
    i64 md_t = (max_den > 0 && max_den < 2048LL) ? max_den : 2048LL;

    BrepBigRat cu_q, cv_q, u1_q, v1_q, r_rat, e0x, e0y, e1x, e1y, sx, sy, tmp;
    br_init(&cu_q); br_init(&cv_q); br_init(&u1_q); br_init(&v1_q);
    br_init(&r_rat); br_init(&e0x); br_init(&e0y); br_init(&e1x); br_init(&e1y);
    br_init(&sx); br_init(&sy); br_init(&tmp);
    br_snap_from_double(&r_rat, r_avg, md_r, eps);

    /* Direction from P0 toward C: C = P0 + R*e0 => |P0 - C|^2 === R^2 identically! */
    bool ok = (prof_br_sgn(&r_rat) > 0) &&
              prof_cayley_unit_vec_f64(&e0x, &e0y, cu - u0_d, cv - v0_d, md_t, eps);
    if (ok) {
        br_mul(&tmp, &r_rat, &e0x); br_add(&cu_q, u0_exact, &tmp);
        br_mul(&tmp, &r_rat, &e0y); br_add(&cv_q, v0_exact, &tmp);
        double cu_snapped = br_to_double(&cu_q);
        double cv_snapped = br_to_double(&cv_q);
        ok = prof_cayley_unit_vec_f64(&e1x, &e1y, u1 - cu_snapped, v1 - cv_snapped, md_t, eps);
    }
    if (ok) {
        /* Reject collapsed arc P1 == P0 <=> e0 + e1 == (0, 0)! */
        br_add(&sx, &e0x, &e1x);
        br_add(&sy, &e0y, &e1y);
        if (br_is_zero(&sx) && br_is_zero(&sy)) {
            ok = false;
        }
    }
    if (ok) {
        br_mul(&tmp, &r_rat, &e1x); br_add(&u1_q, &cu_q, &tmp);
        br_mul(&tmp, &r_rat, &e1y); br_add(&v1_q, &cv_q, &tmp);
        if (br_cmp(&u1_q, u0_exact) == 0 && br_cmp(&v1_q, v0_exact) == 0) {
            ok = false;
        }
    }
    if (ok) {
        double d1 = hypot(br_to_double(&u1_q) - u1, br_to_double(&v1_q) - v1);
        double dc = hypot(br_to_double(&cu_q) - cu, br_to_double(&cv_q) - cv);
        double snap_tol = fmax(eps, 6e-4) * fmax(1.0, r_avg);
        if (!isfinite(d1) || !isfinite(dc) || d1 > snap_tol || dc > snap_tol) {
            ok = false;
        }
    }
    if (ok) {
        seg->kind = BREP_PROF_SEG_ARC;
        seg->ccw = ccw;
        seg->face_entity = face_entity;
        br_copy(&seg->u0, u0_exact);
        br_copy(&seg->v0, v0_exact);
        br_copy(&seg->cu, &cu_q);
        br_copy(&seg->cv, &cv_q);
        br_copy(&seg->u1, &u1_q);
        br_copy(&seg->v1, &v1_q);
    }

    br_clear(&cu_q); br_clear(&cv_q); br_clear(&u1_q); br_clear(&v1_q);
    br_clear(&r_rat); br_clear(&e0x); br_clear(&e0y); br_clear(&e1x); br_clear(&e1y);
    br_clear(&sx); br_clear(&sy); br_clear(&tmp);
    return ok;
}

bool brep_prof_sew_loop_segments(BrepProfSeg2D *segs, u32 n_segs) {
    if (!segs || n_segs == 0u) return false;
    for (u32 i = 0; i < n_segs; i++) {
        if (segs[i].kind != BREP_PROF_SEG_ARC) continue;
        u32 prev = (i + n_segs - 1u) % n_segs;
        u32 next = (i + 1u) % n_segs;
        if (segs[prev].kind == BREP_PROF_SEG_LINE) {
            br_copy(&segs[prev].u1, &segs[i].u0);
            br_copy(&segs[prev].v1, &segs[i].v0);
        }
        if (segs[next].kind == BREP_PROF_SEG_LINE) {
            br_copy(&segs[next].u0, &segs[i].u1);
            br_copy(&segs[next].v0, &segs[i].v1);
        }
    }
    for (u32 i = 0; i < n_segs; i++) {
        u32 next = (i + 1u) % n_segs;
        if (br_cmp(&segs[i].u1, &segs[next].u0) != 0 ||
            br_cmp(&segs[i].v1, &segs[next].v0) != 0) {
            return false;
        }
    }
    return true;
}

bool brep_prof_snap_arc_f64(BrepProfSeg2D *seg,
                            double u0, double v0,
                            double u1, double v1,
                            double cu, double cv,
                            bool ccw, u64 face_entity,
                            i64 max_den, double tol) {
    if (!seg || !isfinite(u0) || !isfinite(v0) || !isfinite(u1) || !isfinite(v1) ||
        !isfinite(cu) || !isfinite(cv)) {
        return false;
    }
    double r0 = hypot(u0 - cu, v0 - cv);
    double r1 = hypot(u1 - cu, v1 - cv);
    double r_avg = 0.5 * (r0 + r1);
    if (!isfinite(r_avg) || r_avg <= 1e-12) return false;
    if (hypot(u1 - u0, v1 - v0) <= 1e-12 * fmax(1.0, r_avg)) return false;

    i64 md = (max_den > 0) ? max_den : 1000000LL;
    double t = (tol > 0.0) ? tol : 1e-9;
    if (fabs(r0 - r1) > t * fmax(1.0, r_avg)) return false;

    BrepBigRat u0_q, v0_q, u1_q, v1_q, cu_q, cv_q;
    br_init(&u0_q); br_init(&v0_q); br_init(&u1_q); br_init(&v1_q); br_init(&cu_q); br_init(&cv_q);
    br_snap_from_double(&u0_q, u0, md, t);
    br_snap_from_double(&v0_q, v0, md, t);
    br_snap_from_double(&u1_q, u1, md, t);
    br_snap_from_double(&v1_q, v1, md, t);
    br_snap_from_double(&cu_q, cu, md, t);
    br_snap_from_double(&cv_q, cv, md, t);

    /* Check exact equidistance |P0 - C|^2 == |P1 - C|^2 */
    BrepBigRat dx0, dy0, dx1, dy1, r0sq, r1sq, t1, t2;
    br_init(&dx0); br_init(&dy0); br_init(&dx1); br_init(&dy1);
    br_init(&r0sq); br_init(&r1sq); br_init(&t1); br_init(&t2);
    br_sub(&dx0, &u0_q, &cu_q); br_sub(&dy0, &v0_q, &cv_q);
    br_sub(&dx1, &u1_q, &cu_q); br_sub(&dy1, &v1_q, &cv_q);
    br_mul(&t1, &dx0, &dx0); br_mul(&t2, &dy0, &dy0); br_add(&r0sq, &t1, &t2);
    br_mul(&t1, &dx1, &dx1); br_mul(&t2, &dy1, &dy1); br_add(&r1sq, &t1, &t2);

    bool ok = !(br_cmp(&u0_q, &u1_q) == 0 && br_cmp(&v0_q, &v1_q) == 0);
    if (ok && br_cmp(&r0sq, &r1sq) != 0) {
        /* Project C onto exact rational perpendicular bisector of P0 and P1!
         * Keeps P0 and P1 untouched when this already yields a pure-Q radius (sf_d == 1). */
        BrepBigRat du, dv, len2, mu, mv, half, nx, ny, cmx, cmy, dot, alpha, cnew_u, cnew_v;
        br_init(&du); br_init(&dv); br_init(&len2); br_init(&mu); br_init(&mv);
        br_init(&half); br_init(&nx); br_init(&ny); br_init(&cmx); br_init(&cmy);
        br_init(&dot); br_init(&alpha); br_init(&cnew_u); br_init(&cnew_v);
        br_set_i64(&half, 1, 2);

        br_sub(&du, &u1_q, &u0_q);
        br_sub(&dv, &v1_q, &v0_q);
        br_mul(&t1, &du, &du); br_mul(&t2, &dv, &dv); br_add(&len2, &t1, &t2);
        if (prof_br_sgn(&len2) <= 0) {
            ok = false;
        } else {
            br_add(&mu, &u0_q, &u1_q); br_mul(&mu, &mu, &half);
            br_add(&mv, &v0_q, &v1_q); br_mul(&mv, &mv, &half);
            prof_br_neg(&nx, &dv);
            br_copy(&ny, &du);
            br_sub(&cmx, &cu_q, &mu);
            br_sub(&cmy, &cv_q, &mv);
            br_mul(&t1, &cmx, &nx); br_mul(&t2, &cmy, &ny); br_add(&dot, &t1, &t2);
            br_div(&alpha, &dot, &len2);
            br_mul(&t1, &alpha, &nx); br_add(&cnew_u, &mu, &t1);
            br_mul(&t2, &alpha, &ny); br_add(&cnew_v, &mv, &t2);

            br_copy(&cu_q, &cnew_u);
            br_copy(&cv_q, &cnew_v);

            br_sub(&dx0, &u0_q, &cu_q); br_sub(&dy0, &v0_q, &cv_q);
            br_mul(&t1, &dx0, &dx0); br_mul(&t2, &dy0, &dy0); br_add(&r0sq, &t1, &t2);
        }
        br_clear(&du); br_clear(&dv); br_clear(&len2); br_clear(&mu); br_clear(&mv);
        br_clear(&half); br_clear(&nx); br_clear(&ny); br_clear(&cmx); br_clear(&cmy);
        br_clear(&dot); br_clear(&alpha); br_clear(&cnew_u); br_clear(&cnew_v);
    }

    /* Verify whether r0sq decomposes cleanly into pure Q (sf_d == 1) without >64-bit blowup.
     * For arbitrary non-90-deg circular arcs (30, 37, 45, 60, 120 deg), independent snapping
     * makes r0sq non-square or >64-bit -> switch cleanly to Cayley stereographic arc snapping! */
    bool pure_q_ok = false;
    if (ok && prof_br_sgn(&r0sq) > 0) {
        double d0 = hypot(br_to_double(&u0_q) - u0, br_to_double(&v0_q) - v0);
        double d1 = hypot(br_to_double(&u1_q) - u1, br_to_double(&v1_q) - v1);
        double dc = hypot(br_to_double(&cu_q) - cu, br_to_double(&cv_q) - cv);
        double snap_tol = fmax(t, 6e-4) * fmax(1.0, r_avg);
        if (isfinite(d0) && isfinite(d1) && isfinite(dc) &&
            d0 <= snap_tol && d1 <= snap_tol && dc <= snap_tol) {
            BrepBigRat coeff;
            u64 sf_d = 0ULL;
            br_init(&coeff);
            if (prof_rat_sqrt_decompose(&r0sq, &coeff, &sf_d) && sf_d == 1ULL) {
                pure_q_ok = true;
            }
            br_clear(&coeff);
        }
    }

    if (pure_q_ok) {
        seg->kind = BREP_PROF_SEG_ARC;
        seg->ccw = ccw;
        seg->face_entity = face_entity;
        br_copy(&seg->u0, &u0_q); br_copy(&seg->v0, &v0_q);
        br_copy(&seg->u1, &u1_q); br_copy(&seg->v1, &v1_q);
        br_copy(&seg->cu, &cu_q); br_copy(&seg->cv, &cv_q);
    }

    br_clear(&u0_q); br_clear(&v0_q); br_clear(&u1_q); br_clear(&v1_q); br_clear(&cu_q); br_clear(&cv_q);
    br_clear(&dx0); br_clear(&dy0); br_clear(&dx1); br_clear(&dy1);
    br_clear(&r0sq); br_clear(&r1sq); br_clear(&t1); br_clear(&t2);

    if (pure_q_ok) return true;
    return brep_prof_snap_arc_cayley_f64(seg, u0, v0, u1, v1, cu, cv, ccw, face_entity, md, t);
}

void brep_prof_loop_init(BrepProfLoop2D *loop, BrepProfLoopKind kind, bool is_hole) {
    memset(loop, 0, sizeof(*loop));
    loop->kind = kind;
    loop->is_hole = is_hole;
    br_init(&loop->cu);
    br_init(&loop->cv);
    br_init(&loop->radius);
}

void brep_prof_loop_clear(BrepProfLoop2D *loop) {
    br_clear(&loop->cu);
    br_clear(&loop->cv);
    br_clear(&loop->radius);
}

/* ============================================================================
 * Normalized 2D Profile Loops & Shared Planar Cap Builder
 * ============================================================================ */

typedef struct {
    BrepProfLoopKind kind;
    bool             is_hole;
    u32              n_segs;
    BrepProfSeg2D   *segs;
    BrepBigRat      *arc_r2;      /* per-segment R^2 for BREP_PROF_SEG_ARC */
    BrepBigRat       cu, cv, radius;
    u64              circle_face_entity;
} ProfNormLoop;

static void prof_norm_loops_free(ProfNormLoop *nl, u32 n_loops) {
    if (!nl) return;
    for (u32 i = 0; i < n_loops; i++) {
        for (u32 k = 0; k < nl[i].n_segs; k++) {
            brep_prof_seg_clear(&nl[i].segs[k]);
            br_clear(&nl[i].arc_r2[k]);
        }
        free(nl[i].segs);
        free(nl[i].arc_r2);
        br_clear(&nl[i].cu);
        br_clear(&nl[i].cv);
        br_clear(&nl[i].radius);
    }
    free(nl);
}

static void prof_bbox2_expand(bool *have, BrepBigRat *umin, BrepBigRat *umax,
                              BrepBigRat *vmin, BrepBigRat *vmax,
                              const BrepBigRat *u, const BrepBigRat *v) {
    if (!*have) {
        br_copy(umin, u); br_copy(umax, u);
        br_copy(vmin, v); br_copy(vmax, v);
        *have = true;
    } else {
        if (br_cmp(u, umin) < 0) br_copy(umin, u);
        if (br_cmp(u, umax) > 0) br_copy(umax, u);
        if (br_cmp(v, vmin) < 0) br_copy(vmin, v);
        if (br_cmp(v, vmax) > 0) br_copy(vmax, v);
    }
}

/* Validate & normalize multi-loop 2D profile (CCW outer, CW holes), join all arc square-root
 * fields into nf_out, and compute rational bounding box enclosing ALL points AND full arc circles! */
static u64 prof_normalize_loops(const BrepProfLoop2D *in_loops, u32 n_loops,
                                bool mirror_v_input,
                                ProfNormLoop **nl_out,
                                BrepNumField *nf_out,
                                BrepBigRat *umin_out, BrepBigRat *umax_out,
                                BrepBigRat *vmin_out, BrepBigRat *vmax_out,
                                bool *has_curved_out) {
    if (!in_loops || n_loops == 0u || in_loops[0].is_hole) return BREP_ERR_DEGENERATE;
    for (u32 li = 1u; li < n_loops; li++) {
        if (!in_loops[li].is_hole) return BREP_ERR_UNSUPPORTED;
    }

    ProfNormLoop *nl = (ProfNormLoop *)prof_xcalloc(n_loops, sizeof(ProfNormLoop));
    for (u32 i = 0; i < n_loops; i++) {
        br_init(&nl[i].cu); br_init(&nl[i].cv); br_init(&nl[i].radius);
    }

    BrepNumField nf;
    nf_init_field(&nf, BREP_NF_Q);
    bool have_box = false;
    bool has_curved = false;

    BrepBigRat dx0, dy0, dx1, dy1, r0sq, r1sq, t1, t2, r_hi, lo_c, hi_c;
    br_init(&dx0); br_init(&dy0); br_init(&dx1); br_init(&dy1);
    br_init(&r0sq); br_init(&r1sq); br_init(&t1); br_init(&t2);
    br_init(&r_hi); br_init(&lo_c); br_init(&hi_c);

    u64 rc = BREP_OK;

    for (u32 li = 0; li < n_loops && rc == BREP_OK; li++) {
        const BrepProfLoop2D *src = &in_loops[li];
        nl[li].kind = src->kind;
        nl[li].is_hole = src->is_hole;
        nl[li].circle_face_entity = src->circle_face_entity;

        if (src->kind == BREP_PROF_LOOP_CIRCLE) {
            has_curved = true;
            if (prof_br_sgn(&src->radius) <= 0) { rc = BREP_ERR_DEGENERATE; break; }
            br_copy(&nl[li].cu, &src->cu);
            if (mirror_v_input) prof_br_neg(&nl[li].cv, &src->cv);
            else br_copy(&nl[li].cv, &src->cv);
            br_copy(&nl[li].radius, &src->radius);

            br_sub(&lo_c, &nl[li].cu, &nl[li].radius);
            br_add(&hi_c, &nl[li].cu, &nl[li].radius);
            br_sub(&t1, &nl[li].cv, &nl[li].radius);
            br_add(&t2, &nl[li].cv, &nl[li].radius);
            prof_bbox2_expand(&have_box, umin_out, umax_out, vmin_out, vmax_out, &lo_c, &t1);
            prof_bbox2_expand(&have_box, umin_out, umax_out, vmin_out, vmax_out, &hi_c, &t2);
        } else if (src->kind == BREP_PROF_LOOP_SEGMENTS) {
            if (src->n_segs == 0u || !src->segs) { rc = BREP_ERR_DEGENERATE; break; }
            u32 ns = src->n_segs;
            nl[li].n_segs = ns;
            nl[li].segs = (BrepProfSeg2D *)prof_xcalloc(ns, sizeof(BrepProfSeg2D));
            nl[li].arc_r2 = (BrepBigRat *)prof_xcalloc(ns, sizeof(BrepBigRat));
            for (u32 k = 0; k < ns; k++) {
                brep_prof_seg_init(&nl[li].segs[k]);
                br_init(&nl[li].arc_r2[k]);
            }

            /* Copy segments (applying mirror_v_input if requested) */
            for (u32 k = 0; k < ns && rc == BREP_OK; k++) {
                const BrepProfSeg2D *ss = &src->segs[k];
                BrepProfSeg2D *ds = &nl[li].segs[k];
                if (ss->kind != BREP_PROF_SEG_LINE && ss->kind != BREP_PROF_SEG_ARC) {
                    rc = BREP_ERR_UNSUPPORTED;
                    break;
                }
                ds->kind = ss->kind;
                ds->face_entity = ss->face_entity;
                br_copy(&ds->u0, &ss->u0);
                br_copy(&ds->u1, &ss->u1);
                br_copy(&ds->cu, &ss->cu);
                if (mirror_v_input) {
                    prof_br_neg(&ds->v0, &ss->v0);
                    prof_br_neg(&ds->v1, &ss->v1);
                    prof_br_neg(&ds->cv, &ss->cv);
                    ds->ccw = !ss->ccw;
                } else {
                    br_copy(&ds->v0, &ss->v0);
                    br_copy(&ds->v1, &ss->v1);
                    br_copy(&ds->cv, &ss->cv);
                    ds->ccw = ss->ccw;
                }
            }
            if (rc != BREP_OK) break;

            /* Verify exact closure & segment validity */
            for (u32 k = 0; k < ns && rc == BREP_OK; k++) {
                const BrepProfSeg2D *s0 = &nl[li].segs[k];
                const BrepProfSeg2D *s1 = &nl[li].segs[(k + 1u) % ns];
                if (br_cmp(&s0->u1, &s1->u0) != 0 || br_cmp(&s0->v1, &s1->v0) != 0) {
                    rc = BREP_ERR_DEGENERATE;
                    break;
                }
                prof_bbox2_expand(&have_box, umin_out, umax_out, vmin_out, vmax_out, &s0->u0, &s0->v0);
                if (s0->kind == BREP_PROF_SEG_LINE) {
                    if (br_cmp(&s0->u0, &s0->u1) == 0 && br_cmp(&s0->v0, &s0->v1) == 0) {
                        rc = BREP_ERR_DEGENERATE;
                        break;
                    }
                } else {
                    has_curved = true;
                    if (br_cmp(&s0->u0, &s0->u1) == 0 && br_cmp(&s0->v0, &s0->v1) == 0) {
                        rc = BREP_ERR_DEGENERATE;
                        break;
                    }
                    br_sub(&dx0, &s0->u0, &s0->cu); br_sub(&dy0, &s0->v0, &s0->cv);
                    br_sub(&dx1, &s0->u1, &s0->cu); br_sub(&dy1, &s0->v1, &s0->cv);
                    br_mul(&t1, &dx0, &dx0); br_mul(&t2, &dy0, &dy0); br_add(&r0sq, &t1, &t2);
                    br_mul(&t1, &dx1, &dx1); br_mul(&t2, &dy1, &dy1); br_add(&r1sq, &t1, &t2);
                    if (prof_br_sgn(&r0sq) <= 0 || br_cmp(&r0sq, &r1sq) != 0) {
                        rc = BREP_ERR_DEGENERATE;
                        break;
                    }
                    br_copy(&nl[li].arc_r2[k], &r0sq);

                    /* Join sqrt(r0sq) into minimal BrepNumField */
                    BrepBigRat coeff;
                    u64 sf_d = 1ULL;
                    br_init(&coeff);
                    if (!prof_rat_sqrt_decompose(&r0sq, &coeff, &sf_d) ||
                        !prof_nf_join_quad_d(&nf, sf_d)) {
                        br_clear(&coeff);
                        rc = BREP_ERR_UNSUPPORTED;
                        break;
                    }
                    br_clear(&coeff);

                    /* Include full circle [cu - R_hi, cu + R_hi] x [cv - R_hi, cv + R_hi] in cap UV box
                     * so BOTH circle branches ALWAYS lie inside [0, 1]^2 (invariant ordinal rank!). */
                    if (!prof_rat_sqrt_upper_bound(&r_hi, &r0sq)) {
                        rc = BREP_ERR_DEGENERATE;
                        break;
                    }
                    br_sub(&lo_c, &s0->cu, &r_hi); br_add(&hi_c, &s0->cu, &r_hi);
                    br_sub(&t1, &s0->cv, &r_hi);   br_add(&t2, &s0->cv, &r_hi);
                    prof_bbox2_expand(&have_box, umin_out, umax_out, vmin_out, vmax_out, &lo_c, &t1);
                    prof_bbox2_expand(&have_box, umin_out, umax_out, vmin_out, vmax_out, &hi_c, &t2);
                }
            }
            if (rc != BREP_OK) break;

            /* Enforce CCW outer (is_hole==false), CW inner holes (is_hole==true) */
            i32 asgn = prof_seg_loop_area_sgn(nl[li].segs, ns);
            if (asgn == 0) { rc = BREP_ERR_DEGENERATE; break; }
            bool need_rev = (!nl[li].is_hole && asgn < 0) || (nl[li].is_hole && asgn > 0);
            if (need_rev) {
                BrepProfSeg2D *rev = (BrepProfSeg2D *)prof_xcalloc(ns, sizeof(BrepProfSeg2D));
                BrepBigRat *rev_r2 = (BrepBigRat *)prof_xcalloc(ns, sizeof(BrepBigRat));
                for (u32 k = 0; k < ns; k++) {
                    u32 j = ns - 1u - k;
                    brep_prof_seg_init(&rev[k]);
                    br_init(&rev_r2[k]);
                    const BrepProfSeg2D *s = &nl[li].segs[j];
                    rev[k].kind = s->kind;
                    rev[k].face_entity = s->face_entity;
                    br_copy(&rev[k].u0, &s->u1); br_copy(&rev[k].v0, &s->v1);
                    br_copy(&rev[k].u1, &s->u0); br_copy(&rev[k].v1, &s->v0);
                    br_copy(&rev[k].cu, &s->cu); br_copy(&rev[k].cv, &s->cv);
                    rev[k].ccw = !s->ccw;
                    br_copy(&rev_r2[k], &nl[li].arc_r2[j]);
                }
                for (u32 k = 0; k < ns; k++) {
                    brep_prof_seg_clear(&nl[li].segs[k]);
                    br_clear(&nl[li].arc_r2[k]);
                }
                free(nl[li].segs); free(nl[li].arc_r2);
                nl[li].segs = rev;
                nl[li].arc_r2 = rev_r2;
            }
        } else {
            rc = BREP_ERR_UNSUPPORTED;
            break;
        }
    }

    br_clear(&dx0); br_clear(&dy0); br_clear(&dx1); br_clear(&dy1);
    br_clear(&r0sq); br_clear(&r1sq); br_clear(&t1); br_clear(&t2);
    br_clear(&r_hi); br_clear(&lo_c); br_clear(&hi_c);

    if (rc != BREP_OK || !have_box) {
        prof_norm_loops_free(nl, n_loops);
        nf_clear_field(&nf);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }

    /* Verify non-degenerate 2D bounding box */
    BrepBigRat du_chk, dv_chk;
    br_init(&du_chk); br_init(&dv_chk);
    br_sub(&du_chk, umax_out, umin_out);
    br_sub(&dv_chk, vmax_out, vmin_out);
    bool box_ok = (prof_br_sgn(&du_chk) > 0 && prof_br_sgn(&dv_chk) > 0);
    br_clear(&du_chk); br_clear(&dv_chk);
    if (!box_ok) {
        prof_norm_loops_free(nl, n_loops);
        nf_clear_field(&nf);
        return BREP_ERR_DEGENERATE;
    }

    *nl_out = nl;
    nf_copy_field(nf_out, &nf);
    nf_clear_field(&nf);
    if (has_curved_out) *has_curved_out = has_curved;
    return BREP_OK;
}

#include "brep_profile_prod_live.inc"

/* Map exact 2D point (u_nf, v_nf) in nf into normalized planar cap UV [0, 1]^2! */
static void prof_map_2d_to_cap_uv(BrepNfElem *uc_out, BrepNfElem *vc_out,
                                  const BrepNumField *nf,
                                  const BrepNfElem *u_nf, const BrepNfElem *v_nf,
                                  const BrepNfElem *umin_n, const BrepNfElem *vmin_n,
                                  const BrepNfElem *vmax_n, const BrepNfElem *du_n,
                                  const BrepNfElem *dv_n, bool flip_v) {
    BrepNfElem tmp;
    nfe_init(&tmp, nf->deg);
    nfe_sub(&tmp, nf, u_nf, umin_n);
    nfe_div(uc_out, nf, &tmp, du_n);
    if (flip_v) nfe_sub(&tmp, nf, vmax_n, v_nf);
    else        nfe_sub(&tmp, nf, v_nf, vmin_n);
    nfe_div(vc_out, nf, &tmp, dv_n);
    nfe_clear(&tmp);
}

/* Populate ALL outer + hole UV loops & exact rational interior witness on a planar cap BrepFace! */
static bool prof_populate_planar_cap(const BrepNumField *nf, BrepFace *f,
                                     const ProfNormLoop *nl, u32 n_loops,
                                     const BrepBigRat *umin, const BrepBigRat *vmin,
                                     const BrepBigRat *vmax, const BrepBigRat *du,
                                     const BrepBigRat *dv, bool flip_v) {
    u32 d = nf->deg;
    BrepNfElem umin_n, vmin_n, vmax_n, du_n, dv_n;
    nfe_init(&umin_n, d); nfe_init(&vmin_n, d); nfe_init(&vmax_n, d);
    nfe_init(&du_n, d);   nfe_init(&dv_n, d);
    nfe_set_rat(&umin_n, d, umin);
    nfe_set_rat(&vmin_n, d, vmin);
    nfe_set_rat(&vmax_n, d, vmax);
    nfe_set_rat(&du_n, d, du);
    nfe_set_rat(&dv_n, d, dv);

    bool ok = true;
    BrepBigRat t1, cu_c, cv_c, r_sq;
    br_init(&t1); br_init(&cu_c); br_init(&cv_c); br_init(&r_sq);

    BrepNfElem u0n, v0n, u1n, v1n, cun, cvn, rn, dx0, dy0, dx1, dy1;
    BrepNfElem p0u, p0v, p1u, p1v, uc0, vc0, uc1, vc1;
    nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
    nfe_init(&cun, d); nfe_init(&cvn, d); nfe_init(&rn, d);
    nfe_init(&dx0, d); nfe_init(&dy0, d); nfe_init(&dx1, d); nfe_init(&dy1, d);
    nfe_init(&p0u, d); nfe_init(&p0v, d); nfe_init(&p1u, d); nfe_init(&p1v, d);
    nfe_init(&uc0, d); nfe_init(&vc0, d); nfe_init(&uc1, d); nfe_init(&vc1, d);

    ProfSubArc subs[5];
    for (int s = 0; s < 5; s++) {
        nfe_init(&subs[s].u_start, d);
        nfe_init(&subs[s].u_end, d);
    }

    for (u32 li = 0; li < n_loops && ok; li++) {
        const ProfNormLoop *lp_in = &nl[li];
        BrepUvLoop *dl = prof_face_push_loop(f, lp_in->is_hole);

        if (lp_in->kind == BREP_PROF_LOOP_CIRCLE) {
            br_sub(&t1, &lp_in->cu, umin); br_div(&cu_c, &t1, du);
            if (flip_v) { br_sub(&t1, vmax, &lp_in->cv); br_div(&cv_c, &t1, dv); }
            else        { br_sub(&t1, &lp_in->cv, vmin); br_div(&cv_c, &t1, dv); }
            br_mul(&r_sq, &lp_in->radius, &lp_in->radius);

            BrepPoly2 circ;
            prof_build_cap_circle_poly2(&circ, nf, &cu_c, &cv_c, du, dv, &r_sq);

            nfe_set_rat(&cun, d, &lp_in->cu);
            nfe_set_rat(&cvn, d, &lp_in->cv);
            nfe_set_rat(&rn, d, &lp_in->radius);
            BrepNfElem zero, one;
            nfe_init(&zero, d); nfe_init(&one, d);
            nfe_set_i64(&zero, d, 0, 1); nfe_set_i64(&one, d, 1, 1);

            /* Normalized circle loop: outer is CCW in (u,v), hole is CW in (u,v).
             * Flipping v reverses 2D orientation -> reverse traversal direction! */
            bool traverse_ccw = (!lp_in->is_hole) ^ flip_v;
            static const int q_ccw[4] = { 0, 1, 2, 3 };
            static const int q_cw[4]  = { 3, 2, 1, 0 };
            const int *qord = traverse_ccw ? q_ccw : q_cw;

            for (int step = 0; step < 4 && ok; step++) {
                int q = qord[step];
                const BrepNfElem *us = traverse_ccw ? &zero : &one;
                const BrepNfElem *ue = traverse_ccw ? &one  : &zero;
                prof_circle_quad_pt(&p0u, &p0v, nf, &cun, &cvn, &rn, q, us);
                prof_circle_quad_pt(&p1u, &p1v, nf, &cun, &cvn, &rn, q, ue);
                prof_map_2d_to_cap_uv(&uc0, &vc0, nf, &p0u, &p0v, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                prof_map_2d_to_cap_uv(&uc1, &vc1, nf, &p1u, &p1v, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                bool upper = flip_v ? (q == 2 || q == 3) : (q == 0 || q == 1);
                ok = prof_push_cap_arc_seg(nf, dl, &uc0, &vc0, &uc1, &vc1, &circ, &cv_c, upper);
            }
            nfe_clear(&zero); nfe_clear(&one);
            prof_p2_clear(&circ);
        } else {
            u32 ns = lp_in->n_segs;
            for (u32 step = 0; step < ns && ok; step++) {
                u32 idx = flip_v ? (ns - 1u - step) : step;
                const BrepProfSeg2D *seg = &lp_in->segs[idx];
                const BrepBigRat *su0 = flip_v ? &seg->u1 : &seg->u0;
                const BrepBigRat *sv0 = flip_v ? &seg->v1 : &seg->v0;
                const BrepBigRat *su1 = flip_v ? &seg->u0 : &seg->u1;
                const BrepBigRat *sv1 = flip_v ? &seg->v0 : &seg->v1;
                bool seg_ccw = flip_v ? !seg->ccw : seg->ccw;

                if (seg->kind == BREP_PROF_SEG_LINE) {
                    nfe_set_rat(&u0n, d, su0); nfe_set_rat(&v0n, d, sv0);
                    nfe_set_rat(&u1n, d, su1); nfe_set_rat(&v1n, d, sv1);
                    prof_map_2d_to_cap_uv(&uc0, &vc0, nf, &u0n, &v0n, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                    prof_map_2d_to_cap_uv(&uc1, &vc1, nf, &u1n, &v1n, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                    BrepUvSeg *e = prof_uvloop_push(dl, d);
                    e->kind = BREP_UV_SEG_LINE;
                    prof_ra_set_nf(&e->u0, &uc0); prof_ra_set_nf(&e->v0, &vc0);
                    prof_ra_set_nf(&e->u1, &uc1); prof_ra_set_nf(&e->v1, &vc1);
                } else {
                    br_sub(&t1, &seg->cu, umin); br_div(&cu_c, &t1, du);
                    if (flip_v) { br_sub(&t1, vmax, &seg->cv); br_div(&cv_c, &t1, dv); }
                    else        { br_sub(&t1, &seg->cv, vmin); br_div(&cv_c, &t1, dv); }

                    BrepPoly2 circ;
                    prof_build_cap_circle_poly2(&circ, nf, &cu_c, &cv_c, du, dv, &lp_in->arc_r2[idx]);

                    nfe_set_rat(&cun, d, &seg->cu); nfe_set_rat(&cvn, d, &seg->cv);
                    nfe_set_rat(&u0n, d, su0);      nfe_set_rat(&v0n, d, sv0);
                    nfe_set_rat(&u1n, d, su1);      nfe_set_rat(&v1n, d, sv1);
                    nfe_sub(&dx0, nf, &u0n, &cun);  nfe_sub(&dy0, nf, &v0n, &cvn);
                    nfe_sub(&dx1, nf, &u1n, &cun);  nfe_sub(&dy1, nf, &v1n, &cvn);

                    if (!prof_nfe_set_sqrt_rat(&rn, nf, &lp_in->arc_r2[idx])) {
                        prof_p2_clear(&circ);
                        ok = false;
                        break;
                    }
                    u32 n_sub = prof_split_arc_quads(subs, nf, &dx0, &dy0, &dx1, &dy1, &rn, seg_ccw);
                    if (n_sub == 0u) {
                        prof_p2_clear(&circ);
                        ok = false;
                        break;
                    }
                    for (u32 k = 0; k < n_sub && ok; k++) {
                        prof_circle_quad_pt(&p0u, &p0v, nf, &cun, &cvn, &rn, subs[k].quad, &subs[k].u_start);
                        prof_circle_quad_pt(&p1u, &p1v, nf, &cun, &cvn, &rn, subs[k].quad, &subs[k].u_end);
                        prof_map_2d_to_cap_uv(&uc0, &vc0, nf, &p0u, &p0v, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                        prof_map_2d_to_cap_uv(&uc1, &vc1, nf, &p1u, &p1v, &umin_n, &vmin_n, &vmax_n, &du_n, &dv_n, flip_v);
                        bool upper = flip_v ? (subs[k].quad == 2 || subs[k].quad == 3)
                                            : (subs[k].quad == 0 || subs[k].quad == 1);
                        ok = prof_push_cap_arc_seg(nf, dl, &uc0, &vc0, &uc1, &vc1, &circ, &cv_c, upper);
                    }
                    prof_p2_clear(&circ);
                }
            }
        }
    }

    if (ok) {
        if (n_loops == 1u && nl[0].kind == BREP_PROF_LOOP_CIRCLE) {
            br_set_i64(&f->wit_u, 1, 2);
            br_set_i64(&f->wit_v, 1, 2);
        } else {
            ok = prof_pick_face_witness_rat(nf, f, &f->wit_u, &f->wit_v);
        }
    }

    for (int s = 0; s < 5; s++) {
        nfe_clear(&subs[s].u_start);
        nfe_clear(&subs[s].u_end);
    }
    nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
    nfe_clear(&cun); nfe_clear(&cvn); nfe_clear(&rn);
    nfe_clear(&dx0); nfe_clear(&dy0); nfe_clear(&dx1); nfe_clear(&dy1);
    nfe_clear(&p0u); nfe_clear(&p0v); nfe_clear(&p1u); nfe_clear(&p1v);
    nfe_clear(&uc0); nfe_clear(&vc0); nfe_clear(&uc1); nfe_clear(&vc1);
    br_clear(&t1); br_clear(&cu_c); br_clear(&cv_c); br_clear(&r_sq);
    nfe_clear(&umin_n); nfe_clear(&vmin_n); nfe_clear(&vmax_n);
    nfe_clear(&du_n); nfe_clear(&dv_n);
    return ok;
}

/* ============================================================================
 * Public Exact Mixed Line + Circular-Arc 3D Extrusion
 * ============================================================================ */

u64 brep_make_extrude_profile_rat(BrepShell *sh,
                                  const BrepBigRat origin[3],
                                  const BrepBigRat u_vec[3],
                                  const BrepBigRat v_vec[3],
                                  const BrepBigRat normal[3],
                                  const BrepBigRat tbot[3],
                                  const BrepBigRat ttop[3],
                                  const BrepProfLoop2D *loops,
                                  u32 n_loops,
                                  u64 bot_face_entity,
                                  u64 top_face_entity,
                                  u32 user_color,
                                  u32 user_tag) {
    if (sh) memset(sh, 0, sizeof(*sh));
    if (!sh || !origin || !u_vec || !v_vec || !normal || !tbot || !ttop ||
        !loops || n_loops == 0u || loops[0].is_hole) {
        return BREP_ERR_DEGENERATE;
    }

    BrepBigRat d_ext[3], h_dot, one, zero, n_cross[3], cross_dot;
    for (int c = 0; c < 3; c++) {
        br_init(&d_ext[c]);
        br_init(&n_cross[c]);
        br_sub(&d_ext[c], &ttop[c], &tbot[c]);
    }
    br_init(&h_dot); br_init(&one); br_init(&zero); br_init(&cross_dot);
    br_set_i64(&one, 1, 1); br_set_i64(&zero, 0, 1);

    prof_br_vec3_dot(&h_dot, d_ext, normal);
    prof_br_vec3_cross(n_cross, u_vec, v_vec);
    prof_br_vec3_dot(&cross_dot, n_cross, normal);
    if (prof_br_sgn(&h_dot) <= 0 || prof_br_sgn(&cross_dot) == 0) {
        for (int c = 0; c < 3; c++) { br_clear(&d_ext[c]); br_clear(&n_cross[c]); }
        br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
        return BREP_ERR_DEGENERATE;
    }

    /* If (u_vec x v_vec) . normal < 0, internally flip v_vec -> -v_vec and negate input v coords
     * so (u_use, v_use, normal) is ALWAYS strictly right-handed! */
    bool flip_input_v = (prof_br_sgn(&cross_dot) < 0);
    BrepBigRat v_use[3];
    for (int c = 0; c < 3; c++) {
        br_init(&v_use[c]);
        if (flip_input_v) prof_br_neg(&v_use[c], &v_vec[c]);
        else br_copy(&v_use[c], &v_vec[c]);
    }

    ProfNormLoop *nl = NULL;
    BrepNumField nf;
    BrepBigRat umin, umax, vmin, vmax, du, dv;
    br_init(&umin); br_init(&umax); br_init(&vmin); br_init(&vmax);
    br_init(&du); br_init(&dv);
    bool has_curved = false;

    u64 rc = prof_normalize_loops(loops, n_loops, flip_input_v, &nl, &nf,
                                  &umin, &umax, &vmin, &vmax, &has_curved);
    if (rc != BREP_OK) {
        for (int c = 0; c < 3; c++) { br_clear(&d_ext[c]); br_clear(&n_cross[c]); br_clear(&v_use[c]); }
        br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
        br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax);
        br_clear(&du); br_clear(&dv);
        return rc;
    }

    /* Live Phase 6 P6-2 verified x86-64 extrude producer + watertightness gate */
    rc = prof_live_x64_produce_extrude(nl, n_loops, &h_dot, bot_face_entity, top_face_entity);
    if (rc != BREP_OK) {
        prof_norm_loops_free(nl, n_loops);
        nf_clear_field(&nf);
        for (int c = 0; c < 3; c++) { br_clear(&d_ext[c]); br_clear(&n_cross[c]); br_clear(&v_use[c]); }
        br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
        br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax);
        br_clear(&du); br_clear(&dv);
        return rc;
    }

    /* If any arc or full circle is present, verify exact orthonormal right-handed frame & non-skewed extrude! */
    if (has_curved) {
        BrepBigRat uu, vv, nn, uv, un, vn, chk, prod;
        br_init(&uu); br_init(&vv); br_init(&nn);
        br_init(&uv); br_init(&un); br_init(&vn);
        br_init(&chk); br_init(&prod);
        prof_br_vec3_dot(&uu, u_vec, u_vec);
        prof_br_vec3_dot(&vv, v_use, v_use);
        prof_br_vec3_dot(&nn, normal, normal);
        prof_br_vec3_dot(&uv, u_vec, v_use);
        prof_br_vec3_dot(&un, u_vec, normal);
        prof_br_vec3_dot(&vn, v_use, normal);
        bool ortho_ok = (br_cmp(&uu, &one) == 0 && br_cmp(&vv, &one) == 0 && br_cmp(&nn, &one) == 0 &&
                         br_is_zero(&uv) && br_is_zero(&un) && br_is_zero(&vn));
        if (ortho_ok) {
            for (int c = 0; c < 3; c++) {
                br_mul(&prod, &h_dot, &normal[c]);
                br_sub(&chk, &d_ext[c], &prod);
                if (!br_is_zero(&chk)) { ortho_ok = false; break; }
            }
        }
        br_clear(&uu); br_clear(&vv); br_clear(&nn);
        br_clear(&uv); br_clear(&un); br_clear(&vn);
        br_clear(&chk); br_clear(&prod);
        if (!ortho_ok) {
            prof_norm_loops_free(nl, n_loops);
            nf_clear_field(&nf);
            for (int c = 0; c < 3; c++) { br_clear(&d_ext[c]); br_clear(&n_cross[c]); br_clear(&v_use[c]); }
            br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
            br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax);
            br_clear(&du); br_clear(&dv);
            return BREP_ERR_UNSUPPORTED;
        }
    }

    br_sub(&du, &umax, &umin);
    br_sub(&dv, &vmax, &vmin);

    BrepBigRat n_exact[3];
    for (int c = 0; c < 3; c++) br_init(&n_exact[c]);
    if (has_curved) {
        for (int c = 0; c < 3; c++) br_copy(&n_exact[c], &normal[c]);
    } else {
        prof_br_vec3_cross(n_exact, u_vec, v_use);
        BrepBigRat h_exact;
        br_init(&h_exact);
        prof_br_vec3_dot(&h_exact, d_ext, n_exact);
        bool h_ok = (prof_br_sgn(&h_exact) > 0);
        br_clear(&h_exact);
        if (!h_ok) {
            for (int c = 0; c < 3; c++) {
                br_clear(&n_exact[c]); br_clear(&d_ext[c]); br_clear(&n_cross[c]); br_clear(&v_use[c]);
            }
            prof_norm_loops_free(nl, n_loops);
            nf_clear_field(&nf);
            br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
            br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax);
            br_clear(&du); br_clear(&dv);
            return BREP_ERR_DEGENERATE;
        }
    }

    BrepShell raw;
    brep_shell_init_field(&raw, &nf);
    u32 d = raw.nf.deg;

    BrepBigRat t1;
    br_init(&t1);
    bool build_ok = true;

    /* 1. Bottom cap (cap==0, flip_v=true, normal=-n_exact) & Top cap (cap==1, flip_v=false, normal=+n_exact) */
    for (int cap = 0; cap < 2 && build_ok; cap++) {
        const BrepBigRat *tshift = (cap == 0) ? tbot : ttop;
        const BrepBigRat *v_orig = (cap == 0) ? &vmax : &vmin;
        BrepBigRat cap_o[3], cap_e1[3], cap_e2[3], cap_ax[3];
        for (int c = 0; c < 3; c++) {
            br_init(&cap_o[c]); br_init(&cap_e1[c]); br_init(&cap_e2[c]); br_init(&cap_ax[c]);
            br_add(&cap_o[c], &origin[c], &tshift[c]);
            br_mul(&t1, &umin, &u_vec[c]);  br_add(&cap_o[c], &cap_o[c], &t1);
            br_mul(&t1, v_orig, &v_use[c]); br_add(&cap_o[c], &cap_o[c], &t1);
            br_mul(&cap_e1[c], &du, &u_vec[c]);
            br_mul(&cap_e2[c], &dv, &v_use[c]);
            if (cap == 0) prof_br_neg(&cap_e2[c], &cap_e2[c]);
            br_copy(&cap_ax[c], &n_exact[c]);
            if (cap == 0) prof_br_neg(&cap_ax[c], &cap_ax[c]);
        }

        BrepSurf *s = NULL;
        u32 sid = prof_shell_add_surf(&raw, &s);
        s->kind = BREP_SURF_PLANE;
        s->orient = 1;
        prof_v3_set_rat(&s->origin, d, cap_o);
        prof_v3_set_rat(&s->e1, d, cap_e1);
        prof_v3_set_rat(&s->e2, d, cap_e2);
        prof_v3_set_rat(&s->axis, d, cap_ax);

        for (int c = 0; c < 3; c++) {
            br_clear(&cap_o[c]); br_clear(&cap_e1[c]); br_clear(&cap_e2[c]); br_clear(&cap_ax[c]);
        }

        BrepFace *f = NULL;
        prof_shell_add_face(&raw, &f);
        f->surf_id = sid;
        f->orient = 1;
        f->user_face_entity = (cap == 0) ? bot_face_entity : top_face_entity;
        f->user_color = user_color;
        f->user_tag = user_tag;

        build_ok = prof_populate_planar_cap(&raw.nf, f, nl, n_loops,
                                            &umin, &vmin, &vmax, &du, &dv, (cap == 0));
    }

    /* 2. Side walls (planar walls for LINEs, stereographic quadrant cylinder walls for ARCs & CIRCLEs!) */
    BrepBigRat bq[4][3];
    for (int q = 0; q < 4; q++) {
        for (int c = 0; c < 3; c++) br_init(&bq[q][c]);
    }
    for (int c = 0; c < 3; c++) {
        br_copy(&bq[0][c], &u_vec[c]);
        br_copy(&bq[1][c], &v_use[c]);
        prof_br_neg(&bq[2][c], &u_vec[c]);
        prof_br_neg(&bq[3][c], &v_use[c]);
    }

    BrepNfElem nzero, none;
    nfe_init(&nzero, d); nfe_init(&none, d);
    nfe_set_i64(&nzero, d, 0, 1); nfe_set_i64(&none, d, 1, 1);

    ProfSubArc subs[5];
    for (int k = 0; k < 5; k++) {
        nfe_init(&subs[k].u_start, d);
        nfe_init(&subs[k].u_end, d);
    }

    for (u32 li = 0; li < n_loops && build_ok; li++) {
        const ProfNormLoop *lp_in = &nl[li];
        if (lp_in->kind == BREP_PROF_LOOP_CIRCLE) {
            BrepBigRat cbot[3];
            for (int c = 0; c < 3; c++) {
                br_init(&cbot[c]);
                br_add(&cbot[c], &origin[c], &tbot[c]);
                br_mul(&t1, &lp_in->cu, &u_vec[c]); br_add(&cbot[c], &cbot[c], &t1);
                br_mul(&t1, &lp_in->cv, &v_use[c]); br_add(&cbot[c], &cbot[c], &t1);
            }
            for (int q = 0; q < 4 && build_ok; q++) {
                int qn = (q + 1) & 3;
                BrepSurf *s = NULL;
                u32 sid = prof_shell_add_surf(&raw, &s);
                s->kind = BREP_SURF_CYLINDER;
                s->orient = 1;
                s->quad_idx = q;
                prof_v3_set_rat(&s->origin, d, cbot);
                prof_v3_set_rat(&s->e1, d, bq[q]);
                prof_v3_set_rat(&s->e2, d, bq[qn]);
                prof_v3_set_rat(&s->axis, d, n_exact);
                nfe_set_rat(&s->r_major, d, &lp_in->radius);
                nfe_set_rat(&s->z0, d, &zero);
                nfe_set_rat(&s->z1, d, &h_dot);

                BrepFace *f = NULL;
                prof_shell_add_face(&raw, &f);
                f->surf_id = sid;
                f->orient = lp_in->is_hole ? -1 : 1;
                f->user_face_entity = lp_in->circle_face_entity;
                f->user_color = user_color;
                f->user_tag = user_tag;
                build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid], &nzero, &none, &nzero, &none);
            }
            for (int c = 0; c < 3; c++) br_clear(&cbot[c]);
        } else {
            for (u32 si = 0; si < lp_in->n_segs && build_ok; si++) {
                const BrepProfSeg2D *seg = &lp_in->segs[si];
                if (seg->kind == BREP_PROF_SEG_LINE) {
                    BrepBigRat p0[3], p1[3], e1[3], ax[3];
                    for (int c = 0; c < 3; c++) {
                        br_init(&p0[c]); br_init(&p1[c]); br_init(&e1[c]); br_init(&ax[c]);
                        br_add(&p0[c], &origin[c], &tbot[c]);
                        br_mul(&t1, &seg->u0, &u_vec[c]); br_add(&p0[c], &p0[c], &t1);
                        br_mul(&t1, &seg->v0, &v_use[c]); br_add(&p0[c], &p0[c], &t1);

                        br_add(&p1[c], &origin[c], &tbot[c]);
                        br_mul(&t1, &seg->u1, &u_vec[c]); br_add(&p1[c], &p1[c], &t1);
                        br_mul(&t1, &seg->v1, &v_use[c]); br_add(&p1[c], &p1[c], &t1);

                        br_sub(&e1[c], &p1[c], &p0[c]);
                    }
                    prof_br_vec3_cross(ax, e1, d_ext);

                    BrepSurf *s = NULL;
                    u32 sid = prof_shell_add_surf(&raw, &s);
                    s->kind = BREP_SURF_PLANE;
                    s->orient = 1;
                    prof_v3_set_rat(&s->origin, d, p0);
                    prof_v3_set_rat(&s->e1, d, e1);
                    prof_v3_set_rat(&s->e2, d, d_ext);
                    prof_v3_set_rat(&s->axis, d, ax);

                    BrepFace *f = NULL;
                    prof_shell_add_face(&raw, &f);
                    f->surf_id = sid;
                    f->orient = 1;
                    f->user_face_entity = seg->face_entity;
                    f->user_color = user_color;
                    f->user_tag = user_tag;
                    build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid], &nzero, &none, &nzero, &none);

                    for (int c = 0; c < 3; c++) {
                        br_clear(&p0[c]); br_clear(&p1[c]); br_clear(&e1[c]); br_clear(&ax[c]);
                    }
                } else {
                    /* BREP_PROF_SEG_ARC: split into quadrant sub-arcs; each becomes a trimmed cylinder wall! */
                    BrepBigRat cbot[3];
                    for (int c = 0; c < 3; c++) {
                        br_init(&cbot[c]);
                        br_add(&cbot[c], &origin[c], &tbot[c]);
                        br_mul(&t1, &seg->cu, &u_vec[c]); br_add(&cbot[c], &cbot[c], &t1);
                        br_mul(&t1, &seg->cv, &v_use[c]); br_add(&cbot[c], &cbot[c], &t1);
                    }
                    BrepNfElem rn, dx0, dy0, dx1, dy1, u0n, v0n, u1n, v1n, cun, cvn;
                    nfe_init(&rn, d); nfe_init(&dx0, d); nfe_init(&dy0, d);
                    nfe_init(&dx1, d); nfe_init(&dy1, d);
                    nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
                    nfe_init(&cun, d); nfe_init(&cvn, d);

                    nfe_set_rat(&u0n, d, &seg->u0); nfe_set_rat(&v0n, d, &seg->v0);
                    nfe_set_rat(&u1n, d, &seg->u1); nfe_set_rat(&v1n, d, &seg->v1);
                    nfe_set_rat(&cun, d, &seg->cu); nfe_set_rat(&cvn, d, &seg->cv);
                    nfe_sub(&dx0, &raw.nf, &u0n, &cun); nfe_sub(&dy0, &raw.nf, &v0n, &cvn);
                    nfe_sub(&dx1, &raw.nf, &u1n, &cun); nfe_sub(&dy1, &raw.nf, &v1n, &cvn);

                    if (!prof_nfe_set_sqrt_rat(&rn, &raw.nf, &lp_in->arc_r2[si])) {
                        build_ok = false;
                    } else {
                        u32 n_sub = prof_split_arc_quads(subs, &raw.nf, &dx0, &dy0, &dx1, &dy1, &rn, seg->ccw);
                        if (n_sub == 0u) build_ok = false;
                        for (u32 k = 0; k < n_sub && build_ok; k++) {
                            int q = subs[k].quad;
                            int qn = (q + 1) & 3;
                            const BrepNfElem *u_lo = (prof_nfe_cmp(&raw.nf, &subs[k].u_start, &subs[k].u_end) < 0)
                                                   ? &subs[k].u_start : &subs[k].u_end;
                            const BrepNfElem *u_hi = (prof_nfe_cmp(&raw.nf, &subs[k].u_start, &subs[k].u_end) < 0)
                                                   ? &subs[k].u_end : &subs[k].u_start;

                            BrepSurf *s = NULL;
                            u32 sid = prof_shell_add_surf(&raw, &s);
                            s->kind = BREP_SURF_CYLINDER;
                            s->orient = 1;
                            s->quad_idx = q;
                            prof_v3_set_rat(&s->origin, d, cbot);
                            prof_v3_set_rat(&s->e1, d, bq[q]);
                            prof_v3_set_rat(&s->e2, d, bq[qn]);
                            prof_v3_set_rat(&s->axis, d, n_exact);
                            nfe_copy(&s->r_major, &rn);
                            nfe_set_rat(&s->z0, d, &zero);
                            nfe_set_rat(&s->z1, d, &h_dot);

                            BrepFace *f = NULL;
                            prof_shell_add_face(&raw, &f);
                            f->surf_id = sid;
                            /* Solid is on LEFT of normalized loop: CCW arc -> convex (+1), CW arc -> concave (-1)! */
                            f->orient = seg->ccw ? 1 : -1;
                            f->user_face_entity = seg->face_entity;
                            f->user_color = user_color;
                            f->user_tag = user_tag;
                            build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid], u_lo, u_hi, &nzero, &none);
                        }
                    }

                    nfe_clear(&rn); nfe_clear(&dx0); nfe_clear(&dy0);
                    nfe_clear(&dx1); nfe_clear(&dy1);
                    nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
                    nfe_clear(&cun); nfe_clear(&cvn);
                    for (int c = 0; c < 3; c++) br_clear(&cbot[c]);
                }
            }
        }
    }

    for (int k = 0; k < 5; k++) {
        nfe_clear(&subs[k].u_start);
        nfe_clear(&subs[k].u_end);
    }
    nfe_clear(&nzero); nfe_clear(&none);
    for (int q = 0; q < 4; q++) {
        for (int c = 0; c < 3; c++) br_clear(&bq[q][c]);
    }
    br_clear(&t1);
    prof_norm_loops_free(nl, n_loops);
    nf_clear_field(&nf);
    for (int c = 0; c < 3; c++) {
        br_clear(&d_ext[c]); br_clear(&n_cross[c]); br_clear(&v_use[c]); br_clear(&n_exact[c]);
    }
    br_clear(&h_dot); br_clear(&one); br_clear(&zero); br_clear(&cross_dot);
    br_clear(&umin); br_clear(&umax); br_clear(&vmin); br_clear(&vmax);
    br_clear(&du); br_clear(&dv);

    if (!build_ok) {
        brep_shell_free(&raw);
        return BREP_ERR_DEGENERATE;
    }
    return prof_certify_raw_shell(sh, &raw, NULL, NULL);
}
