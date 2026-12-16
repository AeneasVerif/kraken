/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Exact General Polygon + Arc `GroupLathe` (360 deg) & `GroupRevolve` (Partial Angle)
 * (included by brep_profiles.c).
 */

/* ============================================================================
 * Public Revolve Angle Helpers
 * ============================================================================ */

void brep_revolve_angle_init(BrepRevolveAngle *ang) {
    memset(ang, 0, sizeof(*ang));
    ang->kind = BREP_REVOLVE_FULL_360;
    ang->deg_mul_15 = 24;
    ang->q_quads = 0u;
    br_init(&ang->t_rem);
    br_set_i64(&ang->t_rem, 0, 1);
}

void brep_revolve_angle_clear(BrepRevolveAngle *ang) {
    br_clear(&ang->t_rem);
}

bool brep_revolve_angle_from_deg(BrepRevolveAngle *ang, double deg,
                                 i64 max_den, double tol) {
    if (!ang || !isfinite(deg) || deg <= 1e-12) return false;
    if (deg >= 360.0 - 1e-9) {
        ang->kind = BREP_REVOLVE_FULL_360;
        ang->deg_mul_15 = 24;
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }
    double deg_tol = (tol > 0.0) ? tol : 1e-9;
    double k_f = floor(deg / 15.0 + 0.5);
    i32 k = (i32)k_f;
    if (k >= 1 && k <= 23 && fabs(deg - 15.0 * (double)k) <= deg_tol) {
        ang->kind = BREP_REVOLVE_DEG_MUL_15;
        ang->deg_mul_15 = k;
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }

    u32 q = (u32)(deg / 90.0);
    if (q > 3u) q = 3u;
    double rem_deg = deg - 90.0 * (double)q;
    if (rem_deg < 1e-12) {
        if (q == 0u) return false;
        ang->kind = BREP_REVOLVE_DEG_MUL_15;
        ang->deg_mul_15 = (i32)(q * 6u);
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }

    const double pi = 3.14159265358979323846;
    double t_f = tan(0.5 * rem_deg * pi / 180.0);
    i64 md = (max_den > 0) ? max_den : 1000000LL;
    double snap_tol = (tol > 0.0) ? tol : 1e-9;
    br_snap_from_double(&ang->t_rem, t_f, md, snap_tol);

    BrepBigRat zero, one;
    br_init(&zero); br_init(&one);
    br_set_i64(&zero, 0, 1); br_set_i64(&one, 1, 1);
    if (br_cmp(&ang->t_rem, &zero) < 0) br_set_i64(&ang->t_rem, 0, 1);
    if (br_cmp(&ang->t_rem, &one) >= 0) {
        q++;
        br_set_i64(&ang->t_rem, 0, 1);
    }
    br_clear(&zero); br_clear(&one);

    if (q >= 4u) {
        ang->kind = BREP_REVOLVE_FULL_360;
        ang->deg_mul_15 = 24;
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }
    if (q == 0u && br_is_zero(&ang->t_rem)) return false;

    ang->kind = BREP_REVOLVE_CAYLEY_Q;
    ang->deg_mul_15 = 0;
    ang->q_quads = q;
    return true;
}

bool brep_revolve_angle_cayley_from_deg(BrepRevolveAngle *ang, double deg,
                                        i64 max_den, double tol) {
    if (!ang || !isfinite(deg) || deg <= 1e-12) return false;
    if (deg >= 360.0 - 1e-9) {
        ang->kind = BREP_REVOLVE_FULL_360;
        ang->deg_mul_15 = 24;
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }
    u32 q = (u32)(deg / 90.0);
    if (q > 3u) q = 3u;
    double rem_deg = deg - 90.0 * (double)q;
    if (rem_deg < 1e-12) {
        if (q == 0u) return false;
        ang->kind = BREP_REVOLVE_CAYLEY_Q;
        ang->deg_mul_15 = 0;
        ang->q_quads = q;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }
    const double pi = 3.14159265358979323846;
    double t_f = tan(0.5 * rem_deg * pi / 180.0);
    i64 md = (max_den > 0 && max_den < 16384LL) ? max_den : 16384LL;
    double snap_tol = (tol > 0.0) ? tol : 1e-9;
    br_snap_from_double(&ang->t_rem, t_f, md, snap_tol);

    BrepBigRat zero, one;
    br_init(&zero); br_init(&one);
    br_set_i64(&zero, 0, 1); br_set_i64(&one, 1, 1);
    if (br_cmp(&ang->t_rem, &zero) < 0) br_set_i64(&ang->t_rem, 0, 1);
    if (br_cmp(&ang->t_rem, &one) >= 0) {
        q++;
        br_set_i64(&ang->t_rem, 0, 1);
    }
    br_clear(&zero); br_clear(&one);

    if (q >= 4u) {
        ang->kind = BREP_REVOLVE_FULL_360;
        ang->deg_mul_15 = 24;
        ang->q_quads = 0u;
        br_set_i64(&ang->t_rem, 0, 1);
        return true;
    }
    if (q == 0u && br_is_zero(&ang->t_rem)) return false;
    ang->kind = BREP_REVOLVE_CAYLEY_Q;
    ang->deg_mul_15 = 0;
    ang->q_quads = q;
    return true;
}

/* ============================================================================
 * Internal Sweep Quadrants & Horizontal Disk / Annulus / Sector Builder
 * ============================================================================ */

typedef struct {
    int        quad; /* CCW XY quadrant 0..3 */
    BrepNfElem u_lo; /* 0 */
    BrepNfElem u_hi; /* 1 or u_end in (0, 1) */
} ProfSweepQuad;

/* Map XY point (x, y) in nf into horizontal plane cap UV [0,1]^2 for square [-r_hi, r_hi]^2! */
static void prof_map_xy_to_horiz_uv(BrepNfElem *uc, BrepNfElem *vc,
                                    const BrepNumField *nf,
                                    const BrepNfElem *x, const BrepNfElem *y,
                                    const BrepNfElem *r_hi, const BrepNfElem *two_r_hi,
                                    bool flip_y) {
    BrepNfElem tmp;
    nfe_init(&tmp, nf->deg);
    nfe_add(&tmp, nf, x, r_hi);
    nfe_div(uc, nf, &tmp, two_r_hi);
    if (flip_y) nfe_sub(&tmp, nf, r_hi, y);
    else        nfe_add(&tmp, nf, y, r_hi);
    nfe_div(vc, nf, &tmp, two_r_hi);
    nfe_clear(&tmp);
}

/* Add exact horizontal planar disk, annulus, circular sector, or annular sector at z = z_val! */
static bool prof_revolve_add_horiz_face(BrepShell *raw,
                                        const BrepBigRat *z_val,
                                        const BrepBigRat *r_lo, const BrepBigRat *r_hi,
                                        i32 nz, bool full_360,
                                        const ProfSweepQuad *sweep, u32 n_sweep,
                                        const BrepNfElem *cos_phi, const BrepNfElem *sin_phi,
                                        u64 face_entity, u32 user_color, u32 user_tag) {
    const BrepNumField *nf = &raw->nf;
    u32 d = nf->deg;
    bool flip_y = (nz < 0);
    bool has_inner = (prof_br_sgn(r_lo) > 0);

    BrepBigRat two, two_r_hi, neg_r_hi, zero, half, r_hi_sq, r_lo_sq;
    br_init(&two); br_init(&two_r_hi); br_init(&neg_r_hi);
    br_init(&zero); br_init(&half); br_init(&r_hi_sq); br_init(&r_lo_sq);
    br_set_i64(&two, 2, 1); br_set_i64(&zero, 0, 1); br_set_i64(&half, 1, 2);
    br_mul(&two_r_hi, &two, r_hi);
    prof_br_neg(&neg_r_hi, r_hi);
    br_mul(&r_hi_sq, r_hi, r_hi);
    br_mul(&r_lo_sq, r_lo, r_lo);

    BrepSurf *s = NULL;
    u32 sid = prof_shell_add_surf(raw, &s);
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    nfe_set_rat(&s->origin.x, d, &neg_r_hi);
    nfe_set_rat(&s->origin.y, d, flip_y ? r_hi : &neg_r_hi);
    nfe_set_rat(&s->origin.z, d, z_val);
    nfe_set_rat(&s->e1.x, d, &two_r_hi);
    if (flip_y) {
        BrepBigRat neg_2r; br_init(&neg_2r);
        prof_br_neg(&neg_2r, &two_r_hi);
        nfe_set_rat(&s->e2.y, d, &neg_2r);
        br_clear(&neg_2r);
    } else {
        nfe_set_rat(&s->e2.y, d, &two_r_hi);
    }
    nfe_set_i64(&s->axis.z, d, flip_y ? -1 : 1, 1);

    BrepFace *f = NULL;
    prof_shell_add_face(raw, &f);
    f->surf_id = sid;
    f->orient = 1;
    f->user_face_entity = face_entity;
    f->user_color = user_color;
    f->user_tag = user_tag;

    BrepPoly2 circ_hi, circ_lo;
    prof_build_cap_circle_poly2(&circ_hi, nf, &half, &half, &two_r_hi, &two_r_hi, &r_hi_sq);
    prof_p2_init(&circ_lo);
    if (has_inner) {
        prof_build_cap_circle_poly2(&circ_lo, nf, &half, &half, &two_r_hi, &two_r_hi, &r_lo_sq);
    }

    BrepNfElem nzero, r_hi_n, r_lo_n, two_r_hi_n, x0, y0, x1, y1, uc0, vc0, uc1, vc1;
    nfe_init(&nzero, d); nfe_init(&r_hi_n, d); nfe_init(&r_lo_n, d); nfe_init(&two_r_hi_n, d);
    nfe_init(&x0, d); nfe_init(&y0, d); nfe_init(&x1, d); nfe_init(&y1, d);
    nfe_init(&uc0, d); nfe_init(&vc0, d); nfe_init(&uc1, d); nfe_init(&vc1, d);
    nfe_set_i64(&nzero, d, 0, 1);
    nfe_set_rat(&r_hi_n, d, r_hi);
    nfe_set_rat(&r_lo_n, d, r_lo);
    nfe_set_rat(&two_r_hi_n, d, &two_r_hi);

    bool ok = true;

    if (full_360) {
        /* Outer CCW circle at r_hi */
        BrepUvLoop *outer = prof_face_push_loop(f, false);
        BrepNfElem one; nfe_init(&one, d); nfe_set_i64(&one, d, 1, 1);
        static const int q_ccw[4] = { 0, 1, 2, 3 };
        static const int q_cw[4]  = { 3, 2, 1, 0 };
        const int *qord = flip_y ? q_cw : q_ccw;
        for (int step = 0; step < 4 && ok; step++) {
            int q = qord[step];
            const BrepNfElem *us = flip_y ? &one   : &nzero;
            const BrepNfElem *ue = flip_y ? &nzero : &one;
            prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_hi_n, q, us);
            prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_hi_n, q, ue);
            prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, flip_y);
            prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, flip_y);
            bool upper = flip_y ? (q == 2 || q == 3) : (q == 0 || q == 1);
            ok = prof_push_cap_arc_seg(nf, outer, &uc0, &vc0, &uc1, &vc1, &circ_hi, &half, upper);
        }
        if (has_inner && ok) {
            /* Inner CW hole circle at r_lo */
            BrepUvLoop *hole = prof_face_push_loop(f, true);
            const int *hqord = flip_y ? q_ccw : q_cw;
            for (int step = 0; step < 4 && ok; step++) {
                int q = hqord[step];
                const BrepNfElem *us = flip_y ? &nzero : &one;
                const BrepNfElem *ue = flip_y ? &one   : &nzero;
                prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_lo_n, q, us);
                prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_lo_n, q, ue);
                prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, flip_y);
                prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, flip_y);
                bool upper = flip_y ? (q == 2 || q == 3) : (q == 0 || q == 1);
                ok = prof_push_cap_arc_seg(nf, hole, &uc0, &vc0, &uc1, &vc1, &circ_lo, &half, upper);
            }
        }
        nfe_clear(&one);

        if (ok) {
            if (!has_inner) {
                br_set_i64(&f->wit_u, 1, 2);
                br_set_i64(&f->wit_v, 1, 2);
            } else {
                /* Exact rational interior witness along +X ray: u = 1/2 + (r_lo + r_hi)/(4*r_hi), v = 1/2 */
                BrepBigRat num, den, frac, four;
                br_init(&num); br_init(&den); br_init(&frac); br_init(&four);
                br_set_i64(&four, 4, 1);
                br_add(&num, r_lo, r_hi);
                br_mul(&den, &four, r_hi);
                br_div(&frac, &num, &den);
                br_add(&f->wit_u, &half, &frac);
                br_copy(&f->wit_v, &half);
                br_clear(&num); br_clear(&den); br_clear(&frac); br_clear(&four);
            }
        }
    } else {
        /* Partial angle circular sector (r_lo==0) or annular sector (r_lo>0): single CCW loop! */
        BrepUvLoop *outer = prof_face_push_loop(f, false);
        BrepNfElem p0_hi_u, p0_hi_v, p0_lo_u, p0_lo_v;
        BrepNfElem pe_hi_u, pe_hi_v, pe_lo_u, pe_lo_v;
        nfe_init(&p0_hi_u, d); nfe_init(&p0_hi_v, d);
        nfe_init(&p0_lo_u, d); nfe_init(&p0_lo_v, d);
        nfe_init(&pe_hi_u, d); nfe_init(&pe_hi_v, d);
        nfe_init(&pe_lo_u, d); nfe_init(&pe_lo_v, d);

        /* theta = 0 points: (r_hi, 0) and (r_lo, 0) */
        prof_map_xy_to_horiz_uv(&p0_hi_u, &p0_hi_v, nf, &r_hi_n, &nzero, &r_hi_n, &two_r_hi_n, flip_y);
        prof_map_xy_to_horiz_uv(&p0_lo_u, &p0_lo_v, nf, &r_lo_n, &nzero, &r_hi_n, &two_r_hi_n, flip_y);

        /* theta = phi points: r*(cos_phi, sin_phi) */
        nfe_mul(&x0, nf, &r_hi_n, cos_phi); nfe_mul(&y0, nf, &r_hi_n, sin_phi);
        prof_map_xy_to_horiz_uv(&pe_hi_u, &pe_hi_v, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, flip_y);
        nfe_mul(&x1, nf, &r_lo_n, cos_phi); nfe_mul(&y1, nf, &r_lo_n, sin_phi);
        prof_map_xy_to_horiz_uv(&pe_lo_u, &pe_lo_v, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, flip_y);

        if (!flip_y) {
            /* 1. Outer CCW arcs at r_hi (0 -> phi) */
            for (u32 k = 0; k < n_sweep && ok; k++) {
                int q = sweep[k].quad;
                prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_hi_n, q, &sweep[k].u_lo);
                prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_hi_n, q, &sweep[k].u_hi);
                prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, false);
                prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, false);
                ok = prof_push_cap_arc_seg(nf, outer, &uc0, &vc0, &uc1, &vc1, &circ_hi, &half, (q == 0 || q == 1));
            }
            /* 2. Radial line at phi: r_hi -> r_lo */
            if (ok) {
                BrepUvSeg *e = prof_uvloop_push(outer, d);
                e->kind = BREP_UV_SEG_LINE;
                prof_ra_set_nf(&e->u0, &pe_hi_u); prof_ra_set_nf(&e->v0, &pe_hi_v);
                prof_ra_set_nf(&e->u1, &pe_lo_u); prof_ra_set_nf(&e->v1, &pe_lo_v);
            }
            /* 3. Inner CW arcs at r_lo (phi -> 0) if annular */
            if (has_inner && ok) {
                for (u32 k = n_sweep; k > 0u && ok; k--) {
                    u32 idx = k - 1u;
                    int q = sweep[idx].quad;
                    prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_lo_n, q, &sweep[idx].u_hi);
                    prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_lo_n, q, &sweep[idx].u_lo);
                    prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, false);
                    prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, false);
                    ok = prof_push_cap_arc_seg(nf, outer, &uc0, &vc0, &uc1, &vc1, &circ_lo, &half, (q == 0 || q == 1));
                }
            }
            /* 4. Radial line at 0: r_lo -> r_hi */
            if (ok) {
                BrepUvSeg *e = prof_uvloop_push(outer, d);
                e->kind = BREP_UV_SEG_LINE;
                prof_ra_set_nf(&e->u0, &p0_lo_u); prof_ra_set_nf(&e->v0, &p0_lo_v);
                prof_ra_set_nf(&e->u1, &p0_hi_u); prof_ra_set_nf(&e->v1, &p0_hi_v);
            }
        } else {
            /* flip_y == true (nz == -1): reverse XY loop so it is strictly CCW in Y-flipped UV! */
            /* 1. Radial line at 0: r_hi -> r_lo */
            {
                BrepUvSeg *e = prof_uvloop_push(outer, d);
                e->kind = BREP_UV_SEG_LINE;
                prof_ra_set_nf(&e->u0, &p0_hi_u); prof_ra_set_nf(&e->v0, &p0_hi_v);
                prof_ra_set_nf(&e->u1, &p0_lo_u); prof_ra_set_nf(&e->v1, &p0_lo_v);
            }
            /* 2. Inner CCW arcs at r_lo (0 -> phi) if annular */
            if (has_inner && ok) {
                for (u32 k = 0; k < n_sweep && ok; k++) {
                    int q = sweep[k].quad;
                    prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_lo_n, q, &sweep[k].u_lo);
                    prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_lo_n, q, &sweep[k].u_hi);
                    prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, true);
                    prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, true);
                    ok = prof_push_cap_arc_seg(nf, outer, &uc0, &vc0, &uc1, &vc1, &circ_lo, &half, (q == 2 || q == 3));
                }
            }
            /* 3. Radial line at phi: r_lo -> r_hi */
            if (ok) {
                BrepUvSeg *e = prof_uvloop_push(outer, d);
                e->kind = BREP_UV_SEG_LINE;
                prof_ra_set_nf(&e->u0, &pe_lo_u); prof_ra_set_nf(&e->v0, &pe_lo_v);
                prof_ra_set_nf(&e->u1, &pe_hi_u); prof_ra_set_nf(&e->v1, &pe_hi_v);
            }
            /* 4. Outer CW arcs at r_hi (phi -> 0) */
            for (u32 k = n_sweep; k > 0u && ok; k--) {
                u32 idx = k - 1u;
                int q = sweep[idx].quad;
                prof_circle_quad_pt(&x0, &y0, nf, &nzero, &nzero, &r_hi_n, q, &sweep[idx].u_hi);
                prof_circle_quad_pt(&x1, &y1, nf, &nzero, &nzero, &r_hi_n, q, &sweep[idx].u_lo);
                prof_map_xy_to_horiz_uv(&uc0, &vc0, nf, &x0, &y0, &r_hi_n, &two_r_hi_n, true);
                prof_map_xy_to_horiz_uv(&uc1, &vc1, nf, &x1, &y1, &r_hi_n, &two_r_hi_n, true);
                ok = prof_push_cap_arc_seg(nf, outer, &uc0, &vc0, &uc1, &vc1, &circ_hi, &half, (q == 2 || q == 3));
            }
        }

        nfe_clear(&p0_hi_u); nfe_clear(&p0_hi_v); nfe_clear(&p0_lo_u); nfe_clear(&p0_lo_v);
        nfe_clear(&pe_hi_u); nfe_clear(&pe_hi_v); nfe_clear(&pe_lo_u); nfe_clear(&pe_lo_v);

        if (ok) {
            /* Fast analytical mid-angle/mid-radius probe first, then grid+inward fallback */
            double r_mid = 0.5 * (br_to_double(r_lo) + br_to_double(r_hi));
            double r_hi_d = br_to_double(r_hi);
            double u_half = 0.5 * nfe_to_double(nf, &sweep[0].u_hi);
            double c0 = (1.0 - u_half * u_half) / (1.0 + u_half * u_half);
            double s0 = (2.0 * u_half) / (1.0 + u_half * u_half);
            double wu_d = 0.5 + (r_mid / (2.0 * r_hi_d)) * c0;
            double wv_d = flip_y ? (0.5 - (r_mid / (2.0 * r_hi_d)) * s0)
                                 : (0.5 + (r_mid / (2.0 * r_hi_d)) * s0);
            BrepBigRat cu, cv; br_init(&cu); br_init(&cv);
            br_snap_from_double(&cu, wu_d, 4096LL, 1e-6);
            br_snap_from_double(&cv, wv_d, 4096LL, 1e-6);
            if (prof_uv_point_in_face_rat(nf, f, &cu, &cv) == 1) {
                br_copy(&f->wit_u, &cu);
                br_copy(&f->wit_v, &cv);
            } else {
                ok = prof_pick_face_witness_rat(nf, f, &f->wit_u, &f->wit_v);
            }
            br_clear(&cu); br_clear(&cv);
        }
    }

    prof_p2_clear(&circ_hi);
    prof_p2_clear(&circ_lo);
    nfe_clear(&nzero); nfe_clear(&r_hi_n); nfe_clear(&r_lo_n); nfe_clear(&two_r_hi_n);
    nfe_clear(&x0); nfe_clear(&y0); nfe_clear(&x1); nfe_clear(&y1);
    nfe_clear(&uc0); nfe_clear(&vc0); nfe_clear(&uc1); nfe_clear(&vc1);
    br_clear(&two); br_clear(&two_r_hi); br_clear(&neg_r_hi);
    br_clear(&zero); br_clear(&half); br_clear(&r_hi_sq); br_clear(&r_lo_sq);
    return ok;
}

/* ============================================================================
 * Public General Polygon + Arc Lathe (360 deg) & Partial Revolve
 * ============================================================================ */

u64 brep_make_revolve_profile_rat(BrepShell *sh,
                                  const BrepBigRat axis_origin[3],
                                  const BrepBigRat r_vec[3],
                                  const BrepBigRat t_vec[3],
                                  const BrepBigRat axis_vec[3],
                                  const BrepProfLoop2D *loops,
                                  u32 n_loops,
                                  const BrepRevolveAngle *angle,
                                  u64 start_cap_entity,
                                  u64 end_cap_entity,
                                  u32 user_color,
                                  u32 user_tag) {
    if (sh) memset(sh, 0, sizeof(*sh));
    if (!sh || !axis_origin || !r_vec || !t_vec || !axis_vec ||
        !loops || n_loops == 0u || loops[0].is_hole) {
        return BREP_ERR_DEGENERATE;
    }

    /* 1. Validate orthogonal right-handed 3D axis frame (r_vec, t_vec, axis_vec) */
    BrepBigRat rr, tt, aa, rt, ra, ta, rxt[3], rxt_a;
    br_init(&rr); br_init(&tt); br_init(&aa);
    br_init(&rt); br_init(&ra); br_init(&ta); br_init(&rxt_a);
    for (int c = 0; c < 3; c++) br_init(&rxt[c]);

    prof_br_vec3_dot(&rr, r_vec, r_vec);
    prof_br_vec3_dot(&tt, t_vec, t_vec);
    prof_br_vec3_dot(&aa, axis_vec, axis_vec);
    prof_br_vec3_dot(&rt, r_vec, t_vec);
    prof_br_vec3_dot(&ra, r_vec, axis_vec);
    prof_br_vec3_dot(&ta, t_vec, axis_vec);
    prof_br_vec3_cross(rxt, r_vec, t_vec);
    prof_br_vec3_dot(&rxt_a, rxt, axis_vec);

    bool frame_ok = (prof_br_sgn(&rr) > 0 && prof_br_sgn(&tt) > 0 && prof_br_sgn(&aa) > 0 &&
                     br_is_zero(&rt) && br_is_zero(&ra) && br_is_zero(&ta) &&
                     prof_br_sgn(&rxt_a) > 0);
    for (int c = 0; c < 3; c++) br_clear(&rxt[c]);
    br_clear(&rt); br_clear(&ra); br_clear(&ta); br_clear(&rxt_a);
    if (!frame_ok) {
        br_clear(&rr); br_clear(&tt); br_clear(&aa);
        return BREP_ERR_DEGENERATE;
    }

    /* 2. Normalize profile loops in (r, z) half-plane */
    ProfNormLoop *nl = NULL;
    BrepNumField nf;
    BrepBigRat rmin, rmax, zmin, zmax;
    br_init(&rmin); br_init(&rmax); br_init(&zmin); br_init(&zmax);
    bool has_curved = false;

    u64 rc = prof_normalize_loops(loops, n_loops, false, &nl, &nf,
                                  &rmin, &rmax, &zmin, &zmax, &has_curved);
    (void)has_curved;
    if (rc != BREP_OK) {
        br_clear(&rr); br_clear(&tt); br_clear(&aa);
        br_clear(&rmin); br_clear(&rmax); br_clear(&zmin); br_clear(&zmax);
        return rc;
    }

    /* Join normalization square roots of (r_vec, t_vec, axis_vec) into nf if not already unit */
    const BrepBigRat *lens2[3] = { &rr, &tt, &aa };
    for (int i = 0; i < 3 && rc == BREP_OK; i++) {
        BrepBigRat coeff; u64 sf_d = 1ULL;
        br_init(&coeff);
        if (!prof_rat_sqrt_decompose(lens2[i], &coeff, &sf_d) || !prof_nf_join_quad_d(&nf, sf_d)) {
            rc = BREP_ERR_UNSUPPORTED;
        }
        br_clear(&coeff);
    }

    /* 3. Determine revolve angle mode and join required trig field into nf */
    bool full_360 = true;
    i32 deg_mul_15 = 24;
    u32 cayley_q = 0u;
    bool use_cayley = false;
    BrepBigRat cayley_t;
    br_init(&cayley_t);
    br_set_i64(&cayley_t, 0, 1);

    if (rc == BREP_OK && angle != NULL) {
        if (angle->kind == BREP_REVOLVE_FULL_360) {
            full_360 = true;
        } else if (angle->kind == BREP_REVOLVE_DEG_MUL_15) {
            if (angle->deg_mul_15 <= 0) {
                rc = BREP_ERR_DEGENERATE;
            } else if (angle->deg_mul_15 >= 24) {
                full_360 = true;
            } else {
                full_360 = false;
                deg_mul_15 = angle->deg_mul_15;
                i32 rem = deg_mul_15 % 6;
                if (rem == 3) {
                    if (!prof_nf_join_quad_d(&nf, 2ULL)) rc = BREP_ERR_UNSUPPORTED;
                } else if (rem == 2 || rem == 4) {
                    if (!prof_nf_join_quad_d(&nf, 3ULL)) rc = BREP_ERR_UNSUPPORTED;
                } else if (rem == 1 || rem == 5) {
                    if (!prof_nf_join_quad_d(&nf, 2ULL) || !prof_nf_join_quad_d(&nf, 3ULL)) {
                        rc = BREP_ERR_UNSUPPORTED;
                    }
                }
            }
        } else if (angle->kind == BREP_REVOLVE_CAYLEY_Q) {
            BrepBigRat zero, one;
            br_init(&zero); br_init(&one);
            br_set_i64(&zero, 0, 1); br_set_i64(&one, 1, 1);
            if (br_cmp(&angle->t_rem, &zero) < 0 || br_cmp(&angle->t_rem, &one) >= 0) {
                rc = BREP_ERR_DEGENERATE;
            } else if (angle->q_quads >= 4u) {
                full_360 = true;
            } else if (angle->q_quads == 0u && br_is_zero(&angle->t_rem)) {
                rc = BREP_ERR_DEGENERATE;
            } else {
                full_360 = false;
                use_cayley = true;
                cayley_q = angle->q_quads;
                br_copy(&cayley_t, &angle->t_rem);
            }
            br_clear(&zero); br_clear(&one);
        } else {
            rc = BREP_ERR_UNSUPPORTED;
        }
    }

    /* Validate all profile vertices and circle loops stay in r >= 0 half-plane */
    if (rc == BREP_OK && prof_br_sgn(&rmax) <= 0) rc = BREP_ERR_DEGENERATE;
    for (u32 li = 0; li < n_loops && rc == BREP_OK; li++) {
        const ProfNormLoop *lp = &nl[li];
        if (lp->kind == BREP_PROF_LOOP_CIRCLE) {
            BrepBigRat r_in; br_init(&r_in);
            br_sub(&r_in, &lp->cu, &lp->radius);
            if (prof_br_sgn(&lp->cu) <= 0 || prof_br_sgn(&r_in) < 0) rc = BREP_ERR_DEGENERATE;
            br_clear(&r_in);
        } else {
            for (u32 si = 0; si < lp->n_segs && rc == BREP_OK; si++) {
                const BrepProfSeg2D *seg = &lp->segs[si];
                if (prof_br_sgn(&seg->u0) < 0 || prof_br_sgn(&seg->u1) < 0) {
                    rc = BREP_ERR_DEGENERATE;
                    break;
                }
                if (seg->kind == BREP_PROF_SEG_ARC) {
                    i32 scu = prof_br_sgn(&seg->cu);
                    if (scu < 0) {
                        rc = BREP_ERR_UNSUPPORTED;
                        break;
                    }
                    if (scu > 0) {
                        /* Reject spindle-torus arcs (0 < cu < R <=> cu^2 < arc_r2) */
                        BrepBigRat cu2;
                        br_init(&cu2);
                        br_mul(&cu2, &seg->cu, &seg->cu);
                        bool is_spindle = (br_cmp(&cu2, &lp->arc_r2[si]) < 0);
                        br_clear(&cu2);
                        if (is_spindle) {
                            rc = BREP_ERR_UNSUPPORTED;
                            break;
                        }
                    }
                }
            }
        }
    }

    if (rc == BREP_OK) {
        /* Live Phase 6 P6-2 verified x86-64 revolve producer + watertightness gate */
        rc = prof_live_x64_produce_revolve(nl, n_loops, full_360, use_cayley, deg_mul_15,
                                           cayley_q, &cayley_t, start_cap_entity, end_cap_entity);
    }

    if (rc != BREP_OK) {
        br_clear(&cayley_t);
        prof_norm_loops_free(nl, n_loops);
        nf_clear_field(&nf);
        br_clear(&rr); br_clear(&tt); br_clear(&aa);
        br_clear(&rmin); br_clear(&rmax); br_clear(&zmin); br_clear(&zmax);
        return rc;
    }

    /* 4. Build exact local shell around Z axis in raw.nf */
    BrepShell raw;
    brep_shell_init_field(&raw, &nf);
    u32 d = raw.nf.deg;

    BrepNfElem nzero, none, cos_phi, sin_phi;
    nfe_init(&nzero, d); nfe_init(&none, d);
    nfe_init(&cos_phi, d); nfe_init(&sin_phi, d);
    nfe_set_i64(&nzero, d, 0, 1); nfe_set_i64(&none, d, 1, 1);
    nfe_set_i64(&cos_phi, d, 1, 1); nfe_set_i64(&sin_phi, d, 0, 1);

    ProfSweepQuad sweep[4];
    u32 n_sweep = 0u;
    for (int k = 0; k < 4; k++) {
        sweep[k].quad = k;
        nfe_init(&sweep[k].u_lo, d);
        nfe_init(&sweep[k].u_hi, d);
    }

    bool build_ok = true;
    if (full_360) {
        n_sweep = 4u;
        for (int q = 0; q < 4; q++) {
            sweep[q].quad = q;
            nfe_copy(&sweep[q].u_lo, &nzero);
            nfe_copy(&sweep[q].u_hi, &none);
        }
    } else if (!use_cayley) {
        /* Exact multiple of 15 deg! */
        u32 q_full = (u32)(deg_mul_15 / 6);
        i32 rem = deg_mul_15 % 6;
        BrepNfKind tk = BREP_NF_Q;
        if (rem == 3) tk = BREP_NF_SQRT2;
        else if (rem == 2 || rem == 4) tk = BREP_NF_SQRT3;
        else if (rem == 1 || rem == 5) tk = BREP_NF_SQRT2_SQRT3;
        BrepNumField tnf;
        nf_init_field(&tnf, tk);
        BrepNfElem c_tmp, s_tmp, c_rem_t, s_rem_t, c_rem, s_rem, den, u_end;
        nfe_init(&c_tmp, tnf.deg); nfe_init(&s_tmp, tnf.deg);
        nfe_init(&c_rem_t, tnf.deg); nfe_init(&s_rem_t, tnf.deg);
        nfe_init(&c_rem, d); nfe_init(&s_rem, d); nfe_init(&den, d); nfe_init(&u_end, d);

        brep_exact_angle_trig(tk, deg_mul_15, &c_tmp, &s_tmp);
        if (!nfe_embed_field(&cos_phi, &raw.nf, &c_tmp, &tnf) ||
            !nfe_embed_field(&sin_phi, &raw.nf, &s_tmp, &tnf)) {
            build_ok = false;
        }
        for (u32 q = 0; q < q_full; q++) {
            sweep[n_sweep].quad = (int)q;
            nfe_copy(&sweep[n_sweep].u_lo, &nzero);
            nfe_copy(&sweep[n_sweep].u_hi, &none);
            n_sweep++;
        }
        if (rem > 0 && build_ok) {
            brep_exact_angle_trig(tk, rem, &c_rem_t, &s_rem_t);
            if (!nfe_embed_field(&c_rem, &raw.nf, &c_rem_t, &tnf) ||
                !nfe_embed_field(&s_rem, &raw.nf, &s_rem_t, &tnf)) {
                build_ok = false;
            } else {
                nfe_add(&den, &raw.nf, &none, &c_rem);
                nfe_div(&u_end, &raw.nf, &s_rem, &den);
                sweep[n_sweep].quad = (int)q_full;
                nfe_copy(&sweep[n_sweep].u_lo, &nzero);
                nfe_copy(&sweep[n_sweep].u_hi, &u_end);
                n_sweep++;
            }
        }
        nfe_clear(&c_tmp); nfe_clear(&s_tmp); nfe_clear(&c_rem_t); nfe_clear(&s_rem_t);
        nfe_clear(&c_rem); nfe_clear(&s_rem); nfe_clear(&den); nfe_clear(&u_end);
        nf_clear_field(&tnf);
    } else {
        /* Exact Cayley rational angle: q_quads * 90 deg + 2*atan(t_rem) */
        BrepNumField qnf;
        nf_init_field(&qnf, BREP_NF_Q);
        BrepNfElem cr_q, sr_q, cr, sr;
        nfe_init(&cr_q, 1); nfe_init(&sr_q, 1);
        nfe_init(&cr, d); nfe_init(&sr, d);
        brep_cayley_angle_trig(BREP_NF_Q, &cayley_t, &cr_q, &sr_q);
        (void)nfe_embed_field(&cr, &raw.nf, &cr_q, &qnf);
        (void)nfe_embed_field(&sr, &raw.nf, &sr_q, &qnf);
        if (cayley_q == 0u)      { nfe_copy(&cos_phi, &cr); nfe_copy(&sin_phi, &sr); }
        else if (cayley_q == 1u) { nfe_neg(&cos_phi, &sr);  nfe_copy(&sin_phi, &cr); }
        else if (cayley_q == 2u) { nfe_neg(&cos_phi, &cr);  nfe_neg(&sin_phi, &sr);  }
        else                     { nfe_copy(&cos_phi, &sr); nfe_neg(&sin_phi, &cr);  }

        for (u32 q = 0; q < cayley_q; q++) {
            sweep[n_sweep].quad = (int)q;
            nfe_copy(&sweep[n_sweep].u_lo, &nzero);
            nfe_copy(&sweep[n_sweep].u_hi, &none);
            n_sweep++;
        }
        if (!br_is_zero(&cayley_t)) {
            sweep[n_sweep].quad = (int)cayley_q;
            nfe_copy(&sweep[n_sweep].u_lo, &nzero);
            nfe_set_rat(&sweep[n_sweep].u_hi, d, &cayley_t);
            n_sweep++;
        }
        nfe_clear(&cr_q); nfe_clear(&sr_q); nfe_clear(&cr); nfe_clear(&sr);
        nf_clear_field(&qnf);
    }

    /* Standard CCW XY basis b_ccw[0..3] and CW XY basis b_cw[0..3] (for apex_above cones) */
    BrepVec3Nf b_ccw[4], b_cw[4], az_pos, az_neg;
    for (int q = 0; q < 4; q++) { prof_v3_init(&b_ccw[q], d); prof_v3_init(&b_cw[q], d); }
    prof_v3_init(&az_pos, d); prof_v3_init(&az_neg, d);
    nfe_set_i64(&b_ccw[0].x, d,  1, 1); nfe_set_i64(&b_ccw[1].y, d,  1, 1);
    nfe_set_i64(&b_ccw[2].x, d, -1, 1); nfe_set_i64(&b_ccw[3].y, d, -1, 1);
    nfe_set_i64(&b_cw[0].x,  d,  1, 1); nfe_set_i64(&b_cw[1].y,  d, -1, 1);
    nfe_set_i64(&b_cw[2].x,  d, -1, 1); nfe_set_i64(&b_cw[3].y,  d,  1, 1);
    nfe_set_i64(&az_pos.z,   d,  1, 1); nfe_set_i64(&az_neg.z,   d, -1, 1);

    /* 5. If partial angle, emit exact planar Start Cap (theta=0) & End Cap (theta=phi) */
    if (!full_360 && build_ok) {
        BrepBigRat dr_box, dz_box;
        br_init(&dr_box); br_init(&dz_box);
        br_sub(&dr_box, &rmax, &rmin);
        br_sub(&dz_box, &zmax, &zmin);

        /* Start cap: theta = 0, outward normal = -Y = (+X) x (+Z), flip_v = false */
        {
            BrepSurf *s = NULL;
            u32 sid = prof_shell_add_surf(&raw, &s);
            s->kind = BREP_SURF_PLANE;
            s->orient = 1;
            nfe_set_rat(&s->origin.x, d, &rmin);
            nfe_set_rat(&s->origin.z, d, &zmin);
            nfe_set_rat(&s->e1.x, d, &dr_box);
            nfe_set_rat(&s->e2.z, d, &dz_box);
            nfe_set_i64(&s->axis.y, d, -1, 1);

            BrepFace *f = NULL;
            prof_shell_add_face(&raw, &f);
            f->surf_id = sid;
            f->orient = 1;
            f->user_face_entity = start_cap_entity;
            f->user_color = user_color;
            f->user_tag = user_tag;
            build_ok = prof_populate_planar_cap(&raw.nf, f, nl, n_loops,
                                                &rmin, &zmin, &zmax, &dr_box, &dz_box, false);
        }
        /* End cap: theta = phi, outward normal = t_end = (-sin_phi, cos_phi, 0) = r_end x (-Z), flip_v = true */
        if (build_ok) {
            BrepNfElem rmin_n, dr_n, neg_dz_n;
            nfe_init(&rmin_n, d); nfe_init(&dr_n, d); nfe_init(&neg_dz_n, d);
            nfe_set_rat(&rmin_n, d, &rmin);
            nfe_set_rat(&dr_n, d, &dr_box);
            nfe_set_rat(&neg_dz_n, d, &dz_box);
            nfe_neg(&neg_dz_n, &neg_dz_n);

            BrepSurf *s = NULL;
            u32 sid = prof_shell_add_surf(&raw, &s);
            s->kind = BREP_SURF_PLANE;
            s->orient = 1;
            nfe_mul(&s->origin.x, &raw.nf, &rmin_n, &cos_phi);
            nfe_mul(&s->origin.y, &raw.nf, &rmin_n, &sin_phi);
            nfe_set_rat(&s->origin.z, d, &zmax);
            nfe_mul(&s->e1.x, &raw.nf, &dr_n, &cos_phi);
            nfe_mul(&s->e1.y, &raw.nf, &dr_n, &sin_phi);
            nfe_copy(&s->e2.z, &neg_dz_n);
            nfe_neg(&s->axis.x, &sin_phi);
            nfe_copy(&s->axis.y, &cos_phi);

            nfe_clear(&rmin_n); nfe_clear(&dr_n); nfe_clear(&neg_dz_n);

            BrepFace *f = NULL;
            prof_shell_add_face(&raw, &f);
            f->surf_id = sid;
            f->orient = 1;
            f->user_face_entity = end_cap_entity;
            f->user_color = user_color;
            f->user_tag = user_tag;
            build_ok = prof_populate_planar_cap(&raw.nf, f, nl, n_loops,
                                                &rmin, &zmin, &zmax, &dr_box, &dz_box, true);
        }
        br_clear(&dr_box); br_clear(&dz_box);
    }

    /* 6. Revolve every loop segment (or full circle) around +Z across sweep[0..n_sweep-1]! */
    ProfSubArc subs[5];
    for (int k = 0; k < 5; k++) {
        nfe_init(&subs[k].u_start, d);
        nfe_init(&subs[k].u_end, d);
    }

    for (u32 li = 0; li < n_loops && build_ok; li++) {
        const ProfNormLoop *lp = &nl[li];

        if (lp->kind == BREP_PROF_LOOP_CIRCLE) {
            /* Full circle in (r, z) at (cu > 0, cv) with radius -> exact TORUS! */
            i32 tor_orient = lp->is_hole ? -1 : 1;
            for (u32 sw = 0; sw < n_sweep && build_ok; sw++) {
                int qu = sweep[sw].quad;
                for (int qv = 0; qv < 4 && build_ok; qv++) {
                    BrepSurf *s = NULL;
                    u32 sid = prof_shell_add_surf(&raw, &s);
                    s->kind = BREP_SURF_TORUS;
                    s->orient = 1;
                    s->quad_idx = qu;
                    s->minor_quad = qv;
                    nfe_set_rat(&s->origin.z, d, &lp->cv);
                    prof_v3_copy(&s->e1, &b_ccw[qu]);
                    prof_v3_copy(&s->e2, &b_ccw[(qu + 1) & 3]);
                    prof_v3_copy(&s->axis, &az_pos);
                    nfe_set_rat(&s->r_major, d, &lp->cu);
                    nfe_set_rat(&s->r_minor, d, &lp->radius);

                    BrepFace *f = NULL;
                    prof_shell_add_face(&raw, &f);
                    f->surf_id = sid;
                    f->orient = tor_orient;
                    f->user_face_entity = lp->circle_face_entity;
                    f->user_color = user_color;
                    f->user_tag = user_tag;
                    build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid],
                                                       &sweep[sw].u_lo, &sweep[sw].u_hi,
                                                       &nzero, &none);
                }
            }
            continue;
        }

        for (u32 si = 0; si < lp->n_segs && build_ok; si++) {
            const BrepProfSeg2D *seg = &lp->segs[si];

            if (seg->kind == BREP_PROF_SEG_LINE) {
                bool r0_zero = br_is_zero(&seg->u0);
                bool r1_zero = br_is_zero(&seg->u1);
                if (r0_zero && r1_zero) {
                    /* On-axis segment: skipped for 360 deg, already stitched via start/end caps for partial! */
                    continue;
                }
                i32 rcmp = br_cmp(&seg->u0, &seg->u1);
                i32 zcmp = br_cmp(&seg->v0, &seg->v1);

                if (zcmp == 0) {
                    /* Horizontal line -> planar disk / annulus / circular sector / annular sector! */
                    const BrepBigRat *r_lo = (rcmp < 0) ? &seg->u0 : &seg->u1;
                    const BrepBigRat *r_hi = (rcmp < 0) ? &seg->u1 : &seg->u0;
                    i32 nz = (rcmp > 0) ? 1 : -1; /* r1 < r0 => +Z outward, r1 > r0 => -Z outward */
                    build_ok = prof_revolve_add_horiz_face(&raw, &seg->v0, r_lo, r_hi, nz,
                                                           full_360, sweep, n_sweep,
                                                           &cos_phi, &sin_phi,
                                                           seg->face_entity, user_color, user_tag);
                } else if (rcmp == 0) {
                    /* Vertical line (r > 0) -> exact CYLINDER! */
                    const BrepBigRat *z_lo = (zcmp < 0) ? &seg->v0 : &seg->v1;
                    const BrepBigRat *z_hi = (zcmp < 0) ? &seg->v1 : &seg->v0;
                    i32 cyl_orient = (zcmp < 0) ? 1 : -1; /* z1 > z0 => +r outward, z1 < z0 => -r bore */
                    for (u32 sw = 0; sw < n_sweep && build_ok; sw++) {
                        int qu = sweep[sw].quad;
                        BrepSurf *s = NULL;
                        u32 sid = prof_shell_add_surf(&raw, &s);
                        s->kind = BREP_SURF_CYLINDER;
                        s->orient = 1;
                        s->quad_idx = qu;
                        prof_v3_copy(&s->e1, &b_ccw[qu]);
                        prof_v3_copy(&s->e2, &b_ccw[(qu + 1) & 3]);
                        prof_v3_copy(&s->axis, &az_pos);
                        nfe_set_rat(&s->r_major, d, &seg->u0);
                        nfe_set_rat(&s->z0, d, z_lo);
                        nfe_set_rat(&s->z1, d, z_hi);

                        BrepFace *f = NULL;
                        prof_shell_add_face(&raw, &f);
                        f->surf_id = sid;
                        f->orient = cyl_orient;
                        f->user_face_entity = seg->face_entity;
                        f->user_color = user_color;
                        f->user_tag = user_tag;
                        build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid],
                                                           &sweep[sw].u_lo, &sweep[sw].u_hi,
                                                           &nzero, &none);
                    }
                } else {
                    /* Sloped line -> exact CONE or conical frustum! */
                    const BrepBigRat *z_lo = (zcmp < 0) ? &seg->v0 : &seg->v1;
                    const BrepBigRat *z_hi = (zcmp < 0) ? &seg->v1 : &seg->v0;
                    const BrepBigRat *r_lo_z = (zcmp < 0) ? &seg->u0 : &seg->u1;
                    const BrepBigRat *r_hi_z = (zcmp < 0) ? &seg->u1 : &seg->u0;
                    i32 cone_orient = (zcmp < 0) ? 1 : -1; /* z1 > z0 => outward (+1), z1 < z0 => inward (-1) */

                    BrepBigRat H, dr, dr_abs, kslope, sz0, sz1, z_apex;
                    br_init(&H); br_init(&dr); br_init(&dr_abs); br_init(&kslope);
                    br_init(&sz0); br_init(&sz1); br_init(&z_apex);
                    br_sub(&H, z_hi, z_lo);
                    br_sub(&dr, r_hi_z, r_lo_z);
                    bool apex_above = (prof_br_sgn(&dr) < 0); /* narrows upward */
                    prof_br_abs(&dr_abs, &dr);
                    br_div(&kslope, &dr_abs, &H);
                    if (apex_above) {
                        br_div(&sz0, r_hi_z, &kslope);
                        br_div(&sz1, r_lo_z, &kslope);
                        br_add(&z_apex, z_hi, &sz0);
                    } else {
                        br_div(&sz0, r_lo_z, &kslope);
                        br_div(&sz1, r_hi_z, &kslope);
                        br_sub(&z_apex, z_lo, &sz0);
                    }

                    for (u32 sw = 0; sw < n_sweep && build_ok; sw++) {
                        int q_use;
                        BrepNfElem u_lo_use, u_hi_use, num, den;
                        nfe_init(&u_lo_use, d); nfe_init(&u_hi_use, d);
                        nfe_init(&num, d); nfe_init(&den, d);

                        if (!apex_above) {
                            q_use = sweep[sw].quad;
                            nfe_copy(&u_lo_use, &sweep[sw].u_lo);
                            nfe_copy(&u_hi_use, &sweep[sw].u_hi);
                        } else {
                            /* Map CCW quadrant [u_lo, u_hi] -> CW quadrant q_cw = (3 - q_ccw) & 3
                             * with u_cw in [(1 - u_hi)/(1 + u_hi), (1 - u_lo)/(1 + u_lo)]! */
                            q_use = (3 - sweep[sw].quad) & 3;
                            nfe_sub(&num, &raw.nf, &none, &sweep[sw].u_hi);
                            nfe_add(&den, &raw.nf, &none, &sweep[sw].u_hi);
                            nfe_div(&u_lo_use, &raw.nf, &num, &den);
                            nfe_sub(&num, &raw.nf, &none, &sweep[sw].u_lo);
                            nfe_add(&den, &raw.nf, &none, &sweep[sw].u_lo);
                            nfe_div(&u_hi_use, &raw.nf, &num, &den);
                        }

                        BrepSurf *s = NULL;
                        u32 sid = prof_shell_add_surf(&raw, &s);
                        s->kind = BREP_SURF_CONE;
                        s->orient = 1;
                        s->quad_idx = q_use;
                        nfe_set_rat(&s->origin.z, d, &z_apex);
                        if (apex_above) {
                            prof_v3_copy(&s->e1, &b_cw[q_use]);
                            prof_v3_copy(&s->e2, &b_cw[(q_use + 1) & 3]);
                            prof_v3_copy(&s->axis, &az_neg);
                        } else {
                            prof_v3_copy(&s->e1, &b_ccw[q_use]);
                            prof_v3_copy(&s->e2, &b_ccw[(q_use + 1) & 3]);
                            prof_v3_copy(&s->axis, &az_pos);
                        }
                        nfe_set_rat(&s->r_major, d, &kslope);
                        nfe_set_rat(&s->z0, d, &sz0);
                        nfe_set_rat(&s->z1, d, &sz1);

                        BrepFace *f = NULL;
                        prof_shell_add_face(&raw, &f);
                        f->surf_id = sid;
                        f->orient = cone_orient;
                        f->user_face_entity = seg->face_entity;
                        f->user_color = user_color;
                        f->user_tag = user_tag;
                        build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid],
                                                           &u_lo_use, &u_hi_use,
                                                           &nzero, &none);
                        nfe_clear(&u_lo_use); nfe_clear(&u_hi_use);
                        nfe_clear(&num); nfe_clear(&den);
                    }

                    br_clear(&H); br_clear(&dr); br_clear(&dr_abs); br_clear(&kslope);
                    br_clear(&sz0); br_clear(&sz1); br_clear(&z_apex);
                }
            } else {
                /* BREP_PROF_SEG_ARC in (r, z):
                 *   rc == 0 -> exact BREP_SURF_SPHERE (split at equator into hemi 0/1)
                 *   rc >  0 -> exact BREP_SURF_TORUS  (split at minor cardinal points qv 0..3) */
                bool on_axis = br_is_zero(&seg->cu);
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

                if (!prof_nfe_set_sqrt_rat(&rn, &raw.nf, &lp->arc_r2[si])) {
                    build_ok = false;
                } else {
                    u32 n_sub = prof_split_arc_quads(subs, &raw.nf, &dx0, &dy0, &dx1, &dy1, &rn, seg->ccw);
                    if (n_sub == 0u) build_ok = false;
                    i32 arc_orient = seg->ccw ? 1 : -1;

                    for (u32 k = 0; k < n_sub && build_ok; k++) {
                        int qv = subs[k].quad;
                        const BrepNfElem *v_lo = (prof_nfe_cmp(&raw.nf, &subs[k].u_start, &subs[k].u_end) < 0)
                                               ? &subs[k].u_start : &subs[k].u_end;
                        const BrepNfElem *v_hi = (prof_nfe_cmp(&raw.nf, &subs[k].u_start, &subs[k].u_end) < 0)
                                               ? &subs[k].u_end : &subs[k].u_start;

                        if (on_axis) {
                            /* Sphere: sub-arc must stay in r >= 0 -> qv must be 3 (hemi=0) or 0 (hemi=1)! */
                            if (qv != 0 && qv != 3) { build_ok = false; break; }
                            int hemi = (qv == 3) ? 0 : 1;
                            for (u32 sw = 0; sw < n_sweep && build_ok; sw++) {
                                int qu = sweep[sw].quad;
                                BrepSurf *s = NULL;
                                u32 sid = prof_shell_add_surf(&raw, &s);
                                s->kind = BREP_SURF_SPHERE;
                                s->orient = 1;
                                s->hemi = hemi;
                                s->quad_idx = qu;
                                nfe_copy(&s->origin.z, &cvn);
                                prof_v3_copy(&s->e1, &b_ccw[qu]);
                                prof_v3_copy(&s->e2, &b_ccw[(qu + 1) & 3]);
                                prof_v3_copy(&s->axis, &az_pos);
                                nfe_copy(&s->r_major, &rn);

                                BrepFace *f = NULL;
                                prof_shell_add_face(&raw, &f);
                                f->surf_id = sid;
                                f->orient = arc_orient;
                                f->user_face_entity = seg->face_entity;
                                f->user_color = user_color;
                                f->user_tag = user_tag;
                                build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid],
                                                                   &sweep[sw].u_lo, &sweep[sw].u_hi,
                                                                   v_lo, v_hi);
                            }
                        } else {
                            /* Torus: verify sub-arc stays in r >= 0! */
                            BrepNfElem p0r, p0z, p1r, p1z;
                            nfe_init(&p0r, d); nfe_init(&p0z, d); nfe_init(&p1r, d); nfe_init(&p1z, d);
                            prof_circle_quad_pt(&p0r, &p0z, &raw.nf, &cun, &cvn, &rn, qv, v_lo);
                            prof_circle_quad_pt(&p1r, &p1z, &raw.nf, &cun, &cvn, &rn, qv, v_hi);
                            bool r_nonneg = (nfe_sgn(&raw.nf, &p0r) >= 0 && nfe_sgn(&raw.nf, &p1r) >= 0);
                            nfe_clear(&p0r); nfe_clear(&p0z); nfe_clear(&p1r); nfe_clear(&p1z);
                            if (!r_nonneg) { build_ok = false; break; }

                            for (u32 sw = 0; sw < n_sweep && build_ok; sw++) {
                                int qu = sweep[sw].quad;
                                BrepSurf *s = NULL;
                                u32 sid = prof_shell_add_surf(&raw, &s);
                                s->kind = BREP_SURF_TORUS;
                                s->orient = 1;
                                s->quad_idx = qu;
                                s->minor_quad = qv;
                                nfe_copy(&s->origin.z, &cvn);
                                prof_v3_copy(&s->e1, &b_ccw[qu]);
                                prof_v3_copy(&s->e2, &b_ccw[(qu + 1) & 3]);
                                prof_v3_copy(&s->axis, &az_pos);
                                nfe_copy(&s->r_major, &cun);
                                nfe_copy(&s->r_minor, &rn);

                                BrepFace *f = NULL;
                                prof_shell_add_face(&raw, &f);
                                f->surf_id = sid;
                                f->orient = arc_orient;
                                f->user_face_entity = seg->face_entity;
                                f->user_color = user_color;
                                f->user_tag = user_tag;
                                build_ok = prof_face_set_rect_loop(&raw.nf, f, &raw.surfs[sid],
                                                                   &sweep[sw].u_lo, &sweep[sw].u_hi,
                                                                   v_lo, v_hi);
                            }
                        }
                    }
                }

                nfe_clear(&rn); nfe_clear(&dx0); nfe_clear(&dy0);
                nfe_clear(&dx1); nfe_clear(&dy1);
                nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
                nfe_clear(&cun); nfe_clear(&cvn);
            }
        }
    }

    for (int k = 0; k < 5; k++) { nfe_clear(&subs[k].u_start); nfe_clear(&subs[k].u_end); }
    for (int k = 0; k < 4; k++) { nfe_clear(&sweep[k].u_lo); nfe_clear(&sweep[k].u_hi); }
    for (int q = 0; q < 4; q++) { prof_v3_clear(&b_ccw[q]); prof_v3_clear(&b_cw[q]); }
    prof_v3_clear(&az_pos); prof_v3_clear(&az_neg);
    nfe_clear(&nzero); nfe_clear(&none); nfe_clear(&cos_phi); nfe_clear(&sin_phi);
    br_clear(&cayley_t);
    prof_norm_loops_free(nl, n_loops);
    nf_clear_field(&nf);
    br_clear(&rmin); br_clear(&rmax); br_clear(&zmin); br_clear(&zmax);

    if (!build_ok || raw.n_faces == 0u) {
        brep_shell_free(&raw);
        br_clear(&rr); br_clear(&tt); br_clear(&aa);
        return BREP_ERR_DEGENERATE;
    }

    /* 7. Build exact rigid world transform R_world = [r_hat | t_hat | a_hat], T_world = axis_origin */
    BrepNfElem R_w[3][3], lr, lt, la;
    BrepVec3Nf T_w;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&R_w[i][j], d);
    nfe_init(&lr, d); nfe_init(&lt, d); nfe_init(&la, d);
    prof_v3_init(&T_w, d);

    bool tf_ok = prof_nfe_set_sqrt_rat(&lr, &raw.nf, &rr) &&
                 prof_nfe_set_sqrt_rat(&lt, &raw.nf, &tt) &&
                 prof_nfe_set_sqrt_rat(&la, &raw.nf, &aa);
    if (tf_ok) {
        BrepNfElem tmp; nfe_init(&tmp, d);
        for (int i = 0; i < 3; i++) {
            nfe_set_rat(&tmp, d, &r_vec[i]);    nfe_div(&R_w[i][0], &raw.nf, &tmp, &lr);
            nfe_set_rat(&tmp, d, &t_vec[i]);    nfe_div(&R_w[i][1], &raw.nf, &tmp, &lt);
            nfe_set_rat(&tmp, d, &axis_vec[i]); nfe_div(&R_w[i][2], &raw.nf, &tmp, &la);
        }
        nfe_clear(&tmp);
        prof_v3_set_rat(&T_w, d, axis_origin);
    }
    br_clear(&rr); br_clear(&tt); br_clear(&aa);

    u64 ret = BREP_ERR_DEGENERATE;
    if (tf_ok) {
        ret = prof_certify_raw_shell(sh, &raw, R_w, &T_w);
    } else {
        brep_shell_free(&raw);
    }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&R_w[i][j]);
    nfe_clear(&lr); nfe_clear(&lt); nfe_clear(&la);
    prof_v3_clear(&T_w);
    return ret;
}
