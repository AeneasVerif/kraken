/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_pipe.inc — Op 3 (`GroupPipe`: mitered 3D polyline & cubic-rail
 * Bishop RMF sweeps).
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 1. Shared 2D Profile Sampling, Rational Arc Conversion & SO(3, Q) Helpers
 * ============================================================================ */

static void ff_eval_cubic2d(const double p0[2], const double c1[2],
                            const double c2[2], const double p1[2],
                            double t, double out[2]) {
    double s = 1.0 - t;
    double b0 = s * s * s, b1 = 3.0 * s * s * t, b2 = 3.0 * s * t * t, b3 = t * t * t;
    out[0] = b0 * p0[0] + b1 * c1[0] + b2 * c2[0] + b3 * p1[0];
    out[1] = b0 * p0[1] + b1 * c1[1] + b2 * c2[1] + b3 * p1[1];
}

/* Sample a closed BrepFfLoop2D into an oriented CCW 2D polygon (caller frees *pts_out). */
static bool ff_sample_loop_to_poly2d(const BrepFfLoop2D *lp, u32 circle_segs,
                                     double (**pts_out)[2], u32 *n_out) {
    if (!lp || !pts_out || !n_out || !ff_loop_valid(lp)) return false;
    if (circle_segs < 6u) circle_segs = 16u;
    if (lp->is_circle) {
        if (!(lp->circle_radius > 1e-8)) return false;
        double (*pts)[2] = (double (*)[2])ff_xcalloc(circle_segs, sizeof(double[2]));
        for (u32 k = 0; k < circle_segs; k++) {
            double a = (2.0 * BREP_FF_PI * (double)k) / (double)circle_segs;
            pts[k][0] = lp->circle_center[0] + lp->circle_radius * cos(a);
            pts[k][1] = lp->circle_center[1] + lp->circle_radius * sin(a);
        }
        *pts_out = pts; *n_out = circle_segs;
        return true;
    }
    if (!lp->segs || lp->n_segs < 2u) return false;
    u32 cap = lp->n_segs * 8u + 16u;
    double (*pts)[2] = (double (*)[2])ff_xcalloc(cap, sizeof(double[2]));
    u32 n = 0u;
    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepFfSeg2D *s = &lp->segs[i];
        u32 sub = 1u;
        if (s->kind == BREP_FF_SEG_ARC) sub = 4u;
        else if (s->kind == BREP_FF_SEG_BEZIER2D) sub = 8u;
        if (n + sub + 2u > cap) {
            cap = (n + sub + 16u) * 2u;
            pts = (double (*)[2])ff_xrealloc(pts, (size_t)cap * sizeof(double[2]));
        }
        if (s->kind == BREP_FF_SEG_LINE) {
            pts[n][0] = s->p0[0]; pts[n][1] = s->p0[1]; n++;
        } else if (s->kind == BREP_FF_SEG_ARC) {
            double r = hypot(s->p0[0] - s->center[0], s->p0[1] - s->center[1]);
            double a0 = atan2(s->p0[1] - s->center[1], s->p0[0] - s->center[0]);
            double a1 = atan2(s->p1[1] - s->center[1], s->p1[0] - s->center[0]);
            double da = a1 - a0;
            if (s->ccw) { while (da <= 1e-9) da += 2.0 * BREP_FF_PI; }
            else        { while (da >= -1e-9) da -= 2.0 * BREP_FF_PI; }
            for (u32 k = 0; k < sub; k++) {
                double a = a0 + da * ((double)k / (double)sub);
                pts[n][0] = s->center[0] + r * cos(a);
                pts[n][1] = s->center[1] + r * sin(a);
                n++;
            }
        } else {
            for (u32 k = 0; k < sub; k++) {
                ff_eval_cubic2d(s->p0, s->c1, s->c2, s->p1, (double)k / (double)sub, pts[n]);
                n++;
            }
        }
    }
    if (n < 3u) { free(pts); return false; }
    /* Ensure CCW orientation if outer loop (CW if hole) */
    double area2 = 0.0;
    for (u32 i = 0; i < n; i++) {
        u32 j = (i + 1u) % n;
        area2 += pts[i][0] * pts[j][1] - pts[j][0] * pts[i][1];
    }
    if (fabs(area2) < 1e-10) { free(pts); return false; }
    bool want_ccw = !lp->is_hole;
    if ((want_ccw && area2 < 0.0) || (!want_ccw && area2 > 0.0)) {
        for (u32 i = 0; i < n / 2u; i++) {
            double tx = pts[i][0], ty = pts[i][1];
            pts[i][0] = pts[n - 1u - i][0]; pts[i][1] = pts[n - 1u - i][1];
            pts[n - 1u - i][0] = tx; pts[n - 1u - i][1] = ty;
        }
    }
    *pts_out = pts; *n_out = n;
    return true;
}

/* Convert a 2D circular arc (sweep < pi) into an exact rational quadratic Bezier in 2D:
 *   P0 = start, P2 = end, P1 = intersection of tangents at P0 and P2,
 *   weights = (1, cos(sweep/2), 1) (snapped cleanly to exact rationals in Q!).
 * For >= 150 deg arcs, callers should split into <= 90 deg sub-arcs first. */
typedef struct {
    int        deg;      /* 1, 2, or 3 */
    BrepBigRat u[4];
    BrepBigRat v[4];
    BrepBigRat w[4];
} FfRatSeg2D;

static void ff_rseg2_init(FfRatSeg2D *s, int deg) {
    memset(s, 0, sizeof(*s));
    s->deg = deg;
    for (int i = 0; i < 4; i++) {
        br_init(&s->u[i]); br_init(&s->v[i]); br_init(&s->w[i]);
        br_set_i64(&s->w[i], 1, 1);
    }
}

static void ff_rseg2_clear(FfRatSeg2D *s) {
    for (int i = 0; i < 4; i++) { br_clear(&s->u[i]); br_clear(&s->v[i]); br_clear(&s->w[i]); }
}

/* Exact pure-Q 8-segment Pythagorean circle in 2D centered at (cx, cy) radius R (CCW if !rev) */
static void ff_make_circle_8seg_2d(double cx, double cy, double R, bool rev, FfRatSeg2D segs[8]) {
    BrepBigRat rcx, rcy, rR, r3_5, r4_5, r1_2, r1_3;
    br_init(&rcx); br_init(&rcy); br_init(&rR);
    br_init(&r3_5); br_init(&r4_5); br_init(&r1_2); br_init(&r1_3);
    ff_br_snap(&rcx, cx, 10000LL); ff_br_snap(&rcy, cy, 10000LL); ff_br_snap(&rR, R, 10000LL);
    br_set_i64(&r3_5, 3, 5); br_set_i64(&r4_5, 4, 5);
    br_set_i64(&r1_2, 1, 2); br_set_i64(&r1_3, 1, 3);

    const i64 ex[4] = { 1, 0, -1, 0 }, ey[4] = { 0, 1, 0, -1 };
    BrepBigRat e1x, e1y, e2x, e2y, t1, t2;
    br_init(&e1x); br_init(&e1y); br_init(&e2x); br_init(&e2y); br_init(&t1); br_init(&t2);
    FfRatSeg2D raw[8];
    for (int q = 0; q < 4; q++) {
        int qn = (q + 1) & 3;
        BrepBigRat s1, s2; br_init(&s1); br_init(&s2);
        br_set_i64(&s1, ex[q], 1);  br_mul(&e1x, &rR, &s1);
        br_set_i64(&s1, ey[q], 1);  br_mul(&e1y, &rR, &s1);
        br_set_i64(&s2, ex[qn], 1); br_mul(&e2x, &rR, &s2);
        br_set_i64(&s2, ey[qn], 1); br_mul(&e2y, &rR, &s2);
        br_clear(&s1); br_clear(&s2);

        FfRatSeg2D *c0 = &raw[2 * q];
        ff_rseg2_init(c0, 2);
        br_add(&c0->u[0], &rcx, &e1x); br_add(&c0->v[0], &rcy, &e1y);
        br_mul(&t1, &e2x, &r1_2); br_add(&c0->u[1], &c0->u[0], &t1);
        br_mul(&t1, &e2y, &r1_2); br_add(&c0->v[1], &c0->v[0], &t1);
        br_mul(&t1, &e1x, &r3_5); br_mul(&t2, &e2x, &r4_5); br_add(&c0->u[2], &t1, &t2); br_add(&c0->u[2], &rcx, &c0->u[2]);
        br_mul(&t1, &e1y, &r3_5); br_mul(&t2, &e2y, &r4_5); br_add(&c0->v[2], &t1, &t2); br_add(&c0->v[2], &rcy, &c0->v[2]);
        br_set_i64(&c0->w[0], 4, 1); br_set_i64(&c0->w[1], 4, 1); br_set_i64(&c0->w[2], 5, 1);

        FfRatSeg2D *c1 = &raw[2 * q + 1];
        ff_rseg2_init(c1, 2);
        br_copy(&c1->u[0], &c0->u[2]); br_copy(&c1->v[0], &c0->v[2]);
        br_mul(&t1, &e1x, &r1_3); br_add(&c1->u[1], &rcx, &e2x); br_add(&c1->u[1], &c1->u[1], &t1);
        br_mul(&t1, &e1y, &r1_3); br_add(&c1->v[1], &rcy, &e2y); br_add(&c1->v[1], &c1->v[1], &t1);
        br_add(&c1->u[2], &rcx, &e2x); br_add(&c1->v[2], &rcy, &e2y);
        br_set_i64(&c1->w[0], 5, 1); br_set_i64(&c1->w[1], 6, 1); br_set_i64(&c1->w[2], 8, 1);
    }
    for (int k = 0; k < 8; k++) {
        int src_k = rev ? (7 - k) : k;
        ff_rseg2_init(&segs[k], 2);
        for (int i = 0; i <= 2; i++) {
            int si = rev ? (2 - i) : i;
            br_copy(&segs[k].u[i], &raw[src_k].u[si]);
            br_copy(&segs[k].v[i], &raw[src_k].v[si]);
            br_copy(&segs[k].w[i], &raw[src_k].w[si]);
        }
        ff_rseg2_clear(&raw[src_k]);
    }
    br_clear(&e1x); br_clear(&e1y); br_clear(&e2x); br_clear(&e2y); br_clear(&t1); br_clear(&t2);
    br_clear(&rcx); br_clear(&rcy); br_clear(&rR);
    br_clear(&r3_5); br_clear(&r4_5); br_clear(&r1_2); br_clear(&r1_3);
}

/* Convert a general BrepFfLoop2D into a list of FfRatSeg2D (exact lines, rational quad arcs <= 90 deg, cubic Beziers). */
static bool ff_loop_to_rat_segs2d(const BrepFfLoop2D *lp, FfRatSeg2D **segs_out, u32 *n_out) {
    if (!lp || !segs_out || !n_out || !ff_loop_valid(lp)) return false;
    if (lp->is_circle) {
        if (!(lp->circle_radius > 1e-8)) return false;
        FfRatSeg2D *arr = (FfRatSeg2D *)ff_xcalloc(8u, sizeof(FfRatSeg2D));
        ff_make_circle_8seg_2d(lp->circle_center[0], lp->circle_center[1], lp->circle_radius, lp->is_hole, arr);
        *segs_out = arr; *n_out = 8u;
        return true;
    }
    if (!lp->segs || lp->n_segs < 2u) return false;
    u32 cap = lp->n_segs * 4u + 8u;
    FfRatSeg2D *arr = (FfRatSeg2D *)ff_xcalloc(cap, sizeof(FfRatSeg2D));
    u32 n = 0u;

    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepFfSeg2D *s = &lp->segs[i];
        if (n + 6u > cap) {
            cap *= 2u;
            arr = (FfRatSeg2D *)ff_xrealloc(arr, (size_t)cap * sizeof(FfRatSeg2D));
        }
        if (s->kind == BREP_FF_SEG_LINE) {
            FfRatSeg2D *d = &arr[n++];
            ff_rseg2_init(d, 1);
            ff_br_snap(&d->u[0], s->p0[0], 10000LL); ff_br_snap(&d->v[0], s->p0[1], 10000LL);
            ff_br_snap(&d->u[1], s->p1[0], 10000LL); ff_br_snap(&d->v[1], s->p1[1], 10000LL);
        } else if (s->kind == BREP_FF_SEG_BEZIER2D) {
            FfRatSeg2D *d = &arr[n++];
            ff_rseg2_init(d, 3);
            ff_br_snap(&d->u[0], s->p0[0], 10000LL); ff_br_snap(&d->v[0], s->p0[1], 10000LL);
            ff_br_snap(&d->u[1], s->c1[0], 10000LL); ff_br_snap(&d->v[1], s->c1[1], 10000LL);
            ff_br_snap(&d->u[2], s->c2[0], 10000LL); ff_br_snap(&d->v[2], s->c2[1], 10000LL);
            ff_br_snap(&d->u[3], s->p1[0], 10000LL); ff_br_snap(&d->v[3], s->p1[1], 10000LL);
        } else if (s->kind == BREP_FF_SEG_ARC) {
            double r = hypot(s->p0[0] - s->center[0], s->p0[1] - s->center[1]);
            if (r < 1e-8) { for (u32 k = 0; k < n; k++) ff_rseg2_clear(&arr[k]); free(arr); return false; }
            double a0 = atan2(s->p0[1] - s->center[1], s->p0[0] - s->center[0]);
            double a1 = atan2(s->p1[1] - s->center[1], s->p1[0] - s->center[0]);
            double da = a1 - a0;
            if (s->ccw) { while (da <= 1e-9) da += 2.0 * BREP_FF_PI; }
            else        { while (da >= -1e-9) da -= 2.0 * BREP_FF_PI; }
            u32 nsub = (u32)ceil(fabs(da) / (0.5 * BREP_FF_PI + 1e-6));
            if (nsub < 1u) nsub = 1u;
            if (nsub > 4u) nsub = 4u;
            for (u32 k = 0; k < nsub; k++) {
                double t0 = a0 + da * ((double)k / (double)nsub);
                double t1 = a0 + da * ((double)(k + 1u) / (double)nsub);
                double h = 0.5 * (t1 - t0);
                double ch = cos(h);
                if (fabs(ch) < 1e-6) continue;
                double q0[2] = { s->center[0] + r * cos(t0), s->center[1] + r * sin(t0) };
                double q2[2] = { s->center[0] + r * cos(t1), s->center[1] + r * sin(t1) };
                if (k == 0u) { q0[0] = s->p0[0]; q0[1] = s->p0[1]; }
                if (k + 1u == nsub) { q2[0] = s->p1[0]; q2[1] = s->p1[1]; }
                double tm = 0.5 * (t0 + t1);
                double rm = r / ch;
                double q1[2] = { s->center[0] + rm * cos(tm), s->center[1] + rm * sin(tm) };

                FfRatSeg2D *d = &arr[n++];
                ff_rseg2_init(d, 2);
                ff_br_snap(&d->u[0], q0[0], 10000LL); ff_br_snap(&d->v[0], q0[1], 10000LL);
                ff_br_snap(&d->u[1], q1[0], 10000LL); ff_br_snap(&d->v[1], q1[1], 10000LL);
                ff_br_snap(&d->u[2], q2[0], 10000LL); ff_br_snap(&d->v[2], q2[1], 10000LL);
                /* Exact rational weight (1, 1, 2) for 90-deg arcs; else snapped (1, cos(h), 1) */
                if (fabs(fabs(h) - 0.25 * BREP_FF_PI) < 1e-6) {
                    /* Reparameterized exact pure-Q quarter circle: weights (1, 1, 2)!
                     * Wait: symmetric weights (1, cos(pi/4), 1) need sqrt(2), whereas
                     * weights (1, 1, 2) with exact same control points (P0, P1_tangent, P2)
                     * trace the EXACT SAME quarter circle in pure Q (since w1^2/(w0*w2) = 1/2 = cos^2(pi/4))!! */
                    br_set_i64(&d->w[0], 1, 1); br_set_i64(&d->w[1], 1, 1); br_set_i64(&d->w[2], 2, 1);
                } else {
                    br_set_i64(&d->w[0], 1, 1);
                    ff_br_snap(&d->w[1], fabs(ch), 10000LL);
                    br_set_i64(&d->w[2], 1, 1);
                }
            }
        }
    }
    /* Sew adjacent endpoints bit-identically! */
    for (u32 i = 0; i < n; i++) {
        u32 next = (i + 1u) % n;
        br_copy(&arr[next].u[0], &arr[i].u[arr[i].deg]);
        br_copy(&arr[next].v[0], &arr[i].v[arr[i].deg]);
    }
    *segs_out = arr; *n_out = n;
    return (n >= 2u);
}

/* Convert SO(3) double frame (N, B, T) -> EXACT orthonormal SO(3, Q) via Euler-Rodrigues unit quaternion! */
static void ff_snap_so3_q(const double Nf[3], const double Bf[3], const double Tf[3],
                          BrepVec3Nf *Nq, BrepVec3Nf *Bq, BrepVec3Nf *Tq, i64 scale) {
    double R[3][3] = {
        { Nf[0], Bf[0], Tf[0] },
        { Nf[1], Bf[1], Tf[1] },
        { Nf[2], Bf[2], Tf[2] }
    };
    double tr = R[0][0] + R[1][1] + R[2][2];
    double qw, qx, qy, qz;
    if (tr > 0.0) {
        double s = 0.5 / sqrt(tr + 1.0);
        qw = 0.25 / s; qx = (R[2][1] - R[1][2]) * s; qy = (R[0][2] - R[2][0]) * s; qz = (R[1][0] - R[0][1]) * s;
    } else if (R[0][0] > R[1][1] && R[0][0] > R[2][2]) {
        double s = 2.0 * sqrt(1.0 + R[0][0] - R[1][1] - R[2][2]);
        qw = (R[2][1] - R[1][2]) / s; qx = 0.25 * s; qy = (R[0][1] + R[1][0]) / s; qz = (R[0][2] + R[2][0]) / s;
    } else if (R[1][1] > R[2][2]) {
        double s = 2.0 * sqrt(1.0 + R[1][1] - R[0][0] - R[2][2]);
        qw = (R[0][2] - R[2][0]) / s; qx = (R[0][1] + R[1][0]) / s; qy = 0.25 * s; qz = (R[1][2] + R[2][1]) / s;
    } else {
        double s = 2.0 * sqrt(1.0 + R[2][2] - R[0][0] - R[1][1]);
        qw = (R[1][0] - R[0][1]) / s; qx = (R[0][2] + R[2][0]) / s; qy = (R[1][2] + R[2][1]) / s; qz = 0.25 * s;
    }
    i64 a = (i64)llround(qw * (double)scale);
    i64 b = (i64)llround(qx * (double)scale);
    i64 c = (i64)llround(qy * (double)scale);
    i64 d = (i64)llround(qz * (double)scale);
    i64 den = a * a + b * b + c * c + d * d;
    if (den == 0) { a = 1; den = 1; }
    nfe_set_i64(&Nq->x, 1u, a*a + b*b - c*c - d*d, den);
    nfe_set_i64(&Nq->y, 1u, 2*(b*c + a*d), den);
    nfe_set_i64(&Nq->z, 1u, 2*(b*d - a*c), den);
    nfe_set_i64(&Bq->x, 1u, 2*(b*c - a*d), den);
    nfe_set_i64(&Bq->y, 1u, a*a - b*b + c*c - d*d, den);
    nfe_set_i64(&Bq->z, 1u, 2*(c*d + a*b), den);
    nfe_set_i64(&Tq->x, 1u, 2*(b*d + a*c), den);
    nfe_set_i64(&Tq->y, 1u, 2*(c*d - a*b), den);
    nfe_set_i64(&Tq->z, 1u, a*a - b*b - c*c + d*d, den);
}

/* ============================================================================
 * 2. Op 3a: `brep_pipe_sweep_mitered` (Exact Rational Ray-Plane Miter Sweep!)
 *    Supports planar & non-planar 3D polylines + peaked-roof / gable profiles!
 * ============================================================================ */

u64 brep_pipe_sweep_mitered(BrepCtx *ctx,
                            BrepShell *out,
                            const BrepFfLoop2D *profile,
                            const BrepPipeMiterSpec *path,
                            BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !profile || !path || !path->pts || path->n_pts < 2u ||
        (path->closed && path->n_pts < 3u) ||
        (path->has_up_hint && !ff_vec3_finite(path->up_hint))) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid miter pipe spec"); }
        return BREP_ERR_DEGENERATE;
    }
    for (u32 i = 0; i < path->n_pts; i++) {
        if (!ff_vec3_finite(path->pts[i])) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-finite path point %u", i); }
            return BREP_ERR_DEGENERATE;
        }
    }

    double (*prof2d)[2] = NULL;
    u32 m = 0u;
    if (!ff_sample_loop_to_poly2d(profile, path->circle_segs ? path->circle_segs : 16u, &prof2d, &m)) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid or open pipe profile"); }
        return BREP_ERR_DEGENERATE;
    }

    u32 n_pts = path->n_pts;
    u32 n_segs = path->closed ? n_pts : (n_pts - 1u);
    double (*P_d)[3] = (double (*)[3])ff_xcalloc(n_pts, sizeof(double[3]));
    double (*d_u)[3] = (double (*)[3])ff_xcalloc(n_segs, sizeof(double[3]));
    for (u32 i = 0; i < n_pts; i++) memcpy(P_d[i], path->pts[i], 3u * sizeof(double));
    for (u32 i = 0; i < n_segs; i++) {
        u32 inext = (i + 1u) % n_pts;
        double dv[3] = { P_d[inext][0] - P_d[i][0], P_d[inext][1] - P_d[i][1], P_d[inext][2] - P_d[i][2] };
        if (!ff_unit3(dv, d_u[i])) { free(prof2d); free(P_d); free(d_u); return BREP_ERR_DEGENERATE; }
    }

    /* Compute miter plane normals n_pl[0..n_segs] */
    u32 n_joints = n_segs + 1u;
    double (*n_pl)[3] = (double (*)[3])ff_xcalloc(n_joints, sizeof(double[3]));
    for (u32 i = 0; i < n_joints; i++) {
        if (!path->closed && i == 0u) {
            memcpy(n_pl[0], d_u[0], 3u * sizeof(double));
        } else if (!path->closed && i == n_segs) {
            memcpy(n_pl[i], d_u[n_segs - 1u], 3u * sizeof(double));
        } else {
            u32 prev_s = (i + n_segs - 1u) % n_segs;
            u32 curr_s = i % n_segs;
            if (ff_dot3(d_u[prev_s], d_u[curr_s]) < -0.995) {
                /* 180-deg hairpin fold -> fail closed! */
                free(prof2d); free(P_d); free(d_u); free(n_pl);
                if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "hairpin bend > 174 deg"); }
                return BREP_ERR_DEGENERATE;
            }
            double bis[3] = {
                d_u[prev_s][0] + d_u[curr_s][0],
                d_u[prev_s][1] + d_u[curr_s][1],
                d_u[prev_s][2] + d_u[curr_s][2]
            };
            ff_unit3(bis, n_pl[i]);
        }
    }

    /* Construct orthonormal start cross-section frame (U0, V0, d_u[0]) honoring up_hint if supplied! */
    double U0[3], V0[3];
    double up[3] = { 0.0, 0.0, 1.0 };
    if (path->has_up_hint) ff_unit3(path->up_hint, up);
    if (fabs(ff_dot3(up, d_u[0])) > 0.99) {
        up[0] = (fabs(d_u[0][0]) < 0.9) ? 1.0 : 0.0;
        up[1] = (fabs(d_u[0][0]) < 0.9) ? 0.0 : 1.0;
        up[2] = 0.0;
    }
    /* U0 = normalize(up x d_u[0]) or V0 aligned with up: choose U0 = d_u[0] x up?
     * Standard right-handed (U0, V0, d_u[0]): U0 = normalize(up x (-d_u[0])) = d_u[0] x up?
     * Check: if d_u[0] = (1,0,0), up = (0,0,1): V0 = (0,0,1), U0 = V0 x d_u[0] = (0,1,0) -> U0 x V0 = (1,0,0) = d_u[0]! */
    double dp_up = ff_dot3(up, d_u[0]);
    for (int c = 0; c < 3; c++) V0[c] = up[c] - dp_up * d_u[0][c];
    ff_unit3(V0, V0);
    ff_cross3(V0, d_u[0], U0);
    ff_unit3(U0, U0);

    /* Snap exact rational path vertices P_q, directions d_q, and miter plane normals n_q */
    BrepBigRat (*P_q)[3] = (BrepBigRat (*)[3])ff_xcalloc(n_pts, sizeof(BrepBigRat[3]));
    BrepBigRat (*n_q)[3] = (BrepBigRat (*)[3])ff_xcalloc(n_joints, sizeof(BrepBigRat[3]));
    for (u32 i = 0; i < n_pts; i++)
        for (int c = 0; c < 3; c++) { br_init(&P_q[i][c]); ff_br_snap(&P_q[i][c], P_d[i][c], 10000LL); }
    for (u32 i = 0; i < n_joints; i++)
        for (int c = 0; c < 3; c++) { br_init(&n_q[i][c]); ff_br_snap(&n_q[i][c], n_pl[i][c], 10000LL); }

    /* Compute EXACT rational joint vertices M[0..n_segs][0..m-1] via exact ray-plane intersection!
     * Start at joint 0: project (P0 + u*U0 + v*V0) along d_u[0] onto start plane (P0, n_q[0]),
     * then for each segment i = 0..n_segs-1 shoot exact rational ray M[i][j] + t*(P_{i+1}-P_i) into (P_{i+1}, n_q[i+1])! */
    BrepBigRat (*M)[3] = (BrepBigRat (*)[3])ff_xcalloc((size_t)n_joints * (size_t)m, sizeof(BrepBigRat[3]));
    for (u32 idx = 0; idx < n_joints * m; idx++)
        for (int c = 0; c < 3; c++) br_init(&M[idx][c]);

    /* Joint 0 exact rational vertices lying identically in plane (P_q[0], n_q[0]) */
    BrepBigRat d0_q[3], den0, num0, tq, tmp, diff[3];
    for (int c = 0; c < 3; c++) {
        br_init(&d0_q[c]); br_init(&diff[c]);
        br_sub(&d0_q[c], &P_q[1 % n_pts][c], &P_q[0][c]);
    }
    br_init(&den0); br_init(&num0); br_init(&tq); br_init(&tmp);
    br_set_i64(&den0, 0, 1);
    for (int c = 0; c < 3; c++) { br_mul(&tmp, &n_q[0][c], &d0_q[c]); br_add(&den0, &den0, &tmp); }
    bool ok = (den0.num.sign > 0);
    for (u32 j = 0; j < m && ok; j++) {
        BrepBigRat base_pt[3];
        for (int c = 0; c < 3; c++) {
            br_init(&base_pt[c]);
            double pt_d = P_d[0][c] + prof2d[j][0] * U0[c] + prof2d[j][1] * V0[c];
            ff_br_snap(&base_pt[c], pt_d, 10000LL);
            br_sub(&diff[c], &P_q[0][c], &base_pt[c]);
        }
        br_set_i64(&num0, 0, 1);
        for (int c = 0; c < 3; c++) { br_mul(&tmp, &n_q[0][c], &diff[c]); br_add(&num0, &num0, &tmp); }
        br_div(&tq, &num0, &den0);
        for (int c = 0; c < 3; c++) {
            br_mul(&tmp, &tq, &d0_q[c]);
            br_add(&M[j][c], &base_pt[c], &tmp);
            br_clear(&base_pt[c]);
        }
    }

    /* Propagate exact rational miter joints i = 0..n_segs-1 with strict foldback guard t > 0! */
    for (u32 i = 0; i < n_segs && ok; i++) {
        u32 p_next = (i + 1u) % n_pts;
        BrepBigRat seg_d[3], den;
        br_init(&den); br_set_i64(&den, 0, 1);
        for (int c = 0; c < 3; c++) {
            br_init(&seg_d[c]);
            br_sub(&seg_d[c], &P_q[p_next][c], &P_q[i][c]);
            br_mul(&tmp, &n_q[i + 1u][c], &seg_d[c]);
            br_add(&den, &den, &tmp);
        }
        if (den.num.sign <= 0) {
            ok = false;
        } else {
            for (u32 j = 0; j < m && ok; j++) {
                BrepBigRat *src_m = M[(size_t)i * m + j];
                BrepBigRat *dst_m = M[(size_t)(i + 1u) * m + j];
                br_set_i64(&num0, 0, 1);
                for (int c = 0; c < 3; c++) {
                    br_sub(&diff[c], &P_q[p_next][c], &src_m[c]);
                    br_mul(&tmp, &n_q[i + 1u][c], &diff[c]);
                    br_add(&num0, &num0, &tmp);
                }
                br_div(&tq, &num0, &den);
                if (tq.num.sign <= 0) {
                    /* Inner-corner miter foldback / self-intersection -> FAIL CLOSED! */
                    ok = false;
                    if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "miter self-intersection foldback at seg %u", i); }
                } else {
                    for (int c = 0; c < 3; c++) {
                        br_mul(&tmp, &tq, &seg_d[c]);
                        br_add(&dst_m[c], &src_m[c], &tmp);
                    }
                }
            }
        }
        for (int c = 0; c < 3; c++) br_clear(&seg_d[c]);
        br_clear(&den);
    }

    /* For closed loops, verify exact closure M[n_segs][j] == M[0][j] (planar loops close identically!) */
    if (ok && path->closed) {
        for (u32 j = 0; j < m && ok; j++) {
            for (int c = 0; c < 3; c++) {
                double e = fabs(br_to_double(&M[(size_t)n_segs * m + j][c]) - br_to_double(&M[j][c]));
                if (e > 1e-4) {
                    ok = false;
                    if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-planar closed miter loop accumulated twist"); }
                    break;
                }
                br_copy(&M[(size_t)n_segs * m + j][c], &M[j][c]);
            }
        }
    }

    /* Assemble exact pure-Q planar BrepShell (every side quad is identically coplanar over Q!) */
    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);
    if (ok) {
        for (u32 i = 0; i < n_segs && ok; i++) {
            u32 inext = (path->closed && i + 1u == n_segs) ? 0u : (i + 1u);
            for (u32 j = 0; j < m && ok; j++) {
                u32 jn = (j + 1u) % m;
                BrepBigRat quad[4][3];
                for (int c = 0; c < 3; c++) {
                    br_init(&quad[0][c]); br_copy(&quad[0][c], &M[(size_t)i * m + j][c]);
                    br_init(&quad[1][c]); br_copy(&quad[1][c], &M[(size_t)i * m + jn][c]);
                    br_init(&quad[2][c]); br_copy(&quad[2][c], &M[(size_t)inext * m + jn][c]);
                    br_init(&quad[3][c]); br_copy(&quad[3][c], &M[(size_t)inext * m + j][c]);
                }
                ok &= ff_raw_add_planar_poly_q(&raw, quad, 4u);
                for (int k = 0; k < 4; k++) for (int c = 0; c < 3; c++) br_clear(&quad[k][c]);
            }
        }
        if (!path->closed && ok) {
            /* Start cap (reversed CW wrt d0 -> outward normal -n0) & End cap (CCW -> outward +n_last) */
            BrepBigRat (*cap0)[3] = (BrepBigRat (*)[3])ff_xcalloc(m, sizeof(BrepBigRat[3]));
            BrepBigRat (*cap1)[3] = (BrepBigRat (*)[3])ff_xcalloc(m, sizeof(BrepBigRat[3]));
            for (u32 j = 0; j < m; j++) {
                for (int c = 0; c < 3; c++) {
                    br_init(&cap0[j][c]); br_copy(&cap0[j][c], &M[m - 1u - j][c]);
                    br_init(&cap1[j][c]); br_copy(&cap1[j][c], &M[(size_t)n_segs * m + j][c]);
                }
            }
            ok &= ff_raw_add_planar_poly_q(&raw, cap0, m);
            ok &= ff_raw_add_planar_poly_q(&raw, cap1, m);
            for (u32 j = 0; j < m; j++) for (int c = 0; c < 3; c++) { br_clear(&cap0[j][c]); br_clear(&cap1[j][c]); }
            free(cap0); free(cap1);
        }
    }

    for (u32 idx = 0; idx < n_joints * m; idx++) for (int c = 0; c < 3; c++) br_clear(&M[idx][c]);
    free(M);
    for (u32 i = 0; i < n_pts; i++) for (int c = 0; c < 3; c++) br_clear(&P_q[i][c]);
    for (u32 i = 0; i < n_joints; i++) for (int c = 0; c < 3; c++) br_clear(&n_q[i][c]);
    free(P_q); free(n_q);
    for (int c = 0; c < 3; c++) { br_clear(&d0_q[c]); br_clear(&diff[c]); }
    br_clear(&den0); br_clear(&num0); br_clear(&tq); br_clear(&tmp);
    free(prof2d); free(P_d); free(d_u); free(n_pl);

    if (!ok) { brep_shell_free(&raw); return BREP_ERR_DEGENERATE; }
    u64 rc = ff_raw_finalize_certified(out, &raw);
    if (rc != BREP_OK) return rc;
    u64 vrc = ff_verify_shell_into_report(ctx, out, 0u, rep);
    if (vrc != BREP_OK) brep_shell_free(out);
    return vrc;
}

/* ============================================================================
 * 3. Op 3b: `brep_pipe_sweep_cubic_rail` (Hardened Pure-C11 Track-6 Bishop RMF!)
 * ============================================================================ */

u64 brep_pipe_sweep_cubic_rail(BrepCtx *ctx,
                               BrepFreeformSolid *out,
                               const double rail_ctrl[4][3],
                               const BrepFfLoop2D *profile,
                               u32 n_stations,
                               BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!out || !rail_ctrl || !profile) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid cubic rail args"); }
        return BREP_ERR_DEGENERATE;
    }
    for (int i = 0; i < 4; i++) {
        if (!ff_vec3_finite(rail_ctrl[i])) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-finite rail control point"); }
            return BREP_ERR_DEGENERATE;
        }
    }
    brep_freeform_solid_init(out, BREP_NF_Q);
    if (n_stations < 2u) n_stations = 4u;
    if (n_stations > 16u) n_stations = 16u;

    FfRatSeg2D *prof = NULL;
    u32 n_prof = 0u;
    if (!ff_loop_to_rat_segs2d(profile, &prof, &n_prof)) {
        brep_freeform_solid_free(out);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid or open sweep profile"); }
        return BREP_ERR_DEGENERATE;
    }

    const BrepNumField *nf = &out->nf;
    BrepVec3Nf G[4];
    for (int i = 0; i < 4; i++) { ff_v3_init(&G[i], 1u); ff_v3_set_snap(&G[i], 1u, rail_ctrl[i], 1000LL); }

    /* Propagate Wang et al. (2008) double-reflection Bishop RMF over n_stations * 64 substeps */
    const u32 SUBS = 64u;
    u32 n_steps = n_stations * SUBS;
    double (*rP)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));
    double (*rT)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));
    double (*rN)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));
    double (*rB)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));
    double (*rdP)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));
    double (*rdT)[3] = (double (*)[3])ff_xcalloc(n_steps + 1u, sizeof(double[3]));

    bool rail_ok = true;
    for (u32 i = 0; i <= n_steps; i++) {
        double t = (double)i / (double)n_steps;
        double s = 1.0 - t;
        double B[4]   = { s*s*s, 3.0*s*s*t, 3.0*s*t*t, t*t*t };
        double dB[4]  = { -3.0*s*s, 3.0*s*(s - 2.0*t), 3.0*t*(2.0*s - t), 3.0*t*t };
        double ddB[4] = { 6.0*s, 6.0*(3.0*t - 2.0), 6.0*(1.0 - 3.0*t), 6.0*t };
        double ddP[3] = { 0.0, 0.0, 0.0 };
        for (int k = 0; k < 4; k++) {
            for (int c = 0; c < 3; c++) {
                rP[i][c]  += B[k]   * rail_ctrl[k][c];
                rdP[i][c] += dB[k]  * rail_ctrl[k][c];
                ddP[c]    += ddB[k] * rail_ctrl[k][c];
            }
        }
        double spd = ff_norm3(rdP[i]);
        if (spd < 1e-8) { rail_ok = false; break; }
        for (int c = 0; c < 3; c++) rT[i][c] = rdP[i][c] / spd;
        double ddt = ff_dot3(ddP, rT[i]);
        for (int c = 0; c < 3; c++) rdT[i][c] = (ddP[c] - ddt * rT[i][c]) / spd;

        if (i == 0u) {
            double ref[3] = { (fabs(rT[0][1]) < 0.9) ? 0.0 : 1.0, (fabs(rT[0][1]) < 0.9) ? 1.0 : 0.0, 0.0 };
            double dot_r = ff_dot3(ref, rT[0]);
            for (int c = 0; c < 3; c++) rN[0][c] = ref[c] - dot_r * rT[0][c];
            ff_unit3(rN[0], rN[0]);
            ff_cross3(rT[0], rN[0], rB[0]);
            ff_unit3(rB[0], rB[0]);
        } else {
            double v1[3] = { rP[i][0]-rP[i-1u][0], rP[i][1]-rP[i-1u][1], rP[i][2]-rP[i-1u][2] };
            double c1 = ff_dot3(v1, v1);
            if (c1 < 1e-24) { memcpy(rN[i], rN[i-1u], 24); memcpy(rB[i], rB[i-1u], 24); continue; }
            double tL[3], nL[3];
            double d1t = (2.0 / c1) * ff_dot3(v1, rT[i-1u]);
            double d1n = (2.0 / c1) * ff_dot3(v1, rN[i-1u]);
            for (int c = 0; c < 3; c++) { tL[c] = rT[i-1u][c] - d1t * v1[c]; nL[c] = rN[i-1u][c] - d1n * v1[c]; }
            double v2[3] = { rT[i][0] - tL[0], rT[i][1] - tL[1], rT[i][2] - tL[2] };
            double c2 = ff_dot3(v2, v2);
            if (c2 > 1e-24) {
                double d2n = (2.0 / c2) * ff_dot3(v2, nL);
                for (int c = 0; c < 3; c++) rN[i][c] = nL[c] - d2n * v2[c];
            } else {
                memcpy(rN[i], nL, 24);
            }
            double dnt = ff_dot3(rN[i], rT[i]);
            for (int c = 0; c < 3; c++) rN[i][c] -= dnt * rT[i][c];
            ff_unit3(rN[i], rN[i]);
            ff_cross3(rT[i], rN[i], rB[i]);
            ff_unit3(rB[i], rB[i]);
        }
    }

    if (!rail_ok) {
        free(rP); free(rT); free(rN); free(rB); free(rdP); free(rdT);
        for (int i = 0; i < 4; i++) ff_v3_clear(&G[i]);
        for (u32 k = 0; k < n_prof; k++) ff_rseg2_clear(&prof[k]);
        free(prof); brep_freeform_solid_free(out);
        return BREP_ERR_DEGENERATE;
    }

    /* Build exact SO(3, Q) rational station frames st[0..n_stations] */
    typedef struct { BrepVec3Nf P, N, B, T; double spd, ndt, bdt; } FfStation;
    FfStation *st = (FfStation *)ff_xcalloc(n_stations + 1u, sizeof(FfStation));
    BrepBigRat t_q, s_q, one, r3, Bq[4], tmp_r;
    br_init(&t_q); br_init(&s_q); br_init(&one); br_init(&r3); br_init(&tmp_r);
    br_set_i64(&one, 1, 1); br_set_i64(&r3, 3, 1);
    for (int i = 0; i < 4; i++) br_init(&Bq[i]);
    BrepVec3Nf tv; ff_v3_init(&tv, 1u);

    for (u32 m = 0; m <= n_stations; m++) {
        u32 idx = m * SUBS;
        ff_v3_init(&st[m].P, 1u); ff_v3_init(&st[m].N, 1u); ff_v3_init(&st[m].B, 1u); ff_v3_init(&st[m].T, 1u);
        br_set_i64(&t_q, (i64)m, (i64)n_stations);
        br_sub(&s_q, &one, &t_q);
        br_mul(&tmp_r, &s_q, &s_q); br_mul(&Bq[0], &tmp_r, &s_q);
        br_mul(&Bq[1], &r3, &tmp_r); br_mul(&Bq[1], &Bq[1], &t_q);
        br_mul(&tmp_r, &t_q, &t_q); br_mul(&Bq[2], &r3, &s_q); br_mul(&Bq[2], &Bq[2], &tmp_r);
        br_mul(&Bq[3], &tmp_r, &t_q);
        ff_v3_set_i64(&st[m].P, 1u, 0, 0, 0);
        for (int k = 0; k < 4; k++) {
            ff_v3_scale_rat(&tv, nf, &G[k], &Bq[k]);
            ff_v3_add(&st[m].P, nf, &st[m].P, &tv);
        }
        ff_snap_so3_q(rN[idx], rB[idx], rT[idx], &st[m].N, &st[m].B, &st[m].T, 1000LL);
        st[m].spd = ff_norm3(rdP[idx]);
        st[m].ndt = ff_dot3(rN[idx], rdT[idx]);
        st[m].bdt = ff_dot3(rB[idx], rdT[idx]);
    }
    free(rP); free(rT); free(rN); free(rB); free(rdP); free(rdT);
    for (int i = 0; i < 4; i++) { br_clear(&Bq[i]); ff_v3_clear(&G[i]); }
    br_clear(&t_q); br_clear(&s_q); br_clear(&one); br_clear(&r3); br_clear(&tmp_r);

    /* Build n_stations x n_prof exact C^1-joined swept rational Bezier patches */
    BrepFfPatch *swept = (BrepFfPatch *)ff_xcalloc((size_t)n_stations * (size_t)n_prof, sizeof(BrepFfPatch));
    BrepVec3Nf P0, P1, H0, H1, t1, t2;
    ff_v3_init(&P0, 1u); ff_v3_init(&P1, 1u); ff_v3_init(&H0, 1u); ff_v3_init(&H1, 1u);
    ff_v3_init(&t1, 1u); ff_v3_init(&t2, 1u);
    BrepBigRat h_q; br_init(&h_q);

    bool sweep_fold = false;
    for (u32 m = 0; m < n_stations && !sweep_fold; m++) {
        for (u32 k = 0; k < n_prof && !sweep_fold; k++) {
            BrepFfPatch *p = &swept[(size_t)m * n_prof + k];
            ff_patch_init(p, 1u, BREP_FF_PATCH_BEZIER);
            p->deg_u = prof[k].deg;
            p->deg_v = 3;
            p->is_rational = (prof[k].deg == 2);
            for (int i = 0; i <= prof[k].deg; i++) {
                ff_v3_scale_rat(&t1, nf, &st[m].N, &prof[k].u[i]);
                ff_v3_scale_rat(&t2, nf, &st[m].B, &prof[k].v[i]);
                ff_v3_add(&P0, nf, &t1, &t2); ff_v3_add(&P0, nf, &st[m].P, &P0);

                ff_v3_scale_rat(&t1, nf, &st[m + 1u].N, &prof[k].u[i]);
                ff_v3_scale_rat(&t2, nf, &st[m + 1u].B, &prof[k].v[i]);
                ff_v3_add(&P1, nf, &t1, &t2); ff_v3_add(&P1, nf, &st[m + 1u].P, &P1);

                double pu = br_to_double(&prof[k].u[i]), pv = br_to_double(&prof[k].v[i]);
                double sp0 = st[m].spd - pu * st[m].ndt - pv * st[m].bdt;
                double sp1 = st[m + 1u].spd - pu * st[m + 1u].ndt - pv * st[m + 1u].bdt;
                /* P2-4: Fail closed on curvature-center foldback (no artificial 0.25 distortion floor!) */
                if (!isfinite(sp0) || !isfinite(sp1) || sp0 <= 1e-6 || sp1 <= 1e-6) {
                    sweep_fold = true;
                    break;
                }
                ff_br_snap(&h_q, sp0 / (3.0 * (double)n_stations), 1000LL);
                ff_v3_scale_rat(&H0, nf, &st[m].T, &h_q);
                ff_br_snap(&h_q, sp1 / (3.0 * (double)n_stations), 1000LL);
                ff_v3_scale_rat(&H1, nf, &st[m + 1u].T, &h_q);

                ff_v3_copy(&p->ctrl[i][0], &P0);
                ff_v3_add(&p->ctrl[i][1], nf, &P0, &H0);
                ff_v3_sub(&p->ctrl[i][2], nf, &P1, &H1);
                ff_v3_copy(&p->ctrl[i][3], &P1);
                for (int j = 0; j <= 3; j++) br_copy(&p->w[i][j], &prof[k].w[i]);
            }
        }
    }
    br_clear(&h_q);
    ff_v3_clear(&P0); ff_v3_clear(&P1); ff_v3_clear(&H0); ff_v3_clear(&H1);
    ff_v3_clear(&t1); ff_v3_clear(&t2);
    if (sweep_fold) {
        for (u32 idx = 0; idx < n_stations * n_prof; idx++) ff_patch_clear(&swept[idx]);
        free(swept);
        for (u32 m = 0; m <= n_stations; m++) {
            ff_v3_clear(&st[m].P); ff_v3_clear(&st[m].N); ff_v3_clear(&st[m].B); ff_v3_clear(&st[m].T);
        }
        free(st);
        for (u32 k = 0; k < n_prof; k++) ff_rseg2_clear(&prof[k]);
        free(prof); ff_v3_clear(&tv); brep_freeform_solid_free(out);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "cubic rail curvature foldback (profile exceeds bend radius)"); }
        return BREP_ERR_DEGENERATE;
    }

    /* Register canonical vertices & shared GeomCurves */
    u32 *v_st = (u32 *)ff_xcalloc((size_t)(n_stations + 1u) * n_prof, sizeof(u32));
    for (u32 m = 0; m <= n_stations; m++) {
        for (u32 k = 0; k < n_prof; k++) {
            const BrepVec3Nf *pt = (m < n_stations) ? &swept[(size_t)m * n_prof + k].ctrl[0][0]
                                                    : &swept[(size_t)(m - 1u) * n_prof + k].ctrl[0][3];
            v_st[(size_t)m * n_prof + k] = ff_solid_add_vert(out, pt);
        }
    }

    const u32 NU_CRV = 12u, NV = 10u;
    u32 *c_prof = (u32 *)ff_xcalloc((size_t)(n_stations + 1u) * n_prof, sizeof(u32));
    u32 *c_long = (u32 *)ff_xcalloc((size_t)n_stations * n_prof, sizeof(u32));
    for (u32 m = 0; m <= n_stations; m++) {
        for (u32 k = 0; k < n_prof; k++) {
            u32 kn = (k + 1u) % n_prof;
            u32 va = v_st[(size_t)m * n_prof + k], vb = v_st[(size_t)m * n_prof + kn];
            if (prof[k].deg == 1) {
                c_prof[(size_t)m * n_prof + k] = ff_solid_add_line_curve(out, va, vb);
            } else {
                BrepFfRatCurve3 iso;
                const BrepFfPatch *sp = (m < n_stations) ? &swept[(size_t)m * n_prof + k]
                                                         : &swept[(size_t)(m - 1u) * n_prof + k];
                ff_extract_patch_iso(sp, 1u, (m < n_stations) ? 0 : 2, &iso);
                c_prof[(size_t)m * n_prof + k] = ff_solid_add_rat_curve(out, va, vb, &iso, NU_CRV);
                ff_rcurve_clear(&iso);
            }
        }
    }
    for (u32 m = 0; m < n_stations; m++) {
        for (u32 k = 0; k < n_prof; k++) {
            BrepFfRatCurve3 iso;
            ff_extract_patch_iso(&swept[(size_t)m * n_prof + k], 1u, 3, &iso);
            c_long[(size_t)m * n_prof + k] = ff_solid_add_rat_curve(out,
                v_st[(size_t)m * n_prof + k], v_st[(size_t)(m + 1u) * n_prof + k], &iso, NV);
            ff_rcurve_clear(&iso);
        }
    }

    const bool rect_r[4] = { false, false, true, true };
    for (u32 m = 0; m < n_stations; m++) {
        for (u32 k = 0; k < n_prof; k++) {
            u32 kn = (k + 1u) % n_prof;
            u32 cids[4] = {
                c_prof[(size_t)m * n_prof + k],
                c_long[(size_t)m * n_prof + kn],
                c_prof[(size_t)(m + 1u) * n_prof + k],
                c_long[(size_t)m * n_prof + k]
            };
            ff_solid_add_rect_bezier_face(out, &swept[(size_t)m * n_prof + k],
                                          cids, rect_r, (prof[k].deg == 1) ? 1u : NU_CRV, NV);
            ff_patch_clear(&swept[(size_t)m * n_prof + k]);
        }
    }
    free(swept);

    /* Start & End planar caps */
    u32 *cap_c = (u32 *)ff_xcalloc(n_prof, sizeof(u32));
    bool *cap_r = (bool *)ff_xcalloc(n_prof, sizeof(bool));
    {
        BrepFfPatch pl; ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        BrepBigRat neg1; br_init(&neg1); br_set_i64(&neg1, -1, 1);
        ff_v3_copy(&pl.origin, &st[0].P);
        ff_v3_copy(&pl.e1, &st[0].B); ff_v3_copy(&pl.e2, &st[0].N);
        ff_v3_scale_rat(&pl.axis, nf, &st[0].T, &neg1);
        br_clear(&neg1);
        for (u32 s = 0; s < n_prof; s++) { cap_c[s] = c_prof[n_prof - 1u - s]; cap_r[s] = true; }
        BrepFfFaceLoop lp = { false, n_prof, cap_c, cap_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    {
        BrepFfPatch pl; ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_copy(&pl.origin, &st[n_stations].P);
        ff_v3_copy(&pl.e1, &st[n_stations].N); ff_v3_copy(&pl.e2, &st[n_stations].B);
        ff_v3_copy(&pl.axis, &st[n_stations].T);
        for (u32 s = 0; s < n_prof; s++) { cap_c[s] = c_prof[(size_t)n_stations * n_prof + s]; cap_r[s] = false; }
        BrepFfFaceLoop lp = { false, n_prof, cap_c, cap_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    free(cap_c); free(cap_r);
    free(v_st); free(c_prof); free(c_long);
    for (u32 m = 0; m <= n_stations; m++) {
        ff_v3_clear(&st[m].P); ff_v3_clear(&st[m].N); ff_v3_clear(&st[m].B); ff_v3_clear(&st[m].T);
    }
    free(st);
    for (u32 k = 0; k < n_prof; k++) ff_rseg2_clear(&prof[k]);
    free(prof);
    ff_v3_clear(&tv);

    u64 vrc = brep_freeform_solid_verify_x64(ctx, out, rep);
    if (vrc != BREP_OK) { brep_freeform_solid_free(out); return vrc; }

#ifdef BREP_LINK_VERIFIED_X64_CERTS
    /* Live verified x86-64 NativeBRepBezierCert verification of the exact 3D cubic rail
     * respecting exact BezierCert bounds (P1-5: handles fractional rails like 12.33 cleanly!). */
    {
        BrepFfRatCurve3 rail_c;
        ff_rcurve_init(&rail_c, 1u, 3);
        double rmin[3] = { 1e300, 1e300, 1e300 }, rmax[3] = { -1e300, -1e300, -1e300 };
        for (int k = 0; k < 4; k++) {
            ff_v3_set_snap(&rail_c.ctrl[k], 1u, rail_ctrl[k], 1000LL);
            for (int c = 0; c < 3; c++) {
                if (rail_ctrl[k][c] < rmin[c]) rmin[c] = rail_ctrl[k][c];
                if (rail_ctrl[k][c] > rmax[c]) rmax[c] = rail_ctrl[k][c];
            }
        }
        i64 ro[3] = { (i64)floor(rmin[0]), (i64)floor(rmin[1]), (i64)floor(rmin[2]) };
        BrepX64RatCtrlPt rc4[4];
        i64 csc = 1;
        int cvt = ff_rat_ctrl_net_to_x64(&out->nf, rail_c.ctrl, rail_c.w, 4u, ro, 1048576LL, 1073741824LL, rc4, &csc);
        if (cvt > 0) {
            BrepX64BezierBox3 box; memset(&box, 0, sizeof(box)); box.scale_den = 1;
            box.xmin = (i64)floor((rmin[0] - (double)ro[0]) * (double)csc) - 2;
            box.xmax = (i64)ceil ((rmax[0] - (double)ro[0]) * (double)csc) + 2;
            box.ymin = (i64)floor((rmin[1] - (double)ro[1]) * (double)csc) - 2;
            box.ymax = (i64)ceil ((rmax[1] - (double)ro[1]) * (double)csc) + 2;
            box.zmin = (i64)floor((rmin[2] - (double)ro[2]) * (double)csc) - 2;
            box.zmax = (i64)ceil ((rmax[2] - (double)ro[2]) * (double)csc) + 2;
            bool rok = (leanqbe_brep_bezier_check_ctrl_net_box(rc4, 4ULL, &box) == BREP_BEZIER_OK);
            u32 added = rok ? 1u : 0u;
            if (rok && cvt == 1) {
                /* Exact de Casteljau midpoint & split check ONLY when values satisfy BezierCert preconditions! */
                bool fits20 = true;
                for (int k = 0; k < 4; k++) {
                    if (rc4[k].w > 1048576LL || llabs(rc4[k].wx) > 1048576LL ||
                        llabs(rc4[k].wy) > 1048576LL || llabs(rc4[k].wz) > 1048576LL) { fits20 = false; break; }
                }
                if (fits20) {
                    BrepX64RatCtrlPt mid = {
                        rc4[0].wx + 3*rc4[1].wx + 3*rc4[2].wx + rc4[3].wx,
                        rc4[0].wy + 3*rc4[1].wy + 3*rc4[2].wy + rc4[3].wy,
                        rc4[0].wz + 3*rc4[1].wz + 3*rc4[2].wz + rc4[3].wz,
                        rc4[0].w  + 3*rc4[1].w  + 3*rc4[2].w  + rc4[3].w
                    };
                    i64 gm = ff_gcd_i64(ff_gcd_i64(mid.wx, mid.wy), ff_gcd_i64(mid.wz, mid.w));
                    BrepX64RatCtrlPt mid_red = { mid.wx/gm, mid.wy/gm, mid.wz/gm, mid.w/gm };
                    if (mid_red.w <= 1048576LL && llabs(mid_red.wx) <= 1048576LL &&
                        llabs(mid_red.wy) <= 1048576LL && llabs(mid_red.wz) <= 1048576LL) {
                        rok &= (leanqbe_brep_bezier_check_de_casteljau_mid(rc4, &mid_red) == BREP_BEZIER_OK);
                        if (rok) added++;
                    }
                    /* Exact de Casteljau half-curves L[4], R[4] (reduced by per-point GCD for c1_join <= 16384!) */
                    BrepX64RatCtrlPt L[4] = {
                        { 8*rc4[0].wx, 8*rc4[0].wy, 8*rc4[0].wz, 8*rc4[0].w },
                        { 4*(rc4[0].wx+rc4[1].wx), 4*(rc4[0].wy+rc4[1].wy), 4*(rc4[0].wz+rc4[1].wz), 4*(rc4[0].w+rc4[1].w) },
                        { 2*(rc4[0].wx+2*rc4[1].wx+rc4[2].wx), 2*(rc4[0].wy+2*rc4[1].wy+rc4[2].wy), 2*(rc4[0].wz+2*rc4[1].wz+rc4[2].wz), 2*(rc4[0].w+2*rc4[1].w+rc4[2].w) },
                        mid
                    };
                    BrepX64RatCtrlPt R[4] = {
                        mid,
                        { 2*(rc4[1].wx+2*rc4[2].wx+rc4[3].wx), 2*(rc4[1].wy+2*rc4[2].wy+rc4[3].wy), 2*(rc4[1].wz+2*rc4[2].wz+rc4[3].wz), 2*(rc4[1].w+2*rc4[2].w+rc4[3].w) },
                        { 4*(rc4[2].wx+rc4[3].wx), 4*(rc4[2].wy+rc4[3].wy), 4*(rc4[2].wz+rc4[3].wz), 4*(rc4[2].w+rc4[3].w) },
                        { 8*rc4[3].wx, 8*rc4[3].wy, 8*rc4[3].wz, 8*rc4[3].w }
                    };
                    bool fits14 = true;
                    for (int k = 0; k < 4; k++) {
                        i64 gl = ff_gcd_i64(ff_gcd_i64(L[k].wx, L[k].wy), ff_gcd_i64(L[k].wz, L[k].w));
                        L[k].wx /= gl; L[k].wy /= gl; L[k].wz /= gl; L[k].w /= gl;
                        i64 gr = ff_gcd_i64(ff_gcd_i64(R[k].wx, R[k].wy), ff_gcd_i64(R[k].wz, R[k].w));
                        R[k].wx /= gr; R[k].wy /= gr; R[k].wz /= gr; R[k].w /= gr;
                        if (L[k].w > 16384LL || R[k].w > 16384LL ||
                            llabs(L[k].wx) > 16384LL || llabs(L[k].wy) > 16384LL || llabs(L[k].wz) > 16384LL ||
                            llabs(R[k].wx) > 16384LL || llabs(R[k].wy) > 16384LL || llabs(R[k].wz) > 16384LL) {
                            fits14 = false;
                        }
                    }
                    if (fits14) {
                        rok &= (leanqbe_brep_bezier_check_c1_join(L, R) == BREP_BEZIER_OK);
                        if (rok) added++;
                    }
                }
            }
            if (!rok) {
                brep_freeform_solid_free(out);
                ff_rcurve_clear(&rail_c);
                if (rep) { rep->status = BREP_ERR_CERT_FAIL; rep->bezier_cert_ok = false; }
                return BREP_ERR_CERT_FAIL;
            }
            if (rep) rep->n_bezier_checks += added;
        }
        ff_rcurve_clear(&rail_c);
    }
#endif
    return BREP_OK;
}
