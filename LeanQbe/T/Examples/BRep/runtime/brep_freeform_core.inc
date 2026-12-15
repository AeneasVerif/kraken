/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_core.inc — Pure-C11 Exact Rational Bezier/NURBS B-Rep Engine
 * (`BrepFreeformSolid`), Exact Planar Ear-Clipping Triangulation with Holes,
 * Raw BrepShell Helper Constructors, Live Verified x86-64 Topology/Mesh/Bezier
 * Certification, and FreeCAD 1.1.3 / OCCT 7.9.2 AP214 STEP Exporter.
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 1. Allocation, Rational, Number-Field, & Exact Vector Helpers
 * ============================================================================ */

static void *ff_xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_freeform: OOM\n"); abort(); }
    return p;
}

static void *ff_xrealloc(void *ptr, size_t sz) {
    void *p = realloc(ptr, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_freeform: OOM\n"); abort(); }
    return p;
}

static double ff_dot3(const double a[3], const double b[3]) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static void ff_cross3(const double a[3], const double b[3], double out[3]) {
    double x = a[1] * b[2] - a[2] * b[1];
    double y = a[2] * b[0] - a[0] * b[2];
    double z = a[0] * b[1] - a[1] * b[0];
    out[0] = x; out[1] = y; out[2] = z;
}

static double ff_norm3(const double a[3]) {
    return sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]);
}

static bool ff_unit3(const double a[3], double out[3]) {
    double l = ff_norm3(a);
    if (!(l > 1e-30)) { out[0] = 0.0; out[1] = 0.0; out[2] = 1.0; return false; }
    out[0] = a[0] / l; out[1] = a[1] / l; out[2] = a[2] / l;
    return true;
}

static double ff_dist3(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return sqrt(dx * dx + dy * dy + dz * dz);
}

static bool ff_vec2_finite(const double p[2]) {
    return p && isfinite(p[0]) && isfinite(p[1]);
}

static bool ff_vec3_finite(const double p[3]) {
    return p && isfinite(p[0]) && isfinite(p[1]) && isfinite(p[2]);
}

static bool ff_wp_valid(const BrepFfWorkplane *wp) {
    if (!wp || !ff_vec3_finite(wp->origin) || !ff_vec3_finite(wp->u_vec) ||
        !ff_vec3_finite(wp->v_vec) || !ff_vec3_finite(wp->normal)) return false;
    return (ff_norm3(wp->u_vec) > 1e-12 && ff_norm3(wp->v_vec) > 1e-12 && ff_norm3(wp->normal) > 1e-12);
}

/* Strict fail-closed 2D loop validator (P0-4, P1-6, P1-7): finite coords, positive circle radius,
 * non-NULL segs with n_segs >= 2, and strictly closed contour (gap <= 1e-5)! */
static bool ff_loop_valid(const BrepFfLoop2D *lp) {
    if (!lp) return false;
    if (lp->is_circle) {
        return ff_vec2_finite(lp->circle_center) && isfinite(lp->circle_radius) && (lp->circle_radius > 1e-8);
    }
    if (!lp->segs || lp->n_segs < 2u) return false;
    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepFfSeg2D *s = &lp->segs[i];
        if (!ff_vec2_finite(s->p0) || !ff_vec2_finite(s->p1)) return false;
        if (s->kind == BREP_FF_SEG_ARC) {
            if (!ff_vec2_finite(s->center)) return false;
            double r0 = hypot(s->p0[0] - s->center[0], s->p0[1] - s->center[1]);
            double r1 = hypot(s->p1[0] - s->center[0], s->p1[1] - s->center[1]);
            if (!(r0 > 1e-8) || !(r1 > 1e-8) || fabs(r0 - r1) > 1e-2 * fmax(1.0, r0)) return false;
        } else if (s->kind == BREP_FF_SEG_BEZIER2D) {
            if (!ff_vec2_finite(s->c1) || !ff_vec2_finite(s->c2)) return false;
        } else if (s->kind != BREP_FF_SEG_LINE) {
            return false;
        }
        /* Strict contour closure check (P1-7): never silently teleport-close open contours! */
        const BrepFfSeg2D *sn = &lp->segs[(i + 1u) % lp->n_segs];
        double gap = hypot(s->p1[0] - sn->p0[0], s->p1[1] - sn->p0[1]);
        if (!isfinite(gap) || gap > 1e-5) return false;
    }
    return true;
}

static void ff_br_snap(BrepBigRat *out, double v, i64 max_den) {
    if (!isfinite(v) || fabs(v) < 1e-13) { br_set_i64(out, 0, 1); return; }
    if (fabs(v) > 1e12) { br_set_double_exact(out, v); return; }
    /* First try exact continued-fraction snap for clean rationals (e.g. 1/3, 3/5, integers);
     * if irrational (e.g. cos(22.5 deg)), round cleanly to /max_den instead of 53-bit dyadic! */
    br_snap_from_double(out, v, max_den, 1e-9);
    if (out->den.len > 1u || (out->den.len == 1u &&
        ((out->den.cap > 0u ? out->den.limbs[0] : out->den.inline_limbs[0]) > (u32)max_den))) {
        i64 den = (max_den > 0 && max_den <= 1000000LL) ? max_den : 10000LL;
        double scaled = v * (double)den;
        if (isfinite(scaled) && fabs(scaled) < 4.5e18) {
            i64 num = (i64)llround(scaled);
            br_set_i64(out, num, den);
        }
    }
}

static void ff_v3_init(BrepVec3Nf *v, u32 deg) {
    nfe_init(&v->x, deg); nfe_init(&v->y, deg); nfe_init(&v->z, deg);
}

static void ff_v3_clear(BrepVec3Nf *v) {
    nfe_clear(&v->x); nfe_clear(&v->y); nfe_clear(&v->z);
}

static void ff_v3_copy(BrepVec3Nf *dst, const BrepVec3Nf *src) {
    nfe_copy(&dst->x, &src->x); nfe_copy(&dst->y, &src->y); nfe_copy(&dst->z, &src->z);
}

static void ff_v3_set_i64(BrepVec3Nf *v, u32 deg, i64 x, i64 y, i64 z) {
    nfe_set_i64(&v->x, deg, x, 1);
    nfe_set_i64(&v->y, deg, y, 1);
    nfe_set_i64(&v->z, deg, z, 1);
}

static void ff_v3_set_rat3(BrepVec3Nf *v, u32 deg, const BrepBigRat p[3]) {
    nfe_set_rat(&v->x, deg, &p[0]);
    nfe_set_rat(&v->y, deg, &p[1]);
    nfe_set_rat(&v->z, deg, &p[2]);
}

static void ff_v3_set_q3(BrepVec3Nf *v, u32 deg,
                         const BrepBigRat *x, const BrepBigRat *y, const BrepBigRat *z) {
    nfe_set_rat(&v->x, deg, x);
    nfe_set_rat(&v->y, deg, y);
    nfe_set_rat(&v->z, deg, z);
}

static void ff_v3_set_snap(BrepVec3Nf *v, u32 deg, const double p[3], i64 max_den) {
    BrepBigRat r[3];
    for (int c = 0; c < 3; c++) { br_init(&r[c]); ff_br_snap(&r[c], p[c], max_den); }
    ff_v3_set_rat3(v, deg, r);
    for (int c = 0; c < 3; c++) br_clear(&r[c]);
}

static void ff_v3_add(BrepVec3Nf *out, const BrepNumField *nf,
                      const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_add(&out->x, nf, &a->x, &b->x);
    nfe_add(&out->y, nf, &a->y, &b->y);
    nfe_add(&out->z, nf, &a->z, &b->z);
}

static void ff_v3_sub(BrepVec3Nf *out, const BrepNumField *nf,
                      const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_sub(&out->x, nf, &a->x, &b->x);
    nfe_sub(&out->y, nf, &a->y, &b->y);
    nfe_sub(&out->z, nf, &a->z, &b->z);
}

static void ff_v3_scale_rat(BrepVec3Nf *out, const BrepNumField *nf,
                            const BrepVec3Nf *a, const BrepBigRat *s) {
    BrepNfElem sn; nfe_init(&sn, nf->deg); nfe_set_rat(&sn, nf->deg, s);
    nfe_mul(&out->x, nf, &a->x, &sn);
    nfe_mul(&out->y, nf, &a->y, &sn);
    nfe_mul(&out->z, nf, &a->z, &sn);
    nfe_clear(&sn);
}

static void ff_v3_lerp_rat(BrepVec3Nf *out, const BrepNumField *nf,
                           const BrepVec3Nf *a, const BrepVec3Nf *b,
                           const BrepBigRat *t) {
    BrepBigRat one, s; br_init(&one); br_init(&s);
    br_set_i64(&one, 1, 1); br_sub(&s, &one, t);
    BrepVec3Nf p1, p2; ff_v3_init(&p1, nf->deg); ff_v3_init(&p2, nf->deg);
    ff_v3_scale_rat(&p1, nf, a, &s);
    ff_v3_scale_rat(&p2, nf, b, t);
    ff_v3_add(out, nf, &p1, &p2);
    ff_v3_clear(&p1); ff_v3_clear(&p2);
    br_clear(&one); br_clear(&s);
}

static bool ff_v3_eq(const BrepNumField *nf, const BrepVec3Nf *a, const BrepVec3Nf *b) {
    BrepVec3Nf d; ff_v3_init(&d, nf->deg);
    ff_v3_sub(&d, nf, a, b);
    bool eq = nfe_is_zero(&d.x) && nfe_is_zero(&d.y) && nfe_is_zero(&d.z);
    ff_v3_clear(&d);
    return eq;
}

static void ff_v3_to_dbl(const BrepNumField *nf, const BrepVec3Nf *v, double out[3]) {
    out[0] = nfe_to_double(nf, &v->x);
    out[1] = nfe_to_double(nf, &v->y);
    out[2] = nfe_to_double(nf, &v->z);
    for (int i = 0; i < 3; i++) if (out[i] == 0.0) out[i] = 0.0;
}

static void ff_v3_cross(BrepVec3Nf *out, const BrepNumField *nf,
                        const BrepVec3Nf *a, const BrepVec3Nf *b) {
    u32 d = nf->deg;
    BrepNfElem p1, p2, rx, ry, rz;
    nfe_init(&p1, d); nfe_init(&p2, d);
    nfe_init(&rx, d); nfe_init(&ry, d); nfe_init(&rz, d);
    nfe_mul(&p1, nf, &a->y, &b->z); nfe_mul(&p2, nf, &a->z, &b->y); nfe_sub(&rx, nf, &p1, &p2);
    nfe_mul(&p1, nf, &a->z, &b->x); nfe_mul(&p2, nf, &a->x, &b->z); nfe_sub(&ry, nf, &p1, &p2);
    nfe_mul(&p1, nf, &a->x, &b->y); nfe_mul(&p2, nf, &a->y, &b->x); nfe_sub(&rz, nf, &p1, &p2);
    nfe_copy(&out->x, &rx); nfe_copy(&out->y, &ry); nfe_copy(&out->z, &rz);
    nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&rx); nfe_clear(&ry); nfe_clear(&rz);
}

static void ff_v3_dot(BrepNfElem *out, const BrepNumField *nf,
                      const BrepVec3Nf *a, const BrepVec3Nf *b) {
    u32 d = nf->deg;
    BrepNfElem t1, t2, t3, s1;
    nfe_init(&t1, d); nfe_init(&t2, d); nfe_init(&t3, d); nfe_init(&s1, d);
    nfe_mul(&t1, nf, &a->x, &b->x);
    nfe_mul(&t2, nf, &a->y, &b->y);
    nfe_mul(&t3, nf, &a->z, &b->z);
    nfe_add(&s1, nf, &t1, &t2);
    nfe_add(out, nf, &s1, &t3);
    nfe_clear(&t1); nfe_clear(&t2); nfe_clear(&t3); nfe_clear(&s1);
}

/* ============================================================================
 * 2. Workplane Constructors
 * ============================================================================ */

void brep_ff_workplane_xy(BrepFfWorkplane *wp, double z) {
    if (!wp) return;
    wp->origin[0] = 0.0; wp->origin[1] = 0.0; wp->origin[2] = z;
    wp->u_vec[0] = 1.0; wp->u_vec[1] = 0.0; wp->u_vec[2] = 0.0;
    wp->v_vec[0] = 0.0; wp->v_vec[1] = 1.0; wp->v_vec[2] = 0.0;
    wp->normal[0] = 0.0; wp->normal[1] = 0.0; wp->normal[2] = 1.0;
}

void brep_ff_workplane_init(BrepFfWorkplane *wp,
                            const double origin[3],
                            const double u_vec[3],
                            const double v_vec[3]) {
    if (!wp) return;
    for (int c = 0; c < 3; c++) wp->origin[c] = (origin && isfinite(origin[c])) ? origin[c] : 0.0;
    double u[3] = { 1.0, 0.0, 0.0 }, v[3] = { 0.0, 1.0, 0.0 }, n[3] = { 0.0, 0.0, 1.0 };
    if (u_vec && ff_vec3_finite(u_vec)) ff_unit3(u_vec, u);
    bool have_v = false;
    if (v_vec && ff_vec3_finite(v_vec)) {
        double uv = ff_dot3(v_vec, u);
        double vp[3] = { v_vec[0] - uv * u[0], v_vec[1] - uv * u[1], v_vec[2] - uv * u[2] };
        have_v = ff_unit3(vp, v);
    }
    if (!have_v) {
        /* Guaranteed non-parallel orthonormal fallback (handles u || (0,0,1) or (0,1,0)!) */
        double ref[3] = { (fabs(u[0]) < 0.9) ? 1.0 : 0.0, (fabs(u[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
        double cr[3]; ff_cross3(u, ref, cr);
        ff_unit3(cr, v);
    }
    ff_cross3(u, v, n);
    ff_unit3(n, n);
    memcpy(wp->u_vec, u, 3u * sizeof(double));
    memcpy(wp->v_vec, v, 3u * sizeof(double));
    memcpy(wp->normal, n, 3u * sizeof(double));
}

/* ============================================================================
 * 3. Rational Bezier Curve & Patch Lifecycle + Evaluation (deg <= 3x3)
 * ============================================================================ */

static void ff_rcurve_init(BrepFfRatCurve3 *c, u32 deg_nf, int deg_crv) {
    memset(c, 0, sizeof(*c));
    c->deg = deg_crv;
    c->is_rational = false;
    for (int i = 0; i < 4; i++) {
        ff_v3_init(&c->ctrl[i], deg_nf);
        br_init(&c->w[i]);
        br_set_i64(&c->w[i], 1, 1);
    }
}

static void ff_rcurve_clear(BrepFfRatCurve3 *c) {
    for (int i = 0; i < 4; i++) {
        ff_v3_clear(&c->ctrl[i]);
        br_clear(&c->w[i]);
    }
}

static void ff_rcurve_copy(BrepFfRatCurve3 *dst, const BrepFfRatCurve3 *src, u32 deg_nf) {
    ff_rcurve_init(dst, deg_nf, src->deg);
    dst->is_rational = src->is_rational;
    for (int i = 0; i < 4; i++) {
        ff_v3_copy(&dst->ctrl[i], &src->ctrl[i]);
        br_copy(&dst->w[i], &src->w[i]);
    }
}

static void ff_patch_init(BrepFfPatch *p, u32 deg_nf, BrepFfPatchKind kind) {
    memset(p, 0, sizeof(*p));
    p->kind = kind;
    p->deg_u = 1; p->deg_v = 1;
    p->is_rational = false;
    ff_v3_init(&p->origin, deg_nf);
    ff_v3_init(&p->e1, deg_nf);
    ff_v3_init(&p->e2, deg_nf);
    ff_v3_init(&p->axis, deg_nf);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            ff_v3_init(&p->ctrl[i][j], deg_nf);
            br_init(&p->w[i][j]);
            br_set_i64(&p->w[i][j], 1, 1);
        }
    }
}

static void ff_patch_clear(BrepFfPatch *p) {
    ff_v3_clear(&p->origin); ff_v3_clear(&p->e1);
    ff_v3_clear(&p->e2); ff_v3_clear(&p->axis);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            ff_v3_clear(&p->ctrl[i][j]);
            br_clear(&p->w[i][j]);
        }
    }
}

static void ff_bernstein(int deg, double t, double B[4], double dB[4]) {
    double s = 1.0 - t;
    for (int i = 0; i < 4; i++) { B[i] = 0.0; dB[i] = 0.0; }
    if (deg == 1) {
        B[0] = s; B[1] = t; dB[0] = -1.0; dB[1] = 1.0;
    } else if (deg == 2) {
        B[0] = s * s; B[1] = 2.0 * s * t; B[2] = t * t;
        dB[0] = -2.0 * s; dB[1] = 2.0 * (s - t); dB[2] = 2.0 * t;
    } else {
        B[0] = s * s * s; B[1] = 3.0 * s * s * t; B[2] = 3.0 * s * t * t; B[3] = t * t * t;
        dB[0] = -3.0 * s * s; dB[1] = 3.0 * s * (s - 2.0 * t);
        dB[2] = 3.0 * t * (2.0 * s - t); dB[3] = 3.0 * t * t;
    }
}

static void ff_rcurve_eval_dbl(const BrepNumField *nf, const BrepFfRatCurve3 *c,
                               double t, double out[3]) {
    if (t <= 0.0) { ff_v3_to_dbl(nf, &c->ctrl[0], out); return; }
    if (t >= 1.0) { ff_v3_to_dbl(nf, &c->ctrl[c->deg], out); return; }
    double B[4], dB[4];
    ff_bernstein(c->deg, t, B, dB);
    double sw = 0.0, sx = 0.0, sy = 0.0, sz = 0.0;
    for (int i = 0; i <= c->deg; i++) {
        double bw = B[i] * br_to_double(&c->w[i]);
        double p[3]; ff_v3_to_dbl(nf, &c->ctrl[i], p);
        sw += bw; sx += bw * p[0]; sy += bw * p[1]; sz += bw * p[2];
    }
    double inv = (fabs(sw) > 1e-30) ? (1.0 / sw) : 1.0;
    out[0] = sx * inv; out[1] = sy * inv; out[2] = sz * inv;
    for (int i = 0; i < 3; i++) if (out[i] == 0.0) out[i] = 0.0;
}

static void ff_patch_eval_dbl(const BrepNumField *nf, const BrepFfPatch *p,
                              double u, double v, double pos[3], double nrm[3]) {
    double Bu[4], dBu[4], Bv[4], dBv[4];
    ff_bernstein(p->deg_u, u, Bu, dBu);
    ff_bernstein(p->deg_v, v, Bv, dBv);
    double sw = 0.0, sx = 0.0, sy = 0.0, sz = 0.0;
    double dsw_u = 0.0, dsx_u = 0.0, dsy_u = 0.0, dsz_u = 0.0;
    double dsw_v = 0.0, dsx_v = 0.0, dsy_v = 0.0, dsz_v = 0.0;
    for (int i = 0; i <= p->deg_u; i++) {
        for (int j = 0; j <= p->deg_v; j++) {
            double wij = br_to_double(&p->w[i][j]);
            double pt[3]; ff_v3_to_dbl(nf, &p->ctrl[i][j], pt);
            double b = Bu[i] * Bv[j] * wij;
            double bu = dBu[i] * Bv[j] * wij;
            double bv = Bu[i] * dBv[j] * wij;
            sw += b; sx += b * pt[0]; sy += b * pt[1]; sz += b * pt[2];
            dsw_u += bu; dsx_u += bu * pt[0]; dsy_u += bu * pt[1]; dsz_u += bu * pt[2];
            dsw_v += bv; dsx_v += bv * pt[0]; dsy_v += bv * pt[1]; dsz_v += bv * pt[2];
        }
    }
    double inv = (fabs(sw) > 1e-30) ? (1.0 / sw) : 1.0;
    pos[0] = sx * inv; pos[1] = sy * inv; pos[2] = sz * inv;
    for (int k = 0; k < 3; k++) if (pos[k] == 0.0) pos[k] = 0.0;
    if (nrm) {
        double du[3] = { (dsx_u - dsw_u * pos[0]) * inv, (dsy_u - dsw_u * pos[1]) * inv, (dsz_u - dsw_u * pos[2]) * inv };
        double dv[3] = { (dsx_v - dsw_v * pos[0]) * inv, (dsy_v - dsw_v * pos[1]) * inv, (dsz_v - dsw_v * pos[2]) * inv };
        double cr[3]; ff_cross3(du, dv, cr);
        ff_unit3(cr, nrm);
    }
}

/* Extract boundary iso-curve from BEZIER patch (edge 0: v=0 u:0->1, 1: u=1 v:0->1, 2: v=1 u:0->1, 3: u=0 v:0->1) */
static void ff_extract_patch_iso(const BrepFfPatch *p, u32 deg_nf, int edge, BrepFfRatCurve3 *out) {
    int deg = (edge == 0 || edge == 2) ? p->deg_u : p->deg_v;
    ff_rcurve_init(out, deg_nf, deg);
    for (int k = 0; k <= deg; k++) {
        int i = 0, j = 0;
        if (edge == 0) { i = k; j = 0; }
        else if (edge == 1) { i = p->deg_u; j = k; }
        else if (edge == 2) { i = k; j = p->deg_v; }
        else { i = 0; j = k; }
        ff_v3_copy(&out->ctrl[k], &p->ctrl[i][j]);
        br_copy(&out->w[k], &p->w[i][j]);
    }
    bool rat = false;
    for (int k = 1; k <= deg; k++) {
        if (br_cmp(&out->w[k], &out->w[0]) != 0) { rat = true; break; }
    }
    out->is_rational = rat;
}

/* Exact rational degree elevation of quadratic curve (deg=2) to cubic (deg=3) */
static void ff_elevate_quad_to_cubic(const BrepNumField *nf, const BrepFfRatCurve3 *q,
                                     BrepFfRatCurve3 *c_out) {
    u32 d = nf->deg;
    ff_rcurve_init(c_out, d, 3);
    c_out->is_rational = q->is_rational;
    BrepBigRat r2, r3, tw[4], inv;
    br_init(&r2); br_init(&r3); br_init(&inv);
    br_set_i64(&r2, 2, 1); br_set_i64(&r3, 3, 1);
    for (int i = 0; i < 4; i++) br_init(&tw[i]);
    BrepBigRat tmp; br_init(&tmp);
    br_mul(&tw[0], &r3, &q->w[0]);
    br_mul(&tmp, &r2, &q->w[1]); br_add(&tw[1], &q->w[0], &tmp);
    br_add(&tw[2], &tmp, &q->w[2]);
    br_mul(&tw[3], &r3, &q->w[2]);

    BrepVec3Nf W[3], TW[4], t2;
    for (int i = 0; i < 3; i++) { ff_v3_init(&W[i], d); ff_v3_scale_rat(&W[i], nf, &q->ctrl[i], &q->w[i]); }
    for (int i = 0; i < 4; i++) ff_v3_init(&TW[i], d);
    ff_v3_init(&t2, d);
    ff_v3_scale_rat(&TW[0], nf, &W[0], &r3);
    ff_v3_scale_rat(&t2, nf, &W[1], &r2);
    ff_v3_add(&TW[1], nf, &W[0], &t2);
    ff_v3_add(&TW[2], nf, &t2, &W[2]);
    ff_v3_scale_rat(&TW[3], nf, &W[2], &r3);

    BrepBigRat one; br_init(&one); br_set_i64(&one, 1, 1);
    for (int i = 0; i < 4; i++) {
        br_copy(&c_out->w[i], &tw[i]);
        br_div(&inv, &one, &tw[i]);
        ff_v3_scale_rat(&c_out->ctrl[i], nf, &TW[i], &inv);
    }
    if (br_cmp(&c_out->w[0], &c_out->w[1]) != 0 ||
        br_cmp(&c_out->w[1], &c_out->w[2]) != 0 ||
        br_cmp(&c_out->w[2], &c_out->w[3]) != 0) {
        c_out->is_rational = true;
    }
    br_clear(&one); br_clear(&tmp); br_clear(&r2); br_clear(&r3); br_clear(&inv);
    for (int i = 0; i < 4; i++) { br_clear(&tw[i]); ff_v3_clear(&TW[i]); }
    for (int i = 0; i < 3; i++) ff_v3_clear(&W[i]);
    ff_v3_clear(&t2);
}

/* ============================================================================
 * 4. BrepFreeformSolid Lifecycle & Builders
 * ============================================================================ */

void brep_freeform_solid_init(BrepFreeformSolid *sol, BrepNfKind nf_kind) {
    if (!sol) return;
    memset(sol, 0, sizeof(*sol));
    nf_init_field(&sol->nf, nf_kind);
}

void brep_freeform_solid_free(BrepFreeformSolid *sol) {
    if (!sol) return;
    for (u32 i = 0; i < sol->n_patches; i++) ff_patch_clear(&sol->patches[i]);
    free(sol->patches);
    for (u32 i = 0; i < sol->n_verts; i++) ff_v3_clear(&sol->verts[i].exact);
    free(sol->verts);
    for (u32 i = 0; i < sol->n_curves; i++) {
        if (sol->curves[i].has_exact_curve) ff_rcurve_clear(&sol->curves[i].exact_curve);
        free(sol->curves[i].pts_xyz);
    }
    free(sol->curves);
    for (u32 i = 0; i < sol->n_faces; i++) {
        for (u32 l = 0; l < sol->faces[i].n_loops; l++) {
            free(sol->faces[i].loops[l].curve_ids);
            free(sol->faces[i].loops[l].reversed);
        }
        free(sol->faces[i].loops);
        free(sol->faces[i].tris);
    }
    free(sol->faces);
    nf_clear_field(&sol->nf);
    memset(sol, 0, sizeof(*sol));
}

static u32 ff_solid_add_vert(BrepFreeformSolid *sol, const BrepVec3Nf *pt) {
    for (u32 i = 0; i < sol->n_verts; i++) {
        if (ff_v3_eq(&sol->nf, &sol->verts[i].exact, pt)) return i;
    }
    if (sol->n_verts == sol->cap_verts) {
        u32 nc = sol->cap_verts ? sol->cap_verts * 2u : 32u;
        sol->verts = (BrepFfVert *)ff_xrealloc(sol->verts, (size_t)nc * sizeof(BrepFfVert));
        sol->cap_verts = nc;
    }
    u32 id = sol->n_verts++;
    BrepFfVert *v = &sol->verts[id];
    memset(v, 0, sizeof(*v));
    ff_v3_init(&v->exact, sol->nf.deg);
    ff_v3_copy(&v->exact, pt);
    double p[3]; ff_v3_to_dbl(&sol->nf, pt, p);
    v->x = p[0]; v->y = p[1]; v->z = p[2];
    return id;
}

static u32 ff_solid_add_line_curve(BrepFreeformSolid *sol, u32 v0, u32 v1) {
    if (sol->n_curves == sol->cap_curves) {
        u32 nc = sol->cap_curves ? sol->cap_curves * 2u : 32u;
        sol->curves = (BrepFfCurve *)ff_xrealloc(sol->curves, (size_t)nc * sizeof(BrepFfCurve));
        sol->cap_curves = nc;
    }
    u32 id = sol->n_curves++;
    BrepFfCurve *c = &sol->curves[id];
    memset(c, 0, sizeof(*c));
    c->v0 = v0; c->v1 = v1;
    c->has_exact_curve = true;
    ff_rcurve_init(&c->exact_curve, sol->nf.deg, 1);
    ff_v3_copy(&c->exact_curve.ctrl[0], &sol->verts[v0].exact);
    ff_v3_copy(&c->exact_curve.ctrl[1], &sol->verts[v1].exact);
    c->n_pts = 2u;
    c->pts_xyz = (double *)ff_xcalloc(6u, sizeof(double));
    c->pts_xyz[0] = sol->verts[v0].x; c->pts_xyz[1] = sol->verts[v0].y; c->pts_xyz[2] = sol->verts[v0].z;
    c->pts_xyz[3] = sol->verts[v1].x; c->pts_xyz[4] = sol->verts[v1].y; c->pts_xyz[5] = sol->verts[v1].z;
    return id;
}

static u32 ff_solid_add_rat_curve(BrepFreeformSolid *sol, u32 v0, u32 v1,
                                  const BrepFfRatCurve3 *rc, u32 n_segs) {
    if (n_segs < 1u) n_segs = 1u;
    if (sol->n_curves == sol->cap_curves) {
        u32 nc = sol->cap_curves ? sol->cap_curves * 2u : 32u;
        sol->curves = (BrepFfCurve *)ff_xrealloc(sol->curves, (size_t)nc * sizeof(BrepFfCurve));
        sol->cap_curves = nc;
    }
    u32 id = sol->n_curves++;
    BrepFfCurve *c = &sol->curves[id];
    memset(c, 0, sizeof(*c));
    c->v0 = v0; c->v1 = v1;
    c->has_exact_curve = true;
    ff_rcurve_copy(&c->exact_curve, rc, sol->nf.deg);
    c->n_pts = n_segs + 1u;
    c->pts_xyz = (double *)ff_xcalloc((size_t)c->n_pts * 3u, sizeof(double));
    c->pts_xyz[0] = sol->verts[v0].x; c->pts_xyz[1] = sol->verts[v0].y; c->pts_xyz[2] = sol->verts[v0].z;
    for (u32 s = 1u; s < n_segs; s++) {
        ff_rcurve_eval_dbl(&sol->nf, rc, (double)s / (double)n_segs, &c->pts_xyz[3u * s]);
    }
    c->pts_xyz[3u * n_segs + 0u] = sol->verts[v1].x;
    c->pts_xyz[3u * n_segs + 1u] = sol->verts[v1].y;
    c->pts_xyz[3u * n_segs + 2u] = sol->verts[v1].z;
    return id;
}

static u32 ff_solid_push_patch(BrepFreeformSolid *sol, const BrepFfPatch *src) {
    if (sol->n_patches == sol->cap_patches) {
        u32 nc = sol->cap_patches ? sol->cap_patches * 2u : 32u;
        sol->patches = (BrepFfPatch *)ff_xrealloc(sol->patches, (size_t)nc * sizeof(BrepFfPatch));
        sol->cap_patches = nc;
    }
    u32 id = sol->n_patches++;
    BrepFfPatch *dst = &sol->patches[id];
    ff_patch_init(dst, sol->nf.deg, src->kind);
    dst->deg_u = src->deg_u; dst->deg_v = src->deg_v; dst->is_rational = src->is_rational;
    ff_v3_copy(&dst->origin, &src->origin);
    ff_v3_copy(&dst->e1, &src->e1);
    ff_v3_copy(&dst->e2, &src->e2);
    ff_v3_copy(&dst->axis, &src->axis);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            ff_v3_copy(&dst->ctrl[i][j], &src->ctrl[i][j]);
            br_copy(&dst->w[i][j], &src->w[i][j]);
        }
    }
    return id;
}

static void ff_face_push_tri(BrepFfFace *f, const double a[3], const double b[3],
                             const double c[3], const double n[3], u32 fid) {
    if (f->n_tris == f->cap_tris) {
        u32 nc = f->cap_tris ? f->cap_tris * 2u : 32u;
        f->tris = (BrepTri *)ff_xrealloc(f->tris, (size_t)nc * sizeof(BrepTri));
        f->cap_tris = nc;
    }
    BrepTri *t = &f->tris[f->n_tris++];
    memcpy(t->a, a, 3u * sizeof(double));
    memcpy(t->b, b, 3u * sizeof(double));
    memcpy(t->c, c, 3u * sizeof(double));
    memcpy(t->n, n, 3u * sizeof(double));
    t->face_id = fid;
}

/* Triangulate a rectangular BEZIER patch face reusing BIT-EXACT boundary curve points! */
static void ff_solid_add_rect_bezier_face(BrepFreeformSolid *sol, const BrepFfPatch *pat,
                                          const u32 cids[4], const bool revs[4],
                                          u32 nu, u32 nv) {
    u32 pid = ff_solid_push_patch(sol, pat);
    if (sol->n_faces == sol->cap_faces) {
        u32 nc = sol->cap_faces ? sol->cap_faces * 2u : 32u;
        sol->faces = (BrepFfFace *)ff_xrealloc(sol->faces, (size_t)nc * sizeof(BrepFfFace));
        sol->cap_faces = nc;
    }
    u32 fid = sol->n_faces++;
    BrepFfFace *f = &sol->faces[fid];
    memset(f, 0, sizeof(*f));
    f->patch_id = pid; f->orient = 1; f->sheet_id = 0u;
    f->n_loops = 1u;
    f->loops = (BrepFfFaceLoop *)ff_xcalloc(1u, sizeof(BrepFfFaceLoop));
    f->loops[0].is_hole = false;
    f->loops[0].n_curves = 4u;
    f->loops[0].curve_ids = (u32 *)ff_xcalloc(4u, sizeof(u32));
    f->loops[0].reversed = (bool *)ff_xcalloc(4u, sizeof(bool));
    for (int k = 0; k < 4; k++) {
        f->loops[0].curve_ids[k] = cids[k];
        f->loops[0].reversed[k] = revs[k];
    }

    /* Build (nu+1) x (nv+1) grid; overwrite perimeter with BIT-EXACT shared GeomCurve samples! */
    double *grid = (double *)ff_xcalloc((size_t)(nu + 1u) * (size_t)(nv + 1u) * 3u, sizeof(double));
    for (u32 i = 0; i <= nu; i++) {
        for (u32 j = 0; j <= nv; j++) {
            double *dst = &grid[((size_t)i * (size_t)(nv + 1u) + (size_t)j) * 3u];
            ff_patch_eval_dbl(&sol->nf, &sol->patches[pid],
                              (double)i / (double)nu, (double)j / (double)nv, dst, NULL);
        }
    }
    /* Edge 0: bot (v=0, u:0->1); Edge 1: right (u=1, v:0->1); Edge 2: top (v=1, u:1->0); Edge 3: left (u=0, v:1->0) */
    for (u32 s = 0; s <= nu; s++) {
        const BrepFfCurve *cb = &sol->curves[cids[0]];
        if (cb->n_pts == nu + 1u) {
            u32 idx = revs[0] ? (nu - s) : s;
            memcpy(&grid[((size_t)s * (size_t)(nv + 1u) + 0u) * 3u], &cb->pts_xyz[3u * idx], 3u * sizeof(double));
        }
        const BrepFfCurve *ct = &sol->curves[cids[2]];
        if (ct->n_pts == nu + 1u) {
            /* cids[2] goes from (u=1,v=1) to (u=0,v=1) along loop */
            u32 idx = revs[2] ? s : (nu - s);
            memcpy(&grid[((size_t)s * (size_t)(nv + 1u) + (size_t)nv) * 3u], &ct->pts_xyz[3u * idx], 3u * sizeof(double));
        }
    }
    for (u32 s = 0; s <= nv; s++) {
        const BrepFfCurve *cr = &sol->curves[cids[1]];
        if (cr->n_pts == nv + 1u) {
            u32 idx = revs[1] ? (nv - s) : s;
            memcpy(&grid[((size_t)nu * (size_t)(nv + 1u) + (size_t)s) * 3u], &cr->pts_xyz[3u * idx], 3u * sizeof(double));
        }
        const BrepFfCurve *cl = &sol->curves[cids[3]];
        if (cl->n_pts == nv + 1u) {
            /* cids[3] goes from (u=0,v=1) to (u=0,v=0) along loop */
            u32 idx = revs[3] ? s : (nv - s);
            memcpy(&grid[(0u * (size_t)(nv + 1u) + (size_t)s) * 3u], &cl->pts_xyz[3u * idx], 3u * sizeof(double));
        }
    }

    for (u32 i = 0; i < nu; i++) {
        for (u32 j = 0; j < nv; j++) {
            const double *p00 = &grid[((size_t)i * (size_t)(nv + 1u) + (size_t)j) * 3u];
            const double *p10 = &grid[((size_t)(i + 1u) * (size_t)(nv + 1u) + (size_t)j) * 3u];
            const double *p11 = &grid[((size_t)(i + 1u) * (size_t)(nv + 1u) + (size_t)(j + 1u)) * 3u];
            const double *p01 = &grid[((size_t)i * (size_t)(nv + 1u) + (size_t)(j + 1u)) * 3u];
            double e1[3] = { p10[0] - p00[0], p10[1] - p00[1], p10[2] - p00[2] };
            double e2[3] = { p11[0] - p00[0], p11[1] - p00[1], p11[2] - p00[2] };
            double n1[3]; ff_cross3(e1, e2, n1);
            if (ff_unit3(n1, n1)) ff_face_push_tri(f, p00, p10, p11, n1, fid);
            double f1[3] = { p11[0] - p00[0], p11[1] - p00[1], p11[2] - p00[2] };
            double f2[3] = { p01[0] - p00[0], p01[1] - p00[1], p01[2] - p00[2] };
            double n2[3]; ff_cross3(f1, f2, n2);
            if (ff_unit3(n2, n2)) ff_face_push_tri(f, p00, p11, p01, n2, fid);
        }
    }
    free(grid);
}

/* Pure-C11 ear-clipping triangulation of a planar polygon with holes (bit-exact boundary vertices!) */
static double ff_cross2d(double ax, double ay, double bx, double by, double cx, double cy) {
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}

static bool ff_pt_in_tri2d(double px, double py, double ax, double ay, double bx, double by, double cx, double cy) {
    double c1 = ff_cross2d(ax, ay, bx, by, px, py);
    double c2 = ff_cross2d(bx, by, cx, cy, px, py);
    double c3 = ff_cross2d(cx, cy, ax, ay, px, py);
    return (c1 >= -1e-12 && c2 >= -1e-12 && c3 >= -1e-12);
}

static void ff_solid_add_planar_face(BrepFreeformSolid *sol, const BrepFfPatch *plane_patch,
                                     u32 n_loops, const BrepFfFaceLoop *loops_in) {
    u32 pid = ff_solid_push_patch(sol, plane_patch);
    if (sol->n_faces == sol->cap_faces) {
        u32 nc = sol->cap_faces ? sol->cap_faces * 2u : 32u;
        sol->faces = (BrepFfFace *)ff_xrealloc(sol->faces, (size_t)nc * sizeof(BrepFfFace));
        sol->cap_faces = nc;
    }
    u32 fid = sol->n_faces++;
    BrepFfFace *f = &sol->faces[fid];
    memset(f, 0, sizeof(*f));
    f->patch_id = pid; f->orient = 1; f->sheet_id = 0u;
    f->n_loops = n_loops;
    f->loops = (BrepFfFaceLoop *)ff_xcalloc(n_loops ? n_loops : 1u, sizeof(BrepFfFaceLoop));
    for (u32 l = 0; l < n_loops; l++) {
        f->loops[l].is_hole = loops_in[l].is_hole;
        f->loops[l].n_curves = loops_in[l].n_curves;
        f->loops[l].curve_ids = (u32 *)ff_xcalloc(loops_in[l].n_curves ? loops_in[l].n_curves : 1u, sizeof(u32));
        f->loops[l].reversed = (bool *)ff_xcalloc(loops_in[l].n_curves ? loops_in[l].n_curves : 1u, sizeof(bool));
        memcpy(f->loops[l].curve_ids, loops_in[l].curve_ids, (size_t)loops_in[l].n_curves * sizeof(u32));
        memcpy(f->loops[l].reversed, loops_in[l].reversed, (size_t)loops_in[l].n_curves * sizeof(bool));
    }

    double orig[3], e1[3], e2[3], nrm[3];
    ff_v3_to_dbl(&sol->nf, &plane_patch->origin, orig);
    ff_v3_to_dbl(&sol->nf, &plane_patch->e1, e1);
    ff_v3_to_dbl(&sol->nf, &plane_patch->e2, e2);
    ff_v3_to_dbl(&sol->nf, &plane_patch->axis, nrm);
    ff_unit3(e1, e1); ff_unit3(e2, e2); ff_unit3(nrm, nrm);

    /* Extract 2D+3D vertex chains per loop */
    typedef struct { u32 n; double *uv; double *xyz; } LoopPoly;
    LoopPoly *lps = (LoopPoly *)ff_xcalloc(n_loops ? n_loops : 1u, sizeof(LoopPoly));
    for (u32 l = 0; l < n_loops; l++) {
        u32 total = 0u;
        for (u32 k = 0; k < f->loops[l].n_curves; k++) {
            u32 np = sol->curves[f->loops[l].curve_ids[k]].n_pts;
            if (np >= 2u) total += (np - 1u);
        }
        lps[l].uv = (double *)ff_xcalloc((total ? total : 1u) * 2u, sizeof(double));
        lps[l].xyz = (double *)ff_xcalloc((total ? total : 1u) * 3u, sizeof(double));
        u32 cur = 0u;
        for (u32 k = 0; k < f->loops[l].n_curves; k++) {
            const BrepFfCurve *gc = &sol->curves[f->loops[l].curve_ids[k]];
            bool rev = f->loops[l].reversed[k];
            for (u32 s = 0; s + 1u < gc->n_pts; s++) {
                u32 idx = rev ? (gc->n_pts - 1u - s) : s;
                const double *p = &gc->pts_xyz[3u * idx];
                double d[3] = { p[0] - orig[0], p[1] - orig[1], p[2] - orig[2] };
                lps[l].uv[2u * cur] = ff_dot3(d, e1);
                lps[l].uv[2u * cur + 1u] = ff_dot3(d, e2);
                memcpy(&lps[l].xyz[3u * cur], p, 3u * sizeof(double));
                cur++;
            }
        }
        lps[l].n = cur;
    }

    if (n_loops > 0u && lps[0].n >= 3u) {
        /* Merge holes into outer ring via rightmost-vertex visible bridge */
        u32 cur_n = lps[0].n;
        double *poly_uv = (double *)ff_xcalloc((size_t)cur_n * 2u, sizeof(double));
        double *poly_xyz = (double *)ff_xcalloc((size_t)cur_n * 3u, sizeof(double));
        memcpy(poly_uv, lps[0].uv, (size_t)cur_n * 2u * sizeof(double));
        memcpy(poly_xyz, lps[0].xyz, (size_t)cur_n * 3u * sizeof(double));

        /* Sort holes by descending max X */
        u32 n_holes = (n_loops > 1u) ? (n_loops - 1u) : 0u;
        u32 *h_ord = (u32 *)ff_xcalloc(n_holes ? n_holes : 1u, sizeof(u32));
        double *h_mx = (double *)ff_xcalloc(n_holes ? n_holes : 1u, sizeof(double));
        u32 *h_mi = (u32 *)ff_xcalloc(n_holes ? n_holes : 1u, sizeof(u32));
        for (u32 hi = 0; hi < n_holes; hi++) {
            h_ord[hi] = hi + 1u;
            double mx = -1e300; u32 mi = 0u;
            for (u32 k = 0; k < lps[hi + 1u].n; k++) {
                if (lps[hi + 1u].uv[2u * k] > mx) { mx = lps[hi + 1u].uv[2u * k]; mi = k; }
            }
            h_mx[hi] = mx; h_mi[hi] = mi;
        }
        for (u32 i = 0; i < n_holes; i++) {
            for (u32 j = i + 1u; j < n_holes; j++) {
                if (h_mx[j] > h_mx[i]) {
                    double tm = h_mx[i]; h_mx[i] = h_mx[j]; h_mx[j] = tm;
                    u32 to = h_ord[i]; h_ord[i] = h_ord[j]; h_ord[j] = to;
                    u32 ti = h_mi[i]; h_mi[i] = h_mi[j]; h_mi[j] = ti;
                }
            }
        }
        for (u32 hi = 0; hi < n_holes; hi++) {
            const LoopPoly *hl = &lps[h_ord[hi]];
            if (hl->n < 3u) continue;
            u32 hm = h_mi[hi];
            double hx = hl->uv[2u * hm], hy = hl->uv[2u * hm + 1u];
            /* Pick closest outer vertex with x >= hx (or globally closest valid bridge vertex) */
            u32 best_o = 0u;
            double best_d2 = 1e300;
            for (u32 oi = 0; oi < cur_n; oi++) {
                double ox = poly_uv[2u * oi], oy = poly_uv[2u * oi + 1u];
                double d2 = (ox - hx) * (ox - hx) + (oy - hy) * (oy - hy);
                if (ox >= hx - 1e-9 && d2 < best_d2) { best_d2 = d2; best_o = oi; }
            }
            if (best_d2 > 1e200) {
                for (u32 oi = 0; oi < cur_n; oi++) {
                    double ox = poly_uv[2u * oi], oy = poly_uv[2u * oi + 1u];
                    double d2 = (ox - hx) * (ox - hx) + (oy - hy) * (oy - hy);
                    if (d2 < best_d2) { best_d2 = d2; best_o = oi; }
                }
            }
            u32 new_n = cur_n + hl->n + 2u;
            double *nuv = (double *)ff_xcalloc((size_t)new_n * 2u, sizeof(double));
            double *nxyz = (double *)ff_xcalloc((size_t)new_n * 3u, sizeof(double));
            u32 w = 0u;
            for (u32 k = 0; k <= best_o; k++) {
                nuv[2u * w] = poly_uv[2u * k]; nuv[2u * w + 1u] = poly_uv[2u * k + 1u];
                memcpy(&nxyz[3u * w], &poly_xyz[3u * k], 3u * sizeof(double)); w++;
            }
            for (u32 s = 0; s <= hl->n; s++) {
                u32 idx = (hm + s) % hl->n;
                nuv[2u * w] = hl->uv[2u * idx]; nuv[2u * w + 1u] = hl->uv[2u * idx + 1u];
                memcpy(&nxyz[3u * w], &hl->xyz[3u * idx], 3u * sizeof(double)); w++;
            }
            for (u32 k = best_o; k < cur_n; k++) {
                nuv[2u * w] = poly_uv[2u * k]; nuv[2u * w + 1u] = poly_uv[2u * k + 1u];
                memcpy(&nxyz[3u * w], &poly_xyz[3u * k], 3u * sizeof(double)); w++;
            }
            free(poly_uv); free(poly_xyz);
            poly_uv = nuv; poly_xyz = nxyz; cur_n = w;
        }
        free(h_ord); free(h_mx); free(h_mi);

        /* Ear-clipping loop */
        u32 *idx = (u32 *)ff_xcalloc(cur_n, sizeof(u32));
        for (u32 k = 0; k < cur_n; k++) idx[k] = k;
        u32 rem = cur_n;
        u32 guard = 0u;
        while (rem > 3u && guard < cur_n * cur_n + 16u) {
            guard++;
            bool clipped = false;
            for (u32 i = 0; i < rem; i++) {
                u32 ip = idx[(i + rem - 1u) % rem];
                u32 ic = idx[i];
                u32 in = idx[(i + 1u) % rem];
                double ax = poly_uv[2u * ip], ay = poly_uv[2u * ip + 1u];
                double bx = poly_uv[2u * ic], by = poly_uv[2u * ic + 1u];
                double cx = poly_uv[2u * in], cy = poly_uv[2u * in + 1u];
                if (ff_cross2d(ax, ay, bx, by, cx, cy) <= 1e-12) continue;
                bool any_in = false;
                for (u32 j = 0; j < rem; j++) {
                    u32 ij = idx[j];
                    if (ij == ip || ij == ic || ij == in) continue;
                    double px = poly_uv[2u * ij], py = poly_uv[2u * ij + 1u];
                    if ((fabs(px - ax) < 1e-12 && fabs(py - ay) < 1e-12) ||
                        (fabs(px - bx) < 1e-12 && fabs(py - by) < 1e-12) ||
                        (fabs(px - cx) < 1e-12 && fabs(py - cy) < 1e-12)) continue;
                    if (ff_pt_in_tri2d(px, py, ax, ay, bx, by, cx, cy)) { any_in = true; break; }
                }
                if (!any_in) {
                    ff_face_push_tri(f, &poly_xyz[3u * ip], &poly_xyz[3u * ic], &poly_xyz[3u * in], nrm, fid);
                    for (u32 k = i; k + 1u < rem; k++) idx[k] = idx[k + 1u];
                    rem--;
                    clipped = true;
                    break;
                }
            }
            if (!clipped) {
                /* Degenerate collinear ear fallback */
                bool cut_zero = false;
                for (u32 i = 0; i < rem; i++) {
                    u32 ip = idx[(i + rem - 1u) % rem], ic = idx[i], in = idx[(i + 1u) % rem];
                    double cr = ff_cross2d(poly_uv[2u*ip], poly_uv[2u*ip+1u],
                                           poly_uv[2u*ic], poly_uv[2u*ic+1u],
                                           poly_uv[2u*in], poly_uv[2u*in+1u]);
                    if (cr >= -1e-10) {
                        if (cr > 1e-13) {
                            ff_face_push_tri(f, &poly_xyz[3u*ip], &poly_xyz[3u*ic], &poly_xyz[3u*in], nrm, fid);
                        }
                        for (u32 k = i; k + 1u < rem; k++) idx[k] = idx[k + 1u];
                        rem--; cut_zero = true; break;
                    }
                }
                if (!cut_zero) break;
            }
        }
        if (rem == 3u) {
            ff_face_push_tri(f, &poly_xyz[3u * idx[0]], &poly_xyz[3u * idx[1]], &poly_xyz[3u * idx[2]], nrm, fid);
        }
        free(idx); free(poly_uv); free(poly_xyz);
    }

    for (u32 l = 0; l < n_loops; l++) { free(lps[l].uv); free(lps[l].xyz); }
    free(lps);
}

/* ============================================================================
 * 5. Live Verified x86-64 Topology, Watertight Mesh, & Bezier Certifiers
 * ============================================================================ */

#ifdef BREP_LINK_VERIFIED_X64_CERTS
static bool ff_bi_to_i64(const BrepBigInt *bi, i64 *out) {
    if (!bi || bi->len > 2u) return false;
    if (bi->sign == 0 || bi->len == 0u) { *out = 0; return true; }
    const u32 *lp = (bi->cap > 0u && bi->limbs) ? bi->limbs : bi->inline_limbs;
    u64 mag = (u64)lp[0];
    if (bi->len == 2u) mag |= ((u64)lp[1] << 32);
    if (mag > (u64)INT64_MAX) return false;
    *out = (bi->sign < 0) ? -(i64)mag : (i64)mag;
    return true;
}

static i64 ff_gcd_i64(i64 a, i64 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { i64 t = a % b; a = b; b = t; }
    return a ? a : 1;
}

/* Convert an array of rational control points (size n <= 16) shifted by integer origin
 * origin_int[3] into integer homogeneous BrepX64RatCtrlPt respecting exact BezierCert bounds:
 *   1 <= w <= max_w, |wx|,|wy|,|wz| <= max_c.
 * Returns 1 if exact cleared-denominator conversion succeeded;
 *         2 if scaled fixed-point integer conversion succeeded (for ctrl_net_box);
 *         0 if invalid (e.g. non-positive weight or non-finite coordinate -> MUST FAIL CLOSED!). */
static int ff_rat_ctrl_net_to_x64(const BrepNumField *nf,
                                  const BrepVec3Nf *pts, const BrepBigRat *ws, u32 n,
                                  const i64 origin_int[3],
                                  i64 max_w, i64 max_c,
                                  BrepX64RatCtrlPt *out, i64 *coord_scale_out) {
    if (!pts || !ws || n == 0u || n > 16u) return 0;
    /* Step 1: Reject non-positive weights & non-finite coordinates FAIL-CLOSED! */
    double pd[16][3], wd_f[16];
    for (u32 k = 0; k < n; k++) {
        if (ws[k].num.sign <= 0 || ws[k].den.sign <= 0) return 0;
        wd_f[k] = br_to_double(&ws[k]);
        if (!isfinite(wd_f[k]) || !(wd_f[k] > 0.0)) return 0;
        ff_v3_to_dbl(nf, &pts[k], pd[k]);
        if (!ff_vec3_finite(pd[k])) return 0;
    }

    /* Step 2: Try exact pure-Q cleared-denominator conversion (preserves exact de Casteljau & C1!) */
    if (nf->deg == 1u) {
        i64 num[16][3], den[16][3], wn[16], wd[16];
        i64 lcm_w = 1, lcm_c = 1;
        bool exact_ok = true;
        for (u32 k = 0; k < n && exact_ok; k++) {
            if (!ff_bi_to_i64(&ws[k].num, &wn[k]) || !ff_bi_to_i64(&ws[k].den, &wd[k]) || wn[k] <= 0 || wd[k] <= 0) {
                exact_ok = false; break;
            }
            i64 g = ff_gcd_i64(lcm_w, wd[k]);
            if (wd[k] / g > max_w / lcm_w) { exact_ok = false; break; }
            lcm_w = (lcm_w / g) * wd[k];
            const BrepBigRat *coords[3] = { &pts[k].x.c[0], &pts[k].y.c[0], &pts[k].z.c[0] };
            for (int a = 0; a < 3; a++) {
                if (!ff_bi_to_i64(&coords[a]->num, &num[k][a]) || !ff_bi_to_i64(&coords[a]->den, &den[k][a]) || den[k][a] <= 0) {
                    exact_ok = false; break;
                }
                i64 g2 = ff_gcd_i64(lcm_c, den[k][a]);
                if (den[k][a] / g2 > 1048576LL / lcm_c) { exact_ok = false; break; }
                lcm_c = (lcm_c / g2) * den[k][a];
            }
        }
        if (exact_ok) {
            /* Scale all weights by lcm_w (and coords by lcm_c) -> effective point is (wx / (w * lcm_c))! */
            i64 g_all_w = 0;
            i64 W[16];
            for (u32 k = 0; k < n; k++) {
                __int128 wi = ((__int128)(lcm_w / wd[k])) * wn[k];
                if (wi <= 0 || wi > max_w) { exact_ok = false; break; }
                W[k] = (i64)wi;
                g_all_w = (k == 0u) ? W[k] : ff_gcd_i64(g_all_w, W[k]);
            }
            if (exact_ok && g_all_w > 1) {
                for (u32 k = 0; k < n; k++) W[k] /= g_all_w;
            }
            for (u32 k = 0; k < n && exact_ok; k++) {
                out[k].w = W[k];
                i64 vals[3];
                for (int a = 0; a < 3; a++) {
                    /* exact shifted integer: W[k] * (lcm_c / den[k][a]) * (num[k][a] - origin_int[a] * den[k][a]) */
                    __int128 snum = (__int128)num[k][a] - (__int128)origin_int[a] * (__int128)den[k][a];
                    __int128 qv = (__int128)W[k] * (__int128)(lcm_c / den[k][a]) * snum;
                    if (qv < -(__int128)max_c || qv > (__int128)max_c) { exact_ok = false; break; }
                    vals[a] = (i64)qv;
                }
                if (exact_ok) { out[k].wx = vals[0]; out[k].wy = vals[1]; out[k].wz = vals[2]; }
            }
            if (exact_ok && lcm_c <= max_w) {
                if (coord_scale_out) *coord_scale_out = lcm_c;
                return 1;
            }
        }
    }

    /* Step 3: Scaled integer representation for ctrl_net_box when exact LCM exceeds max_w/max_c */
    double w_max_d = 0.0, c_max_d = 1.0;
    for (u32 k = 0; k < n; k++) {
        if (wd_f[k] > w_max_d) w_max_d = wd_f[k];
        for (int a = 0; a < 3; a++) {
            double v = fabs(pd[k][a] - (double)origin_int[a]);
            if (v > c_max_d) c_max_d = v;
        }
    }
    double w_sc = (w_max_d > 0.0) ? fmin(1000.0, ((double)max_w * 0.25) / w_max_d) : 1.0;
    if (w_sc < 1.0) w_sc = ((double)max_w * 0.25) / w_max_d;
    double c_sc_d = floor(fmin(1000.0, ((double)max_c * 0.25) / (fmax(1.0, w_max_d * w_sc) * c_max_d)));
    i64 c_sc = (c_sc_d >= 1.0) ? (i64)c_sc_d : 1LL;
    if (c_sc > max_w) c_sc = max_w;
    for (u32 k = 0; k < n; k++) {
        i64 wi = (i64)llround(wd_f[k] * w_sc);
        if (wi < 1) wi = 1;
        if (wi > max_w) wi = max_w;
        out[k].w = wi;
        for (int a = 0; a < 3; a++) {
            double qv = (pd[k][a] - (double)origin_int[a]) * (double)c_sc * (double)wi;
            if (!isfinite(qv) || fabs(qv) > (double)max_c) return 0;
            i64 iv = (i64)llround(qv);
            if (a == 0) out[k].wx = iv; else if (a == 1) out[k].wy = iv; else out[k].wz = iv;
        }
    }
    if (coord_scale_out) *coord_scale_out = c_sc;
    return 2;
}
#endif

u64 brep_freeform_solid_export_mesh(const BrepFreeformSolid *sol, BrepMeshOut *mesh_out) {
    if (!sol || !mesh_out) return BREP_ERR_DEGENERATE;
    u32 total = 0u;
    for (u32 fi = 0; fi < sol->n_faces; fi++) total += sol->faces[fi].n_tris;
    if (total == 0u) return BREP_ERR_DEGENERATE;
    if (mesh_out->cap_tris < mesh_out->n_tris + total) {
        u32 nc = mesh_out->n_tris + total;
        mesh_out->tris = (BrepTri *)ff_xrealloc(mesh_out->tris, (size_t)nc * sizeof(BrepTri));
        mesh_out->cap_tris = nc;
    }
    for (u32 fi = 0; fi < sol->n_faces; fi++) {
        if (sol->faces[fi].n_tris > 0u) {
            memcpy(&mesh_out->tris[mesh_out->n_tris], sol->faces[fi].tris,
                   (size_t)sol->faces[fi].n_tris * sizeof(BrepTri));
            mesh_out->n_tris += sol->faces[fi].n_tris;
        }
    }
    return BREP_OK;
}

u64 brep_freeform_solid_verify_x64(BrepCtx *ctx, const BrepFreeformSolid *sol, BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!sol || sol->n_faces == 0u || sol->n_curves == 0u) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "empty freeform solid"); }
        return BREP_ERR_DEGENERATE;
    }

    /* 1. Build 2-manifold half-edge table & verify every edge has strictly 2 opposite half-edges */
    u32 n_he = 0u, n_rings = 0u;
    for (u32 fi = 0; fi < sol->n_faces; fi++) {
        if (sol->faces[fi].n_loops > 1u) n_rings += (sol->faces[fi].n_loops - 1u);
        for (u32 l = 0; l < sol->faces[fi].n_loops; l++) n_he += sol->faces[fi].loops[l].n_curves;
    }
    if (n_he == 0u || (n_he & 1u) != 0u) {
        if (rep) { rep->status = BREP_ERR_CERT_FAIL; snprintf(rep->detail, sizeof(rep->detail), "odd or zero half-edge count"); }
        return BREP_ERR_CERT_FAIL;
    }
    BrepX64HalfEdge *hes = (BrepX64HalfEdge *)ff_xcalloc(n_he, sizeof(BrepX64HalfEdge));
    u32 *cid_he0 = (u32 *)ff_xcalloc(sol->n_curves, sizeof(u32));
    u32 *cid_he1 = (u32 *)ff_xcalloc(sol->n_curves, sizeof(u32));
    u32 *cid_cnt = (u32 *)ff_xcalloc(sol->n_curves, sizeof(u32));
    for (u32 i = 0; i < sol->n_curves; i++) { cid_he0[i] = UINT32_MAX; cid_he1[i] = UINT32_MAX; }

    bool topo_ok = true;
    u32 cur_he = 0u;
    for (u32 fi = 0; fi < sol->n_faces && topo_ok; fi++) {
        const BrepFfFace *f = &sol->faces[fi];
        /* P0-3 bounds check: reject OOB patch_id fail-closed! */
        if (f->patch_id >= sol->n_patches) { topo_ok = false; break; }
        for (u32 l = 0; l < f->n_loops && topo_ok; l++) {
            const BrepFfFaceLoop *lp = &f->loops[l];
            u32 base = cur_he;
            u32 m = lp->n_curves;
            if (m == 0u || !lp->curve_ids || !lp->reversed) { topo_ok = false; break; }
            for (u32 k = 0; k < m; k++) {
                u32 cid = lp->curve_ids[k];
                if (cid >= sol->n_curves) { topo_ok = false; break; }
                bool rev = lp->reversed[k];
                u32 sv = rev ? sol->curves[cid].v1 : sol->curves[cid].v0;
                u32 dv = rev ? sol->curves[cid].v0 : sol->curves[cid].v1;
                /* P0-3 bounds check: reject OOB vertex indices fail-closed! */
                if (sv >= sol->n_verts || dv >= sol->n_verts) { topo_ok = false; break; }
                u32 h = cur_he++;
                hes[h].src_tv = sv; hes[h].dst_tv = dv;
                hes[h].src_gv = sv; hes[h].dst_gv = dv;
                hes[h].topo_edge = cid; hes[h].geom_curve = cid;
                hes[h].face_idx = fi;
                hes[h].twin = UINT32_MAX;
                hes[h].next = base + ((k + 1u) % m);
                hes[h].prev = base + ((k + m - 1u) % m);
                hes[h].is_pole = 0u; hes[h].pad = 0u;
                if (cid_cnt[cid] == 0u) cid_he0[cid] = h;
                else if (cid_cnt[cid] == 1u) cid_he1[cid] = h;
                cid_cnt[cid]++;
            }
        }
    }
    u32 n_used_edges = 0u;
    for (u32 cid = 0; cid < sol->n_curves && topo_ok; cid++) {
        if (cid_cnt[cid] == 0u) continue;
        if (cid_cnt[cid] != 2u) { topo_ok = false; break; }
        u32 h0 = cid_he0[cid], h1 = cid_he1[cid];
        if (hes[h0].src_tv != hes[h1].dst_tv || hes[h0].dst_tv != hes[h1].src_tv) { topo_ok = false; break; }
        hes[h0].twin = h1; hes[h1].twin = h0;
        hes[h0].topo_edge = n_used_edges;
        hes[h1].topo_edge = n_used_edges;
        n_used_edges++;
    }

    /* Compact active vertex count for Euler-Poincare chi + P2-4 loop continuity check */
    u32 *v_map = (u32 *)ff_xcalloc(sol->n_verts ? sol->n_verts : 1u, sizeof(u32));
    for (u32 i = 0; i < sol->n_verts; i++) v_map[i] = UINT32_MAX;
    u32 n_used_verts = 0u;
    for (u32 h = 0; h < n_he && topo_ok; h++) {
        if (hes[h].src_tv >= sol->n_verts || hes[h].dst_tv >= sol->n_verts) { topo_ok = false; break; }
        if (hes[h].next >= n_he || hes[h].dst_tv != hes[hes[h].next].src_tv) { topo_ok = false; break; }
        if (v_map[hes[h].src_tv] == UINT32_MAX) v_map[hes[h].src_tv] = n_used_verts++;
        if (v_map[hes[h].dst_tv] == UINT32_MAX) v_map[hes[h].dst_tv] = n_used_verts++;
    }
    for (u32 h = 0; h < n_he && topo_ok; h++) {
        hes[h].src_tv = v_map[hes[h].src_tv];
        hes[h].dst_tv = v_map[hes[h].dst_tv];
    }
    free(v_map);

    i32 chi = (i32)n_used_verts - (i32)n_used_edges + (i32)sol->n_faces - (i32)n_rings;
    if (topo_ok && (chi > 2 || (chi & 1) != 0)) topo_ok = false;

#ifdef BREP_LINK_VERIFIED_X64
    if (topo_ok) {
        u64 xrc = leanqbe_brep_check_sheet_topo(hes, (u64)n_he, (u64)n_used_verts,
                                                (u64)n_used_edges, (u64)sol->n_faces, (u64)n_rings);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (xrc != BREP_OK) topo_ok = false;
    }
#endif
    free(hes); free(cid_he0); free(cid_he1); free(cid_cnt);

    /* 2. Live verified x86-64 watertight mesh check + independent verified mesh AABB + volume */
    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_freeform_solid_export_mesh(sol, &mesh);
    u64 wrc = (mrc == BREP_OK && mesh.n_tris > 0u)
              ? brep_x64_verify_mesh_out_watertight(ctx, &mesh)
              : BREP_ERR_CERT_FAIL;
    double vol = (mrc == BREP_OK) ? brep_mesh_signed_volume(&mesh) : 0.0;
    double m_min[3] = { 1e300, 1e300, 1e300 }, m_max[3] = { -1e300, -1e300, -1e300 };
    if (mrc == BREP_OK) {
        for (u32 ti = 0; ti < mesh.n_tris; ti++) {
            const double *vs[3] = { mesh.tris[ti].a, mesh.tris[ti].b, mesh.tris[ti].c };
            for (int k = 0; k < 3; k++) {
                for (int c = 0; c < 3; c++) {
                    if (vs[k][c] < m_min[c]) m_min[c] = vs[k][c];
                    if (vs[k][c] > m_max[c]) m_max[c] = vs[k][c];
                }
            }
        }
    }
    brep_mesh_free(&mesh);
    double solid_diag = (m_max[0] >= m_min[0])
                        ? sqrt((m_max[0]-m_min[0])*(m_max[0]-m_min[0]) +
                               (m_max[1]-m_min[1])*(m_max[1]-m_min[1]) +
                               (m_max[2]-m_min[2])*(m_max[2]-m_min[2]))
                        : 1.0;
    double ctrl_margin = 2.0 * fmax(solid_diag, 1.0) + 10.0;

    /* 3. Non-bypassable Bezier curve & surface patch certification (P0-1 + P1-5!):
     *    - Reject ANY non-positive weight, non-finite coord, endpoint mismatch, or independent
     *      midpoint/mesh divergence fail-closed (NEVER silently continue!).
     *    - Verify ALL curves AND ALL BREP_FF_PATCH_BEZIER patches against the INDEPENDENT
     *      verified mesh AABB via live x86-64 leanqbe_brep_bezier_check_ctrl_net_box,
     *      plus de_casteljau_mid & c1_join when exact cleared integers fit BezierCert bounds! */
    bool bez_ok = topo_ok && (wrc == BREP_OK);
    u32 n_bez_checks = 0u;
#ifdef BREP_LINK_VERIFIED_X64_CERTS
    i64 o_int[3] = {
        (m_max[0] >= m_min[0]) ? (i64)floor(m_min[0]) : 0,
        (m_max[1] >= m_min[1]) ? (i64)floor(m_min[1]) : 0,
        (m_max[2] >= m_min[2]) ? (i64)floor(m_min[2]) : 0
    };
#endif

    /* 3a. Verify EVERY curve: weights > 0, endpoints match verts, independent midpoint matches pts_xyz */
    for (u32 cid = 0; cid < sol->n_curves && bez_ok; cid++) {
        const BrepFfCurve *gc = &sol->curves[cid];
        if (!gc->has_exact_curve || gc->v0 >= sol->n_verts || gc->v1 >= sol->n_verts) {
            bez_ok = false; break;
        }
        const BrepFfRatCurve3 *ec = &gc->exact_curve;
        if (ec->deg < 1 || ec->deg > 3) { bez_ok = false; break; }
        for (int k = 0; k <= ec->deg; k++) {
            double wd = br_to_double(&ec->w[k]);
            double p[3]; ff_v3_to_dbl(&sol->nf, &ec->ctrl[k], p);
            if (ec->w[k].num.sign <= 0 || ec->w[k].den.sign <= 0 || !isfinite(wd) || !(wd > 0.0) || !ff_vec3_finite(p)) {
                bez_ok = false; break;
            }
            for (int c = 0; c < 3; c++) {
                if (p[c] < m_min[c] - ctrl_margin || p[c] > m_max[c] + ctrl_margin) { bez_ok = false; break; }
            }
        }
        if (!bez_ok) break;
        if (!ff_v3_eq(&sol->nf, &ec->ctrl[0], &sol->verts[gc->v0].exact) ||
            !ff_v3_eq(&sol->nf, &ec->ctrl[ec->deg], &sol->verts[gc->v1].exact)) {
            bez_ok = false; break;
        }
        /* Independent midpoint verification against canonical sampled polyline pts_xyz! */
        if (gc->n_pts >= 3u && gc->pts_xyz) {
            u32 mid_i = gc->n_pts / 2u;
            double t_m = (double)mid_i / (double)(gc->n_pts - 1u);
            double ev_m[3];
            ff_rcurve_eval_dbl(&sol->nf, ec, t_m, ev_m);
            double tol = 1e-4 * fmax(1.0, solid_diag);
            if (ff_dist3(ev_m, &gc->pts_xyz[3u * mid_i]) > tol) { bez_ok = false; break; }
        }
#ifdef BREP_LINK_VERIFIED_X64_CERTS
        if (ec->deg == 3) {
            BrepX64RatCtrlPt c4[4];
            i64 csc = 1;
            int cvt = ff_rat_ctrl_net_to_x64(&sol->nf, ec->ctrl, ec->w, 4u, o_int, 1048576LL, 1073741824LL, c4, &csc);
            if (cvt == 0) { bez_ok = false; break; }
            /* Independent mesh AABB (shifted by o_int, scaled by csc, intersected with [-2^30,2^30]) */
            BrepX64BezierBox3 ibox; memset(&ibox, 0, sizeof(ibox));
            ibox.scale_den = 1;
            double lo_x = floor((m_min[0] - ctrl_margin - (double)o_int[0]) * (double)csc) - 2.0;
            double hi_x = ceil ((m_max[0] + ctrl_margin - (double)o_int[0]) * (double)csc) + 2.0;
            double lo_y = floor((m_min[1] - ctrl_margin - (double)o_int[1]) * (double)csc) - 2.0;
            double hi_y = ceil ((m_max[1] + ctrl_margin - (double)o_int[1]) * (double)csc) + 2.0;
            double lo_z = floor((m_min[2] - ctrl_margin - (double)o_int[2]) * (double)csc) - 2.0;
            double hi_z = ceil ((m_max[2] + ctrl_margin - (double)o_int[2]) * (double)csc) + 2.0;
            ibox.xmin = (lo_x < -1073741824.0) ? -1073741824LL : (i64)lo_x;
            ibox.xmax = (hi_x >  1073741824.0) ?  1073741824LL : (i64)hi_x;
            ibox.ymin = (lo_y < -1073741824.0) ? -1073741824LL : (i64)lo_y;
            ibox.ymax = (hi_y >  1073741824.0) ?  1073741824LL : (i64)hi_y;
            ibox.zmin = (lo_z < -1073741824.0) ? -1073741824LL : (i64)lo_z;
            ibox.zmax = (hi_z >  1073741824.0) ?  1073741824LL : (i64)hi_z;
            if (leanqbe_brep_bezier_check_ctrl_net_box(c4, 4ULL, &ibox) != BREP_BEZIER_OK) {
                bez_ok = false; break;
            }
            n_bez_checks++;

            /* Live de_casteljau_mid verified against independent exact rational Bernstein midpoint
             * when exact cleared integers satisfy BezierCert's <= 2^20 precondition (P1-5)! */
            if (cvt == 1) {
                bool fits_mid = true;
                for (int k = 0; k < 4; k++) {
                    if (c4[k].w <= 0 || c4[k].w > 1048576LL ||
                        llabs(c4[k].wx) > 1048576LL || llabs(c4[k].wy) > 1048576LL || llabs(c4[k].wz) > 1048576LL) {
                        fits_mid = false; break;
                    }
                }
                if (fits_mid) {
                    /* Independently compute exact t=1/2 midpoint via BrepBigRat de Casteljau! */
                    BrepBigRat r1_2; br_init(&r1_2); br_set_i64(&r1_2, 1, 2);
                    BrepVec3Nf lvl[4], tmp_v;
                    BrepBigRat wl[4], wa, wb, inv_w;
                    ff_v3_init(&tmp_v, 1u); br_init(&wa); br_init(&wb); br_init(&inv_w);
                    for (int k = 0; k < 4; k++) {
                        ff_v3_init(&lvl[k], 1u); br_init(&wl[k]);
                        ff_v3_scale_rat(&lvl[k], &sol->nf, &ec->ctrl[k], &ec->w[k]);
                        br_copy(&wl[k], &ec->w[k]);
                    }
                    for (int step = 3; step >= 1; step--) {
                        for (int k = 0; k < step; k++) {
                            ff_v3_add(&lvl[k], &sol->nf, &lvl[k], &lvl[k + 1]);
                            ff_v3_scale_rat(&lvl[k], &sol->nf, &lvl[k], &r1_2);
                            br_add(&wl[k], &wl[k], &wl[k + 1]);
                            br_mul(&wl[k], &wl[k], &r1_2);
                        }
                    }
                    BrepBigRat one; br_init(&one); br_set_i64(&one, 1, 1);
                    br_div(&inv_w, &one, &wl[0]);
                    ff_v3_scale_rat(&tmp_v, &sol->nf, &lvl[0], &inv_w);
                    /* Convert independent exact midpoint tmp_v into scaled integer homogeneous point */
                    BrepBigRat m_rat[3] = { tmp_v.x.c[0], tmp_v.y.c[0], tmp_v.z.c[0] };
                    i64 mn[3], md[3], mlcm = 1;
                    bool m_ok = true;
                    for (int a = 0; a < 3; a++) {
                        if (!ff_bi_to_i64(&m_rat[a].num, &mn[a]) || !ff_bi_to_i64(&m_rat[a].den, &md[a]) || md[a] <= 0) {
                            m_ok = false; break;
                        }
                        i64 g = ff_gcd_i64(mlcm, md[a]);
                        if (md[a] / g > 1048576LL / mlcm) { m_ok = false; break; }
                        mlcm = (mlcm / g) * md[a];
                    }
                    if (m_ok) {
                        BrepX64RatCtrlPt mid_pt;
                        mid_pt.w = mlcm;
                        for (int a = 0; a < 3; a++) {
                            __int128 sv = (__int128)(mlcm / md[a]) * ((__int128)mn[a] - (__int128)o_int[a] * md[a]) * (__int128)csc;
                            if (sv < -1048576LL || sv > 1048576LL) { m_ok = false; break; }
                            if (a == 0) mid_pt.wx = (i64)sv; else if (a == 1) mid_pt.wy = (i64)sv; else mid_pt.wz = (i64)sv;
                        }
                        if (m_ok) {
                            i64 g = ff_gcd_i64(ff_gcd_i64(mid_pt.wx, mid_pt.wy), ff_gcd_i64(mid_pt.wz, mid_pt.w));
                            mid_pt.wx /= g; mid_pt.wy /= g; mid_pt.wz /= g; mid_pt.w /= g;
                            if (leanqbe_brep_bezier_check_de_casteljau_mid(c4, &mid_pt) != BREP_BEZIER_OK) {
                                bez_ok = false;
                            } else {
                                n_bez_checks++;
                            }
                        }
                    }
                    for (int k = 0; k < 4; k++) { ff_v3_clear(&lvl[k]); br_clear(&wl[k]); }
                    ff_v3_clear(&tmp_v); br_clear(&wa); br_clear(&wb); br_clear(&inv_w); br_clear(&one); br_clear(&r1_2);
                    if (!bez_ok) break;
                }
            }
        }
#endif
    }

    /* 3b. Verify EVERY BREP_FF_PATCH_BEZIER surface patch (P0-1!):
     *     weights > 0, finite coords, independent face-triangle AABB agreement, AND
     *     live x86-64 leanqbe_brep_bezier_check_ctrl_net_box on full (du+1)*(dv+1) net! */
    for (u32 fi = 0; fi < sol->n_faces && bez_ok; fi++) {
        const BrepFfFace *f = &sol->faces[fi];
        if (f->patch_id >= sol->n_patches) { bez_ok = false; break; }
        const BrepFfPatch *p = &sol->patches[f->patch_id];
        if (p->kind != BREP_FF_PATCH_BEZIER) continue;
        if (p->deg_u < 1 || p->deg_u > 3 || p->deg_v < 1 || p->deg_v > 3) { bez_ok = false; break; }

#ifdef BREP_LINK_VERIFIED_X64_CERTS
        BrepVec3Nf flat_pts[16];
        BrepBigRat flat_w[16];
        u32 n_cp = 0u;
#endif
        for (int i = 0; i <= p->deg_u && bez_ok; i++) {
            for (int j = 0; j <= p->deg_v && bez_ok; j++) {
                double wd = br_to_double(&p->w[i][j]);
                double pt[3]; ff_v3_to_dbl(&sol->nf, &p->ctrl[i][j], pt);
                if (p->w[i][j].num.sign <= 0 || p->w[i][j].den.sign <= 0 ||
                    !isfinite(wd) || !(wd > 0.0) || !ff_vec3_finite(pt)) {
                    bez_ok = false; break;
                }
                for (int c = 0; c < 3; c++) {
                    if (pt[c] < m_min[c] - ctrl_margin || pt[c] > m_max[c] + ctrl_margin) { bez_ok = false; break; }
                }
#ifdef BREP_LINK_VERIFIED_X64_CERTS
                flat_pts[n_cp] = p->ctrl[i][j];
                flat_w[n_cp] = p->w[i][j];
                n_cp++;
#endif
            }
        }
        if (!bez_ok) break;

        /* Independent face-mesh check: corners & center S(u,v) must lie within face's triangulated AABB! */
        if (f->n_tris > 0u) {
            double fbmin[3] = { 1e300, 1e300, 1e300 }, fbmax[3] = { -1e300, -1e300, -1e300 };
            for (u32 ti = 0; ti < f->n_tris; ti++) {
                const double *vs[3] = { f->tris[ti].a, f->tris[ti].b, f->tris[ti].c };
                for (int k = 0; k < 3; k++)
                    for (int c = 0; c < 3; c++) {
                        if (vs[k][c] < fbmin[c]) fbmin[c] = vs[k][c];
                        if (vs[k][c] > fbmax[c]) fbmax[c] = vs[k][c];
                    }
            }
            double fdiag = sqrt((fbmax[0]-fbmin[0])*(fbmax[0]-fbmin[0]) +
                                (fbmax[1]-fbmin[1])*(fbmax[1]-fbmin[1]) +
                                (fbmax[2]-fbmin[2])*(fbmax[2]-fbmin[2]));
            double ftol = 1e-2 * fmax(1.0, fdiag);
            static const double sp_uv[5][2] = {
                {0.0, 0.0}, {1.0, 0.0}, {0.0, 1.0}, {1.0, 1.0}, {0.5, 0.5}
            };
            for (int si = 0; si < 5 && bez_ok; si++) {
                double spt[3];
                ff_patch_eval_dbl(&sol->nf, p, sp_uv[si][0], sp_uv[si][1], spt, NULL);
                for (int c = 0; c < 3; c++) {
                    if (!isfinite(spt[c]) || spt[c] < fbmin[c] - ftol || spt[c] > fbmax[c] + ftol) {
                        bez_ok = false; break;
                    }
                }
            }
        }
        if (!bez_ok) break;

#ifdef BREP_LINK_VERIFIED_X64_CERTS
        BrepX64RatCtrlPt pnet[16];
        i64 csc = 1;
        int cvt = ff_rat_ctrl_net_to_x64(&sol->nf, flat_pts, flat_w, n_cp, o_int, 1048576LL, 1073741824LL, pnet, &csc);
        if (cvt == 0) { bez_ok = false; break; }
        BrepX64BezierBox3 ibox; memset(&ibox, 0, sizeof(ibox));
        ibox.scale_den = 1;
        double plo_x = floor((m_min[0] - ctrl_margin - (double)o_int[0]) * (double)csc) - 2.0;
        double phi_x = ceil ((m_max[0] + ctrl_margin - (double)o_int[0]) * (double)csc) + 2.0;
        double plo_y = floor((m_min[1] - ctrl_margin - (double)o_int[1]) * (double)csc) - 2.0;
        double phi_y = ceil ((m_max[1] + ctrl_margin - (double)o_int[1]) * (double)csc) + 2.0;
        double plo_z = floor((m_min[2] - ctrl_margin - (double)o_int[2]) * (double)csc) - 2.0;
        double phi_z = ceil ((m_max[2] + ctrl_margin - (double)o_int[2]) * (double)csc) + 2.0;
        ibox.xmin = (plo_x < -1073741824.0) ? -1073741824LL : (i64)plo_x;
        ibox.xmax = (phi_x >  1073741824.0) ?  1073741824LL : (i64)phi_x;
        ibox.ymin = (plo_y < -1073741824.0) ? -1073741824LL : (i64)plo_y;
        ibox.ymax = (phi_y >  1073741824.0) ?  1073741824LL : (i64)phi_y;
        ibox.zmin = (plo_z < -1073741824.0) ? -1073741824LL : (i64)plo_z;
        ibox.zmax = (phi_z >  1073741824.0) ?  1073741824LL : (i64)phi_z;
        if (leanqbe_brep_bezier_check_ctrl_net_box(pnet, (u64)n_cp, &ibox) != BREP_BEZIER_OK) {
            bez_ok = false; break;
        }
        n_bez_checks++;
#endif
    }

    bool ok = topo_ok && (wrc == BREP_OK) && bez_ok && (vol > 0.0);
    if (rep) {
        rep->status = ok ? BREP_OK : BREP_ERR_CERT_FAIL;
        rep->topo_ok = topo_ok;
        rep->mesh_watertight_ok = (wrc == BREP_OK);
        rep->bezier_cert_ok = bez_ok;
        rep->n_faces = sol->n_faces;
        rep->n_sheets = 1u;
        rep->euler_chi = chi;
        rep->n_bezier_checks = n_bez_checks;
        rep->volume = vol;
        snprintf(rep->detail, sizeof(rep->detail), "%s (topo=%d mesh=%d bez=%d chi=%d)",
                 ok ? "OK" : "FAIL", topo_ok ? 1 : 0, (wrc == BREP_OK) ? 1 : 0, bez_ok ? 1 : 0, chi);
    }
    return ok ? BREP_OK : BREP_ERR_CERT_FAIL;
}
