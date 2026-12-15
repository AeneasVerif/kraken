/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_hlr_geom.inc — Surface/UV caches, B-Rep edge projection (LINE, ARC,
 * ELLIPSE, POLYLINE), and exact analytical silhouette/occluding-contour
 * extraction for CYLINDER, CONE, SPHERE, TORUS, and HYPERBOLOID.
 * Included directly inside `brep_hlr.c`.
 */

/* ============================================================================
 * 1. Memory, Vector & Exact RealAlg Double Helpers
 * ============================================================================ */

static void *hlr_xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_hlr: OOM\n"); abort(); }
    return p;
}

static void *hlr_xrealloc(void *ptr, size_t sz) {
    void *p = realloc(ptr, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_hlr: OOM\n"); abort(); }
    return p;
}

static double hlr_key_to_f64(u64 k) {
    u64 bits = brep_key_to_f64_bits(k);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

static double hlr_dot3(const double a[3], const double b[3]) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static void hlr_cross3(const double a[3], const double b[3], double out[3]) {
    double x = a[1] * b[2] - a[2] * b[1];
    double y = a[2] * b[0] - a[0] * b[2];
    double z = a[0] * b[1] - a[1] * b[0];
    out[0] = x; out[1] = y; out[2] = z;
}

static double hlr_norm3(const double a[3]) {
    return sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]);
}

static double hlr_dist3(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return sqrt(dx * dx + dy * dy + dz * dz);
}

static double hlr_dist2(const double a[2], const double b[2]) {
    double dx = a[0] - b[0], dy = a[1] - b[1];
    return sqrt(dx * dx + dy * dy);
}

static bool hlr_vec3_finite(const double a[3]) {
    return isfinite(a[0]) && isfinite(a[1]) && isfinite(a[2]);
}

static bool hlr_normalize3(const double a[3], double out[3]) {
    if (!a || !hlr_vec3_finite(a)) { out[0] = 0.0; out[1] = 0.0; out[2] = 1.0; return false; }
    double l = hlr_norm3(a);
    if (!isfinite(l) || !(l > 1e-30)) { out[0] = 0.0; out[1] = 0.0; out[2] = 1.0; return false; }
    out[0] = a[0] / l; out[1] = a[1] / l; out[2] = a[2] / l;
    return true;
}

static double hlr_wrap_2pi(double a) {
    double r = fmod(a, BREP_HLR_TWO_PI);
    if (r < 0.0) r += BREP_HLR_TWO_PI;
    return r;
}

static double hlr_ra_to_double(const BrepNumField *nf, const BrepRealAlg *ra) {
    if (!ra) return 0.0;
    if (ra->is_nf) return nfe_to_double(nf, &ra->val);
    double lo = br_to_double(&ra->lo);
    double hi = br_to_double(&ra->hi);
    if (!ra->poly || ra->poly->deg <= 0 || !(hi > lo)) return 0.5 * (lo + hi);
    int deg = ra->poly->deg;
    double c[BREP_POLY1_MAX_DEG + 1];
    for (int k = 0; k <= deg; k++) c[k] = nfe_to_double(nf, &ra->poly->c[k]);
    int slo = ra->sgn_lo;
    if (slo == 0) {
        double v = c[deg];
        for (int k = deg - 1; k >= 0; k--) v = v * lo + c[k];
        slo = (v > 0.0) ? 1 : (v < 0.0 ? -1 : 0);
    }
    for (int it = 0; it < 56; it++) {
        double mid = 0.5 * (lo + hi);
        if (mid == lo || mid == hi) break;
        double val = c[deg];
        for (int k = deg - 1; k >= 0; k--) val = val * mid + c[k];
        if (val == 0.0) return mid;
        int sm = (val > 0.0) ? 1 : -1;
        if (sm == slo) lo = mid; else hi = mid;
    }
    return 0.5 * (lo + hi);
}

static void hlr_proj_pt(const BrepHlrProj *proj, const double p3[3], double out2[2]) {
    double d[3] = { p3[0] - proj->origin[0], p3[1] - proj->origin[1], p3[2] - proj->origin[2] };
    out2[0] = hlr_dot3(d, proj->axis_u);
    out2[1] = hlr_dot3(d, proj->axis_v);
}

static void hlr_proj_vec(const BrepHlrProj *proj, const double v3[3], double out2[2]) {
    out2[0] = hlr_dot3(v3, proj->axis_u);
    out2[1] = hlr_dot3(v3, proj->axis_v);
}

/* ============================================================================
 * 2. Projection Frame Constructors
 * ============================================================================ */

void brep_hlr_proj_init(BrepHlrProj *proj,
                        const double origin[3],
                        const double axis_u[3],
                        const double axis_v[3],
                        const double view_dir[3]) {
    if (!proj) return;
    memset(proj, 0, sizeof(*proj));
    for (int i = 0; i < 3; i++) {
        proj->origin[i] = (origin && isfinite(origin[i])) ? origin[i] : 0.0;
    }
    double n[3] = { 0.0, 0.0, 1.0 };
    if (view_dir) hlr_normalize3(view_dir, n);
    double u[3] = { 1.0, 0.0, 0.0 };
    if (axis_u) {
        double un = hlr_dot3(axis_u, n);
        double up[3] = { axis_u[0] - un * n[0], axis_u[1] - un * n[1], axis_u[2] - un * n[2] };
        if (!hlr_normalize3(up, u)) {
            double fb[3] = { (fabs(n[0]) < 0.9) ? 1.0 : 0.0, (fabs(n[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
            hlr_cross3(fb, n, up);
            hlr_normalize3(up, u);
        }
    } else if (axis_v) {
        double up[3];
        hlr_cross3(axis_v, n, up);
        if (!hlr_normalize3(up, u)) {
            double fb[3] = { (fabs(n[0]) < 0.9) ? 1.0 : 0.0, (fabs(n[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
            hlr_cross3(fb, n, up);
            hlr_normalize3(up, u);
        }
    } else {
        double fb[3] = { (fabs(n[2]) < 0.9) ? 0.0 : 1.0, 0.0, (fabs(n[2]) < 0.9) ? 1.0 : 0.0 };
        double up[3];
        hlr_cross3(fb, n, up);
        hlr_normalize3(up, u);
    }
    double v[3];
    hlr_cross3(n, u, v);
    hlr_normalize3(v, v);
    if (axis_v && hlr_dot3(v, axis_v) < 0.0) {
        for (int i = 0; i < 3; i++) { u[i] = -u[i]; v[i] = -v[i]; }
    }
    for (int i = 0; i < 3; i++) {
        proj->axis_u[i] = u[i];
        proj->axis_v[i] = v[i];
        proj->view_dir[i] = n[i];
    }
    proj->include_hidden = true;
    proj->include_outlines = true;
    proj->include_smooth_edges = false;
    proj->crease_cos_tol = 0.9995;
    proj->curve_subdivs = 48u;
}

void brep_hlr_proj_from_dir(BrepHlrProj *proj,
                            const double origin[3],
                            const double view_dir[3]) {
    if (!proj) return;
    double n[3] = { 0.0, 0.0, 1.0 };
    if (view_dir) hlr_normalize3(view_dir, n);
    /* Canonical OCCT-style gp_Ax2(O, N) orthonormal frame */
    double ax = fabs(n[0]), ay = fabs(n[1]), az = fabs(n[2]);
    double ref[3];
    if (ax <= ay && ax <= az) { ref[0] = 1.0; ref[1] = 0.0; ref[2] = 0.0; }
    else if (ay <= az)        { ref[0] = 0.0; ref[1] = 1.0; ref[2] = 0.0; }
    else                      { ref[0] = 0.0; ref[1] = 0.0; ref[2] = 1.0; }
    double u[3], v[3];
    hlr_cross3(ref, n, u);
    hlr_normalize3(u, u);
    hlr_cross3(n, u, v);
    hlr_normalize3(v, v);
    brep_hlr_proj_init(proj, origin, u, v, n);
}

void brep_hlr_proj_from_quat(BrepHlrProj *proj,
                             const double origin[3],
                             const double quat_xyzw[4]) {
    if (!proj) return;
    double x = 0.0, y = 0.0, z = 0.0, w = 1.0;
    if (quat_xyzw && isfinite(quat_xyzw[0]) && isfinite(quat_xyzw[1]) &&
        isfinite(quat_xyzw[2]) && isfinite(quat_xyzw[3])) {
        x = quat_xyzw[0]; y = quat_xyzw[1]; z = quat_xyzw[2]; w = quat_xyzw[3];
    }
    double l = sqrt(x * x + y * y + z * z + w * w);
    if (isfinite(l) && l > 1e-30) { x /= l; y /= l; z /= l; w /= l; }
    else { x = 0.0; y = 0.0; z = 0.0; w = 1.0; }
    double u[3] = { 1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y + w * z), 2.0 * (x * z - w * y) };
    double v[3] = { 2.0 * (x * y - w * z), 1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z + w * x) };
    double n[3] = { 2.0 * (x * z + w * y), 2.0 * (y * z - w * x), 1.0 - 2.0 * (x * x + y * y) };
    brep_hlr_proj_init(proj, origin, u, v, n);
}

/* ============================================================================
 * 3. Precomputed Double-Precision Surface & Face UV Trim Cache
 * ============================================================================ */

typedef struct {
    BrepSurfKind kind;
    i32          orient;
    i32          hemi;
    i32          minor_quad;
    double       origin[3];
    double       e1[3];
    double       e2[3];
    double       axis[3];
    double       unit_n[3]; /* unit plane normal or unit axis */
    double       e1_u[3];   /* unit e1 for quadrics */
    double       e2_u[3];   /* unit e2 for quadrics */
    double       r_major;
    double       r_minor;
    double       z0;
    double       z1;
    /* Plane metric inverse for fast inverse UV */
    double       g11, g12, g22, inv_det;
} HlrSurfCache;

typedef struct {
    BrepUvSegKind kind;
    u32           n_pts;   /* >= 2: for LINE = 2, for ALG = sampled UV polyline */
    double       *uv;      /* 2 * n_pts doubles */
    double        umin, umax, vmin, vmax;
    /* Optional cached bivariate poly G(u,v)=0 for exact root polish */
    bool          has_poly;
    int           deg_u, deg_v;
    double        c[BREP_POLY2_MAX_U + 1][BREP_POLY2_MAX_V + 1];
} HlrUvSegCache;

typedef struct {
    bool           is_hole;
    u32            n_segs;
    HlrUvSegCache *segs;
} HlrUvLoopCache;

typedef struct {
    u32             surf_id;
    i32             orient;
    bool            is_unit_sq;
    double          bmin[3];
    double          bmax[3];
    u32             n_loops;
    HlrUvLoopCache *loops;
} HlrFaceCache;

typedef struct {
    const BrepShell *sh;
    u32              n_surfs;
    HlrSurfCache    *surfs;
    u32              n_faces;
    HlrFaceCache    *faces;
    double           bmin[3];
    double           bmax[3];
} HlrShellCache;

static void hlr_surf_eval(const HlrSurfCache *s, double u, double v, double out[3]) {
    if (s->kind == BREP_SURF_PLANE) {
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + u * s->e1[c] + v * s->e2[c];
        return;
    }
    double wu = 1.0 + u * u;
    double cu = (1.0 - u * u) / wu;
    double su = (2.0 * u) / wu;
    double rx[3];
    for (int c = 0; c < 3; c++) rx[c] = cu * s->e1[c] + su * s->e2[c];
    if (s->kind == BREP_SURF_CYLINDER) {
        double zv = s->z0 + v * (s->z1 - s->z0);
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + s->r_major * rx[c] + zv * s->axis[c];
        return;
    }
    if (s->kind == BREP_SURF_CONE) {
        double zv = s->z0 + v * (s->z1 - s->z0);
        double rad = s->r_major * zv;
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + rad * rx[c] + zv * s->axis[c];
        return;
    }
    if (s->kind == BREP_SURF_HYPERBOLOID) {
        double zv = s->z0 + v * (s->z1 - s->z0);
        double sz = s->r_minor * zv;
        double c1 = s->r_major * cu - sz * su;
        double c2 = s->r_major * su + sz * cu;
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + c1 * s->e1[c] + c2 * s->e2[c] + zv * s->axis[c];
        return;
    }
    double wv = 1.0 + v * v;
    double cv = (1.0 - v * v) / wv;
    double sv = (2.0 * v) / wv;
    if (s->kind == BREP_SURF_SPHERE) {
        double rr = (s->hemi == 0) ? (s->r_major * sv) : (s->r_major * cv);
        double aa = (s->hemi == 0) ? (-s->r_major * cv) : (s->r_major * sv);
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + rr * rx[c] + aa * s->axis[c];
        return;
    }
    if (s->kind == BREP_SURF_TORUS) {
        int qv = s->minor_quad & 3;
        double rho, zeta;
        if (qv == 0)      { rho =  cv; zeta =  sv; }
        else if (qv == 1) { rho = -sv; zeta =  cv; }
        else if (qv == 2) { rho = -cv; zeta = -sv; }
        else              { rho =  sv; zeta = -cv; }
        double rad = s->r_major + s->r_minor * rho;
        for (int c = 0; c < 3; c++) out[c] = s->origin[c] + rad * rx[c] + (s->r_minor * zeta) * s->axis[c];
        return;
    }
    out[0] = out[1] = out[2] = 0.0;
}

static void hlr_surf_normal(const HlrSurfCache *s, i32 face_orient,
                            const double pt[3], double n_out[3]) {
    double sgn = (double)(s->orient * face_orient);
    if (s->kind == BREP_SURF_PLANE) {
        for (int c = 0; c < 3; c++) n_out[c] = sgn * s->unit_n[c];
        return;
    }
    double dp[3] = { pt[0] - s->origin[0], pt[1] - s->origin[1], pt[2] - s->origin[2] };
    double g[3] = { 0.0, 0.0, 0.0 };
    if (s->kind == BREP_SURF_SPHERE) {
        for (int c = 0; c < 3; c++) g[c] = dp[c];
    } else if (s->kind == BREP_SURF_CYLINDER) {
        double da = hlr_dot3(dp, s->unit_n);
        for (int c = 0; c < 3; c++) g[c] = dp[c] - da * s->unit_n[c];
    } else if (s->kind == BREP_SURF_CONE || s->kind == BREP_SURF_HYPERBOLOID) {
        double da = hlr_dot3(dp, s->unit_n);
        double k = (s->kind == BREP_SURF_CONE) ? s->r_major : s->r_minor;
        double sc = (1.0 + k * k) * da;
        for (int c = 0; c < 3; c++) g[c] = dp[c] - sc * s->unit_n[c];
    } else if (s->kind == BREP_SURF_TORUS) {
        double x = hlr_dot3(dp, s->e1_u);
        double y = hlr_dot3(dp, s->e2_u);
        double z = hlr_dot3(dp, s->unit_n);
        double rho = sqrt(x * x + y * y);
        if (rho > 1e-14) {
            double dr = rho - s->r_major;
            double ux = x / rho, uy = y / rho;
            for (int c = 0; c < 3; c++) {
                g[c] = dr * (ux * s->e1_u[c] + uy * s->e2_u[c]) + z * s->unit_n[c];
            }
        } else {
            for (int c = 0; c < 3; c++) g[c] = z * s->unit_n[c];
        }
    }
    if (!hlr_normalize3(g, n_out)) {
        n_out[0] = 0.0; n_out[1] = 0.0; n_out[2] = 1.0;
    }
    for (int c = 0; c < 3; c++) n_out[c] *= sgn;
}

/* Inverse stereographic UV map: returns true iff P maps cleanly into the patch chart. */
static bool hlr_surf_inv_uv(const HlrSurfCache *s, const double pt[3],
                            double *u_out, double *v_out) {
    double dp[3] = { pt[0] - s->origin[0], pt[1] - s->origin[1], pt[2] - s->origin[2] };
    if (s->kind == BREP_SURF_PLANE) {
        double b1 = hlr_dot3(dp, s->e1);
        double b2 = hlr_dot3(dp, s->e2);
        *u_out = (s->g22 * b1 - s->g12 * b2) * s->inv_det;
        *v_out = (-s->g12 * b1 + s->g11 * b2) * s->inv_det;
        return true;
    }
    double dx = hlr_dot3(dp, s->e1_u);
    double dy = hlr_dot3(dp, s->e2_u);
    double dz = hlr_dot3(dp, s->unit_n);
    double rho = sqrt(dx * dx + dy * dy);

    if (s->kind == BREP_SURF_CYLINDER) {
        if (rho < 1e-12) return false;
        double span = s->z1 - s->z0;
        if (fabs(span) < 1e-18) return false;
        double phi = atan2(dy, dx);
        if (phi < -1e-7 || phi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        *u_out = tan(0.5 * phi);
        *v_out = (dz - s->z0) / span;
        return true;
    }
    if (s->kind == BREP_SURF_CONE) {
        double span = s->z1 - s->z0;
        if (fabs(span) < 1e-18) return false;
        double v = (dz - s->z0) / span;
        if (rho < 1e-12) {
            /* Apex pole */
            *u_out = 0.5;
            *v_out = v;
            return true;
        }
        double phi = atan2(dy, dx);
        if (phi < -1e-7 || phi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        *u_out = tan(0.5 * phi);
        *v_out = v;
        return true;
    }
    if (s->kind == BREP_SURF_SPHERE) {
        double v = 0.0;
        if (s->hemi == 0) {
            if (dz > 1e-7 * s->r_major) return false;
            double th = atan2(rho, -dz);
            if (th < -1e-7 || th > 0.5 * BREP_HLR_PI + 1e-7) return false;
            v = tan(0.5 * th);
        } else {
            if (dz < -1e-7 * s->r_major) return false;
            double th = atan2(dz, rho);
            if (th < -1e-7 || th > 0.5 * BREP_HLR_PI + 1e-7) return false;
            v = tan(0.5 * th);
        }
        if (rho < 1e-12 * s->r_major) {
            *u_out = 0.5;
            *v_out = v;
            return true;
        }
        double phi = atan2(dy, dx);
        if (phi < -1e-7 || phi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        *u_out = tan(0.5 * phi);
        *v_out = v;
        return true;
    }
    if (s->kind == BREP_SURF_TORUS) {
        if (rho < 1e-12) return false;
        double phi = atan2(dy, dx);
        if (phi < -1e-7 || phi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        double dr = rho - s->r_major;
        double psi = atan2(dz, dr);
        if (psi < 0.0) psi += BREP_HLR_TWO_PI;
        double qbase = 0.5 * BREP_HLR_PI * (double)(s->minor_quad & 3);
        double dpsi = psi - qbase;
        if (dpsi < -BREP_HLR_PI) dpsi += BREP_HLR_TWO_PI;
        if (dpsi >  BREP_HLR_PI) dpsi -= BREP_HLR_TWO_PI;
        if (dpsi < -1e-7 || dpsi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        *u_out = tan(0.5 * phi);
        *v_out = tan(0.5 * dpsi);
        return true;
    }
    if (s->kind == BREP_SURF_HYPERBOLOID) {
        double span = s->z1 - s->z0;
        if (fabs(span) < 1e-18) return false;
        double v = (dz - s->z0) / span;
        double sz = s->r_minor * dz;
        double denom = s->r_major * s->r_major + sz * sz;
        if (denom < 1e-18) return false;
        double cu = (dx * s->r_major + dy * sz) / denom;
        double su = (dy * s->r_major - dx * sz) / denom;
        double phi = atan2(su, cu);
        if (phi < -1e-7 || phi > 0.5 * BREP_HLR_PI + 1e-7) return false;
        *u_out = tan(0.5 * phi);
        *v_out = v;
        return true;
    }
    return false;
}

static void hlr_poly2_eval_grad(const HlrUvSegCache *sc, double u, double v,
                                double *g_out, double *gu_out, double *gv_out) {
    double g = 0.0, gu = 0.0, gv = 0.0;
    double up = 1.0;
    for (int i = 0; i <= sc->deg_u; i++) {
        double vp = 1.0;
        for (int j = 0; j <= sc->deg_v; j++) {
            double cij = sc->c[i][j];
            if (cij != 0.0) {
                g += cij * up * vp;
                if (i > 0) gu += cij * (double)i * (up / (fabs(u) > 1e-300 ? u : 1.0)) * vp;
                if (j > 0) gv += cij * up * (double)j * (vp / (fabs(v) > 1e-300 ? v : 1.0));
            }
            vp *= v;
        }
        up *= u;
    }
    /* Safe exact derivative when u==0 or v==0 */
    if (fabs(u) <= 1e-300 || fabs(v) <= 1e-300) {
        gu = 0.0; gv = 0.0;
        double upw[BREP_POLY2_MAX_U + 1];
        double vpw[BREP_POLY2_MAX_V + 1];
        upw[0] = 1.0; for (int i = 1; i <= sc->deg_u; i++) upw[i] = upw[i - 1] * u;
        vpw[0] = 1.0; for (int j = 1; j <= sc->deg_v; j++) vpw[j] = vpw[j - 1] * v;
        for (int i = 0; i <= sc->deg_u; i++) {
            for (int j = 0; j <= sc->deg_v; j++) {
                double cij = sc->c[i][j];
                if (i > 0) gu += cij * (double)i * upw[i - 1] * vpw[j];
                if (j > 0) gv += cij * (double)j * upw[i] * vpw[j - 1];
            }
        }
    }
    if (g_out)  *g_out  = g;
    if (gu_out) *gu_out = gu;
    if (gv_out) *gv_out = gv;
}

static void hlr_build_shell_cache(const BrepShell *sh, HlrShellCache *sc) {
    memset(sc, 0, sizeof(*sc));
    sc->sh = sh;
    sc->n_surfs = sh->n_surfs;
    sc->surfs = (HlrSurfCache *)hlr_xcalloc(sh->n_surfs ? sh->n_surfs : 1u, sizeof(HlrSurfCache));
    for (u32 i = 0; i < sh->n_surfs; i++) {
        const BrepSurf *src = &sh->surfs[i];
        HlrSurfCache *dst = &sc->surfs[i];
        dst->kind = src->kind;
        dst->orient = src->orient;
        dst->hemi = src->hemi;
        dst->minor_quad = src->minor_quad;
        dst->origin[0] = nfe_to_double(&sh->nf, &src->origin.x);
        dst->origin[1] = nfe_to_double(&sh->nf, &src->origin.y);
        dst->origin[2] = nfe_to_double(&sh->nf, &src->origin.z);
        dst->e1[0] = nfe_to_double(&sh->nf, &src->e1.x);
        dst->e1[1] = nfe_to_double(&sh->nf, &src->e1.y);
        dst->e1[2] = nfe_to_double(&sh->nf, &src->e1.z);
        dst->e2[0] = nfe_to_double(&sh->nf, &src->e2.x);
        dst->e2[1] = nfe_to_double(&sh->nf, &src->e2.y);
        dst->e2[2] = nfe_to_double(&sh->nf, &src->e2.z);
        dst->axis[0] = nfe_to_double(&sh->nf, &src->axis.x);
        dst->axis[1] = nfe_to_double(&sh->nf, &src->axis.y);
        dst->axis[2] = nfe_to_double(&sh->nf, &src->axis.z);
        hlr_normalize3(dst->axis, dst->unit_n);
        hlr_normalize3(dst->e1, dst->e1_u);
        hlr_normalize3(dst->e2, dst->e2_u);
        dst->r_major = nfe_to_double(&sh->nf, &src->r_major);
        dst->r_minor = nfe_to_double(&sh->nf, &src->r_minor);
        dst->z0 = nfe_to_double(&sh->nf, &src->z0);
        dst->z1 = nfe_to_double(&sh->nf, &src->z1);
        dst->g11 = hlr_dot3(dst->e1, dst->e1);
        dst->g12 = hlr_dot3(dst->e1, dst->e2);
        dst->g22 = hlr_dot3(dst->e2, dst->e2);
        double det = dst->g11 * dst->g22 - dst->g12 * dst->g12;
        dst->inv_det = (fabs(det) > 1e-30) ? (1.0 / det) : 0.0;
    }

    sc->bmin[0] = hlr_key_to_f64(sh->bbox.xmin_k);
    sc->bmin[1] = hlr_key_to_f64(sh->bbox.ymin_k);
    sc->bmin[2] = hlr_key_to_f64(sh->bbox.zmin_k);
    sc->bmax[0] = hlr_key_to_f64(sh->bbox.xmax_k);
    sc->bmax[1] = hlr_key_to_f64(sh->bbox.ymax_k);
    sc->bmax[2] = hlr_key_to_f64(sh->bbox.zmax_k);

    sc->n_faces = sh->n_faces;
    sc->faces = (HlrFaceCache *)hlr_xcalloc(sh->n_faces ? sh->n_faces : 1u, sizeof(HlrFaceCache));
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        HlrFaceCache *fc = &sc->faces[fi];
        fc->surf_id = f->surf_id;
        fc->orient = f->orient;
        fc->bmin[0] = hlr_key_to_f64(f->bbox.xmin_k);
        fc->bmin[1] = hlr_key_to_f64(f->bbox.ymin_k);
        fc->bmin[2] = hlr_key_to_f64(f->bbox.zmin_k);
        fc->bmax[0] = hlr_key_to_f64(f->bbox.xmax_k);
        fc->bmax[1] = hlr_key_to_f64(f->bbox.ymax_k);
        fc->bmax[2] = hlr_key_to_f64(f->bbox.zmax_k);

        /* Fast unit-square [0,1]^2 check */
        fc->is_unit_sq = false;
        if (f->n_loops == 1u && f->loops[0].n_segs == 4u) {
            bool ok_sq = true;
            for (u32 k = 0; k < 4u; k++) {
                if (f->loops[0].segs[k].kind == BREP_UV_SEG_ALG) { ok_sq = false; break; }
            }
            if (ok_sq) {
                double u0 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[0].u0);
                double v0 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[0].v0);
                double u1 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[1].u0);
                double v1 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[1].v0);
                double u2 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[2].u0);
                double v2 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[2].v0);
                double u3 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[3].u0);
                double v3 = hlr_ra_to_double(&sh->nf, &f->loops[0].segs[3].v0);
                if (fabs(u0) < 1e-14 && fabs(v0) < 1e-14 &&
                    fabs(u1 - 1.0) < 1e-14 && fabs(v1) < 1e-14 &&
                    fabs(u2 - 1.0) < 1e-14 && fabs(v2 - 1.0) < 1e-14 &&
                    fabs(u3) < 1e-14 && fabs(v3 - 1.0) < 1e-14) {
                    fc->is_unit_sq = true;
                }
            }
        }

        const HlrSurfCache *sf = (f->surf_id < sc->n_surfs) ? &sc->surfs[f->surf_id] : NULL;
        fc->n_loops = f->n_loops;
        fc->loops = (HlrUvLoopCache *)hlr_xcalloc(f->n_loops ? f->n_loops : 1u, sizeof(HlrUvLoopCache));
        for (u32 li = 0; li < f->n_loops; li++) {
            const BrepUvLoop *lp = &f->loops[li];
            HlrUvLoopCache *lc = &fc->loops[li];
            lc->is_hole = lp->is_hole;
            lc->n_segs = lp->n_segs;
            lc->segs = (HlrUvSegCache *)hlr_xcalloc(lp->n_segs ? lp->n_segs : 1u, sizeof(HlrUvSegCache));
            for (u32 si = 0; si < lp->n_segs; si++) {
                const BrepUvSeg *e = &lp->segs[si];
                HlrUvSegCache *ec = &lc->segs[si];
                ec->kind = e->kind;
                double u0 = hlr_ra_to_double(&sh->nf, &e->u0);
                double v0 = hlr_ra_to_double(&sh->nf, &e->v0);
                double u1 = hlr_ra_to_double(&sh->nf, &e->u1);
                double v1 = hlr_ra_to_double(&sh->nf, &e->v1);
                if (e->kind == BREP_UV_SEG_ALG && e->curve_g != NULL) {
                    ec->has_poly = true;
                    ec->deg_u = e->curve_g->deg_u;
                    ec->deg_v = e->curve_g->deg_v;
                    for (int iu = 0; iu <= ec->deg_u; iu++) {
                        for (int iv = 0; iv <= ec->deg_v; iv++) {
                            ec->c[iu][iv] = nfe_to_double(&sh->nf, &e->curve_g->c[iu][iv]);
                        }
                    }
                }
                if (e->kind == BREP_UV_SEG_ALG) {
                    /* Sample high-precision UV polyline guided by canonical gcurve + Newton polish */
                    u32 n_samp = 33u;
                    const BrepGeomCurve *gc = (e->geom_curve_id < sh->n_gcurves) ? &sh->gcurves[e->geom_curve_id] : NULL;
                    if (gc && gc->n_pts >= 3u && sf) {
                        u32 np = gc->n_pts;
                        ec->n_pts = np;
                        ec->uv = (double *)hlr_xcalloc((size_t)np * 2u, sizeof(double));
                        ec->uv[0] = u0; ec->uv[1] = v0;
                        ec->uv[2u * (np - 1u) + 0u] = u1;
                        ec->uv[2u * (np - 1u) + 1u] = v1;
                        bool inv_ok = true;
                        for (u32 k = 1u; k + 1u < np; k++) {
                            u32 gidx = e->curve_reversed ? (np - 1u - k) : k;
                            double pu = 0.0, pv = 0.0;
                            if (!hlr_surf_inv_uv(sf, &gc->pts_xyz[3u * gidx], &pu, &pv)) {
                                inv_ok = false; break;
                            }
                            if (ec->has_poly) {
                                for (int it = 0; it < 6; it++) {
                                    double g, gu, gv;
                                    hlr_poly2_eval_grad(ec, pu, pv, &g, &gu, &gv);
                                    double d2 = gu * gu + gv * gv;
                                    if (d2 < 1e-26 || fabs(g) < 1e-14) break;
                                    pu -= g * gu / d2;
                                    pv -= g * gv / d2;
                                }
                            }
                            ec->uv[2u * k + 0u] = pu;
                            ec->uv[2u * k + 1u] = pv;
                        }
                        if (!inv_ok) { free(ec->uv); ec->uv = NULL; ec->n_pts = 0u; }
                    }
                    if (!ec->uv) {
                        ec->n_pts = n_samp;
                        ec->uv = (double *)hlr_xcalloc((size_t)n_samp * 2u, sizeof(double));
                        double mp = br_to_double(&e->mid_param);
                        double mv = hlr_ra_to_double(&sh->nf, &e->mid_val);
                        double cur_u = u0, cur_v = v0;
                        for (u32 k = 0; k < n_samp; k++) {
                            double t = (double)k / (double)(n_samp - 1u);
                            double tu, tv;
                            if (k == 0u) { tu = u0; tv = v0; }
                            else if (k + 1u == n_samp) { tu = u1; tv = v1; }
                            else {
                                /* Quadratic interpolation through exact midpoint (mp, mv) as seed */
                                if (e->u_monotone) {
                                    tu = u0 + t * (u1 - u0);
                                    double s_mid = (fabs(u1 - u0) > 1e-15) ? (mp - u0) / (u1 - u0) : 0.5;
                                    if (s_mid > 0.05 && s_mid < 0.95) {
                                        double v_lin = v0 + t * (v1 - v0);
                                        double v_mid_lin = v0 + s_mid * (v1 - v0);
                                        double bump = (mv - v_mid_lin) / (s_mid * (1.0 - s_mid));
                                        tv = v_lin + bump * t * (1.0 - t);
                                    } else {
                                        tv = cur_v;
                                    }
                                } else {
                                    tv = v0 + t * (v1 - v0);
                                    double s_mid = (fabs(v1 - v0) > 1e-15) ? (mp - v0) / (v1 - v0) : 0.5;
                                    if (s_mid > 0.05 && s_mid < 0.95) {
                                        double u_lin = u0 + t * (u1 - u0);
                                        double u_mid_lin = u0 + s_mid * (u1 - u0);
                                        double bump = (mv - u_mid_lin) / (s_mid * (1.0 - s_mid));
                                        tu = u_lin + bump * t * (1.0 - t);
                                    } else {
                                        tu = cur_u;
                                    }
                                }
                                if (ec->has_poly) {
                                    for (int it = 0; it < 12; it++) {
                                        double g, gu, gv;
                                        hlr_poly2_eval_grad(ec, tu, tv, &g, &gu, &gv);
                                        if (fabs(g) < 1e-14) break;
                                        if (e->u_monotone && fabs(gv) > 1e-14) tv -= g / gv;
                                        else if (!e->u_monotone && fabs(gu) > 1e-14) tu -= g / gu;
                                        else {
                                            double d2 = gu * gu + gv * gv;
                                            if (d2 < 1e-26) break;
                                            tu -= g * gu / d2; tv -= g * gv / d2;
                                        }
                                    }
                                }
                            }
                            cur_u = tu; cur_v = tv;
                            ec->uv[2u * k + 0u] = tu;
                            ec->uv[2u * k + 1u] = tv;
                        }
                    }
                } else {
                    ec->n_pts = 2u;
                    ec->uv = (double *)hlr_xcalloc(4u, sizeof(double));
                    ec->uv[0] = u0; ec->uv[1] = v0;
                    ec->uv[2] = u1; ec->uv[3] = v1;
                }
                ec->umin = ec->umax = ec->uv[0];
                ec->vmin = ec->vmax = ec->uv[1];
                for (u32 k = 1u; k < ec->n_pts; k++) {
                    double uk = ec->uv[2u * k + 0u], vk = ec->uv[2u * k + 1u];
                    if (uk < ec->umin) ec->umin = uk;
                    if (uk > ec->umax) ec->umax = uk;
                    if (vk < ec->vmin) ec->vmin = vk;
                    if (vk > ec->vmax) ec->vmax = vk;
                }
            }
        }
    }
}

static void hlr_free_shell_cache(HlrShellCache *sc) {
    if (!sc) return;
    if (sc->faces) {
        for (u32 fi = 0; fi < sc->n_faces; fi++) {
            HlrFaceCache *fc = &sc->faces[fi];
            if (fc->loops) {
                for (u32 li = 0; li < fc->n_loops; li++) {
                    HlrUvLoopCache *lc = &fc->loops[li];
                    if (lc->segs) {
                        for (u32 si = 0; si < lc->n_segs; si++) free(lc->segs[si].uv);
                        free(lc->segs);
                    }
                }
                free(fc->loops);
            }
        }
        free(sc->faces);
    }
    free(sc->surfs);
    memset(sc, 0, sizeof(*sc));
}

/* Exact 2D UV point-in-face test: returns +1 inside, 0 on boundary (within tol), -1 outside. */
static i32 hlr_uv_point_in_face(const HlrFaceCache *fc, double uq, double vq, double tol) {
    if (fc->is_unit_sq) {
        if (uq < -tol || uq > 1.0 + tol || vq < -tol || vq > 1.0 + tol) return -1;
        if (uq > tol && uq < 1.0 - tol && vq > tol && vq < 1.0 - tol) return 1;
        return 0;
    }
    int winding = 0;
    for (u32 li = 0; li < fc->n_loops; li++) {
        const HlrUvLoopCache *lc = &fc->loops[li];
        for (u32 si = 0; si < lc->n_segs; si++) {
            const HlrUvSegCache *ec = &lc->segs[si];
            /* Distance to segment boundary check (exact polish for ALG) */
            if (uq >= ec->umin - tol && uq <= ec->umax + tol &&
                vq >= ec->vmin - tol && vq <= ec->vmax + tol) {
                for (u32 k = 0; k + 1u < ec->n_pts; k++) {
                    double ax = ec->uv[2u * k], ay = ec->uv[2u * k + 1u];
                    double bx = ec->uv[2u * (k + 1u)], by = ec->uv[2u * (k + 1u) + 1u];
                    double dx = bx - ax, dy = by - ay;
                    double l2 = dx * dx + dy * dy;
                    double t = (l2 > 1e-30) ? (((uq - ax) * dx + (vq - ay) * dy) / l2) : 0.0;
                    if (t < 0.0) t = 0.0; else if (t > 1.0) t = 1.0;
                    double px = ax + t * dx - uq, py = ay + t * dy - vq;
                    if (px * px + py * py <= tol * tol) return 0;
                }
            }
            /* Winding number over polyline chords (+Y ray from (uq, vq)) */
            for (u32 k = 0; k + 1u < ec->n_pts; k++) {
                double ax = ec->uv[2u * k], ay = ec->uv[2u * k + 1u];
                double bx = ec->uv[2u * (k + 1u)], by = ec->uv[2u * (k + 1u) + 1u];
                if (ay <= vq) {
                    if (by > vq) {
                        double cross = (bx - ax) * (vq - ay) - (uq - ax) * (by - ay);
                        if (cross > 0.0) winding++;
                    }
                } else {
                    if (by <= vq) {
                        double cross = (bx - ax) * (vq - ay) - (uq - ax) * (by - ay);
                        if (cross < 0.0) winding--;
                    }
                }
            }
        }
    }
    return (winding != 0) ? 1 : -1;
}

/* ============================================================================
 * 4. Internal Raw 3D+2D Projected Curve Representation
 * ============================================================================ */

#define HLR_MAX_OWN_FACES 16u

typedef struct {
    BrepHlrCurveKind kind;
    BrepHlrEdgeClass edge_class;
    bool             visible;

    /* 2D data */
    double           p0_2d[2], p1_2d[2];
    double           center_2d[2];
    double           major_dir[2]; /* unit 2D major axis; minor_dir = (-major_dir[1], major_dir[0]) */
    double           rx, ry;
    double           a0, a1;       /* |a1 - a0| <= 2*pi */

    /* 3D pre-image data (exact parameter match!) */
    double           p0_3d[3], p1_3d[3];
    double           c3[3];        /* 3D circle center */
    double           m3[3], n3[3]; /* unit orthonormal basis in circle plane matching (major_dir, minor_dir) */
    double           r3;           /* 3D circle radius */
    double           c_axis[3];    /* unit circle plane normal */
    bool             is_edgeon_circle; /* true: 2D LINE whose 3D pre-image lies on circle arc [a0, a1] */
    double           edgeon_sin_sgn;   /* +1 or -1 branch of sin(a) on edge-on semicircle */

    /* Polyline data (for BREP_HLR_POLYLINE) */
    u32              n_pts;
    double          *pts_2d;
    double          *pts_3d;
    double          *s_param;      /* normalized chord-length parameter in [0, 1] */

    /* Local dihedral convexity info for exact local self-occlusion check */
    bool             has_dihedral;
    bool             is_convex_edge; /* true if dihedral < 180 deg, false if reflex */
    u32              shell_idx;
    u32              face_a;
    u32              face_b;
    u32              geom_curve_id;
    u32              n_own_faces;
    u32              own_faces[HLR_MAX_OWN_FACES];

    /* 2D AABB */
    double           bmin[2], bmax[2];
} HlrRawCurve;

typedef struct {
    u32          n, cap;
    HlrRawCurve *items;
} HlrRawList;

static void hlr_raw_list_init(HlrRawList *l) { memset(l, 0, sizeof(*l)); }

static void hlr_raw_curve_free(HlrRawCurve *c) {
    free(c->pts_2d); free(c->pts_3d); free(c->s_param);
    c->pts_2d = NULL; c->pts_3d = NULL; c->s_param = NULL;
    c->n_pts = 0u;
}

static void hlr_raw_list_free(HlrRawList *l) {
    for (u32 i = 0; i < l->n; i++) hlr_raw_curve_free(&l->items[i]);
    free(l->items);
    memset(l, 0, sizeof(*l));
}

static void hlr_raw_add_own_face(HlrRawCurve *c, u32 fid) {
    if (fid == UINT32_MAX) return;
    for (u32 i = 0; i < c->n_own_faces; i++) if (c->own_faces[i] == fid) return;
    if (c->n_own_faces < HLR_MAX_OWN_FACES) c->own_faces[c->n_own_faces++] = fid;
}

static void hlr_raw_eval(const HlrRawCurve *c, double t, double out2[2], double out3[3]) {
    if (c->kind == BREP_HLR_LINE) {
        if (out2) {
            out2[0] = c->p0_2d[0] + t * (c->p1_2d[0] - c->p0_2d[0]);
            out2[1] = c->p0_2d[1] + t * (c->p1_2d[1] - c->p0_2d[1]);
        }
        if (out3) {
            if (c->is_edgeon_circle) {
                /* Exact 3D pre-image on the semicircle arc matching 2D linear x = cos(a)! */
                double c0 = cos(c->a0), c1 = cos(c->a1);
                double ca = c0 + t * (c1 - c0);
                if (ca >  1.0) ca =  1.0;
                if (ca < -1.0) ca = -1.0;
                double sa = c->edgeon_sin_sgn * sqrt(fmax(0.0, 1.0 - ca * ca));
                for (int k = 0; k < 3; k++) {
                    out3[k] = c->c3[k] + c->r3 * (ca * c->m3[k] + sa * c->n3[k]);
                }
            } else {
                out3[0] = c->p0_3d[0] + t * (c->p1_3d[0] - c->p0_3d[0]);
                out3[1] = c->p0_3d[1] + t * (c->p1_3d[1] - c->p0_3d[1]);
                out3[2] = c->p0_3d[2] + t * (c->p1_3d[2] - c->p0_3d[2]);
            }
        }
        return;
    }
    if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double a = c->a0 + t * (c->a1 - c->a0);
        double ca = cos(a), sa = sin(a);
        if (out2) {
            double ux = c->major_dir[0], uy = c->major_dir[1];
            double vx = -uy, vy = ux;
            out2[0] = c->center_2d[0] + c->rx * ca * ux + c->ry * sa * vx;
            out2[1] = c->center_2d[1] + c->rx * ca * uy + c->ry * sa * vy;
        }
        if (out3) {
            for (int k = 0; k < 3; k++) {
                out3[k] = c->c3[k] + c->r3 * (ca * c->m3[k] + sa * c->n3[k]);
            }
        }
        return;
    }
    /* BREP_HLR_POLYLINE */
    if (c->n_pts < 2u || !c->s_param) {
        if (out2) { out2[0] = c->p0_2d[0]; out2[1] = c->p0_2d[1]; }
        if (out3) { out3[0] = c->p0_3d[0]; out3[1] = c->p0_3d[1]; out3[2] = c->p0_3d[2]; }
        return;
    }
    if (t <= 0.0) {
        if (out2) { out2[0] = c->pts_2d[0]; out2[1] = c->pts_2d[1]; }
        if (out3) { memcpy(out3, c->pts_3d, 3u * sizeof(double)); }
        return;
    }
    if (t >= 1.0) {
        u32 last = c->n_pts - 1u;
        if (out2) { out2[0] = c->pts_2d[2u * last]; out2[1] = c->pts_2d[2u * last + 1u]; }
        if (out3) { memcpy(out3, &c->pts_3d[3u * last], 3u * sizeof(double)); }
        return;
    }
    u32 lo = 0u, hi = c->n_pts - 1u;
    while (lo + 1u < hi) {
        u32 mid = (lo + hi) / 2u;
        if (c->s_param[mid] <= t) lo = mid; else hi = mid;
    }
    double denom = c->s_param[hi] - c->s_param[lo];
    double f = (denom > 1e-18) ? ((t - c->s_param[lo]) / denom) : 0.0;
    if (out2) {
        out2[0] = c->pts_2d[2u * lo]     + f * (c->pts_2d[2u * hi]     - c->pts_2d[2u * lo]);
        out2[1] = c->pts_2d[2u * lo + 1] + f * (c->pts_2d[2u * hi + 1] - c->pts_2d[2u * lo + 1]);
    }
    if (out3) {
        for (int k = 0; k < 3; k++) {
            out3[k] = c->pts_3d[3u * lo + k] + f * (c->pts_3d[3u * hi + k] - c->pts_3d[3u * lo + k]);
        }
    }
}

static void hlr_raw_compute_bbox(HlrRawCurve *c) {
    c->bmin[0] = fmin(c->p0_2d[0], c->p1_2d[0]);
    c->bmax[0] = fmax(c->p0_2d[0], c->p1_2d[0]);
    c->bmin[1] = fmin(c->p0_2d[1], c->p1_2d[1]);
    c->bmax[1] = fmax(c->p0_2d[1], c->p1_2d[1]);
    if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double rmax = fmax(c->rx, c->ry);
        /* Tight conservative bbox by sampling 16 points + exact bounds */
        for (int k = 1; k < 16; k++) {
            double q[2];
            hlr_raw_eval(c, (double)k / 16.0, q, NULL);
            if (q[0] < c->bmin[0]) c->bmin[0] = q[0];
            if (q[0] > c->bmax[0]) c->bmax[0] = q[0];
            if (q[1] < c->bmin[1]) c->bmin[1] = q[1];
            if (q[1] > c->bmax[1]) c->bmax[1] = q[1];
        }
        double pad = 0.02 * rmax + 1e-7;
        c->bmin[0] -= pad; c->bmax[0] += pad;
        c->bmin[1] -= pad; c->bmax[1] += pad;
    } else if (c->kind == BREP_HLR_POLYLINE) {
        for (u32 k = 0; k < c->n_pts; k++) {
            double x = c->pts_2d[2u * k], y = c->pts_2d[2u * k + 1u];
            if (x < c->bmin[0]) c->bmin[0] = x;
            if (x > c->bmax[0]) c->bmax[0] = x;
            if (y < c->bmin[1]) c->bmin[1] = y;
            if (y > c->bmax[1]) c->bmax[1] = y;
        }
    }
}

static HlrRawCurve *hlr_raw_list_push(HlrRawList *l) {
    if (l->n == l->cap) {
        u32 nc = l->cap ? l->cap * 2u : 64u;
        l->items = (HlrRawCurve *)hlr_xrealloc(l->items, (size_t)nc * sizeof(HlrRawCurve));
        l->cap = nc;
    }
    HlrRawCurve *c = &l->items[l->n++];
    memset(c, 0, sizeof(*c));
    c->face_a = UINT32_MAX;
    c->face_b = UINT32_MAX;
    c->geom_curve_id = UINT32_MAX;
    return c;
}

static void hlr_raw_push_line(HlrRawList *l, const BrepHlrProj *proj,
                              const double p0_3d[3], const double p1_3d[3],
                              BrepHlrEdgeClass cls, u32 sh_idx,
                              u32 fa, u32 fb, u32 gc_id,
                              bool has_dih, bool is_convex) {
    double q0[2], q1[2];
    hlr_proj_pt(proj, p0_3d, q0);
    hlr_proj_pt(proj, p1_3d, q1);
    if (hlr_dist2(q0, q1) < 1e-11) return; /* edge parallel to view_dir */
    HlrRawCurve *c = hlr_raw_list_push(l);
    c->kind = BREP_HLR_LINE;
    c->edge_class = cls;
    c->p0_2d[0] = q0[0]; c->p0_2d[1] = q0[1];
    c->p1_2d[0] = q1[0]; c->p1_2d[1] = q1[1];
    memcpy(c->p0_3d, p0_3d, 3u * sizeof(double));
    memcpy(c->p1_3d, p1_3d, 3u * sizeof(double));
    c->shell_idx = sh_idx;
    c->face_a = fa; c->face_b = fb; c->geom_curve_id = gc_id;
    c->has_dihedral = has_dih; c->is_convex_edge = is_convex;
    hlr_raw_add_own_face(c, fa);
    hlr_raw_add_own_face(c, fb);
    hlr_raw_compute_bbox(c);
}

/* Project a 3D circular arc defined by center C, radius R, unit normal c_ax,
 * start point P0, interior midpoint PM, end point P1 -> exact LINE / ARC / ELLIPSE! */
static void hlr_raw_push_circle_arc(HlrRawList *l, const BrepHlrProj *proj,
                                    const double c3[3], double r3, const double c_ax_in[3],
                                    const double p0_3d[3], const double pm_3d[3], const double p1_3d[3],
                                    BrepHlrEdgeClass cls, u32 sh_idx,
                                    u32 fa, u32 fb, u32 gc_id,
                                    bool has_dih, bool is_convex) {
    if (!(r3 > 1e-12)) return;
    double c_ax[3];
    if (!hlr_normalize3(c_ax_in, c_ax)) return;
    double cos_t = hlr_dot3(c_ax, proj->view_dir);
    if (cos_t < 0.0) {
        cos_t = -cos_t;
        c_ax[0] = -c_ax[0]; c_ax[1] = -c_ax[1]; c_ax[2] = -c_ax[2];
    }

    double m3[3], n3[3];
    if (cos_t > 1.0 - 1e-12) {
        /* Circle plane parallel to image plane: exact 2D circle */
        memcpy(m3, proj->axis_u, 3u * sizeof(double));
        memcpy(n3, proj->axis_v, 3u * sizeof(double));
    } else {
        /* Exact major axis M = normalize(c_ax x N) lies in BOTH circle plane & screen plane! */
        hlr_cross3(c_ax, proj->view_dir, m3);
        if (!hlr_normalize3(m3, m3)) return;
        hlr_cross3(c_ax, m3, n3);
        hlr_normalize3(n3, n3);
        /* Ensure 2D cross(proj(m3), proj(n3)) >= 0 so (major_dir, minor_dir) is right-handed */
        double m2[2], n2[2];
        hlr_proj_vec(proj, m3, m2);
        hlr_proj_vec(proj, n3, n2);
        if (m2[0] * n2[1] - m2[1] * n2[0] < 0.0) {
            n3[0] = -n3[0]; n3[1] = -n3[1]; n3[2] = -n3[2];
        }
    }

    /* Compute exact 3D angles a0, am, a1 in (m3, n3) */
    double d0[3] = { p0_3d[0] - c3[0], p0_3d[1] - c3[1], p0_3d[2] - c3[2] };
    double dm[3] = { pm_3d[0] - c3[0], pm_3d[1] - c3[1], pm_3d[2] - c3[2] };
    double d1[3] = { p1_3d[0] - c3[0], p1_3d[1] - c3[1], p1_3d[2] - c3[2] };
    double a0 = atan2(hlr_dot3(d0, n3), hlr_dot3(d0, m3));
    double am = atan2(hlr_dot3(dm, n3), hlr_dot3(dm, m3));
    double a1 = atan2(hlr_dot3(d1, n3), hlr_dot3(d1, m3));
    if (a0 < 0.0) a0 += BREP_HLR_TWO_PI;
    /* Determine sweep direction (CCW vs CW) cleanly from interior midpoint am!
     * P1-1 guard: a closed full circle MUST have midpoint opposite to p0 (d0m > 0.5*r3);
     * a micro-sliver where both p1 and pm coincide with p0 is dropped instead of wrapping to 2*pi! */
    double d01 = hlr_dist3(p0_3d, p1_3d);
    double d0m = hlr_dist3(p0_3d, pm_3d);
    double rtol = 1e-10 * fmax(1.0, r3);
    if (d01 < rtol && d0m < rtol) return;
    double dam_ccw = hlr_wrap_2pi(am - a0);
    double da1_ccw = hlr_wrap_2pi(a1 - a0);
    bool is_full = (d01 < rtol) && (d0m > 0.5 * r3);
    double span = 0.0;
    if (is_full) {
        span = (dam_ccw <= BREP_HLR_PI) ? BREP_HLR_TWO_PI : -BREP_HLR_TWO_PI;
    } else {
        if (da1_ccw < 1e-14 || da1_ccw > BREP_HLR_TWO_PI - 1e-14) return;
        span = (dam_ccw < da1_ccw) ? da1_ccw : (da1_ccw - BREP_HLR_TWO_PI);
    }
    if (fabs(span) < 1e-14) return;
    double a_end = a0 + span;

    /* Edge-on circle (cos_t < 1e-10): projects to straight 2D line segment(s) along m3!
     * Split at fold points a = 0 and a = pi (where cos(a) = +-1) so 3D depth stays single-valued! */
    if (cos_t < 1e-10) {
        double cuts[6];
        u32 nc = 0u;
        cuts[nc++] = 0.0;
        cuts[nc++] = 1.0;
        double alo = fmin(a0, a_end), ahi = fmax(a0, a_end);
        for (int k = -4; k <= 4; k++) {
            double af = (double)k * BREP_HLR_PI;
            if (af > alo + 1e-11 && af < ahi - 1e-11) {
                double t = (af - a0) / (a_end - a0);
                if (t > 1e-11 && t < 1.0 - 1e-11 && nc < 6u) cuts[nc++] = t;
            }
        }
        /* Sort cuts */
        for (u32 i = 0; i < nc; i++)
            for (u32 j = i + 1u; j < nc; j++)
                if (cuts[j] < cuts[i]) { double tmp = cuts[i]; cuts[i] = cuts[j]; cuts[j] = tmp; }
        for (u32 i = 0; i + 1u < nc; i++) {
            double aa = a0 + cuts[i] * (a_end - a0);
            double ab = a0 + cuts[i + 1u] * (a_end - a0);
            double qa[3], qb[3];
            for (int k = 0; k < 3; k++) {
                qa[k] = c3[k] + r3 * (cos(aa) * m3[k] + sin(aa) * n3[k]);
                qb[k] = c3[k] + r3 * (cos(ab) * m3[k] + sin(ab) * n3[k]);
            }
            double q0[2], q1[2];
            hlr_proj_pt(proj, qa, q0);
            hlr_proj_pt(proj, qb, q1);
            if (hlr_dist2(q0, q1) < 1e-11) continue;
            HlrRawCurve *c = hlr_raw_list_push(l);
            c->kind = BREP_HLR_LINE;
            c->edge_class = cls;
            c->is_edgeon_circle = true;
            c->edgeon_sin_sgn = (sin(0.5 * (aa + ab)) >= 0.0) ? 1.0 : -1.0;
            c->a0 = aa; c->a1 = ab;
            memcpy(c->c3, c3, 3u * sizeof(double));
            memcpy(c->m3, m3, 3u * sizeof(double));
            memcpy(c->n3, n3, 3u * sizeof(double));
            memcpy(c->c_axis, c_ax, 3u * sizeof(double));
            c->r3 = r3;
            c->p0_2d[0] = q0[0]; c->p0_2d[1] = q0[1];
            c->p1_2d[0] = q1[0]; c->p1_2d[1] = q1[1];
            memcpy(c->p0_3d, qa, 3u * sizeof(double));
            memcpy(c->p1_3d, qb, 3u * sizeof(double));
            c->shell_idx = sh_idx;
            c->face_a = fa; c->face_b = fb; c->geom_curve_id = gc_id;
            c->has_dihedral = has_dih; c->is_convex_edge = is_convex;
            hlr_raw_add_own_face(c, fa);
            hlr_raw_add_own_face(c, fb);
            hlr_raw_compute_bbox(c);
        }
        return;
    }

    HlrRawCurve *c = hlr_raw_list_push(l);
    c->kind = (cos_t > 1.0 - 1e-10) ? BREP_HLR_ARC : BREP_HLR_ELLIPSE;
    c->edge_class = cls;
    hlr_proj_pt(proj, c3, c->center_2d);
    double m2[2];
    hlr_proj_vec(proj, m3, m2);
    double ml = hypot(m2[0], m2[1]);
    if (ml > 1e-15) { c->major_dir[0] = m2[0] / ml; c->major_dir[1] = m2[1] / ml; }
    else { c->major_dir[0] = 1.0; c->major_dir[1] = 0.0; }
    c->rx = r3;
    c->ry = r3 * cos_t;
    c->a0 = a0;
    c->a1 = a_end;
    memcpy(c->c3, c3, 3u * sizeof(double));
    memcpy(c->m3, m3, 3u * sizeof(double));
    memcpy(c->n3, n3, 3u * sizeof(double));
    memcpy(c->c_axis, c_ax, 3u * sizeof(double));
    c->r3 = r3;
    hlr_raw_eval(c, 0.0, c->p0_2d, c->p0_3d);
    hlr_raw_eval(c, 1.0, c->p1_2d, c->p1_3d);
    c->shell_idx = sh_idx;
    c->face_a = fa; c->face_b = fb; c->geom_curve_id = gc_id;
    c->has_dihedral = has_dih; c->is_convex_edge = is_convex;
    hlr_raw_add_own_face(c, fa);
    hlr_raw_add_own_face(c, fb);
    hlr_raw_compute_bbox(c);
}

static void hlr_raw_push_polyline(HlrRawList *l, const BrepHlrProj *proj,
                                  const double *pts_3d, u32 n_pts,
                                  BrepHlrEdgeClass cls, u32 sh_idx,
                                  u32 fa, u32 fb, u32 gc_id,
                                  bool has_dih, bool is_convex) {
    if (!pts_3d || n_pts < 2u) return;
    double *p2 = (double *)hlr_xcalloc((size_t)n_pts * 2u, sizeof(double));
    double *p3 = (double *)hlr_xcalloc((size_t)n_pts * 3u, sizeof(double));
    double *sp = (double *)hlr_xcalloc((size_t)n_pts, sizeof(double));
    u32 out_n = 0u;
    double total_len = 0.0;
    for (u32 k = 0; k < n_pts; k++) {
        double q[2];
        hlr_proj_pt(proj, &pts_3d[3u * k], q);
        if (out_n > 0u) {
            double d = hlr_dist2(q, &p2[2u * (out_n - 1u)]);
            if (d < 1e-11 && k + 1u < n_pts) continue;
            total_len += d;
        }
        p2[2u * out_n] = q[0]; p2[2u * out_n + 1u] = q[1];
        memcpy(&p3[3u * out_n], &pts_3d[3u * k], 3u * sizeof(double));
        sp[out_n] = total_len;
        out_n++;
    }
    if (out_n < 2u || total_len < 1e-11) {
        free(p2); free(p3); free(sp);
        return;
    }
    for (u32 k = 0; k < out_n; k++) sp[k] /= total_len;
    sp[out_n - 1u] = 1.0;

    HlrRawCurve *c = hlr_raw_list_push(l);
    c->kind = BREP_HLR_POLYLINE;
    c->edge_class = cls;
    c->n_pts = out_n;
    c->pts_2d = p2;
    c->pts_3d = p3;
    c->s_param = sp;
    c->p0_2d[0] = p2[0]; c->p0_2d[1] = p2[1];
    c->p1_2d[0] = p2[2u * (out_n - 1u)]; c->p1_2d[1] = p2[2u * (out_n - 1u) + 1u];
    memcpy(c->p0_3d, p3, 3u * sizeof(double));
    memcpy(c->p1_3d, &p3[3u * (out_n - 1u)], 3u * sizeof(double));
    c->shell_idx = sh_idx;
    c->face_a = fa; c->face_b = fb; c->geom_curve_id = gc_id;
    c->has_dihedral = has_dih; c->is_convex_edge = is_convex;
    hlr_raw_add_own_face(c, fa);
    hlr_raw_add_own_face(c, fb);
    hlr_raw_compute_bbox(c);
}

/* ============================================================================
 * 5. B-Rep Topological Edge Extraction & Exact 3D Curve Classification
 * ============================================================================ */

static bool hlr_fit_circle_3d(const double *pts, u32 n_pts,
                              double c_out[3], double *r_out, double ax_out[3]) {
    if (!pts || n_pts < 3u) return false;
    const double *p0 = &pts[0];
    const double *pm = &pts[3u * (n_pts / 2u)];
    const double *p1 = &pts[3u * (n_pts - 1u)];
    double u[3] = { pm[0] - p0[0], pm[1] - p0[1], pm[2] - p0[2] };
    double v[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
    double n[3];
    hlr_cross3(u, v, n);
    double nlen = hlr_norm3(n);
    if (nlen < 1e-11) return false;
    n[0] /= nlen; n[1] /= nlen; n[2] /= nlen;

    /* Exact 3D circumcenter of (p0, pm, p1) */
    double u2 = hlr_dot3(u, u), v2 = hlr_dot3(v, v);
    double uxv2 = nlen * nlen;
    double t1[3], t2[3], diff[3], num[3];
    for (int k = 0; k < 3; k++) {
        t1[k] = u2 * v[k];
        t2[k] = v2 * u[k];
        diff[k] = t1[k] - t2[k];
    }
    /* Exact formula: C = p0 + ((u^2 * v - v^2 * u) x (u x v)) / (2 |u x v|^2) */
    double uxv[3] = { n[0] * nlen, n[1] * nlen, n[2] * nlen };
    hlr_cross3(diff, uxv, num);
    for (int k = 0; k < 3; k++) c_out[k] = p0[k] + num[k] / (2.0 * uxv2);
    double r = hlr_dist3(p0, c_out);
    if (!(r > 1e-9)) return false;

    /* Verify ALL sampled points lie in the plane AND at exact radius r */
    double tol = 1e-7 * fmax(1.0, r);
    for (u32 i = 0; i < n_pts; i++) {
        const double *q = &pts[3u * i];
        double dq[3] = { q[0] - c_out[0], q[1] - c_out[1], q[2] - c_out[2] };
        if (fabs(hlr_dot3(dq, n)) > tol) return false;
        if (fabs(hlr_norm3(dq) - r) > tol) return false;
    }
    *r_out = r;
    memcpy(ax_out, n, 3u * sizeof(double));
    return true;
}

static bool hlr_detect_line_3d(const double *pts, u32 n_pts) {
    if (!pts || n_pts < 2u) return false;
    if (n_pts == 2u) return true;
    const double *p0 = &pts[0];
    const double *p1 = &pts[3u * (n_pts - 1u)];
    double d[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
    double len = hlr_norm3(d);
    if (len < 1e-12) return false;
    d[0] /= len; d[1] /= len; d[2] /= len;
    double tol = 1e-8 * fmax(1.0, len);
    for (u32 i = 1u; i + 1u < n_pts; i++) {
        double v[3] = { pts[3u * i] - p0[0], pts[3u * i + 1u] - p0[1], pts[3u * i + 2u] - p0[2] };
        double cr[3];
        hlr_cross3(v, d, cr);
        if (hlr_norm3(cr) > tol) return false;
    }
    return true;
}

/* Check analytical circle directly from surface iso-lines (exact even for tiny 2-pt arcs!) */
static bool hlr_try_iso_circle(const HlrShellCache *sc, const BrepHalfEdge *he,
                               double c_out[3], double *r_out, double ax_out[3],
                               double p0_out[3], double pm_out[3], double p1_out[3]) {
    const BrepShell *sh = sc->sh;
    if (he->face_id >= sh->n_faces) return false;
    const BrepFace *f = &sh->faces[he->face_id];
    if (he->loop_idx >= f->n_loops) return false;
    const BrepUvLoop *lp = &f->loops[he->loop_idx];
    if (he->seg_idx >= lp->n_segs) return false;
    const BrepUvSeg *e = &lp->segs[he->seg_idx];
    if (e->kind != BREP_UV_SEG_LINE) return false;
    const HlrSurfCache *s = &sc->surfs[f->surf_id];
    if (s->kind == BREP_SURF_PLANE || s->kind == BREP_SURF_HYPERBOLOID) return false;

    double u0 = hlr_ra_to_double(&sh->nf, &e->u0), v0 = hlr_ra_to_double(&sh->nf, &e->v0);
    double u1 = hlr_ra_to_double(&sh->nf, &e->u1), v1 = hlr_ra_to_double(&sh->nf, &e->v1);
    bool const_v = (fabs(v1 - v0) < 1e-13 && fabs(u1 - u0) > 1e-13);
    bool const_u = (fabs(u1 - u0) < 1e-13 && fabs(v1 - v0) > 1e-13);

    if (const_v && (s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_CONE)) {
        double zv = s->z0 + v0 * (s->z1 - s->z0);
        double rad = (s->kind == BREP_SURF_CYLINDER) ? s->r_major : fabs(s->r_major * zv);
        if (rad < 1e-12) return false;
        for (int k = 0; k < 3; k++) c_out[k] = s->origin[k] + zv * s->axis[k];
        *r_out = rad;
        memcpy(ax_out, s->unit_n, 3u * sizeof(double));
        hlr_surf_eval(s, u0, v0, p0_out);
        hlr_surf_eval(s, 0.5 * (u0 + u1), v0, pm_out);
        hlr_surf_eval(s, u1, v1, p1_out);
        return true;
    }
    if (const_v && s->kind == BREP_SURF_SPHERE) {
        double wv = 1.0 + v0 * v0;
        double cv = (1.0 - v0 * v0) / wv, sv = (2.0 * v0) / wv;
        double rr = (s->hemi == 0) ? (s->r_major * sv) : (s->r_major * cv);
        double aa = (s->hemi == 0) ? (-s->r_major * cv) : (s->r_major * sv);
        if (rr < 1e-12) return false;
        for (int k = 0; k < 3; k++) c_out[k] = s->origin[k] + aa * s->axis[k];
        *r_out = rr;
        memcpy(ax_out, s->unit_n, 3u * sizeof(double));
        hlr_surf_eval(s, u0, v0, p0_out);
        hlr_surf_eval(s, 0.5 * (u0 + u1), v0, pm_out);
        hlr_surf_eval(s, u1, v1, p1_out);
        return true;
    }
    if (const_u && s->kind == BREP_SURF_SPHERE) {
        double wu = 1.0 + u0 * u0;
        double cu = (1.0 - u0 * u0) / wu, su = (2.0 * u0) / wu;
        memcpy(c_out, s->origin, 3u * sizeof(double));
        *r_out = s->r_major;
        for (int k = 0; k < 3; k++) ax_out[k] = -su * s->e1_u[k] + cu * s->e2_u[k];
        hlr_surf_eval(s, u0, v0, p0_out);
        hlr_surf_eval(s, u0, 0.5 * (v0 + v1), pm_out);
        hlr_surf_eval(s, u1, v1, p1_out);
        return true;
    }
    if (const_v && s->kind == BREP_SURF_TORUS) {
        double wv = 1.0 + v0 * v0;
        double cv = (1.0 - v0 * v0) / wv, sv = (2.0 * v0) / wv;
        int qv = s->minor_quad & 3;
        double rho = (qv == 0) ? cv : (qv == 1 ? -sv : (qv == 2 ? -cv : sv));
        double zeta = (qv == 0) ? sv : (qv == 1 ? cv : (qv == 2 ? -sv : -cv));
        double rad = s->r_major + s->r_minor * rho;
        if (rad < 1e-12) return false;
        for (int k = 0; k < 3; k++) c_out[k] = s->origin[k] + (s->r_minor * zeta) * s->axis[k];
        *r_out = rad;
        memcpy(ax_out, s->unit_n, 3u * sizeof(double));
        hlr_surf_eval(s, u0, v0, p0_out);
        hlr_surf_eval(s, 0.5 * (u0 + u1), v0, pm_out);
        hlr_surf_eval(s, u1, v1, p1_out);
        return true;
    }
    if (const_u && s->kind == BREP_SURF_TORUS) {
        double wu = 1.0 + u0 * u0;
        double cu = (1.0 - u0 * u0) / wu, su = (2.0 * u0) / wu;
        for (int k = 0; k < 3; k++) {
            c_out[k] = s->origin[k] + s->r_major * (cu * s->e1_u[k] + su * s->e2_u[k]);
            ax_out[k] = -su * s->e1_u[k] + cu * s->e2_u[k];
        }
        *r_out = s->r_minor;
        hlr_surf_eval(s, u0, v0, p0_out);
        hlr_surf_eval(s, u0, 0.5 * (v0 + v1), pm_out);
        hlr_surf_eval(s, u1, v1, p1_out);
        return true;
    }
    return false;
}

static void hlr_extract_brep_edges(const HlrShellCache *sc, u32 sh_idx,
                                   const BrepHlrProj *proj, HlrRawList *out) {
    const BrepShell *sh = sc->sh;
    for (u32 te_i = 0; te_i < sh->n_tedges; te_i++) {
        const BrepTopoEdge *te = &sh->tedges[te_i];
        if (te->he0 >= sh->n_hes || te->he1 >= sh->n_hes) continue;
        const BrepHalfEdge *he0 = &sh->hes[te->he0];
        const BrepHalfEdge *he1 = &sh->hes[te->he1];
        if (he0->is_pole || he1->is_pole) continue;
        u32 gc_id = te->geom_curve_id;
        if (gc_id >= sh->n_gcurves) continue;
        const BrepGeomCurve *gc = &sh->gcurves[gc_id];
        if (gc->is_pole || gc->n_pts < 2u || !gc->pts_xyz) continue;

        u32 fa = he0->face_id, fb = he1->face_id;
        if (fa >= sh->n_faces || fb >= sh->n_faces) continue;
        if (sc->faces[fa].surf_id >= sc->n_surfs || sc->faces[fb].surf_id >= sc->n_surfs) continue;
        const HlrSurfCache *sa = &sc->surfs[sc->faces[fa].surf_id];
        const HlrSurfCache *sb = &sc->surfs[sc->faces[fb].surf_id];

        /* Check edge midpoint normal dot product to classify SHARP vs SMOOTH */
        const double *pmid = &gc->pts_xyz[3u * (gc->n_pts / 2u)];
        double na[3], nb[3];
        hlr_surf_normal(sa, sc->faces[fa].orient, pmid, na);
        hlr_surf_normal(sb, sc->faces[fb].orient, pmid, nb);
        double ndot = hlr_dot3(na, nb);
        bool is_sharp = (fa == fb) || (ndot < proj->crease_cos_tol);
        if (!is_sharp && !proj->include_smooth_edges) continue;
        BrepHlrEdgeClass cls = is_sharp ? BREP_HLR_EDGE_SHARP : BREP_HLR_EDGE_SMOOTH;

        /* Determine exact local convexity: along he0 (CCW around face fa),
         * tangent T_he0 = (P_dst - P_src), face_a interior lies in direction (na x T_he0).
         * Convex iff (na x T_he0) . nb < 0  <=>  (nb x na) . T_he0 > 0 ! */
        bool has_dih = (fa != fb && is_sharp &&
                        he0->loop_idx < sh->faces[fa].n_loops &&
                        he0->seg_idx < sh->faces[fa].loops[he0->loop_idx].n_segs);
        bool is_convex = true;
        if (has_dih) {
            const BrepUvSeg *seg0 = &sh->faces[fa].loops[he0->loop_idx].segs[he0->seg_idx];
            u32 n_p = gc->n_pts;
            u32 i_a = seg0->curve_reversed ? (n_p / 2u) : ((n_p > 2u) ? (n_p / 2u - 1u) : 0u);
            u32 i_b = seg0->curve_reversed ? ((n_p > 2u) ? (n_p / 2u - 1u) : 0u) : (n_p / 2u);
            if (i_a == i_b) { i_a = seg0->curve_reversed ? (n_p - 1u) : 0u; i_b = seg0->curve_reversed ? 0u : (n_p - 1u); }
            double tang[3] = {
                gc->pts_xyz[3u * i_b + 0u] - gc->pts_xyz[3u * i_a + 0u],
                gc->pts_xyz[3u * i_b + 1u] - gc->pts_xyz[3u * i_a + 1u],
                gc->pts_xyz[3u * i_b + 2u] - gc->pts_xyz[3u * i_a + 2u]
            };
            double cr[3];
            hlr_cross3(na, tang, cr);
            /* cr points INTO face_a; convex edge means face_a interior lies on negative side of face_b (cr . nb < 0) */
            double s_cvx = hlr_dot3(cr, nb);
            if (fabs(s_cvx) > 1e-12) is_convex = (s_cvx < 0.0);
            else has_dih = false;
        }

        /* 1. Try exact analytical iso-circle on either incident surface */
        double cc[3], rr = 0.0, cax[3], cp0[3], cpm[3], cp1[3];
        if (hlr_try_iso_circle(sc, he0, cc, &rr, cax, cp0, cpm, cp1) ||
            hlr_try_iso_circle(sc, he1, cc, &rr, cax, cp0, cpm, cp1)) {
            hlr_raw_push_circle_arc(out, proj, cc, rr, cax, cp0, cpm, cp1,
                                    cls, sh_idx, fa, fb, gc_id, has_dih, is_convex);
            continue;
        }
        /* 2. Exact straight line check */
        if (hlr_detect_line_3d(gc->pts_xyz, gc->n_pts)) {
            hlr_raw_push_line(out, proj, &gc->pts_xyz[0], &gc->pts_xyz[3u * (gc->n_pts - 1u)],
                              cls, sh_idx, fa, fb, gc_id, has_dih, is_convex);
            continue;
        }
        /* 3. Exact 3D circle fit (e.g. cylinder-plane orthogonal intersection on planar face) */
        if (hlr_fit_circle_3d(gc->pts_xyz, gc->n_pts, cc, &rr, cax)) {
            hlr_raw_push_circle_arc(out, proj, cc, rr, cax,
                                    &gc->pts_xyz[0],
                                    &gc->pts_xyz[3u * (gc->n_pts / 2u)],
                                    &gc->pts_xyz[3u * (gc->n_pts - 1u)],
                                    cls, sh_idx, fa, fb, gc_id, has_dih, is_convex);
            continue;
        }
        /* 4. General algebraic SSI curve -> exact 3D+2D polyline */
        hlr_raw_push_polyline(out, proj, gc->pts_xyz, gc->n_pts,
                              cls, sh_idx, fa, fb, gc_id, has_dih, is_convex);
    }
}
