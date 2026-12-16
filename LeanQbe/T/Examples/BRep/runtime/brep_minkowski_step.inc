/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * OCCT 7.9 / FreeCAD 1.1.3 AP214 STEP Exporter for `brep_exact_core` &
 * `brep_minkowski`. Included inside `brep_minkowski.c` (all helpers static
 * with `mink_step_` prefix).
 *
 * Emits full AP214 product / unit / uncertainty context,
 * ADVANCED_BREP_SHAPE_REPRESENTATION, BREP_WITH_VOIDS for interior cavities,
 * multi-solid disjoint assemblies, exact analytic surfaces (PLANE,
 * CYLINDRICAL_SURFACE, SPHERICAL_SURFACE, CONICAL_SURFACE, TOROIDAL_SURFACE,
 * SURFACE_OF_REVOLUTION), exact 3D edge curves (LINE, CIRCLE, ELLIPSE, and
 * closed-loop refined clamped cubic B_SPLINE_CURVE_WITH_KNOTS), and
 * SameParameter SURFACE_CURVE + PCURVE representations on curved surfaces so
 * BOTH OCCT BRepCheck_Analyzer AND BOPCheck pass at 1e-7 confusion accuracy.
 */

#include <ctype.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "brep_minkowski.h"

/* ============================================================================
 * 1. Allocation, Formatting & 3D Vector Helpers
 * ============================================================================ */

static void *mink_step_calloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_minkowski_step: OOM\n"); abort(); }
    return p;
}
static void *mink_step_realloc(void *ptr, size_t sz) {
    void *p = realloc(ptr, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_minkowski_step: OOM\n"); abort(); }
    return p;
}

static double mink_step_dot(const double a[3], const double b[3]) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static void mink_step_cross(const double a[3], const double b[3], double out[3]) {
    double x = a[1] * b[2] - a[2] * b[1];
    double y = a[2] * b[0] - a[0] * b[2];
    double z = a[0] * b[1] - a[1] * b[0];
    out[0] = x; out[1] = y; out[2] = z;
}

static double mink_step_norm(const double a[3]) {
    return sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]);
}

static double mink_step_dist(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return sqrt(dx * dx + dy * dy + dz * dz);
}

static bool mink_step_normalize(const double a[3], double out[3]) {
    double len = mink_step_norm(a);
    if (!(len > 1e-30)) { out[0] = 0.0; out[1] = 0.0; out[2] = 1.0; return false; }
    out[0] = a[0] / len; out[1] = a[1] / len; out[2] = a[2] / len;
    return true;
}

static void mink_step_v3_from_nf(const BrepNumField *nf, const BrepVec3Nf *v, double out[3]) {
    out[0] = nfe_to_double(nf, &v->x);
    out[1] = nfe_to_double(nf, &v->y);
    out[2] = nfe_to_double(nf, &v->z);
}

static void mink_step_ortho_x(const double z_unit[3], const double x_hint[3], double x_out[3]) {
    double d = mink_step_dot(x_hint, z_unit);
    double proj[3] = { x_hint[0] - d * z_unit[0], x_hint[1] - d * z_unit[1], x_hint[2] - d * z_unit[2] };
    if (mink_step_norm(proj) > 1e-12) { mink_step_normalize(proj, x_out); return; }
    double fb[3] = { (fabs(z_unit[0]) < 0.9) ? 1.0 : 0.0, (fabs(z_unit[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
    double c[3];
    mink_step_cross(z_unit, fb, c);
    mink_step_normalize(c, x_out);
}

/* Strict ISO 10303-21 Part 21 REAL formatter (always includes decimal point & uppercase E). */
static void mink_step_fmt_real(double v, char *buf, size_t sz) {
    if (sz < 4u) return;
    if (!isfinite(v) || v == 0.0) { buf[0] = '0'; buf[1] = '.'; buf[2] = '\0'; return; }
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%.17g", v);
    if (n <= 0) { buf[0] = '0'; buf[1] = '.'; buf[2] = '\0'; return; }
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1u;
    size_t e_idx = len;
    bool has_dot = false;
    for (size_t i = 0u; i < len; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
        if (tmp[i] == 'e') tmp[i] = 'E';
        if (tmp[i] == 'E' && e_idx == len) e_idx = i;
        if (tmp[i] == '.') has_dot = true;
    }
    size_t out = 0u;
    for (size_t i = 0u; i < len && out + 1u < sz; i++) {
        if (!has_dot && i == e_idx && out + 2u < sz) buf[out++] = '.';
        buf[out++] = tmp[i];
    }
    if (!has_dot && e_idx == len && out + 1u < sz) buf[out++] = '.';
    buf[out] = '\0';
}

static void mink_step_fprint_pt(FILE *fp, u32 id, const double p[3]) {
    char sx[64], sy[64], sz[64];
    mink_step_fmt_real(p[0], sx, sizeof(sx));
    mink_step_fmt_real(p[1], sy, sizeof(sy));
    mink_step_fmt_real(p[2], sz, sizeof(sz));
    fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n", id, sx, sy, sz);
}

static void mink_step_fprint_pt2(FILE *fp, u32 id, double u, double v) {
    char su[64], sv[64];
    mink_step_fmt_real(u, su, sizeof(su));
    mink_step_fmt_real(v, sv, sizeof(sv));
    fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s));\n", id, su, sv);
}

static void mink_step_fprint_dir(FILE *fp, u32 id, const double d[3]) {
    char sx[64], sy[64], sz[64];
    mink_step_fmt_real(d[0], sx, sizeof(sx));
    mink_step_fmt_real(d[1], sy, sizeof(sy));
    mink_step_fmt_real(d[2], sz, sizeof(sz));
    fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", id, sx, sy, sz);
}

static u32 mink_step_emit_ax2(FILE *fp, u32 *next_id,
                              const double o[3], const double z[3], const double x[3]) {
    u32 pid = (*next_id)++, zid = (*next_id)++, xid = (*next_id)++, pl = (*next_id)++;
    mink_step_fprint_pt(fp, pid, o);
    mink_step_fprint_dir(fp, zid, z);
    mink_step_fprint_dir(fp, xid, x);
    fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", pl, pid, zid, xid);
    return pl;
}

static void mink_step_sanitize_str(const char *src, char *dst, size_t sz) {
    if (sz == 0u) return;
    if (!src || !*src) { snprintf(dst, sz, "LeanQbe_BRep"); return; }
    size_t j = 0u;
    for (size_t i = 0u; src[i] != '\0' && j + 2u < sz; i++) {
        unsigned char ch = (unsigned char)src[i];
        if (ch < 32u || ch >= 127u) continue;
        if (ch == '\'') {
            if (j + 3u >= sz) break;
            dst[j++] = '\''; dst[j++] = '\'';
        } else {
            dst[j++] = (char)ch;
        }
    }
    if (j == 0u) { snprintf(dst, sz, "LeanQbe_BRep"); return; }
    dst[j] = '\0';
}

/* ============================================================================
 * 2. STEP Surface Placement Frame, Evaluation & Inverse UV
 * ============================================================================ */

typedef struct {
    u32          surf_ent_id;
    BrepSurfKind kind;
    double       o[3], x[3], y[3], z[3];
    double       r_major, r_minor, semi_ang;
} MinkStepSurfFrame;

static bool mink_step_sf_eval(const MinkStepSurfFrame *sf, double u, double v, double out[3]) {
    if (!sf) return false;
    if (sf->kind == BREP_SURF_PLANE) {
        for (int c = 0; c < 3; c++) out[c] = sf->o[c] + u * sf->x[c] + v * sf->y[c];
        return true;
    }
    double cu = cos(u), su = sin(u);
    double rx[3] = { cu * sf->x[0] + su * sf->y[0], cu * sf->x[1] + su * sf->y[1], cu * sf->x[2] + su * sf->y[2] };
    if (sf->kind == BREP_SURF_CYLINDER) {
        for (int c = 0; c < 3; c++) out[c] = sf->o[c] + sf->r_major * rx[c] + v * sf->z[c];
        return true;
    }
    if (sf->kind == BREP_SURF_SPHERE) {
        double cv = cos(v), sv = sin(v);
        for (int c = 0; c < 3; c++) out[c] = sf->o[c] + sf->r_major * (cv * rx[c] + sv * sf->z[c]);
        return true;
    }
    if (sf->kind == BREP_SURF_CONE) {
        double rad = sf->r_major + v * sin(sf->semi_ang), zh = v * cos(sf->semi_ang);
        for (int c = 0; c < 3; c++) out[c] = sf->o[c] + rad * rx[c] + zh * sf->z[c];
        return true;
    }
    if (sf->kind == BREP_SURF_TORUS) {
        double rad = sf->r_major + sf->r_minor * cos(v), zh = sf->r_minor * sin(v);
        for (int c = 0; c < 3; c++) out[c] = sf->o[c] + rad * rx[c] + zh * sf->z[c];
        return true;
    }
    return false;
}

static bool mink_step_sf_uv(const MinkStepSurfFrame *sf, const double p[3],
                            bool has_prev, double prev_u, double prev_v,
                            double *u_out, double *v_out) {
    const double pi = 3.14159265358979323846, two_pi = 2.0 * pi;
    if (!sf) return false;
    double dp[3] = { p[0] - sf->o[0], p[1] - sf->o[1], p[2] - sf->o[2] };
    double dx = mink_step_dot(dp, sf->x), dy = mink_step_dot(dp, sf->y), dz = mink_step_dot(dp, sf->z);
    if (sf->kind == BREP_SURF_PLANE) { *u_out = dx; *v_out = dy; return true; }
    double rho = sqrt(dx * dx + dy * dy);
    if (sf->kind == BREP_SURF_SPHERE && rho < 1e-4 * sf->r_major) return false;
    if (sf->kind == BREP_SURF_CONE && rho < 1e-6) return false;
    if (rho < 1e-12) return false;

    double u = atan2(dy, dx);
    if (u < 0.0) u += two_pi;
    if (has_prev) {
        while (u - prev_u >  pi) u -= two_pi;
        while (u - prev_u < -pi) u += two_pi;
    }
    if (sf->kind == BREP_SURF_CYLINDER) { *u_out = u; *v_out = dz; return true; }
    if (sf->kind == BREP_SURF_SPHERE) {
        double s = dz / sf->r_major;
        if (s > 1.0) s = 1.0;
        if (s < -1.0) s = -1.0;
        *u_out = u; *v_out = asin(s);
        return true;
    }
    if (sf->kind == BREP_SURF_CONE) {
        double ca = cos(sf->semi_ang);
        if (fabs(ca) < 1e-12) return false;
        *u_out = u; *v_out = dz / ca;
        return true;
    }
    if (sf->kind == BREP_SURF_TORUS) {
        double v = atan2(dz, rho - sf->r_major);
        if (v < 0.0) v += two_pi;
        if (has_prev) {
            while (v - prev_v >  pi) v -= two_pi;
            while (v - prev_v < -pi) v += two_pi;
        }
        *u_out = u; *v_out = v;
        return true;
    }
    return false;
}

static bool mink_step_emit_surface(FILE *fp, u32 *next_id,
                                   const BrepNumField *nf, const BrepSurf *s,
                                   MinkStepSurfFrame *sf_out) {
    memset(sf_out, 0, sizeof(*sf_out));
    sf_out->kind = s->kind;
    double o[3], e1[3], e2[3], ax_raw[3], ax[3], x_ref[3];
    mink_step_v3_from_nf(nf, &s->origin, o);
    mink_step_v3_from_nf(nf, &s->e1, e1);
    mink_step_v3_from_nf(nf, &s->e2, e2);
    mink_step_v3_from_nf(nf, &s->axis, ax_raw);
    mink_step_normalize(ax_raw, ax);

    if (s->kind == BREP_SURF_PLANE) {
        mink_step_ortho_x(ax, e1, x_ref);
        u32 pl = mink_step_emit_ax2(fp, next_id, o, ax, x_ref);
        u32 sf = (*next_id)++;
        fprintf(fp, "#%u=PLANE('',#%u);\n", sf, pl);
        sf_out->surf_ent_id = sf;
        memcpy(sf_out->o, o, sizeof(o)); memcpy(sf_out->z, ax, sizeof(ax));
        memcpy(sf_out->x, x_ref, sizeof(x_ref)); mink_step_cross(ax, x_ref, sf_out->y);
        return true;
    }

    /* Place X_ref opposite quadrant midpoint so u lies in [3*pi/4, 5*pi/4], clear of u=0 seam. */
    double e1u[3], e2u[3];
    mink_step_ortho_x(ax, e1, e1u);
    mink_step_ortho_x(ax, e2, e2u);
    double opp[3] = { -(e1u[0] + e2u[0]), -(e1u[1] + e2u[1]), -(e1u[2] + e2u[2]) };
    mink_step_ortho_x(ax, (mink_step_norm(opp) > 1e-6) ? opp : e1, x_ref);

    if (s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_SPHERE) {
        double R = nfe_to_double(nf, &s->r_major);
        char sr[64];
        mink_step_fmt_real(R, sr, sizeof(sr));
        u32 pl = mink_step_emit_ax2(fp, next_id, o, ax, x_ref);
        u32 sf = (*next_id)++;
        fprintf(fp, "#%u=%s('',#%u,%s);\n", sf,
                (s->kind == BREP_SURF_CYLINDER) ? "CYLINDRICAL_SURFACE" : "SPHERICAL_SURFACE", pl, sr);
        sf_out->surf_ent_id = sf; sf_out->r_major = R;
        memcpy(sf_out->o, o, sizeof(o)); memcpy(sf_out->z, ax, sizeof(ax));
        memcpy(sf_out->x, x_ref, sizeof(x_ref)); mink_step_cross(ax, x_ref, sf_out->y);
        return true;
    }
    if (s->kind == BREP_SURF_CONE) {
        double k = nfe_to_double(nf, &s->r_major);
        double z0 = nfe_to_double(nf, &s->z0), z1 = nfe_to_double(nf, &s->z1);
        double z_ref = (z0 > 1e-12) ? z0 : z1;
        double r_ref = fabs(k * z_ref), ang = atan(fabs(k));
        double o_ref[3] = { o[0] + z_ref * ax[0], o[1] + z_ref * ax[1], o[2] + z_ref * ax[2] };
        char sr[64], sa[64];
        mink_step_fmt_real(r_ref, sr, sizeof(sr)); mink_step_fmt_real(ang, sa, sizeof(sa));
        u32 pl = mink_step_emit_ax2(fp, next_id, o_ref, ax, x_ref);
        u32 sf = (*next_id)++;
        fprintf(fp, "#%u=CONICAL_SURFACE('',#%u,%s,%s);\n", sf, pl, sr, sa);
        sf_out->surf_ent_id = sf; sf_out->r_major = r_ref; sf_out->semi_ang = ang;
        memcpy(sf_out->o, o_ref, sizeof(o_ref)); memcpy(sf_out->z, ax, sizeof(ax));
        memcpy(sf_out->x, x_ref, sizeof(x_ref)); mink_step_cross(ax, x_ref, sf_out->y);
        return true;
    }
    if (s->kind == BREP_SURF_TORUS) {
        double R = nfe_to_double(nf, &s->r_major), r = nfe_to_double(nf, &s->r_minor);
        char sR[64], sr[64];
        mink_step_fmt_real(R, sR, sizeof(sR)); mink_step_fmt_real(r, sr, sizeof(sr));
        u32 pl = mink_step_emit_ax2(fp, next_id, o, ax, x_ref);
        u32 sf = (*next_id)++;
        fprintf(fp, "#%u=TOROIDAL_SURFACE('',#%u,%s,%s);\n", sf, pl, sR, sr);
        sf_out->surf_ent_id = sf; sf_out->r_major = R; sf_out->r_minor = r;
        memcpy(sf_out->o, o, sizeof(o)); memcpy(sf_out->z, ax, sizeof(ax));
        memcpy(sf_out->x, x_ref, sizeof(x_ref)); mink_step_cross(ax, x_ref, sf_out->y);
        return true;
    }
    if (s->kind == BREP_SURF_HYPERBOLOID) {
        double R0 = nfe_to_double(nf, &s->r_major), sl = nfe_to_double(nf, &s->r_minor);
        double y_ax[3]; mink_step_cross(ax, e1u, y_ax);
        double gp[3] = { o[0] + R0 * e1u[0], o[1] + R0 * e1u[1], o[2] + R0 * e1u[2] };
        double gd_raw[3] = { sl * y_ax[0] + ax[0], sl * y_ax[1] + ax[1], sl * y_ax[2] + ax[2] }, gd[3];
        mink_step_normalize(gd_raw, gd);
        u32 gp_id = (*next_id)++, gd_id = (*next_id)++, gv_id = (*next_id)++, gl_id = (*next_id)++;
        u32 ap_id = (*next_id)++, ad_id = (*next_id)++, ax1_id = (*next_id)++, sf = (*next_id)++;
        mink_step_fprint_pt(fp, gp_id, gp); mink_step_fprint_dir(fp, gd_id, gd);
        fprintf(fp, "#%u=VECTOR('',#%u,1.);\n#%u=LINE('',#%u,#%u);\n", gv_id, gd_id, gl_id, gp_id, gv_id);
        mink_step_fprint_pt(fp, ap_id, o); mink_step_fprint_dir(fp, ad_id, ax);
        fprintf(fp, "#%u=AXIS1_PLACEMENT('',#%u,#%u);\n#%u=SURFACE_OF_REVOLUTION('',#%u,#%u);\n",
                ax1_id, ap_id, ad_id, sf, gl_id, ax1_id);
        sf_out->surf_ent_id = sf;
        return true;
    }
    u32 sf = (*next_id)++;
    fprintf(fp, "#%u=SURFACE('');\n", sf);
    sf_out->surf_ent_id = sf;
    return true;
}

/* ============================================================================
 * 3. Exact Double Surface Signed Distance, Gradient & SSI Newton Projection
 * ============================================================================ */

static bool mink_step_surf_dist_grad(const BrepNumField *nf, const BrepSurf *s,
                                     const double p[3], double *dist_out, double grad_out[3]) {
    if (!s) return false;
    double o[3], ax_raw[3], ax[3];
    mink_step_v3_from_nf(nf, &s->origin, o);
    mink_step_v3_from_nf(nf, &s->axis, ax_raw);
    if (!mink_step_normalize(ax_raw, ax)) return false;
    double d[3] = { p[0] - o[0], p[1] - o[1], p[2] - o[2] };

    if (s->kind == BREP_SURF_PLANE) {
        *dist_out = mink_step_dot(d, ax);
        memcpy(grad_out, ax, 3u * sizeof(double));
        return true;
    }
    if (s->kind == BREP_SURF_SPHERE) {
        double R = nfe_to_double(nf, &s->r_major), r = mink_step_norm(d);
        if (r < 1e-15) return false;
        *dist_out = r - R;
        grad_out[0] = d[0] / r; grad_out[1] = d[1] / r; grad_out[2] = d[2] / r;
        return true;
    }
    double z = mink_step_dot(d, ax);
    double dp[3] = { d[0] - z * ax[0], d[1] - z * ax[1], d[2] - z * ax[2] };
    double rho = mink_step_norm(dp);
    if (rho < 1e-15) return false;
    double ur[3] = { dp[0] / rho, dp[1] / rho, dp[2] / rho };

    if (s->kind == BREP_SURF_CYLINDER) {
        *dist_out = rho - nfe_to_double(nf, &s->r_major);
        memcpy(grad_out, ur, 3u * sizeof(double));
        return true;
    }
    if (s->kind == BREP_SURF_CONE) {
        double k = nfe_to_double(nf, &s->r_major), inv_sc = 1.0 / sqrt(1.0 + k * k);
        *dist_out = (rho - k * z) * inv_sc;
        for (int c = 0; c < 3; c++) grad_out[c] = (ur[c] - k * ax[c]) * inv_sc;
        return true;
    }
    if (s->kind == BREP_SURF_TORUS) {
        double dr = rho - nfe_to_double(nf, &s->r_major);
        double tube = sqrt(dr * dr + z * z);
        if (tube < 1e-15) return false;
        *dist_out = tube - nfe_to_double(nf, &s->r_minor);
        for (int c = 0; c < 3; c++) grad_out[c] = (dr * ur[c] + z * ax[c]) / tube;
        return true;
    }
    if (s->kind == BREP_SURF_HYPERBOLOID) {
        double R0 = nfe_to_double(nf, &s->r_major), sl = nfe_to_double(nf, &s->r_minor);
        double f = rho * rho - (R0 * R0 + sl * sl * z * z);
        double g[3] = {
            2.0 * dp[0] - 2.0 * sl * sl * z * ax[0],
            2.0 * dp[1] - 2.0 * sl * sl * z * ax[1],
            2.0 * dp[2] - 2.0 * sl * sl * z * ax[2]
        };
        double gl = mink_step_norm(g);
        if (gl < 1e-15) return false;
        *dist_out = f / gl;
        for (int c = 0; c < 3; c++) grad_out[c] = g[c] / gl;
        return true;
    }
    return false;
}

static double mink_step_surf_abs_err(const BrepNumField *nf, const BrepSurf *s0,
                                     const BrepSurf *s1, const double p[3]) {
    double err = 0.0, d = 0.0, g[3];
    if (s0 && mink_step_surf_dist_grad(nf, s0, p, &d, g) && fabs(d) > err) err = fabs(d);
    if (s1 && s1 != s0 && mink_step_surf_dist_grad(nf, s1, p, &d, g) && fabs(d) > err) err = fabs(d);
    return err;
}

static bool mink_step_ssi_tangent(const BrepNumField *nf, const BrepSurf *s0, const BrepSurf *s1,
                                  const double p[3], const double dir_hint[3], double t_out[3]) {
    if (!s0 || !s1 || s0 == s1) return false;
    double f0 = 0.0, f1 = 0.0, g0[3], g1[3], cr[3];
    if (!mink_step_surf_dist_grad(nf, s0, p, &f0, g0)) return false;
    if (!mink_step_surf_dist_grad(nf, s1, p, &f1, g1)) return false;
    mink_step_cross(g0, g1, cr);
    double cl = mink_step_norm(cr);
    if (cl < 1e-6) return false;
    for (int c = 0; c < 3; c++) t_out[c] = cr[c] / cl;
    if (mink_step_dot(t_out, dir_hint) < 0.0) {
        for (int c = 0; c < 3; c++) t_out[c] = -t_out[c];
    }
    return true;
}

static bool mink_step_project_single(const BrepNumField *nf, const BrepSurf *s,
                                     const double p_in[3], double max_move, double p_out[3]) {
    if (!s) return false;
    double x[3] = { p_in[0], p_in[1], p_in[2] };
    for (int it = 0; it < 6; it++) {
        double f = 0.0, g[3];
        if (!mink_step_surf_dist_grad(nf, s, x, &f, g)) return false;
        if (fabs(f) < 1e-14) break;
        for (int c = 0; c < 3; c++) x[c] -= f * g[c];
        if (mink_step_dist(x, p_in) > max_move) return false;
    }
    memcpy(p_out, x, 3u * sizeof(double));
    return true;
}

static bool mink_step_project_ssi_newton(const BrepNumField *nf, const BrepSurf *s0, const BrepSurf *s1,
                                         const double p_init[3], double max_move, double p_out[3]) {
    if (!s0 || !s1 || s0 == s1) return false;
    double x[3] = { p_init[0], p_init[1], p_init[2] };
    for (int it = 0; it < 12; it++) {
        double f0 = 0.0, f1 = 0.0, g0[3], g1[3];
        if (!mink_step_surf_dist_grad(nf, s0, x, &f0, g0)) return false;
        if (!mink_step_surf_dist_grad(nf, s1, x, &f1, g1)) return false;
        if (fabs(f0) < 1e-14 && fabs(f1) < 1e-14) break;
        double a00 = mink_step_dot(g0, g0), a01 = mink_step_dot(g0, g1), a11 = mink_step_dot(g1, g1);
        double det = a00 * a11 - a01 * a01;
        if (fabs(det) < 1e-12) return false;
        double alpha = (a11 * f0 - a01 * f1) / det;
        double beta  = (-a01 * f0 + a00 * f1) / det;
        for (int c = 0; c < 3; c++) x[c] -= alpha * g0[c] + beta * g1[c];
        if (mink_step_dist(x, p_init) > max_move) return false;
    }
    if (mink_step_surf_abs_err(nf, s0, s1, x) > 1e-10) return false;
    memcpy(p_out, x, 3u * sizeof(double));
    return true;
}

/* ============================================================================
 * 4. Exact 3D Curve Classification (LINE / CIRCLE / ELLIPSE)
 * ============================================================================ */

static double mink_step_wrap_pi(double a) {
    const double pi = 3.14159265358979323846;
    while (a >  pi) a -= 2.0 * pi;
    while (a <= -pi) a += 2.0 * pi;
    return a;
}

typedef struct { double center[3], normal[3], x_ref[3], y_ref[3], radius, sweep; } MinkStepCircle;
typedef struct { double center[3], normal[3], x_maj[3], y_min[3], a, b, u0, u1; } MinkStepEllipse;

static bool mink_step_is_line(const BrepNumField *nf, const double *pts, u32 m,
                              const BrepSurf *s0, const BrepSurf *s1) {
    if (m < 2u) return false;
    const double *p0 = &pts[0], *p1 = &pts[(m - 1u) * 3u];
    double d[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
    double chord = mink_step_norm(d);
    if (chord < 1e-12) return false;
    if (m == 2u) return true;
    double dir[3] = { d[0] / chord, d[1] / chord, d[2] / chord };
    double tol = fmin(1e-9 * fmax(1.0, chord), 1e-10 * chord + 1e-12), prev_s = 0.0;
    for (u32 k = 1u; k + 1u < m; k++) {
        const double *pk = &pts[k * 3u];
        double v[3] = { pk[0] - p0[0], pk[1] - p0[1], pk[2] - p0[2] };
        double s = mink_step_dot(v, dir);
        if (s < prev_s - 1e-9 * chord || s < -1e-9 * chord || s > chord + 1e-9 * chord) return false;
        double perp[3] = { v[0] - s * dir[0], v[1] - s * dir[1], v[2] - s * dir[2] };
        if (mink_step_norm(perp) > tol) return false;
        prev_s = s;
    }
    double mid[3] = { 0.5 * (p0[0] + p1[0]), 0.5 * (p0[1] + p1[1]), 0.5 * (p0[2] + p1[2]) };
    return mink_step_surf_abs_err(nf, s0, s1, mid) <= 1e-8 * fmax(1.0, chord);
}

static bool mink_step_verify_circle(const BrepNumField *nf, const double *pts, u32 m,
                                    const double c_in[3], const double n_in[3], double r_in,
                                    const BrepSurf *s0, const BrepSurf *s1,
                                    MinkStepCircle *out, double *max_err_out) {
    if (m < 3u || !(r_in > 1e-10) || !isfinite(r_in)) return false;
    double n_unit[3];
    if (!mink_step_normalize(n_in, n_unit)) return false;
    double tol = 1e-8, max_err = 0.0;
    for (u32 k = 0u; k < m; k++) {
        const double *pk = &pts[k * 3u];
        double v[3] = { pk[0] - c_in[0], pk[1] - c_in[1], pk[2] - c_in[2] };
        double h = fabs(mink_step_dot(v, n_unit)), rv = fabs(mink_step_norm(v) - r_in);
        if (h > tol || rv > tol) return false;
        if (h > max_err) max_err = h;
        if (rv > max_err) max_err = rv;
    }
    double v0[3] = { pts[0] - c_in[0], pts[1] - c_in[1], pts[2] - c_in[2] };
    double h0 = mink_step_dot(v0, n_unit);
    double r0[3] = { v0[0] - h0 * n_unit[0], v0[1] - h0 * n_unit[1], v0[2] - h0 * n_unit[2] };
    double x_ref[3], y_ref[3];
    if (!mink_step_normalize(r0, x_ref)) return false;
    mink_step_cross(n_unit, x_ref, y_ref);

    double prev_ang = 0.0, total_sweep = 0.0;
    int sweep_sgn = 0;
    for (u32 k = 1u; k < m; k++) {
        const double *pk = &pts[k * 3u];
        double vk[3] = { pk[0] - c_in[0], pk[1] - c_in[1], pk[2] - c_in[2] };
        double ang = atan2(mink_step_dot(vk, y_ref), mink_step_dot(vk, x_ref));
        double da = mink_step_wrap_pi(ang - prev_ang);
        if (fabs(da) > 3.13) return false;
        if (fabs(da) > 1e-9) {
            int sg = (da > 0.0) ? 1 : -1;
            if (sweep_sgn == 0) sweep_sgn = sg;
            else if (sg != sweep_sgn) return false;
        }
        total_sweep += da;
        prev_ang = ang;
    }
    const double two_pi = 6.28318530717958647692;
    if (sweep_sgn == 0 || fabs(total_sweep) < 1e-7 || fabs(total_sweep) > two_pi + 1e-5) return false;

    double n_ccw[3], y_ccw[3];
    for (int c = 0; c < 3; c++) n_ccw[c] = (sweep_sgn > 0) ? n_unit[c] : -n_unit[c];
    mink_step_cross(n_ccw, x_ref, y_ccw);
    static const double fracs[3] = { 0.25, 0.5, 0.75 };
    for (int fi = 0; fi < 3; fi++) {
        double ha = fracs[fi] * fabs(total_sweep), ch = cos(ha), sh = sin(ha);
        double probe[3];
        for (int c = 0; c < 3; c++) probe[c] = c_in[c] + r_in * (ch * x_ref[c] + sh * y_ccw[c]);
        double s_err = mink_step_surf_abs_err(nf, s0, s1, probe);
        if (s_err > 5e-8) return false;
        if (s_err > max_err) max_err = s_err;
    }

    memcpy(out->center, c_in, 3u * sizeof(double));
    memcpy(out->normal, n_ccw, 3u * sizeof(double));
    memcpy(out->x_ref,  x_ref, 3u * sizeof(double));
    memcpy(out->y_ref,  y_ccw, 3u * sizeof(double));
    out->radius = r_in;
    out->sweep  = fabs(total_sweep);
    if (max_err_out) *max_err_out = max_err;
    return true;
}

static bool mink_step_fit_circle(const BrepNumField *nf, const double *pts, u32 m,
                                 const BrepSurf *s0, const BrepSurf *s1, MinkStepCircle *best_out) {
    if (m < 3u) return false;
    bool have = false;
    double best_err = 1e300, cerr = 0.0;
    MinkStepCircle cand;
    const BrepSurf *pair[2] = { s0, s1 };

    for (int sw = 0; sw < 2; sw++) {
        const BrepSurf *sa = pair[sw], *sb = pair[1 - sw];
        if (!sa) continue;
        if (sa->kind == BREP_SURF_SPHERE && sb && sb->kind == BREP_SURF_PLANE) {
            double cs[3], op[3], np_r[3], np[3];
            mink_step_v3_from_nf(nf, &sa->origin, cs);
            mink_step_v3_from_nf(nf, &sb->origin, op);
            mink_step_v3_from_nf(nf, &sb->axis, np_r);
            if (mink_step_normalize(np_r, np)) {
                double R = nfe_to_double(nf, &sa->r_major);
                double diff[3] = { op[0] - cs[0], op[1] - cs[1], op[2] - cs[2] };
                double d = mink_step_dot(diff, np), r2 = R * R - d * d;
                if (r2 > 1e-18) {
                    double cc[3] = { cs[0] + d * np[0], cs[1] + d * np[1], cs[2] + d * np[2] };
                    if (mink_step_verify_circle(nf, pts, m, cc, np, sqrt(r2), s0, s1, &cand, &cerr)
                        && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
                }
            }
        }
        if (sa->kind == BREP_SURF_SPHERE) {
            double cs[3], R = nfe_to_double(nf, &sa->r_major);
            mink_step_v3_from_nf(nf, &sa->origin, cs);
            const double *p0 = &pts[0], *pm = &pts[(m / 2u) * 3u];
            double v0[3] = { p0[0] - cs[0], p0[1] - cs[1], p0[2] - cs[2] };
            double vm[3] = { pm[0] - cs[0], pm[1] - cs[1], pm[2] - cs[2] }, nc[3];
            mink_step_cross(v0, vm, nc);
            if (mink_step_norm(nc) > 1e-12
                && mink_step_verify_circle(nf, pts, m, cs, nc, R, s0, s1, &cand, &cerr)
                && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
            if (sb && sb->kind == BREP_SURF_SPHERE && sb != sa) {
                double c2[3]; mink_step_v3_from_nf(nf, &sb->origin, c2);
                double dv[3] = { c2[0] - cs[0], c2[1] - cs[1], c2[2] - cs[2] }, D = mink_step_norm(dv);
                if (D > 1e-10) {
                    double R2 = nfe_to_double(nf, &sb->r_major);
                    double u[3] = { dv[0] / D, dv[1] / D, dv[2] / D };
                    double a = (R * R - R2 * R2 + D * D) / (2.0 * D), r2 = R * R - a * a;
                    if (r2 > 1e-18) {
                        double cc[3] = { cs[0] + a * u[0], cs[1] + a * u[1], cs[2] + a * u[2] };
                        if (mink_step_verify_circle(nf, pts, m, cc, u, sqrt(r2), s0, s1, &cand, &cerr)
                            && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
                    }
                }
            }
        }
        if (sa->kind == BREP_SURF_CYLINDER || sa->kind == BREP_SURF_CONE) {
            double oc[3], ac_r[3], ac[3];
            mink_step_v3_from_nf(nf, &sa->origin, oc);
            mink_step_v3_from_nf(nf, &sa->axis, ac_r);
            if (mink_step_normalize(ac_r, ac)) {
                double d0[3] = { pts[0] - oc[0], pts[1] - oc[1], pts[2] - oc[2] }, h = mink_step_dot(d0, ac);
                double cc[3] = { oc[0] + h * ac[0], oc[1] + h * ac[1], oc[2] + h * ac[2] };
                double R = (sa->kind == BREP_SURF_CYLINDER) ? nfe_to_double(nf, &sa->r_major)
                                                            : fabs(nfe_to_double(nf, &sa->r_major) * h);
                if (mink_step_verify_circle(nf, pts, m, cc, ac, R, s0, s1, &cand, &cerr)
                    && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
            }
        }
        if (sa->kind == BREP_SURF_TORUS) {
            double ct[3], at_r[3], at[3];
            mink_step_v3_from_nf(nf, &sa->origin, ct);
            mink_step_v3_from_nf(nf, &sa->axis, at_r);
            if (mink_step_normalize(at_r, at)) {
                double Rmaj = nfe_to_double(nf, &sa->r_major), Rmin = nfe_to_double(nf, &sa->r_minor);
                double d0[3] = { pts[0] - ct[0], pts[1] - ct[1], pts[2] - ct[2] }, h = mink_step_dot(d0, at);
                double cc_maj[3] = { ct[0] + h * at[0], ct[1] + h * at[1], ct[2] + h * at[2] };
                if (mink_step_verify_circle(nf, pts, m, cc_maj, at, mink_step_dist(&pts[0], cc_maj),
                                            s0, s1, &cand, &cerr)
                    && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
                double dp[3] = { d0[0] - h * at[0], d0[1] - h * at[1], d0[2] - h * at[2] }, ur[3];
                if (mink_step_normalize(dp, ur)) {
                    double cc_min[3] = { ct[0] + Rmaj * ur[0], ct[1] + Rmaj * ur[1], ct[2] + Rmaj * ur[2] };
                    double n_mer[3]; mink_step_cross(at, ur, n_mer);
                    if (mink_step_verify_circle(nf, pts, m, cc_min, n_mer, Rmin, s0, s1, &cand, &cerr)
                        && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
                }
            }
        }
    }
    if (have && best_err < 1e-11) return true;

    u32 idx1 = m / 2u, idx2 = m - 1u;
    if (mink_step_dist(&pts[0], &pts[(m - 1u) * 3u]) < 1e-10 && m >= 4u) { idx1 = m / 3u; idx2 = (2u * m) / 3u; }
    const double *p0 = &pts[0], *p1 = &pts[idx1 * 3u], *p2 = &pts[idx2 * 3u];
    double a[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
    double b[3] = { p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2] }, ab[3];
    mink_step_cross(a, b, ab);
    double ab2 = mink_step_dot(ab, ab), a2 = mink_step_dot(a, a), b2 = mink_step_dot(b, b);
    if (ab2 > 1e-24 * a2 * b2 && a2 > 1e-24 && b2 > 1e-24) {
        double b_x_ab[3], ab_x_a[3];
        mink_step_cross(b, ab, b_x_ab); mink_step_cross(ab, a, ab_x_a);
        double inv2 = 1.0 / (2.0 * ab2), cc[3];
        for (int c = 0; c < 3; c++) cc[c] = p0[c] + (a2 * b_x_ab[c] + b2 * ab_x_a[c]) * inv2;
        if (mink_step_verify_circle(nf, pts, m, cc, ab, mink_step_dist(p0, cc), s0, s1, &cand, &cerr)
            && (!have || cerr < best_err)) { *best_out = cand; best_err = cerr; have = true; }
    }
    return have;
}

static bool mink_step_verify_ellipse(const BrepNumField *nf, const double *pts, u32 m,
                                     const double c_in[3], const double n_in[3],
                                     const double x_maj_in[3], double a, double b,
                                     const BrepSurf *s0, const BrepSurf *s1, MinkStepEllipse *out) {
    const double two_pi = 6.28318530717958647692;
    if (m < 3u || !(a >= b && b > 1e-10) || !isfinite(a) || !isfinite(b)) return false;
    double n_unit[3], xm[3], ym[3];
    if (!mink_step_normalize(n_in, n_unit)) return false;
    mink_step_ortho_x(n_unit, x_maj_in, xm);
    mink_step_cross(n_unit, xm, ym);

    double tol_p = 1e-8, prev_ang = 0.0, total_sweep = 0.0;
    int sweep_sgn = 0;
    for (u32 k = 0u; k < m; k++) {
        const double *pk = &pts[k * 3u];
        double v[3] = { pk[0] - c_in[0], pk[1] - c_in[1], pk[2] - c_in[2] };
        if (fabs(mink_step_dot(v, n_unit)) > tol_p) return false;
        double u = mink_step_dot(v, xm) / a, w = mink_step_dot(v, ym) / b;
        if (fabs(sqrt(u * u + w * w) - 1.0) * a > tol_p) return false;
        double ang = atan2(w, u);
        if (k > 0u) {
            double da = mink_step_wrap_pi(ang - prev_ang);
            if (fabs(da) > 3.13) return false;
            if (fabs(da) > 1e-9) {
                int sg = (da > 0.0) ? 1 : -1;
                if (sweep_sgn == 0) sweep_sgn = sg;
                else if (sg != sweep_sgn) return false;
            }
            total_sweep += da;
        }
        prev_ang = ang;
    }
    if (sweep_sgn == 0 || fabs(total_sweep) < 1e-7 || fabs(total_sweep) > two_pi + 1e-5) return false;

    double n_ccw[3], y_ccw[3];
    for (int c = 0; c < 3; c++) n_ccw[c] = (sweep_sgn > 0) ? n_unit[c] : -n_unit[c];
    mink_step_cross(n_ccw, xm, y_ccw);
    double v0[3] = { pts[0] - c_in[0], pts[1] - c_in[1], pts[2] - c_in[2] };
    double u0 = atan2(mink_step_dot(v0, y_ccw) / b, mink_step_dot(v0, xm) / a);
    if (u0 < -1e-9) u0 += two_pi;
    if (u0 < 0.0) u0 = 0.0;
    double u1 = u0 + fabs(total_sweep);
    static const double fracs[3] = { 0.25, 0.5, 0.75 };
    for (int fi = 0; fi < 3; fi++) {
        double am = u0 + fracs[fi] * fabs(total_sweep), probe[3];
        for (int c = 0; c < 3; c++) probe[c] = c_in[c] + a * cos(am) * xm[c] + b * sin(am) * y_ccw[c];
        if (mink_step_surf_abs_err(nf, s0, s1, probe) > 5e-8) return false;
    }

    memcpy(out->center, c_in, 3u * sizeof(double));
    memcpy(out->normal, n_ccw, 3u * sizeof(double));
    memcpy(out->x_maj,  xm, 3u * sizeof(double));
    memcpy(out->y_min,  y_ccw, 3u * sizeof(double));
    out->a = a; out->b = b; out->u0 = u0; out->u1 = u1;
    return true;
}

static bool mink_step_try_cyl_plane_ellipse(const BrepNumField *nf, const double *pts, u32 m,
                                            const double oc[3], const double ac[3], double R,
                                            const double op[3], const double np[3],
                                            const BrepSurf *s0, const BrepSurf *s1,
                                            MinkStepEllipse *out) {
    double dot = mink_step_dot(ac, np), cos_th = fabs(dot);
    if (cos_th < 1e-6 || cos_th > 1.0 - 1e-9) return false;
    double diff[3] = { op[0] - oc[0], op[1] - oc[1], op[2] - oc[2] };
    double t = mink_step_dot(diff, np) / dot;
    double cc[3] = { oc[0] + t * ac[0], oc[1] + t * ac[1], oc[2] + t * ac[2] };
    double y_min[3], x_maj[3];
    mink_step_cross(ac, np, y_min);
    if (!mink_step_normalize(y_min, y_min)) return false;
    mink_step_cross(np, y_min, x_maj);
    if (!mink_step_normalize(x_maj, x_maj)) return false;
    return mink_step_verify_ellipse(nf, pts, m, cc, np, x_maj, R / cos_th, R, s0, s1, out);
}

static bool mink_step_fit_ellipse(const BrepNumField *nf, const double *pts, u32 m,
                                  const BrepSurf *s0, const BrepSurf *s1, MinkStepEllipse *out) {
    if (m < 3u) return false;
    const BrepSurf *pair[2] = { s0, s1 };
    /* 1. Oblique Cylinder + Plane */
    for (int sw = 0; sw < 2; sw++) {
        const BrepSurf *sa = pair[sw], *sb = pair[1 - sw];
        if (sa && sb && sa->kind == BREP_SURF_CYLINDER && sb->kind == BREP_SURF_PLANE) {
            double oc[3], ac_r[3], ac[3], op[3], np_r[3], np[3];
            mink_step_v3_from_nf(nf, &sa->origin, oc); mink_step_v3_from_nf(nf, &sa->axis, ac_r);
            mink_step_v3_from_nf(nf, &sb->origin, op); mink_step_v3_from_nf(nf, &sb->axis, np_r);
            if (mink_step_normalize(ac_r, ac) && mink_step_normalize(np_r, np)
                && mink_step_try_cyl_plane_ellipse(nf, pts, m, oc, ac, nfe_to_double(nf, &sa->r_major),
                                                   op, np, s0, s1, out)) {
                return true;
            }
        }
    }
    /* 2. Equal-radius intersecting Cylinders (Steinmetz ellipses in bisector planes) */
    if (s0 && s1 && s0->kind == BREP_SURF_CYLINDER && s1->kind == BREP_SURF_CYLINDER && s0 != s1) {
        double R0 = nfe_to_double(nf, &s0->r_major), R1 = nfe_to_double(nf, &s1->r_major);
        if (fabs(R0 - R1) < 1e-8 * fmax(1.0, R0)) {
            double o0[3], a0_r[3], a0[3], o1[3], a1_r[3], a1[3], cr[3];
            mink_step_v3_from_nf(nf, &s0->origin, o0); mink_step_v3_from_nf(nf, &s0->axis, a0_r);
            mink_step_v3_from_nf(nf, &s1->origin, o1); mink_step_v3_from_nf(nf, &s1->axis, a1_r);
            if (mink_step_normalize(a0_r, a0) && mink_step_normalize(a1_r, a1)) {
                mink_step_cross(a0, a1, cr);
                double crl = mink_step_norm(cr);
                if (crl > 1e-6) {
                    double cr_u[3] = { cr[0] / crl, cr[1] / crl, cr[2] / crl };
                    double dp[3] = { o1[0] - o0[0], o1[1] - o0[1], o1[2] - o0[2] };
                    if (fabs(mink_step_dot(dp, cr_u)) < 1e-7 * fmax(1.0, R0)) {
                        double dp_x_a1[3]; mink_step_cross(dp, a1, dp_x_a1);
                        double t0 = mink_step_dot(dp_x_a1, cr) / (crl * crl);
                        double cx[3] = { o0[0] + t0 * a0[0], o0[1] + t0 * a0[1], o0[2] + t0 * a0[2] };
                        for (int sgn = -1; sgn <= 1; sgn += 2) {
                            double nb_r[3] = { a0[0] + sgn * a1[0], a0[1] + sgn * a1[1], a0[2] + sgn * a1[2] }, nb[3];
                            if (mink_step_normalize(nb_r, nb)
                                && mink_step_try_cyl_plane_ellipse(nf, pts, m, o0, a0, R0, cx, nb, s0, s1, out)) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    /* 3. General planar slice on ANY Cylinder (catches co-cylindrical mitered split curves!) */
    for (int sw = 0; sw < 2; sw++) {
        const BrepSurf *sa = pair[sw];
        if (!sa || sa->kind != BREP_SURF_CYLINDER) continue;
        u32 i1 = m / 2u, i2 = m - 1u;
        if (mink_step_dist(&pts[0], &pts[(m - 1u) * 3u]) < 1e-10 && m >= 4u) { i1 = m / 3u; i2 = (2u * m) / 3u; }
        const double *p0 = &pts[0], *p1 = &pts[i1 * 3u], *p2 = &pts[i2 * 3u];
        double u[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
        double v[3] = { p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2] };
        double n_r[3], np[3], oc[3], ac_r[3], ac[3];
        mink_step_cross(u, v, n_r);
        if (!mink_step_normalize(n_r, np)) continue;
        mink_step_v3_from_nf(nf, &sa->origin, oc);
        mink_step_v3_from_nf(nf, &sa->axis, ac_r);
        if (!mink_step_normalize(ac_r, ac)) continue;
        if (mink_step_try_cyl_plane_ellipse(nf, pts, m, oc, ac, nfe_to_double(nf, &sa->r_major),
                                            p0, np, s0, s1, out)) {
            return true;
        }
    }
    return false;
}

/* ============================================================================
 * 5. Clamped End-Derivative Cubic B-Spline (O(m) Thomas Solver, 2D & 3D)
 * ============================================================================ */

static u32 mink_step_bspline_span(u32 n_ctrl, u32 p, double u, const double *U) {
    u32 n_idx = n_ctrl - 1u;
    if (u >= U[n_idx + 1u]) return n_idx;
    if (u <= U[p]) return p;
    u32 lo = p, hi = n_idx + 1u, mid = (lo + hi) / 2u;
    while (u < U[mid] || u >= U[mid + 1u]) {
        if (u < U[mid]) hi = mid; else lo = mid;
        mid = (lo + hi) / 2u;
    }
    return mid;
}

static void mink_step_bspline_basis(u32 span, double u, u32 p, const double *U, double *N) {
    double left[8], right[8];
    N[0] = 1.0;
    for (u32 j = 1u; j <= p; j++) {
        left[j]  = u - U[span + 1u - j];
        right[j] = U[span + j] - u;
        double saved = 0.0;
        for (u32 r = 0u; r < j; r++) {
            double denom = right[r + 1u] + left[j - r];
            double temp = (fabs(denom) > 1e-30) ? (N[r] / denom) : 0.0;
            N[r] = saved + right[r + 1u] * temp;
            saved = left[j - r] * temp;
        }
        N[j] = saved;
    }
}

typedef struct {
    u32     dim, deg, n_ctrl, n_uniq;
    double *ctrl, *full_knots, *uniq_knots;
} MinkStepBSpline;

static void mink_step_bspline_free(MinkStepBSpline *bs) {
    free(bs->ctrl); free(bs->full_knots); free(bs->uniq_knots);
    memset(bs, 0, sizeof(*bs));
}

static void mink_step_bspline_eval(const MinkStepBSpline *bs, double u, double *out) {
    u32 span = mink_step_bspline_span(bs->n_ctrl, bs->deg, u, bs->full_knots);
    double N[8];
    mink_step_bspline_basis(span, u, bs->deg, bs->full_knots, N);
    for (u32 c = 0u; c < bs->dim; c++) out[c] = 0.0;
    for (u32 r = 0u; r <= bs->deg; r++) {
        u32 idx = span - bs->deg + r;
        for (u32 c = 0u; c < bs->dim; c++) out[c] += N[r] * bs->ctrl[idx * bs->dim + c];
    }
}

static bool mink_step_fit_clamped_bspline(u32 dim, u32 m, const double *pts, const double *ts,
                                          const double *d0, const double *d1, MinkStepBSpline *bs) {
    memset(bs, 0, sizeof(*bs));
    if (m < 3u || (dim != 2u && dim != 3u)) return false;
    u32 nc = m + 2u, K = m - 2u;
    double *U    = (double *)mink_step_calloc(nc + 4u, sizeof(double));
    double *uk   = (double *)mink_step_calloc(m, sizeof(double));
    double *ctrl = (double *)mink_step_calloc((size_t)nc * dim, sizeof(double));
    double *lo   = (double *)mink_step_calloc(K, sizeof(double));
    double *di   = (double *)mink_step_calloc(K, sizeof(double));
    double *hi   = (double *)mink_step_calloc(K, sizeof(double));
    double *rhs  = (double *)mink_step_calloc((size_t)K * dim, sizeof(double));
    if (!U || !uk || !ctrl || !lo || !di || !hi || !rhs) {
        free(U); free(uk); free(ctrl); free(lo); free(di); free(hi); free(rhs);
        return false;
    }

    for (u32 i = 0u; i < m; i++) uk[i] = ts[i];
    for (u32 i = 0u; i < 4u; i++) U[i] = ts[0];
    for (u32 i = 1u; i + 1u < m; i++) U[i + 3u] = ts[i];
    for (u32 i = 0u; i < 4u; i++) U[m + 2u + i] = ts[m - 1u];

    for (u32 c = 0u; c < dim; c++) {
        ctrl[0u * dim + c]        = pts[0u * dim + c];
        ctrl[1u * dim + c]        = pts[0u * dim + c] + ((U[4] - U[0]) / 3.0) * d0[c];
        ctrl[(nc - 2u) * dim + c] = pts[(m - 1u) * dim + c] - ((U[nc] - U[nc - 1u]) / 3.0) * d1[c];
        ctrl[(nc - 1u) * dim + c] = pts[(m - 1u) * dim + c];
    }

    for (u32 k = 0u; k < K; k++) {
        u32 i = k + 1u;
        double N[8];
        mink_step_bspline_basis(i + 3u, ts[i], 3u, U, N);
        lo[k] = N[0]; di[k] = N[1]; hi[k] = N[2];
        for (u32 c = 0u; c < dim; c++) rhs[k * dim + c] = pts[i * dim + c];
        if (k == 0u) {
            for (u32 c = 0u; c < dim; c++) rhs[k * dim + c] -= lo[k] * ctrl[1u * dim + c];
            lo[k] = 0.0;
        }
        if (k + 1u == K) {
            for (u32 c = 0u; c < dim; c++) rhs[k * dim + c] -= hi[k] * ctrl[(nc - 2u) * dim + c];
            hi[k] = 0.0;
        }
    }

    bool ok = true;
    for (u32 k = 1u; k < K; k++) {
        if (fabs(di[k - 1u]) < 1e-18) { ok = false; break; }
        double w = lo[k] / di[k - 1u];
        di[k] -= w * hi[k - 1u];
        for (u32 c = 0u; c < dim; c++) rhs[k * dim + c] -= w * rhs[(k - 1u) * dim + c];
    }
    if (ok && fabs(di[K - 1u]) < 1e-18) ok = false;
    if (ok) {
        for (u32 c = 0u; c < dim; c++) ctrl[(K + 1u) * dim + c] = rhs[(K - 1u) * dim + c] / di[K - 1u];
        for (i32 k = (i32)K - 2; k >= 0; k--) {
            u32 ku = (u32)k;
            for (u32 c = 0u; c < dim; c++) {
                ctrl[(ku + 2u) * dim + c] = (rhs[ku * dim + c] - hi[ku] * ctrl[(ku + 3u) * dim + c]) / di[ku];
            }
        }
    }
    free(lo); free(di); free(hi); free(rhs);
    if (!ok) { free(U); free(uk); free(ctrl); return false; }

    bs->dim = dim; bs->deg = 3u; bs->n_ctrl = nc; bs->n_uniq = m;
    bs->ctrl = ctrl; bs->full_knots = U; bs->uniq_knots = uk;
    return true;
}

static void mink_step_estimate_3d_end_derivs(const BrepNumField *nf, const BrepSurf *s0, const BrepSurf *s1,
                                             bool has_ssi, u32 m, const double *pts, const double *ts,
                                             double total_len, double d0[3], double d1[3]) {
    if (m < 3u || !pts || !ts) {
        for (int c = 0; c < 3; c++) {
            double v = (m == 2u && pts) ? (pts[3 + c] - pts[c]) : 0.0;
            d0[c] = v; d1[c] = v;
        }
        return;
    }
    double h01 = ts[1] - ts[0], h02 = ts[2] - ts[0], h12 = ts[2] - ts[1];
    double d0a = h01 * h02, d0b = h01 * h12, d0c = h02 * h12;
    if (fabs(d0a) > 1e-15 && fabs(d0b) > 1e-15 && fabs(d0c) > 1e-15) {
        double a0 = -(h01 + h02) / d0a, a1 = h02 / d0b, a2 = -h01 / d0c;
        for (int c = 0; c < 3; c++) d0[c] = a0 * pts[c] + a1 * pts[3 + c] + a2 * pts[6 + c];
    } else {
        double inv = (fabs(h01) > 1e-15) ? (1.0 / h01) : 1.0;
        for (int c = 0; c < 3; c++) d0[c] = (pts[3 + c] - pts[c]) * inv;
    }
    double g10 = ts[m - 1u] - ts[m - 2u], g20 = ts[m - 1u] - ts[m - 3u], g21 = ts[m - 2u] - ts[m - 3u];
    double d1a = g20 * g21, d1b = g10 * g21, d1c = g10 * g20;
    if (fabs(d1a) > 1e-15 && fabs(d1b) > 1e-15 && fabs(d1c) > 1e-15) {
        double b0 = g10 / d1a, b1 = -g20 / d1b, b2 = (g10 + g20) / d1c;
        for (int c = 0; c < 3; c++) {
            d1[c] = b0 * pts[(m - 3u) * 3u + c] + b1 * pts[(m - 2u) * 3u + c] + b2 * pts[(m - 1u) * 3u + c];
        }
    } else {
        double inv = (fabs(g10) > 1e-15) ? (1.0 / g10) : 1.0;
        for (int c = 0; c < 3; c++) {
            d1[c] = (pts[(m - 1u) * 3u + c] - pts[(m - 2u) * 3u + c]) * inv;
        }
    }
    if (has_ssi) {
        double dir0[3] = { pts[3] - pts[0], pts[4] - pts[1], pts[5] - pts[2] }, t0[3];
        if (mink_step_ssi_tangent(nf, s0, s1, &pts[0], dir0, t0)) {
            double sc = mink_step_dot(d0, t0);
            if (!(sc > 0.2 * total_len && sc < 5.0 * total_len)) sc = total_len;
            for (int c = 0; c < 3; c++) d0[c] = sc * t0[c];
        }
        double dir1[3] = {
            pts[(m - 1u) * 3u + 0u] - pts[(m - 2u) * 3u + 0u],
            pts[(m - 1u) * 3u + 1u] - pts[(m - 2u) * 3u + 1u],
            pts[(m - 1u) * 3u + 2u] - pts[(m - 2u) * 3u + 2u]
        }, t1[3];
        if (mink_step_ssi_tangent(nf, s0, s1, &pts[(m - 1u) * 3u], dir1, t1)) {
            double sc = mink_step_dot(d1, t1);
            if (!(sc > 0.2 * total_len && sc < 5.0 * total_len)) sc = total_len;
            for (int c = 0; c < 3; c++) d1[c] = sc * t1[c];
        }
    } else if (s0) {
        /* Project end tangents strictly onto s0 tangent plane for co-surface curves */
        double f = 0.0, g[3];
        if (mink_step_surf_dist_grad(nf, s0, &pts[0], &f, g)) {
            double proj = mink_step_dot(d0, g);
            for (int c = 0; c < 3; c++) d0[c] -= proj * g[c];
        }
        if (mink_step_surf_dist_grad(nf, s0, &pts[(m - 1u) * 3u], &f, g)) {
            double proj = mink_step_dot(d1, g);
            for (int c = 0; c < 3; c++) d1[c] -= proj * g[c];
        }
    }
}

/* Closed-loop self-verifying clamped cubic 3D B-spline builder (handles BOTH transverse SSI
 * curves AND co-surface split curves, guaranteeing < 2e-8 mm surface deviation everywhere!). */
static bool mink_step_build_refined_bspline3d(const BrepNumField *nf,
                                              const double *pts_in, u32 m_in,
                                              const BrepSurf *s0, const BrepSurf *s1,
                                              const MinkStepSurfFrame *sf0,
                                              MinkStepBSpline *bs_out) {
    if (!pts_in || m_in < 2u || !bs_out) return false;
    u32 cur_m = m_in;
    double *cur_pts = (double *)mink_step_calloc((size_t)cur_m * 3u, sizeof(double));
    if (!cur_pts) return false;
    memcpy(cur_pts, pts_in, (size_t)cur_m * 3u * sizeof(double));

    bool has_ssi = false;
    if (s0 && s1 && s0 != s1) {
        double f0 = 0.0, f1 = 0.0, g0[3], g1[3], cr[3];
        const double *pm = &cur_pts[(cur_m / 2u) * 3u];
        if (mink_step_surf_dist_grad(nf, s0, pm, &f0, g0)
            && mink_step_surf_dist_grad(nf, s1, pm, &f1, g1)) {
            mink_step_cross(g0, g1, cr);
            has_ssi = (mink_step_norm(cr) > 1e-5);
        }
    }

    /* Clean interior samples onto exact surface(s) */
    for (u32 k = 1u; k + 1u < cur_m; k++) {
        double proj[3];
        if (has_ssi && mink_step_project_ssi_newton(nf, s0, s1, &cur_pts[k * 3u], 1e-3, proj)) {
            memcpy(&cur_pts[k * 3u], proj, 3u * sizeof(double));
        } else if (!has_ssi && s0 && mink_step_project_single(nf, s0, &cur_pts[k * 3u], 1e-3, proj)) {
            memcpy(&cur_pts[k * 3u], proj, 3u * sizeof(double));
        }
    }

    /* Initial targeted SSI Hermite pre-subdivision on high-curvature / steep segments */
    if (has_ssi) {
        for (int pass = 0; pass < 6 && cur_m < 193u; pass++) {
            double *next_pts = (double *)mink_step_calloc((size_t)(cur_m * 2u) * 3u, sizeof(double));
            if (!next_pts) break;
            u32 next_m = 0u;
            bool any_split = false;
            for (u32 k = 0u; k < cur_m; k++) {
                memcpy(&next_pts[next_m * 3u], &cur_pts[k * 3u], 3u * sizeof(double));
                next_m++;
                if (k + 1u >= cur_m || next_m + (cur_m - 1u - k) >= 193u) continue;
                const double *pa = &cur_pts[k * 3u], *pb = &cur_pts[(k + 1u) * 3u];
                double chord = mink_step_dist(pa, pb);
                if (chord < 1e-6) continue;
                double ch_dir[3] = { pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2] }, ta[3], tb[3], mid[3];
                bool hta = mink_step_ssi_tangent(nf, s0, s1, pa, ch_dir, ta);
                bool htb = mink_step_ssi_tangent(nf, s0, s1, pb, ch_dir, tb);
                if (hta && htb) {
                    for (int c = 0; c < 3; c++) mid[c] = 0.5 * (pa[c] + pb[c]) + (chord / 8.0) * (ta[c] - tb[c]);
                } else {
                    for (int c = 0; c < 3; c++) mid[c] = 0.5 * (pa[c] + pb[c]);
                }
                double turn = (hta && htb) ? (1.0 - mink_step_dot(ta, tb)) : 1.0;
                double herr = mink_step_surf_abs_err(nf, s0, s1, mid);
                if (herr > 5e-10 || turn > 0.04) {
                    double proj[3];
                    if (mink_step_project_ssi_newton(nf, s0, s1, mid, 0.45 * chord + 1e-6, proj)
                        && mink_step_dist(proj, pa) > 1e-9 && mink_step_dist(proj, pb) > 1e-9) {
                        memcpy(&next_pts[next_m * 3u], proj, 3u * sizeof(double));
                        next_m++;
                        any_split = true;
                    }
                }
            }
            if (!any_split) { free(next_pts); break; }
            free(cur_pts); cur_pts = next_pts; cur_m = next_m;
        }
    }

    /* Closed-loop fit & targeted interval refinement until ACTUAL B-spline surf err <= 1.5e-8! */
    MinkStepBSpline bs;
    memset(&bs, 0, sizeof(bs));
    bool have_bs = false;

    for (int round = 0; round < 6; round++) {
        double *ts = (double *)mink_step_calloc(cur_m, sizeof(double));
        if (!ts) break;
        double total_len = 0.0;
        ts[0] = 0.0;
        for (u32 k = 1u; k < cur_m; k++) {
            total_len += mink_step_dist(&cur_pts[(k - 1u) * 3u], &cur_pts[k * 3u]);
            ts[k] = total_len;
        }
        if (total_len < 1e-15 || cur_m < 3u) { free(ts); break; }
        for (u32 k = 1u; k < cur_m; k++) {
            ts[k] /= total_len;
            if (ts[k] <= ts[k - 1u] + 1e-11) ts[k] = ts[k - 1u] + 1e-11;
        }
        double t_end = ts[cur_m - 1u];
        if (t_end > 1e-15) {
            for (u32 k = 1u; k + 1u < cur_m; k++) ts[k] /= t_end;
        }
        ts[cur_m - 1u] = 1.0;

        double d0[3], d1[3];
        mink_step_estimate_3d_end_derivs(nf, s0, s1, has_ssi, cur_m, cur_pts, ts, total_len, d0, d1);
        MinkStepBSpline cand;
        bool fit_ok = mink_step_fit_clamped_bspline(3u, cur_m, cur_pts, ts, d0, d1, &cand);
        free(ts);
        if (!fit_ok) break;
        if (have_bs) mink_step_bspline_free(&bs);
        bs = cand;
        have_bs = true;

        if ((!s0 && !s1) || cur_m >= 193u) break;

        /* Measure actual 3D B-spline deviation on every knot span and split offending spans! */
        double *next_pts = (double *)mink_step_calloc((size_t)(cur_m * 2u) * 3u, sizeof(double));
        if (!next_pts) break;
        u32 next_m = 0u;
        bool any_split = false;
        for (u32 k = 0u; k < cur_m; k++) {
            memcpy(&next_pts[next_m * 3u], &cur_pts[k * 3u], 3u * sizeof(double));
            next_m++;
            if (k + 1u >= cur_m || next_m + (cur_m - 1u - k) >= 193u) continue;
            double ta = bs.uniq_knots[k], tb = bs.uniq_knots[k + 1u];
            double tm = 0.5 * (ta + tb);
            double pm[3], p25[3], p75[3];
            mink_step_bspline_eval(&bs, tm, pm);
            mink_step_bspline_eval(&bs, 0.75 * ta + 0.25 * tb, p25);
            mink_step_bspline_eval(&bs, 0.25 * ta + 0.75 * tb, p75);
            double e = mink_step_surf_abs_err(nf, s0, s1, pm);
            double e25 = mink_step_surf_abs_err(nf, s0, s1, p25);
            double e75 = mink_step_surf_abs_err(nf, s0, s1, p75);
            if (e25 > e) e = e25;
            if (e75 > e) e = e75;
            if (e > 1.5e-8) {
                double chord = mink_step_dist(&cur_pts[k * 3u], &cur_pts[(k + 1u) * 3u]);
                double proj[3];
                bool proj_ok = false;
                if (has_ssi) {
                    proj_ok = mink_step_project_ssi_newton(nf, s0, s1, pm, 0.45 * chord + 1e-6, proj);
                } else if (sf0 && sf0->kind != BREP_SURF_PLANE) {
                    double u0 = 0.0, v0 = 0.0, u1 = 0.0, v1 = 0.0, um = 0.0, vm = 0.0;
                    if (mink_step_sf_uv(sf0, &cur_pts[k * 3u], false, 0.0, 0.0, &u0, &v0)
                        && mink_step_sf_uv(sf0, &cur_pts[(k + 1u) * 3u], true, u0, v0, &u1, &v1)
                        && mink_step_sf_uv(sf0, pm, true, 0.5 * (u0 + u1), 0.5 * (v0 + v1), &um, &vm)) {
                        proj_ok = mink_step_sf_eval(sf0, um, vm, proj);
                    }
                }
                if (!proj_ok && s0) {
                    proj_ok = mink_step_project_single(nf, s0, pm, 0.45 * chord + 1e-6, proj);
                }
                if (proj_ok
                    && mink_step_dist(proj, &cur_pts[k * 3u]) > 1e-9
                    && mink_step_dist(proj, &cur_pts[(k + 1u) * 3u]) > 1e-9) {
                    memcpy(&next_pts[next_m * 3u], proj, 3u * sizeof(double));
                    next_m++;
                    any_split = true;
                }
            }
        }
        if (!any_split) { free(next_pts); break; }
        free(cur_pts); cur_pts = next_pts; cur_m = next_m;
    }

    free(cur_pts);
    if (!have_bs) return false;
    *bs_out = bs;
    return true;
}

/* ============================================================================
 * 6. Exact SameParameter 2D PCURVE & SURFACE_CURVE Emitter
 * ============================================================================ */

typedef enum {
    MINK_EV_CIRCLE  = 1,
    MINK_EV_ELLIPSE = 2,
    MINK_EV_BSPLINE = 3
} MinkEvalKind;

typedef struct {
    MinkEvalKind           kind;
    const MinkStepCircle  *circ;
    const MinkStepEllipse *ell;
    const MinkStepBSpline *bs;
    double                 u0, u1;
} MinkCurve3DEval;

static void mink_step_eval_crv3d(const MinkCurve3DEval *ev, double t, double out[3]) {
    if (ev->kind == MINK_EV_CIRCLE) {
        const MinkStepCircle *c = ev->circ;
        double ct = cos(t), st = sin(t);
        for (int k = 0; k < 3; k++) out[k] = c->center[k] + c->radius * (ct * c->x_ref[k] + st * c->y_ref[k]);
    } else if (ev->kind == MINK_EV_ELLIPSE) {
        const MinkStepEllipse *e = ev->ell;
        double ct = cos(t), st = sin(t);
        for (int k = 0; k < 3; k++) out[k] = e->center[k] + e->a * ct * e->x_maj[k] + e->b * st * e->y_min[k];
    } else {
        mink_step_bspline_eval(ev->bs, t, out);
    }
}

static bool mink_step_circle_needs_pcurve(const MinkStepSurfFrame *sf, const MinkStepCircle *c) {
    if (!sf || sf->surf_ent_id == 0u || sf->kind == BREP_SURF_PLANE || sf->kind == BREP_SURF_HYPERBOLOID) {
        return false;
    }
    double dz = fabs(mink_step_dot(c->normal, sf->z));
    if (dz > 1.0 - 1e-8) return false;
    if (sf->kind == BREP_SURF_SPHERE) {
        if (dz < 1e-8 && mink_step_dist(c->center, sf->o) < 1e-8 * fmax(1.0, sf->r_major)) return false;
        return true;
    }
    if (sf->kind == BREP_SURF_TORUS) {
        double d[3] = { c->center[0] - sf->o[0], c->center[1] - sf->o[1], c->center[2] - sf->o[2] };
        if (dz < 1e-8 && fabs(mink_step_dot(d, sf->z)) < 1e-8
            && fabs(mink_step_norm(d) - sf->r_major) < 1e-8 * fmax(1.0, sf->r_major)) {
            return false;
        }
        return true;
    }
    return true;
}

static u32 mink_step_emit_pcurve(FILE *fp, u32 *next_id, u32 ctx2d_id,
                                 const MinkStepSurfFrame *sf, const MinkCurve3DEval *ev) {
    if (!sf || sf->surf_ent_id == 0u || sf->kind == BREP_SURF_PLANE
        || sf->kind == BREP_SURF_HYPERBOLOID) {
        return 0u;
    }
    double u0 = ev->u0, u1 = ev->u1;
    if (!(u1 > u0 + 1e-12)) return 0u;

    /* For BSpline3D, start from the exact 3D knot parameters (preserves local adaptive density!) */
    u32 cur_m = (ev->kind == MINK_EV_BSPLINE && ev->bs->n_uniq >= 3u) ? ev->bs->n_uniq : 33u;
    double *cur_ts = (double *)mink_step_calloc(cur_m, sizeof(double));
    if (!cur_ts) return 0u;
    if (ev->kind == MINK_EV_BSPLINE && ev->bs->n_uniq >= 3u) {
        memcpy(cur_ts, ev->bs->uniq_knots, cur_m * sizeof(double));
    } else {
        for (u32 k = 0u; k < cur_m; k++) {
            cur_ts[k] = (k == 0u) ? u0 : ((k + 1u == cur_m) ? u1 : (u0 + (u1 - u0) * (double)k / (double)(cur_m - 1u)));
        }
    }

    MinkStepBSpline bs2;
    memset(&bs2, 0, sizeof(bs2));
    bool have_bs2 = false;

    for (int round = 0; round < 4; round++) {
        double *uvs = (double *)mink_step_calloc((size_t)cur_m * 2u, sizeof(double));
        if (!uvs) break;
        bool uv_ok = true;
        double prev_u = 0.0, prev_v = 0.0;
        for (u32 k = 0u; k < cur_m; k++) {
            double p3[3], su = 0.0, sv = 0.0;
            mink_step_eval_crv3d(ev, cur_ts[k], p3);
            if (!mink_step_sf_uv(sf, p3, k > 0u, prev_u, prev_v, &su, &sv)) { uv_ok = false; break; }
            uvs[k * 2u + 0u] = su; uvs[k * 2u + 1u] = sv;
            prev_u = su; prev_v = sv;
        }
        double d0[2] = { 0.0, 0.0 }, d1[2] = { 0.0, 0.0 };
        if (uv_ok) {
            double eps = 1e-6 * (u1 - u0);
            double pa[3], pb[3], ua = 0.0, va = 0.0, ub = 0.0, vb = 0.0;
            mink_step_eval_crv3d(ev, u0 + eps, pa); mink_step_eval_crv3d(ev, u0 + 2.0 * eps, pb);
            if (mink_step_sf_uv(sf, pa, true, uvs[0], uvs[1], &ua, &va)
                && mink_step_sf_uv(sf, pb, true, ua, va, &ub, &vb)) {
                d0[0] = (-3.0 * uvs[0] + 4.0 * ua - ub) / (2.0 * eps);
                d0[1] = (-3.0 * uvs[1] + 4.0 * va - vb) / (2.0 * eps);
            } else uv_ok = false;
            double ue = uvs[(cur_m - 1u) * 2u + 0u], ve = uvs[(cur_m - 1u) * 2u + 1u];
            mink_step_eval_crv3d(ev, u1 - eps, pa); mink_step_eval_crv3d(ev, u1 - 2.0 * eps, pb);
            if (uv_ok && mink_step_sf_uv(sf, pa, true, ue, ve, &ua, &va)
                && mink_step_sf_uv(sf, pb, true, ua, va, &ub, &vb)) {
                d1[0] = (3.0 * ue - 4.0 * ua + ub) / (2.0 * eps);
                d1[1] = (3.0 * ve - 4.0 * va + vb) / (2.0 * eps);
            } else uv_ok = false;
        }
        MinkStepBSpline cand;
        bool fit_ok = uv_ok && mink_step_fit_clamped_bspline(2u, cur_m, uvs, cur_ts, d0, d1, &cand);
        free(uvs);
        if (!fit_ok) break;
        if (have_bs2) mink_step_bspline_free(&bs2);
        bs2 = cand;
        have_bs2 = true;
        if (cur_m >= 193u) break;

        /* Targeted interval split wherever SameParameter 3D error > 3e-8 */
        double *next_ts = (double *)mink_step_calloc(cur_m * 2u, sizeof(double));
        if (!next_ts) break;
        u32 next_m = 0u;
        bool any_split = false;
        for (u32 k = 0u; k < cur_m; k++) {
            next_ts[next_m++] = cur_ts[k];
            if (k + 1u >= cur_m || next_m + (cur_m - 1u - k) >= 193u) continue;
            double tm = 0.5 * (cur_ts[k] + cur_ts[k + 1u]);
            double uv_m[2], p3_c[3], p3_s[3];
            mink_step_bspline_eval(&bs2, tm, uv_m);
            mink_step_eval_crv3d(ev, tm, p3_c);
            if (mink_step_sf_eval(sf, uv_m[0], uv_m[1], p3_s) && mink_step_dist(p3_c, p3_s) > 3e-8) {
                next_ts[next_m++] = tm;
                any_split = true;
            }
        }
        if (!any_split) { free(next_ts); break; }
        free(cur_ts); cur_ts = next_ts; cur_m = next_m;
    }
    free(cur_ts);
    if (!have_bs2) return 0u;

    u32 *cp_ids = (u32 *)mink_step_calloc(bs2.n_ctrl, sizeof(u32));
    for (u32 k = 0u; k < bs2.n_ctrl; k++) {
        cp_ids[k] = (*next_id)++;
        mink_step_fprint_pt2(fp, cp_ids[k], bs2.ctrl[k * 2u + 0u], bs2.ctrl[k * 2u + 1u]);
    }
    u32 c2d_id = (*next_id)++;
    fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('',3,(", c2d_id);
    for (u32 k = 0u; k < bs2.n_ctrl; k++) fprintf(fp, "%s#%u", (k == 0u) ? "" : ",", cp_ids[k]);
    fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(");
    for (u32 k = 0u; k < bs2.n_uniq; k++) {
        fprintf(fp, "%s%u", (k == 0u) ? "" : ",", (k == 0u || k + 1u == bs2.n_uniq) ? 4u : 1u);
    }
    fprintf(fp, "),(");
    for (u32 k = 0u; k < bs2.n_uniq; k++) {
        char sk[64]; mink_step_fmt_real(bs2.uniq_knots[k], sk, sizeof(sk));
        fprintf(fp, "%s%s", (k == 0u) ? "" : ",", sk);
    }
    fprintf(fp, "),.UNSPECIFIED.);\n");

    u32 dr_id = (*next_id)++, pc_id = (*next_id)++;
    fprintf(fp, "#%u=DEFINITIONAL_REPRESENTATION('',(#%u),#%u);\n#%u=PCURVE('',#%u,#%u);\n",
            dr_id, c2d_id, ctx2d_id, pc_id, sf->surf_ent_id, dr_id);
    free(cp_ids);
    mink_step_bspline_free(&bs2);
    return pc_id;
}

static u32 mink_step_wrap_surface_curve(FILE *fp, u32 *next_id, u32 crv_id, u32 pc0, u32 pc1) {
    if (pc0 == 0u && pc1 == 0u) return crv_id;
    u32 sc_id = (*next_id)++;
    fprintf(fp, "#%u=SURFACE_CURVE('',#%u,(", sc_id, crv_id);
    if (pc0 != 0u && pc1 != 0u) fprintf(fp, "#%u,#%u", pc0, pc1);
    else                        fprintf(fp, "#%u", (pc0 != 0u) ? pc0 : pc1);
    fprintf(fp, "),.PCURVE_S1.);\n");
    return sc_id;
}

static u32 mink_step_emit_edge_geom(FILE *fp, u32 *next_id, u32 ctx2d_id,
                                    const BrepShell *sh, u32 gcid, const u32 *gv_cp,
                                    const BrepSurf *s0, const BrepSurf *s1,
                                    const MinkStepSurfFrame *sf0, const MinkStepSurfFrame *sf1) {
    const BrepGeomCurve *gc = &sh->gcurves[gcid];
    double p_start[3] = { sh->gverts[gc->v_start].dx, sh->gverts[gc->v_start].dy, sh->gverts[gc->v_start].dz };
    double p_end[3]   = { sh->gverts[gc->v_end].dx,   sh->gverts[gc->v_end].dy,   sh->gverts[gc->v_end].dz   };

    u32 raw_n = (gc->n_pts >= 2u && gc->pts_xyz) ? gc->n_pts : 2u;
    double *pts = (double *)mink_step_calloc((size_t)raw_n * 3u, sizeof(double));
    memcpy(&pts[0], p_start, 3u * sizeof(double));
    u32 m = 1u;
    if (gc->pts_xyz && gc->n_pts > 2u) {
        for (u32 k = 1u; k + 1u < gc->n_pts; k++) {
            const double *pk = &gc->pts_xyz[k * 3u];
            if (mink_step_dist(&pts[(m - 1u) * 3u], pk) < 1e-11 || mink_step_dist(pk, p_end) < 1e-11) continue;
            memcpy(&pts[m * 3u], pk, 3u * sizeof(double));
            m++;
        }
    }
    memcpy(&pts[m * 3u], p_end, 3u * sizeof(double));
    m++;

    /* 1. Straight LINE */
    if (mink_step_is_line(&sh->nf, pts, m, s0, s1)) {
        double d[3] = { p_end[0] - p_start[0], p_end[1] - p_start[1], p_end[2] - p_start[2] }, dir[3];
        mink_step_normalize(d, dir);
        u32 dir_id = (*next_id)++, vec_id = (*next_id)++, crv_id = (*next_id)++;
        mink_step_fprint_dir(fp, dir_id, dir);
        fprintf(fp, "#%u=VECTOR('',#%u,1.);\n#%u=LINE('',#%u,#%u);\n", vec_id, dir_id, crv_id, gv_cp[gc->v_start], vec_id);
        free(pts);
        return crv_id;
    }

    /* 2. Exact CIRCLE (+ SameParameter PCURVEs for non-isoparametric circles on curved surfaces!) */
    MinkStepCircle circ;
    if (mink_step_fit_circle(&sh->nf, pts, m, s0, s1, &circ)) {
        u32 pl = mink_step_emit_ax2(fp, next_id, circ.center, circ.normal, circ.x_ref);
        u32 crv_id = (*next_id)++;
        char sr[64]; mink_step_fmt_real(circ.radius, sr, sizeof(sr));
        fprintf(fp, "#%u=CIRCLE('',#%u,%s);\n", crv_id, pl, sr);
        MinkCurve3DEval ev = { MINK_EV_CIRCLE, &circ, NULL, NULL, 0.0, circ.sweep };
        u32 pc0 = mink_step_circle_needs_pcurve(sf0, &circ)
                ? mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf0, &ev) : 0u;
        u32 pc1 = (sf1 && sf1 != sf0 && mink_step_circle_needs_pcurve(sf1, &circ))
                ? mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf1, &ev) : 0u;
        free(pts);
        return mink_step_wrap_surface_curve(fp, next_id, crv_id, pc0, pc1);
    }

    /* 3. Exact ELLIPSE + SameParameter PCURVEs */
    MinkStepEllipse ell;
    if (mink_step_fit_ellipse(&sh->nf, pts, m, s0, s1, &ell)) {
        u32 pl = mink_step_emit_ax2(fp, next_id, ell.center, ell.normal, ell.x_maj);
        u32 crv_id = (*next_id)++;
        char sa[64], sb[64];
        mink_step_fmt_real(ell.a, sa, sizeof(sa)); mink_step_fmt_real(ell.b, sb, sizeof(sb));
        fprintf(fp, "#%u=ELLIPSE('',#%u,%s,%s);\n", crv_id, pl, sa, sb);
        MinkCurve3DEval ev = { MINK_EV_ELLIPSE, NULL, &ell, NULL, ell.u0, ell.u1 };
        u32 pc0 = mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf0, &ev);
        u32 pc1 = (sf1 && sf1 != sf0) ? mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf1, &ev) : 0u;
        free(pts);
        return mink_step_wrap_surface_curve(fp, next_id, crv_id, pc0, pc1);
    }

    /* 4. Closed-loop refined clamped cubic B_SPLINE_CURVE_WITH_KNOTS + SameParameter PCURVEs */
    MinkStepBSpline bs;
    if (mink_step_build_refined_bspline3d(&sh->nf, pts, m, s0, s1, sf0, &bs)) {
        u32 *cp_ids = (u32 *)mink_step_calloc(bs.n_ctrl, sizeof(u32));
        cp_ids[0] = gv_cp[gc->v_start];
        cp_ids[bs.n_ctrl - 1u] = gv_cp[gc->v_end];
        for (u32 k = 1u; k + 1u < bs.n_ctrl; k++) {
            cp_ids[k] = (*next_id)++;
            mink_step_fprint_pt(fp, cp_ids[k], &bs.ctrl[k * 3u]);
        }
        u32 crv_id = (*next_id)++;
        fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('',3,(", crv_id);
        for (u32 k = 0u; k < bs.n_ctrl; k++) fprintf(fp, "%s#%u", (k == 0u) ? "" : ",", cp_ids[k]);
        fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(");
        for (u32 k = 0u; k < bs.n_uniq; k++) {
            fprintf(fp, "%s%u", (k == 0u) ? "" : ",", (k == 0u || k + 1u == bs.n_uniq) ? 4u : 1u);
        }
        fprintf(fp, "),(");
        for (u32 k = 0u; k < bs.n_uniq; k++) {
            char sk[64]; mink_step_fmt_real(bs.uniq_knots[k], sk, sizeof(sk));
            fprintf(fp, "%s%s", (k == 0u) ? "" : ",", sk);
        }
        fprintf(fp, "),.UNSPECIFIED.);\n");
        free(cp_ids);

        MinkCurve3DEval ev = { MINK_EV_BSPLINE, NULL, NULL, &bs, 0.0, 1.0 };
        u32 pc0 = mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf0, &ev);
        u32 pc1 = (sf1 && sf1 != sf0) ? mink_step_emit_pcurve(fp, next_id, ctx2d_id, sf1, &ev) : 0u;
        mink_step_bspline_free(&bs);
        free(pts);
        return mink_step_wrap_surface_curve(fp, next_id, crv_id, pc0, pc1);
    }

    /* Defensive LINE fallback */
    double d[3] = { p_end[0] - p_start[0], p_end[1] - p_start[1], p_end[2] - p_start[2] }, dir[3];
    mink_step_normalize(d, dir);
    u32 dir_id = (*next_id)++, vec_id = (*next_id)++, crv_id = (*next_id)++;
    mink_step_fprint_dir(fp, dir_id, dir);
    fprintf(fp, "#%u=VECTOR('',#%u,1.);\n#%u=LINE('',#%u,#%u);\n", vec_id, dir_id, crv_id, gv_cp[gc->v_start], vec_id);
    free(pts);
    return crv_id;
}

/* ============================================================================
 * 7. Public AP214 Ed.3 & AP242 STEP Exporters (`brep_minkowski_export_step_*`)
 * ============================================================================ */

static u64 mink_export_step_impl(const BrepShell *sh, const char *path,
                                 const char *model_name, bool is_ap242) {
    if (!sh || !path || path[0] == '\0' || sh->n_faces == 0u || sh->n_sheets == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    size_t tlen = strlen(path) + 64u;
    char *tmp_path = (char *)malloc(tlen);
    bool use_tmp = (tmp_path != NULL && brep_step_make_temp_path(path, tmp_path, tlen));
    const char *write_path = use_tmp ? tmp_path : path;
    FILE *fp = fopen(write_path, "wb");
    if (!fp) {
        free(tmp_path);
        return BREP_ERR_OOM;
    }

    char safe_name[128];
    mink_step_sanitize_str(model_name, safe_name, sizeof(safe_name));

    const char *desc_str = is_ap242
        ? "LeanQbe Exact Algebraic B-Rep STEP AP242"
        : "LeanQbe Exact Algebraic B-Rep STEP AP214 Ed3";
    const char *schema_hdr = is_ap242
        ? "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }"
        : "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }";
    const char *apd_schema = is_ap242
        ? "ap242_managed_model_based_3d_engineering_mim_lf"
        : "automotive_design";
    const char *app_ctx_str = is_ap242
        ? "managed model based 3d engineering"
        : "core data for automotive mechanical design processes";
    int apd_year = is_ap242 ? 2013 : 2010;

    fprintf(fp,
            "ISO-10303-21;\nHEADER;\n"
            "FILE_DESCRIPTION(('%s'),'2;1');\n"
            "FILE_NAME('%s','2026-12-15T00:00:00',('LeanQbe'),('LeanQbe'),"
            "'LeanQbe brep_minkowski STEP Exporter','LeanQbe BRep','');\n"
            "FILE_SCHEMA(('%s'));\n"
            "ENDSEC;\nDATA;\n"
            "#1=APPLICATION_PROTOCOL_DEFINITION('international standard','%s',%d,#2);\n"
            "#2=APPLICATION_CONTEXT('%s');\n"
            "#3=SHAPE_DEFINITION_REPRESENTATION(#4,#10);\n"
            "#4=PRODUCT_DEFINITION_SHAPE('','',#5);\n"
            "#5=PRODUCT_DEFINITION('design','',#6,#9);\n"
            "#6=PRODUCT_DEFINITION_FORMATION('','',#7);\n"
            "#7=PRODUCT('%s','%s','',(#8));\n"
            "#8=PRODUCT_CONTEXT('',#2,'mechanical');\n"
            "#9=PRODUCT_DEFINITION_CONTEXT('part definition',#2,'design');\n"
            "#11=AXIS2_PLACEMENT_3D('',#12,#13,#14);\n"
            "#12=CARTESIAN_POINT('',(0.,0.,0.));\n"
            "#13=DIRECTION('',(0.,0.,1.));\n"
            "#14=DIRECTION('',(1.,0.,0.));\n"
            "#15=( GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#19)) "
            "GLOBAL_UNIT_ASSIGNED_CONTEXT((#16,#17,#18)) "
            "REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY') );\n"
            "#16=( LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.) );\n"
            "#17=( NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.) );\n"
            "#18=( NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT() );\n"
            "#19=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#16,"
            "'distance_accuracy_value','confusion accuracy');\n"
            "#20=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#7));\n"
            "#21=( GEOMETRIC_REPRESENTATION_CONTEXT(2) PARAMETRIC_REPRESENTATION_CONTEXT() "
            "REPRESENTATION_CONTEXT('2D SPACE','') );\n",
            desc_str, safe_name, schema_hdr, apd_schema, apd_year, app_ctx_str,
            safe_name, safe_name);

    const u32 ctx2d_id = 21u;
    u32 next_id = 22u;

    /* 1. Mark used GeomVerts & incident faces per GeomCurve */
    u8  *gv_used = (u8  *)mink_step_calloc(sh->n_gverts  ? sh->n_gverts  : 1u, sizeof(u8));
    u32 *gc_f0   = (u32 *)mink_step_calloc(sh->n_gcurves ? sh->n_gcurves : 1u, sizeof(u32));
    u32 *gc_f1   = (u32 *)mink_step_calloc(sh->n_gcurves ? sh->n_gcurves : 1u, sizeof(u32));
    for (u32 i = 0u; i < sh->n_gcurves; i++) { gc_f0[i] = UINT32_MAX; gc_f1[i] = UINT32_MAX; }
    for (u32 h = 0u; h < sh->n_hes; h++) {
        const BrepHalfEdge *he = &sh->hes[h];
        if (he->is_pole || he->geom_curve_id >= sh->n_gcurves) continue;
        u32 gcid = he->geom_curve_id;
        const BrepGeomCurve *gc = &sh->gcurves[gcid];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) continue;
        gv_used[gc->v_start] = 1u; gv_used[gc->v_end] = 1u;
        if (he->face_id < sh->n_faces) {
            if (gc_f0[gcid] == UINT32_MAX) gc_f0[gcid] = he->face_id;
            else if (gc_f1[gcid] == UINT32_MAX && gc_f0[gcid] != he->face_id) gc_f1[gcid] = he->face_id;
        }
    }

    /* 2. Emit ONE CARTESIAN_POINT + VERTEX_POINT per used canonical GeomVert */
    u32 *gv_cp = (u32 *)mink_step_calloc(sh->n_gverts ? sh->n_gverts : 1u, sizeof(u32));
    u32 *gv_vp = (u32 *)mink_step_calloc(sh->n_gverts ? sh->n_gverts : 1u, sizeof(u32));
    for (u32 i = 0u; i < sh->n_gverts; i++) {
        if (!gv_used[i]) continue;
        double pt[3] = { sh->gverts[i].dx, sh->gverts[i].dy, sh->gverts[i].dz };
        gv_cp[i] = next_id++; gv_vp[i] = next_id++;
        mink_step_fprint_pt(fp, gv_cp[i], pt);
        fprintf(fp, "#%u=VERTEX_POINT('',#%u);\n", gv_vp[i], gv_cp[i]);
    }

    /* 3. Emit exact STEP surface per face first (enables PCURVE referencing) */
    MinkStepSurfFrame *face_sf = (MinkStepSurfFrame *)mink_step_calloc(
        sh->n_faces ? sh->n_faces : 1u, sizeof(MinkStepSurfFrame));
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        if (sh->faces[fi].surf_id < sh->n_surfs) {
            mink_step_emit_surface(fp, &next_id, &sh->nf, &sh->surfs[sh->faces[fi].surf_id], &face_sf[fi]);
        }
    }

    /* 4. Emit ONE EDGE_CURVE per TopoEdge (isolates knife-edges cleanly per manifold sheet) */
    u32 *te_ec = (u32 *)mink_step_calloc(sh->n_tedges  ? sh->n_tedges  : 1u, sizeof(u32));
    u32 *gc_ec = (u32 *)mink_step_calloc(sh->n_gcurves ? sh->n_gcurves : 1u, sizeof(u32));
    for (u32 ti = 0u; ti < sh->n_tedges; ti++) {
        const BrepTopoEdge *te = &sh->tedges[ti];
        u32 gcid = te->geom_curve_id;
        if (gcid >= sh->n_gcurves) continue;
        const BrepGeomCurve *gc = &sh->gcurves[gcid];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) continue;
        u32 f0 = (te->he0 < sh->n_hes) ? sh->hes[te->he0].face_id : gc_f0[gcid];
        u32 f1 = (te->he1 < sh->n_hes) ? sh->hes[te->he1].face_id : gc_f1[gcid];
        const BrepSurf *s0 = (f0 < sh->n_faces && sh->faces[f0].surf_id < sh->n_surfs) ? &sh->surfs[sh->faces[f0].surf_id] : NULL;
        const BrepSurf *s1 = (f1 < sh->n_faces && sh->faces[f1].surf_id < sh->n_surfs) ? &sh->surfs[sh->faces[f1].surf_id] : NULL;
        u32 crv_id = mink_step_emit_edge_geom(fp, &next_id, ctx2d_id, sh, gcid, gv_cp, s0, s1,
                                              (f0 < sh->n_faces) ? &face_sf[f0] : NULL,
                                              (f1 < sh->n_faces) ? &face_sf[f1] : NULL);
        te_ec[ti] = next_id++;
        fprintf(fp, "#%u=EDGE_CURVE('',#%u,#%u,#%u,.T.);\n", te_ec[ti], gv_vp[gc->v_start], gv_vp[gc->v_end], crv_id);
    }
    for (u32 h = 0u; h < sh->n_hes; h++) {
        const BrepHalfEdge *he = &sh->hes[h];
        if (he->is_pole || he->geom_curve_id >= sh->n_gcurves) continue;
        if (he->topo_edge_id < sh->n_tedges && te_ec[he->topo_edge_id] != 0u) continue;
        u32 gcid = he->geom_curve_id;
        if (gc_ec[gcid] != 0u) continue;
        const BrepGeomCurve *gc = &sh->gcurves[gcid];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) continue;
        u32 f0 = gc_f0[gcid], f1 = gc_f1[gcid];
        const BrepSurf *s0 = (f0 < sh->n_faces && sh->faces[f0].surf_id < sh->n_surfs) ? &sh->surfs[sh->faces[f0].surf_id] : NULL;
        const BrepSurf *s1 = (f1 < sh->n_faces && sh->faces[f1].surf_id < sh->n_surfs) ? &sh->surfs[sh->faces[f1].surf_id] : NULL;
        u32 crv_id = mink_step_emit_edge_geom(fp, &next_id, ctx2d_id, sh, gcid, gv_cp, s0, s1,
                                              (f0 < sh->n_faces) ? &face_sf[f0] : NULL,
                                              (f1 < sh->n_faces) ? &face_sf[f1] : NULL);
        gc_ec[gcid] = next_id++;
        fprintf(fp, "#%u=EDGE_CURVE('',#%u,#%u,#%u,.T.);\n", gc_ec[gcid], gv_vp[gc->v_start], gv_vp[gc->v_end], crv_id);
    }

    /* 4b. Per-sheet bounding box, signed volume & cavity assignment BEFORE emitting faces so
     * cavity CLOSED_SHELLs orient faces outward from the void and pair with AIC 514 WR5 (.F.)! */
    u32 ns = sh->n_sheets;
    u32 *sheet_cs  = (u32 *)mink_step_calloc(ns, sizeof(u32));
    double *sh_vol = (double *)mink_step_calloc(ns, sizeof(double));
    double *sh_min = (double *)mink_step_calloc((size_t)ns * 3u, sizeof(double));
    double *sh_max = (double *)mink_step_calloc((size_t)ns * 3u, sizeof(double));
    u8 *sh_is_cav  = (u8 *)mink_step_calloc(ns, sizeof(u8));
    u32 *sh_parent = (u32 *)mink_step_calloc(ns, sizeof(u32));
    for (u32 s = 0u; s < ns; s++) {
        sh_min[s * 3u] = sh_min[s * 3u + 1u] = sh_min[s * 3u + 2u] =  1e300;
        sh_max[s * 3u] = sh_max[s * 3u + 1u] = sh_max[s * 3u + 2u] = -1e300;
        sh_parent[s] = UINT32_MAX;
    }
    for (u32 h = 0u; h < sh->n_hes; h++) {
        if (sh->hes[h].face_id >= sh->n_faces) continue;
        u32 sid = sh->faces[sh->hes[h].face_id].sheet_id, gcid = sh->hes[h].geom_curve_id;
        if (sid >= ns || gcid >= sh->n_gcurves || !sh->gcurves[gcid].pts_xyz) continue;
        const BrepGeomCurve *gc = &sh->gcurves[gcid];
        for (u32 k = 0u; k < gc->n_pts; k++) {
            for (u32 c = 0u; c < 3u; c++) {
                double v = gc->pts_xyz[k * 3u + c];
                if (v < sh_min[sid * 3u + c]) sh_min[sid * 3u + c] = v;
                if (v > sh_max[sid * 3u + c]) sh_max[sid * 3u + c] = v;
            }
        }
    }
    if (ns >= 2u) {
        BrepMeshOut mo;
        brep_mesh_init(&mo);
        if (brep_export_mesh(NULL, &mo, sh, 8u, 0ULL) == BREP_OK) {
            for (u32 i = 0u; i < mo.n_tris; i++) {
                const BrepTri *t = &mo.tris[i];
                if (t->face_id >= sh->n_faces) continue;
                u32 sid = sh->faces[t->face_id].sheet_id;
                if (sid >= ns) continue;
                double cx = t->b[1] * t->c[2] - t->b[2] * t->c[1];
                double cy = t->b[2] * t->c[0] - t->b[0] * t->c[2];
                double cz = t->b[0] * t->c[1] - t->b[1] * t->c[0];
                sh_vol[sid] += (t->a[0] * cx + t->a[1] * cy + t->a[2] * cz) / 6.0;
            }
        }
        brep_mesh_free(&mo);
        for (u32 s = 0u; s < ns; s++) {
            if (sh_vol[s] < -1e-12 || (fabs(sh_vol[s]) <= 1e-12 && sh->sheets[s].is_cavity)) sh_is_cav[s] = 1u;
        }
        for (u32 c = 0u; c < ns; c++) {
            if (!sh_is_cav[c]) continue;
            double best_pvol = 1e300;
            u32 best_p = UINT32_MAX;
            for (u32 p = 0u; p < ns; p++) {
                if (sh_is_cav[p]) continue;
                bool contains = true;
                for (u32 d = 0u; d < 3u; d++) {
                    if (sh_min[p * 3u + d] > sh_min[c * 3u + d] + 1e-5
                        || sh_max[p * 3u + d] < sh_max[c * 3u + d] - 1e-5) { contains = false; break; }
                }
                if (contains && sh_vol[p] > fabs(sh_vol[c]) * 0.999 && sh_vol[p] < best_pvol) {
                    best_pvol = sh_vol[p]; best_p = p;
                }
            }
            if (best_p == UINT32_MAX) {
                for (u32 p = 0u; p < ns; p++) { if (!sh_is_cav[p]) { best_p = p; break; } }
            }
            sh_parent[c] = best_p;
        }
    }

    /* 5. Emit ADVANCED_FACEs using exact 3D HalfEdge loops (cavity sheets flipped outward
     * from the void so ORIENTED_CLOSED_SHELL(..., .F.) satisfies ISO 10303-514 AIC 514 WR5!) */
    u32 *face_af = (u32 *)mink_step_calloc(sh->n_faces ? sh->n_faces : 1u, sizeof(u32));
    u8  *he_vis  = (u8  *)mink_step_calloc(sh->n_hes   ? sh->n_hes   : 1u, sizeof(u8));
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs || face_sf[fi].surf_ent_id == 0u) continue;
        const BrepSurf *s = &sh->surfs[f->surf_id];
        bool is_cav = (f->sheet_id < ns && sh_is_cav[f->sheet_id] != 0u);
        u32 fb_cap = 8u, n_fb = 0u;
        u32 *fb_ids = (u32 *)mink_step_calloc(fb_cap, sizeof(u32));

        for (u32 h = 0u; h < sh->n_hes; h++) {
            if (he_vis[h] || sh->hes[h].face_id != fi) continue;
            u32 oe_cap = 16u, n_oe = 0u;
            u32 *oe_ids = (u32 *)mink_step_calloc(oe_cap, sizeof(u32));
            u32 cur = h, guard = 0u, lidx = sh->hes[h].loop_idx;
            bool is_hole = (lidx > 0u) || (lidx < f->n_loops && f->loops[lidx].is_hole);
            while (!he_vis[cur] && guard++ <= sh->n_hes) {
                he_vis[cur] = 1u;
                const BrepHalfEdge *he = &sh->hes[cur];
                u32 gcid = he->geom_curve_id;
                u32 ec_id = (he->topo_edge_id < sh->n_tedges && te_ec[he->topo_edge_id] != 0u)
                          ? te_ec[he->topo_edge_id] : ((gcid < sh->n_gcurves) ? gc_ec[gcid] : 0u);
                if (ec_id != 0u && gcid < sh->n_gcurves) {
                    const BrepGeomCurve *gc = &sh->gcurves[gcid];
                    bool sense_t;
                    if (gc->v_start != gc->v_end) {
                        sense_t = (he->src_geom_vert == gc->v_start && he->dst_geom_vert == gc->v_end);
                    } else if (he->loop_idx < f->n_loops && he->seg_idx < f->loops[he->loop_idx].n_segs) {
                        bool cr = f->loops[he->loop_idx].segs[he->seg_idx].curve_reversed;
                        sense_t = (f->orient < 0) ? cr : !cr;
                    } else {
                        sense_t = true;
                    }
                    u32 oe_id = next_id++;
                    fprintf(fp, "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n", oe_id, ec_id, sense_t ? ".T." : ".F.");
                    if (n_oe == oe_cap) { oe_cap *= 2u; oe_ids = (u32 *)mink_step_realloc(oe_ids, (size_t)oe_cap * sizeof(u32)); }
                    oe_ids[n_oe++] = oe_id;
                }
                cur = he->next_he;
                if (cur == h || cur >= sh->n_hes) break;
            }
            if (n_oe > 0u) {
                u32 el_id = next_id++;
                fprintf(fp, "#%u=EDGE_LOOP('',(", el_id);
                for (u32 k = 0u; k < n_oe; k++) fprintf(fp, "%s#%u", (k == 0u) ? "" : ",", oe_ids[k]);
                fprintf(fp, "));\n");
                u32 fb_id = next_id++;
                fprintf(fp, "#%u=%s('',#%u,%s);\n", fb_id,
                        is_hole ? "FACE_BOUND" : "FACE_OUTER_BOUND",
                        el_id, is_cav ? ".F." : ".T.");
                if (n_fb == fb_cap) { fb_cap *= 2u; fb_ids = (u32 *)mink_step_realloc(fb_ids, (size_t)fb_cap * sizeof(u32)); }
                fb_ids[n_fb++] = fb_id;
            }
            free(oe_ids);
        }
        bool af_same_sense = ((s->orient * f->orient) >= 0);
        if (is_cav) af_same_sense = !af_same_sense;
        face_af[fi] = next_id++;
        fprintf(fp, "#%u=ADVANCED_FACE('',(", face_af[fi]);
        for (u32 k = 0u; k < n_fb; k++) fprintf(fp, "%s#%u", (k == 0u) ? "" : ",", fb_ids[k]);
        fprintf(fp, "),#%u,%s);\n", face_sf[fi].surf_ent_id, af_same_sense ? ".T." : ".F.");
        free(fb_ids);
    }

    /* 7. Emit CLOSED_SHELL per sheet + MANIFOLD_SOLID_BREP / BREP_WITH_VOIDS */
    for (u32 s = 0u; s < ns; s++) {
        u32 n_sf = 0u;
        for (u32 fi = 0u; fi < sh->n_faces; fi++) if (sh->faces[fi].sheet_id == s && face_af[fi] != 0u) n_sf++;
        if (n_sf == 0u) continue;
        sheet_cs[s] = next_id++;
        fprintf(fp, "#%u=CLOSED_SHELL('',(", sheet_cs[s]);
        bool first = true;
        for (u32 fi = 0u; fi < sh->n_faces; fi++) {
            if (sh->faces[fi].sheet_id != s || face_af[fi] == 0u) continue;
            fprintf(fp, "%s#%u", first ? "" : ",", face_af[fi]);
            first = false;
        }
        fprintf(fp, "));\n");
    }

    u32 *solid_ids = (u32 *)mink_step_calloc(ns, sizeof(u32));
    u32 n_solids = 0u;
    for (u32 s = 0u; s < ns; s++) {
        if (sheet_cs[s] == 0u || sh_is_cav[s]) continue;
        u32 *void_ocs = (u32 *)mink_step_calloc(ns, sizeof(u32)), n_voids = 0u;
        for (u32 c = 0u; c < ns; c++) {
            if (!sh_is_cav[c] || sheet_cs[c] == 0u || sh_parent[c] != s) continue;
            u32 ocs_id = next_id++;
            /* ISO 10303-514 AIC 514 WR5: void ORIENTED_CLOSED_SHELL orientation MUST be .F. */
            fprintf(fp, "#%u=ORIENTED_CLOSED_SHELL('',*,#%u,.F.);\n", ocs_id, sheet_cs[c]);
            void_ocs[n_voids++] = ocs_id;
        }
        u32 sol_id = next_id++;
        if (n_voids == 0u) {
            fprintf(fp, "#%u=MANIFOLD_SOLID_BREP('%s_%u',#%u);\n", sol_id, safe_name, n_solids, sheet_cs[s]);
        } else {
            fprintf(fp, "#%u=BREP_WITH_VOIDS('%s_%u',#%u,(", sol_id, safe_name, n_solids, sheet_cs[s]);
            for (u32 k = 0u; k < n_voids; k++) fprintf(fp, "%s#%u", (k == 0u) ? "" : ",", void_ocs[k]);
            fprintf(fp, "));\n");
        }
        solid_ids[n_solids++] = sol_id;
        free(void_ocs);
    }

    fprintf(fp, "#10=ADVANCED_BREP_SHAPE_REPRESENTATION('%s',(#11", safe_name);
    for (u32 k = 0u; k < n_solids; k++) fprintf(fp, ",#%u", solid_ids[k]);
    fprintf(fp, "),#15);\nENDSEC;\nEND-ISO-10303-21;\n");
    bool write_ok = (ferror(fp) == 0);
    if (fclose(fp) != 0) write_ok = false;

    free(solid_ids); free(sheet_cs); free(sh_vol); free(sh_min); free(sh_max);
    free(sh_is_cav); free(sh_parent); free(he_vis); free(face_af);
    free(te_ec); free(gc_ec); free(face_sf); free(gv_cp); free(gv_vp);
    free(gv_used); free(gc_f0); free(gc_f1);
    if (!write_ok || n_solids == 0u) {
        remove(write_path);
        free(tmp_path);
        return !write_ok ? BREP_ERR_OOM : BREP_ERR_DEGENERATE;
    }
    if (brep_step_v2_verify_x64_available()) {
        BrepStepVerifyReport vrep;
        u64 vrc = brep_verify_step_file_x64(NULL, write_path, BREP_STEPV_FLAG_STRICT, &vrep);
        if (vrc != BREP_OK || !vrep.ok) {
            remove(write_path);
            free(tmp_path);
            return BREP_ERR_CERT_FAIL;
        }
    }
    if (use_tmp && rename(tmp_path, path) != 0) {
        remove(tmp_path);
        free(tmp_path);
        return BREP_ERR_OOM;
    }
    free(tmp_path);
    return BREP_OK;
}

u64 brep_minkowski_export_step_ap214(const BrepShell *sh, const char *path,
                                     const char *model_name) {
    return mink_export_step_impl(sh, path, model_name, false);
}

u64 brep_minkowski_export_step_ap242(const BrepShell *sh, const char *path,
                                     const char *model_name) {
    return mink_export_step_impl(sh, path, model_name, true);
}
