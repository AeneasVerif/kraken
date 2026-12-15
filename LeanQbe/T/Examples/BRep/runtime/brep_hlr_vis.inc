/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_hlr_vis.inc — Exact 2D curve-curve intersection splitting, analytical 3D
 * ray-surface visibility classification (PLANE/CYLINDER/SPHERE/CONE/TORUS/
 * HYPERBOLOID), contiguous merging & deduplication, exact Green's-theorem 2D
 * projected silhouette area, and standalone SVG export.
 * Included directly inside `brep_hlr.c`.
 */

/* ============================================================================
 * 1. Exact Quartic Root Solver (for Analytical Ray-Torus Intersection)
 * ============================================================================ */

static int hlr_solve_quadratic(double a, double b, double c, double roots[2]) {
    if (fabs(a) < 1e-15) {
        if (fabs(b) < 1e-15) return 0;
        roots[0] = -c / b;
        return 1;
    }
    double disc = b * b - 4.0 * a * c;
    if (disc < -1e-12 * (b * b + fabs(4.0 * a * c) + 1.0)) return 0;
    if (disc < 0.0) disc = 0.0;
    double sq = sqrt(disc);
    double q = -0.5 * (b + ((b >= 0.0) ? sq : -sq));
    int n = 0;
    if (fabs(q) > 1e-30) {
        roots[n++] = q / a;
        roots[n++] = c / q;
    } else {
        roots[n++] = (-b - sq) / (2.0 * a);
        roots[n++] = (-b + sq) / (2.0 * a);
    }
    if (n == 2 && roots[0] > roots[1]) {
        double tmp = roots[0]; roots[0] = roots[1]; roots[1] = tmp;
    }
    return n;
}

static int hlr_solve_cubic_real(double a, double b, double c, double roots[3]) {
    /* Solve x^3 + a*x^2 + b*x + c = 0 */
    double a3 = a / 3.0;
    double p = b - a * a3;
    double q = 2.0 * a3 * a3 * a3 - a3 * b + c;
    double D = 0.25 * q * q + (p * p * p) / 27.0;
    if (D > 1e-15) {
        double sD = sqrt(D);
        double u = cbrt(-0.5 * q + sD);
        double v = cbrt(-0.5 * q - sD);
        roots[0] = u + v - a3;
        return 1;
    }
    if (fabs(p) < 1e-15) {
        roots[0] = -cbrt(q) - a3;
        return 1;
    }
    double r = sqrt(-p / 3.0);
    double cos_phi = (-0.5 * q) / (r * r * r);
    if (cos_phi >  1.0) cos_phi =  1.0;
    if (cos_phi < -1.0) cos_phi = -1.0;
    double phi = acos(cos_phi) / 3.0;
    roots[0] = 2.0 * r * cos(phi) - a3;
    roots[1] = 2.0 * r * cos(phi + 2.0 * BREP_HLR_PI / 3.0) - a3;
    roots[2] = 2.0 * r * cos(phi + 4.0 * BREP_HLR_PI / 3.0) - a3;
    return 3;
}

/* Exact real roots of monic quartic x^4 + c3*x^3 + c2*x^2 + c1*x + c0 = 0 + Newton polish */
static int hlr_solve_quartic(double c3, double c2, double c1, double c0, double roots[4]) {
    double shift = 0.25 * c3;
    double s2 = shift * shift;
    double p = c2 - 6.0 * s2;
    double q = c1 - 2.0 * c2 * shift + 8.0 * s2 * shift;
    double r = c0 - c1 * shift + c2 * s2 - 3.0 * s2 * s2;

    double cand[4];
    int n = 0;
    if (fabs(q) < 1e-12 * (fabs(p) * fabs(p) + fabs(r) + 1.0)) {
        /* Biquadratic y^4 + p*y^2 + r = 0 */
        double z[2];
        int nz = hlr_solve_quadratic(1.0, p, r, z);
        for (int i = 0; i < nz; i++) {
            if (z[i] >= -1e-12) {
                double sq = sqrt(fmax(0.0, z[i]));
                cand[n++] =  sq - shift;
                cand[n++] = -sq - shift;
            }
        }
    } else {
        /* Resolvent cubic: u^3 + 2*p*u^2 + (p^2 - 4*r)*u - q^2 = 0 (u = z^2 > 0) */
        double croots[3];
        int nc = hlr_solve_cubic_real(2.0 * p, p * p - 4.0 * r, -q * q, croots);
        double u = croots[0];
        for (int i = 1; i < nc; i++) if (croots[i] > u) u = croots[i];
        if (u < 0.0) u = 0.0;
        double z = sqrt(u);
        if (z < 1e-12) {
            double y2[2];
            int ny = hlr_solve_quadratic(1.0, p, r, y2);
            for (int i = 0; i < ny; i++) {
                if (y2[i] >= 0.0) {
                    double sq = sqrt(y2[i]);
                    cand[n++] =  sq - shift;
                    cand[n++] = -sq - shift;
                }
            }
        } else {
            double r1[2], r2[2];
            int n1 = hlr_solve_quadratic(1.0,  z, 0.5 * (p + u - q / z), r1);
            int n2 = hlr_solve_quadratic(1.0, -z, 0.5 * (p + u + q / z), r2);
            for (int i = 0; i < n1; i++) cand[n++] = r1[i] - shift;
            for (int i = 0; i < n2; i++) cand[n++] = r2[i] - shift;
        }
    }
    /* Newton-Raphson polish on original quartic */
    int out_n = 0;
    for (int i = 0; i < n; i++) {
        double x = cand[i];
        for (int it = 0; it < 8; it++) {
            double f  = (((x + c3) * x + c2) * x + c1) * x + c0;
            double df = ((4.0 * x + 3.0 * c3) * x + 2.0 * c2) * x + c1;
            if (fabs(df) < 1e-18 || fabs(f) < 1e-14) break;
            x -= f / df;
        }
        double f = (((x + c3) * x + c2) * x + c1) * x + c0;
        double scale = 1.0 + fabs(c3) + fabs(c2) + fabs(c1) + fabs(c0);
        if (fabs(f) < 1e-6 * scale * (1.0 + x * x * x * x)) {
            roots[out_n++] = x;
        }
    }
    for (int i = 0; i < out_n; i++)
        for (int j = i + 1; j < out_n; j++)
            if (roots[j] < roots[i]) { double tmp = roots[i]; roots[i] = roots[j]; roots[j] = tmp; }
    return out_n;
}

/* ============================================================================
 * 2. Analytical 3D Ray-Surface Intersection & Global Occlusion Test
 * ============================================================================ */

static bool hlr_ray_hits_box3(const double orig[3], const double dir[3],
                              const double bmin[3], const double bmax[3],
                              double s_min) {
    double tmin = s_min, tmax = 1e300;
    for (int c = 0; c < 3; c++) {
        double pad = 1e-6 * (fabs(bmax[c] - bmin[c]) + 1.0);
        if (fabs(dir[c]) < 1e-15) {
            if (orig[c] < bmin[c] - pad || orig[c] > bmax[c] + pad) return false;
        } else {
            double inv = 1.0 / dir[c];
            double t0 = (bmin[c] - pad - orig[c]) * inv;
            double t1 = (bmax[c] + pad - orig[c]) * inv;
            if (t0 > t1) { double tmp = t0; t0 = t1; t1 = tmp; }
            if (t0 > tmin) tmin = t0;
            if (t1 < tmax) tmax = t1;
            if (tmax < tmin) return false;
        }
    }
    return (tmax >= s_min);
}

static int hlr_ray_surf_hits(const HlrSurfCache *s, const double orig[3],
                             const double dir[3], double hits[4]) {
    double dp[3] = { orig[0] - s->origin[0], orig[1] - s->origin[1], orig[2] - s->origin[2] };
    if (s->kind == BREP_SURF_PLANE) {
        double dn = hlr_dot3(dir, s->unit_n);
        if (fabs(dn) < 1e-13) return 0;
        hits[0] = -hlr_dot3(dp, s->unit_n) / dn;
        return 1;
    }
    if (s->kind == BREP_SURF_SPHERE) {
        double a = hlr_dot3(dir, dir);
        double b = 2.0 * hlr_dot3(dp, dir);
        double c = hlr_dot3(dp, dp) - s->r_major * s->r_major;
        return hlr_solve_quadratic(a, b, c, hits);
    }
    double px = hlr_dot3(dp, s->e1_u), py = hlr_dot3(dp, s->e2_u), pz = hlr_dot3(dp, s->unit_n);
    double dx = hlr_dot3(dir, s->e1_u), dy = hlr_dot3(dir, s->e2_u), dz = hlr_dot3(dir, s->unit_n);
    if (s->kind == BREP_SURF_CYLINDER) {
        double a = dx * dx + dy * dy;
        double b = 2.0 * (px * dx + py * dy);
        double c = px * px + py * py - s->r_major * s->r_major;
        return hlr_solve_quadratic(a, b, c, hits);
    }
    if (s->kind == BREP_SURF_CONE) {
        double k2 = s->r_major * s->r_major;
        double a = dx * dx + dy * dy - k2 * dz * dz;
        double b = 2.0 * (px * dx + py * dy - k2 * pz * dz);
        double c = px * px + py * py - k2 * pz * pz;
        return hlr_solve_quadratic(a, b, c, hits);
    }
    if (s->kind == BREP_SURF_HYPERBOLOID) {
        double k2 = s->r_minor * s->r_minor;
        double a = dx * dx + dy * dy - k2 * dz * dz;
        double b = 2.0 * (px * dx + py * dy - k2 * pz * dz);
        double c = px * px + py * py - k2 * pz * pz - s->r_major * s->r_major;
        return hlr_solve_quadratic(a, b, c, hits);
    }
    if (s->kind == BREP_SURF_TORUS) {
        /* (|p + s*d|^2 + R^2 - r^2)^2 - 4*R^2*((px + s*dx)^2 + (py + s*dy)^2) = 0 */
        double R = s->r_major, r = s->r_minor;
        double dd = dx * dx + dy * dy + dz * dz;
        if (dd < 1e-18) return 0;
        double pd = px * dx + py * dy + pz * dz;
        double pp = px * px + py * py + pz * pz;
        double K = pp + R * R - r * r;
        double a4 = dd * dd;
        double a3 = 4.0 * dd * pd;
        double a2 = 2.0 * dd * K + 4.0 * pd * pd - 4.0 * R * R * (dx * dx + dy * dy);
        double a1 = 4.0 * pd * K - 8.0 * R * R * (px * dx + py * dy);
        double a0 = K * K - 4.0 * R * R * (px * px + py * py);
        return hlr_solve_quartic(a3 / a4, a2 / a4, a1 / a4, a0 / a4, hits);
    }
    return 0;
}

static bool hlr_curve_owns_face(const HlrRawCurve *c, u32 sh_idx, u32 fi) {
    if (c->shell_idx != sh_idx) return false;
    for (u32 i = 0; i < c->n_own_faces; i++) {
        if (c->own_faces[i] == fi) return true;
    }
    return false;
}

/* Exact local dihedral self-occlusion test at 3D point pt on sharp B-Rep edge c */
static bool hlr_point_local_self_occluded(const HlrShellCache *sc,
                                          const HlrRawCurve *c,
                                          const double pt[3],
                                          const double view_dir[3],
                                          double scene_scale) {
    if (!c->has_dihedral || c->edge_class == BREP_HLR_EDGE_OUTLINE) return false;
    /* Find the actual 2 incident faces containing pt */
    double n0[3], n1[3];
    u32 found = 0u;
    double pt_tol = 1e-5 * scene_scale;
    for (u32 k = 0; k < c->n_own_faces && found < 2u; k++) {
        u32 fi = c->own_faces[k];
        if (fi >= sc->n_faces) continue;
        const HlrFaceCache *fc = &sc->faces[fi];
        if (fc->surf_id >= sc->n_surfs) continue;
        const HlrSurfCache *sf = &sc->surfs[fc->surf_id];
        double uu = 0.0, vv = 0.0;
        if (!hlr_surf_inv_uv(sf, pt, &uu, &vv)) continue;
        if (hlr_uv_point_in_face(fc, uu, vv, 1e-4) < 0) continue;
        double ev[3];
        hlr_surf_eval(sf, uu, vv, ev);
        if (hlr_dist3(ev, pt) > pt_tol) continue;
        double nrm[3];
        hlr_surf_normal(sf, fc->orient, pt, nrm);
        if (found == 0u) {
            memcpy(n0, nrm, 3u * sizeof(double));
            found = 1u;
        } else if (hlr_dot3(n0, nrm) < 0.9999) {
            memcpy(n1, nrm, 3u * sizeof(double));
            found = 2u;
        }
    }
    if (found < 2u) return false;
    double d0 = hlr_dot3(n0, view_dir);
    double d1 = hlr_dot3(n1, view_dir);
    if (c->is_convex_edge) {
        /* Convex wedge: ray P + eps*N enters solid interior iff BOTH outward normals face away! */
        return (d0 < -1e-12 && d1 < -1e-12);
    } else {
        /* Concave / reflex wedge: ray enters solid interior iff EITHER outward normal faces away! */
        return (d0 < -1e-12 || d1 < -1e-12);
    }
}

static bool hlr_same_analytic_surf(const HlrSurfCache *a, const HlrSurfCache *b) {
    if (!a || !b || a->kind != b->kind) return false;
    if (a->kind == BREP_SURF_PLANE) return false;
    double tol = 1e-7 * fmax(1.0, fmax(fabs(a->r_major), fabs(a->r_minor)));
    if (hlr_dist3(a->origin, b->origin) > tol) return false;
    if (fabs(a->r_major - b->r_major) > tol) return false;
    if (fabs(a->r_minor - b->r_minor) > tol) return false;
    if (a->kind == BREP_SURF_SPHERE) return true;
    return (fabs(hlr_dot3(a->unit_n, b->unit_n)) > 1.0 - 1e-9);
}

static int hlr_ray_surf_hits_ex(const HlrSurfCache *s, const double orig[3],
                                const double dir[3], bool factor_double_root_at_0,
                                double hits[4]) {
    if (factor_double_root_at_0) {
        if (s->kind == BREP_SURF_PLANE || s->kind == BREP_SURF_SPHERE ||
            s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_CONE) {
            return 0; /* Convex quadric: tangent ray at silhouette has NO other root! */
        }
        if (s->kind == BREP_SURF_TORUS) {
            double dp[3] = { orig[0] - s->origin[0], orig[1] - s->origin[1], orig[2] - s->origin[2] };
            double px = hlr_dot3(dp, s->e1_u), py = hlr_dot3(dp, s->e2_u), pz = hlr_dot3(dp, s->unit_n);
            double dx = hlr_dot3(dir, s->e1_u), dy = hlr_dot3(dir, s->e2_u), dz = hlr_dot3(dir, s->unit_n);
            double R = s->r_major, r = s->r_minor;
            double dd = dx * dx + dy * dy + dz * dz;
            if (dd < 1e-18) return 0;
            double pd = px * dx + py * dy + pz * dz;
            double pp = px * px + py * py + pz * pz;
            double K = pp + R * R - r * r;
            double a4 = dd * dd;
            double a3 = 4.0 * dd * pd;
            double a2 = 2.0 * dd * K + 4.0 * pd * pd - 4.0 * R * R * (dx * dx + dy * dy);
            /* Factor out exact known double root s^2 = 0 -> solve s^2 + (a3/a4)*s + (a2/a4) = 0! */
            return hlr_solve_quadratic(1.0, a3 / a4, a2 / a4, hits);
        }
    }
    return hlr_ray_surf_hits(s, orig, dir, hits);
}

/* Test whether 3D point pt on curve c is occluded along +view_dir by any face of any shell.
 * Returns: +1 = clearly hidden, -1 = clearly visible, 0 = grazing/boundary ambiguous. */
static int hlr_point_occlusion_test(const HlrShellCache *caches, u32 n_shells,
                                    const HlrRawCurve *c, const double pt[3],
                                    const double view_dir[3], double scene_scale) {
    /* 1. Exact local dihedral self-occlusion check (sliver-exact down to 1e-12 rad!) */
    if (c && c->shell_idx < n_shells) {
        if (hlr_point_local_self_occluded(&caches[c->shell_idx], c, pt, view_dir, scene_scale)) {
            return 1;
        }
    }
    const HlrSurfCache *silh_surf = NULL;
    if (c && c->edge_class == BREP_HLR_EDGE_OUTLINE &&
        c->shell_idx < n_shells && c->face_a < caches[c->shell_idx].n_faces) {
        u32 sid = caches[c->shell_idx].faces[c->face_a].surf_id;
        if (sid < caches[c->shell_idx].n_surfs) silh_surf = &caches[c->shell_idx].surfs[sid];
    }

    /* 2. Global analytical ray-surface occlusion across all shells & faces */
    double s_eps_other = 1e-8 * scene_scale;
    double s_eps_own   = 1e-6 * scene_scale;
    bool hit_boundary = false;

    for (u32 si = 0; si < n_shells; si++) {
        const HlrShellCache *sc = &caches[si];
        if (!hlr_ray_hits_box3(pt, view_dir, sc->bmin, sc->bmax, s_eps_other)) continue;
        for (u32 fi = 0; fi < sc->n_faces; fi++) {
            const HlrFaceCache *fc = &sc->faces[fi];
            if (fc->surf_id >= sc->n_surfs) continue;
            bool own = (c != NULL) && hlr_curve_owns_face(c, si, fi);
            const HlrSurfCache *sf = &sc->surfs[fc->surf_id];
            bool same_silh = (silh_surf != NULL && si == c->shell_idx && hlr_same_analytic_surf(silh_surf, sf));
            double s_min = (own || same_silh) ? s_eps_own : s_eps_other;
            if (!hlr_ray_hits_box3(pt, view_dir, fc->bmin, fc->bmax, s_min)) continue;
            if (own && sf->kind == BREP_SURF_PLANE) continue; /* ray on plane can't hit same plane again */

            double hits[4];
            int nh = hlr_ray_surf_hits_ex(sf, pt, view_dir, same_silh, hits);
            for (int h = 0; h < nh; h++) {
                double s = hits[h];
                if (s <= s_min) continue;
                double q[3] = {
                    pt[0] + s * view_dir[0],
                    pt[1] + s * view_dir[1],
                    pt[2] + s * view_dir[2]
                };
                double uu = 0.0, vv = 0.0;
                if (!hlr_surf_inv_uv(sf, q, &uu, &vv)) continue;
                i32 in_res = hlr_uv_point_in_face(fc, uu, vv, 1e-7);
                if (in_res > 0) return 1; /* strictly occluded! */
                if (in_res == 0) {
                    /* Verify 3D point actually matches surface (for closed cones/spheres) */
                    double ev[3];
                    hlr_surf_eval(sf, uu, vv, ev);
                    if (hlr_dist3(ev, q) < 1e-5 * scene_scale) hit_boundary = true;
                }
            }
        }
    }
    return hit_boundary ? 0 : -1;
}

/* Classify an elementary sub-segment [ta, tb] with 3-point consensus against boundary grazing! */
static bool hlr_subseg_is_visible(const HlrShellCache *caches, u32 n_shells,
                                  const HlrRawCurve *c, double ta, double tb,
                                  const double view_dir[3], double scene_scale) {
    double tm = 0.5 * (ta + tb);
    double pm[3];
    hlr_raw_eval(c, tm, NULL, pm);
    int r0 = hlr_point_occlusion_test(caches, n_shells, c, pm, view_dir, scene_scale);
    if (r0 != 0) return (r0 < 0);
    /* Boundary-grazing tie-breaker: probe 0.37 and 0.63 along the sub-segment */
    double p1[3], p2[3];
    hlr_raw_eval(c, ta + 0.37 * (tb - ta), NULL, p1);
    hlr_raw_eval(c, ta + 0.63 * (tb - ta), NULL, p2);
    int r1 = hlr_point_occlusion_test(caches, n_shells, c, p1, view_dir, scene_scale);
    int r2 = hlr_point_occlusion_test(caches, n_shells, c, p2, view_dir, scene_scale);
    if (r1 < 0 && r2 < 0) return true;
    if (r1 > 0 || r2 > 0) return false;
    /* All three hit exact boundary (e.g. bottom box edge directly behind top box edge): HIDDEN */
    return false;
}

/* ============================================================================
 * 3. Exact 2D Curve-Curve Intersections & Parameter Split Lists
 * ============================================================================ */

typedef struct {
    u32     n, cap;
    double *ts;
} HlrSplitList;

static void hlr_splits_push(HlrSplitList *sl, double t) {
    if (t <= 1e-11 || t >= 1.0 - 1e-11) return;
    if (sl->n == sl->cap) {
        u32 nc = sl->cap ? sl->cap * 2u : 16u;
        sl->ts = (double *)hlr_xrealloc(sl->ts, (size_t)nc * sizeof(double));
        sl->cap = nc;
    }
    sl->ts[sl->n++] = t;
}

/* Map 2D angle a into normalized parameter t in [0, 1] of an ARC/ELLIPSE curve c. */
static bool hlr_ellipse_angle_to_t(const HlrRawCurve *c, double ang, double *t_out) {
    double span = c->a1 - c->a0;
    if (fabs(span) < 1e-14) return false;
    double da = ang - c->a0;
    if (span > 0.0) {
        da = hlr_wrap_2pi(da);
        if (da > BREP_HLR_TWO_PI - 1e-11) da = 0.0;
        if (da <= span + 1e-11) {
            *t_out = da / span;
            return (*t_out > 1e-11 && *t_out < 1.0 - 1e-11);
        }
    } else {
        da = -hlr_wrap_2pi(-da);
        if (da < -BREP_HLR_TWO_PI + 1e-11) da = 0.0;
        if (da >= span - 1e-11) {
            *t_out = da / span;
            return (*t_out > 1e-11 && *t_out < 1.0 - 1e-11);
        }
    }
    return false;
}

static void hlr_intersect_line_line(const double a0[2], const double a1[2],
                                    const double b0[2], const double b1[2],
                                    HlrSplitList *sa, HlrSplitList *sb,
                                    double ta_lo, double ta_hi,
                                    double tb_lo, double tb_hi) {
    double dax = a1[0] - a0[0], day = a1[1] - a0[1];
    double dbx = b1[0] - b0[0], dby = b1[1] - b0[1];
    double det = dax * dby - day * dbx;
    double scale = (hypot(dax, day) + 1e-15) * (hypot(dbx, dby) + 1e-15);
    double rx = b0[0] - a0[0], ry = b0[1] - a0[1];
    if (fabs(det) > 1e-11 * scale) {
        double u = (rx * dby - ry * dbx) / det;
        double v = (rx * day - ry * dax) / det;
        if (u >= -1e-9 && u <= 1.0 + 1e-9 && v >= -1e-9 && v <= 1.0 + 1e-9) {
            double uc = fmax(0.0, fmin(1.0, u));
            double vc = fmax(0.0, fmin(1.0, v));
            if (sa) hlr_splits_push(sa, ta_lo + uc * (ta_hi - ta_lo));
            if (sb) hlr_splits_push(sb, tb_lo + vc * (tb_hi - tb_lo));
        }
    } else {
        /* Parallel: check collinear overlap -> split each at the other's endpoints */
        double la2 = dax * dax + day * day;
        double lb2 = dbx * dbx + dby * dby;
        if (la2 < 1e-24 || lb2 < 1e-24) return;
        double dist_perp = fabs(rx * day - ry * dax) / sqrt(la2);
        if (dist_perp > 1e-7 * (sqrt(la2) + sqrt(lb2) + 1.0)) return;
        double u0 = ((b0[0] - a0[0]) * dax + (b0[1] - a0[1]) * day) / la2;
        double u1 = ((b1[0] - a0[0]) * dax + (b1[1] - a0[1]) * day) / la2;
        double v0 = ((a0[0] - b0[0]) * dbx + (a0[1] - b0[1]) * dby) / lb2;
        double v1 = ((a1[0] - b0[0]) * dbx + (a1[1] - b0[1]) * dby) / lb2;
        if (sa && u0 > 1e-9 && u0 < 1.0 - 1e-9) hlr_splits_push(sa, ta_lo + u0 * (ta_hi - ta_lo));
        if (sa && u1 > 1e-9 && u1 < 1.0 - 1e-9) hlr_splits_push(sa, ta_lo + u1 * (ta_hi - ta_lo));
        if (sb && v0 > 1e-9 && v0 < 1.0 - 1e-9) hlr_splits_push(sb, tb_lo + v0 * (tb_hi - tb_lo));
        if (sb && v1 > 1e-9 && v1 < 1.0 - 1e-9) hlr_splits_push(sb, tb_lo + v1 * (tb_hi - tb_lo));
    }
}

static void hlr_intersect_line_ellipse(const double p0[2], const double p1[2],
                                       const HlrRawCurve *el,
                                       HlrSplitList *sl_line, HlrSplitList *sl_el,
                                       double tl_lo, double tl_hi) {
    if (!(el->rx > 1e-12 && el->ry > 1e-12)) return;
    double ux = el->major_dir[0], uy = el->major_dir[1];
    double vx = -uy, vy = ux;
    double d0x = p0[0] - el->center_2d[0], d0y = p0[1] - el->center_2d[1];
    double d1x = p1[0] - el->center_2d[0], d1y = p1[1] - el->center_2d[1];
    /* Transform into normalized unit-circle coordinates */
    double x0 = (d0x * ux + d0y * uy) / el->rx;
    double y0 = (d0x * vx + d0y * vy) / el->ry;
    double x1 = (d1x * ux + d1y * uy) / el->rx;
    double y1 = (d1x * vx + d1y * vy) / el->ry;
    double dx = x1 - x0, dy = y1 - y0;
    double A = dx * dx + dy * dy;
    if (A < 1e-24) return;
    double B = 2.0 * (x0 * dx + y0 * dy);
    double C = x0 * x0 + y0 * y0 - 1.0;
    double disc = B * B - 4.0 * A * C;
    /* Include exact tangency tolerance (disc slightly negative -> double root -B/(2A))! */
    if (disc < -1e-7 * (A + 1.0)) return;
    double ts[2];
    int nt = 0;
    if (disc <= 1e-11 * (A + 1.0)) {
        ts[nt++] = -B / (2.0 * A);
    } else {
        double sq = sqrt(disc);
        ts[nt++] = (-B - sq) / (2.0 * A);
        ts[nt++] = (-B + sq) / (2.0 * A);
    }
    for (int k = 0; k < nt; k++) {
        double t = ts[k];
        if (t < -1e-7 || t > 1.0 + 1e-7) continue;
        double tc = fmax(0.0, fmin(1.0, t));
        double xt = x0 + tc * dx, yt = y0 + tc * dy;
        double ang = atan2(yt, xt);
        double te = 0.0;
        bool on_el = hlr_ellipse_angle_to_t(el, ang, &te);
        /* Also check endpoints of el for exact endpoint hits on the line */
        double q[2] = { p0[0] + tc * (p1[0] - p0[0]), p0[1] + tc * (p1[1] - p0[1]) };
        bool near_end = (hlr_dist2(q, el->p0_2d) < 1e-6 * el->rx) ||
                        (hlr_dist2(q, el->p1_2d) < 1e-6 * el->rx);
        if (on_el || near_end) {
            if (sl_line) hlr_splits_push(sl_line, tl_lo + tc * (tl_hi - tl_lo));
            if (sl_el && on_el) hlr_splits_push(sl_el, te);
        }
    }
}

/* Evaluate normalized implicit ellipse equation E(q) = (x/rx)^2 + (y/ry)^2 - 1 */
static double hlr_ellipse_implicit(const HlrRawCurve *el, const double q[2],
                                   double *gx_out, double *gy_out) {
    double ux = el->major_dir[0], uy = el->major_dir[1];
    double vx = -uy, vy = ux;
    double dx = q[0] - el->center_2d[0], dy = q[1] - el->center_2d[1];
    double x = (dx * ux + dy * uy) / el->rx;
    double y = (dx * vx + dy * vy) / el->ry;
    if (gx_out && gy_out) {
        double ex = (2.0 * x) / el->rx;
        double ey = (2.0 * y) / el->ry;
        *gx_out = ex * ux + ey * vx;
        *gy_out = ex * uy + ey * vy;
    }
    return x * x + y * y - 1.0;
}

static void hlr_intersect_ellipse_ellipse(const HlrRawCurve *ea, const HlrRawCurve *eb,
                                          HlrSplitList *sa, HlrSplitList *sb) {
    /* 1. Check coincident same-ellipse (split each at the other's endpoints!) */
    double rscale = fmax(ea->rx, eb->rx) + 1.0;
    if (hlr_dist2(ea->center_2d, eb->center_2d) < 1e-7 * rscale &&
        fabs(ea->rx - eb->rx) < 1e-7 * rscale &&
        fabs(ea->ry - eb->ry) < 1e-7 * rscale) {
        bool same_axes = (fabs(ea->rx - ea->ry) < 1e-7 * rscale) ||
                         (fabs(ea->major_dir[0] * eb->major_dir[0] + ea->major_dir[1] * eb->major_dir[1]) > 1.0 - 1e-8);
        if (same_axes) {
            double pts[4][2] = {
                { eb->p0_2d[0], eb->p0_2d[1] }, { eb->p1_2d[0], eb->p1_2d[1] },
                { ea->p0_2d[0], ea->p0_2d[1] }, { ea->p1_2d[0], ea->p1_2d[1] }
            };
            for (int k = 0; k < 2; k++) {
                double dx = pts[k][0] - ea->center_2d[0], dy = pts[k][1] - ea->center_2d[1];
                double x = (dx * ea->major_dir[0] + dy * ea->major_dir[1]) / ea->rx;
                double y = (-dx * ea->major_dir[1] + dy * ea->major_dir[0]) / ea->ry;
                double t = 0.0;
                if (hlr_ellipse_angle_to_t(ea, atan2(y, x), &t)) hlr_splits_push(sa, t);
            }
            for (int k = 2; k < 4; k++) {
                double dx = pts[k][0] - eb->center_2d[0], dy = pts[k][1] - eb->center_2d[1];
                double x = (dx * eb->major_dir[0] + dy * eb->major_dir[1]) / eb->rx;
                double y = (-dx * eb->major_dir[1] + dy * eb->major_dir[0]) / eb->ry;
                double t = 0.0;
                if (hlr_ellipse_angle_to_t(eb, atan2(y, x), &t)) hlr_splits_push(sb, t);
            }
            return;
        }
    }

    /* 2. General ellipse-ellipse: sample f(t) = E_b(ea(t)) on 128 subintervals, find both
     *    sign-change roots AND near-zero local extrema (exact tangencies like T62 hemisphere!),
     *    polished to 1e-14 with 1D Newton/secant/golden! */
    const int NS = 128;
    double fv[129];
    for (int i = 0; i <= NS; i++) {
        double q[2];
        hlr_raw_eval(ea, (double)i / (double)NS, q, NULL);
        fv[i] = hlr_ellipse_implicit(eb, q, NULL, NULL);
    }
    for (int i = 0; i < NS; i++) {
        double t_lo = (double)i / (double)NS;
        double t_hi = (double)(i + 1) / (double)NS;
        double root_t = -1.0;
        if ((fv[i] <= 0.0 && fv[i + 1] >= 0.0) || (fv[i] >= 0.0 && fv[i + 1] <= 0.0)) {
            double lo = t_lo, hi = t_hi, flo = fv[i];
            for (int it = 0; it < 52; it++) {
                double mid = 0.5 * (lo + hi);
                double q[2];
                hlr_raw_eval(ea, mid, q, NULL);
                double fm = hlr_ellipse_implicit(eb, q, NULL, NULL);
                if (fabs(fm) < 1e-14 || hi - lo < 1e-15) { lo = hi = mid; break; }
                if ((fm > 0.0) == (flo > 0.0)) { lo = mid; flo = fm; } else { hi = mid; }
            }
            root_t = 0.5 * (lo + hi);
        } else if (i > 0 && fabs(fv[i]) < 0.05 &&
                   ((fv[i] <= fv[i - 1] && fv[i] <= fv[i + 1]) ||
                    (fv[i] >= fv[i - 1] && fv[i] >= fv[i + 1]))) {
            /* Local extremum -> golden-section minimization of |f(t)| to catch tangencies! */
            double lo = (double)(i - 1) / (double)NS;
            double hi = (double)(i + 1) / (double)NS;
            const double phi = 0.6180339887498949;
            for (int it = 0; it < 56; it++) {
                double m1 = hi - phi * (hi - lo);
                double m2 = lo + phi * (hi - lo);
                double q1[2], q2[2];
                hlr_raw_eval(ea, m1, q1, NULL);
                hlr_raw_eval(ea, m2, q2, NULL);
                double f1 = fabs(hlr_ellipse_implicit(eb, q1, NULL, NULL));
                double f2 = fabs(hlr_ellipse_implicit(eb, q2, NULL, NULL));
                if (f1 < f2) hi = m2; else lo = m1;
            }
            double tm = 0.5 * (lo + hi);
            double qm[2];
            hlr_raw_eval(ea, tm, qm, NULL);
            if (fabs(hlr_ellipse_implicit(eb, qm, NULL, NULL)) < 1e-8) root_t = tm;
        }
        if (root_t >= 0.0) {
            double q[2];
            hlr_raw_eval(ea, root_t, q, NULL);
            double dx = q[0] - eb->center_2d[0], dy = q[1] - eb->center_2d[1];
            double x = (dx * eb->major_dir[0] + dy * eb->major_dir[1]) / eb->rx;
            double y = (-dx * eb->major_dir[1] + dy * eb->major_dir[0]) / eb->ry;
            double tb = 0.0;
            bool on_b = hlr_ellipse_angle_to_t(eb, atan2(y, x), &tb);
            bool near_b_end = (hlr_dist2(q, eb->p0_2d) < 1e-6 * rscale) ||
                              (hlr_dist2(q, eb->p1_2d) < 1e-6 * rscale);
            if (on_b || near_b_end) {
                hlr_splits_push(sa, root_t);
                if (on_b) hlr_splits_push(sb, tb);
            }
        }
    }
}

static void hlr_intersect_pair(const HlrRawCurve *a, const HlrRawCurve *b,
                               HlrSplitList *sa, HlrSplitList *sb) {
    double pad = 1e-6 * (fmax(a->bmax[0] - a->bmin[0], a->bmax[1] - a->bmin[1]) +
                         fmax(b->bmax[0] - b->bmin[0], b->bmax[1] - b->bmin[1]) + 1.0);
    if (a->bmax[0] + pad < b->bmin[0] || b->bmax[0] + pad < a->bmin[0] ||
        a->bmax[1] + pad < b->bmin[1] || b->bmax[1] + pad < a->bmin[1]) {
        return;
    }
    bool a_ell = (a->kind == BREP_HLR_ARC || a->kind == BREP_HLR_ELLIPSE);
    bool b_ell = (b->kind == BREP_HLR_ARC || b->kind == BREP_HLR_ELLIPSE);

    if (a->kind == BREP_HLR_LINE && b->kind == BREP_HLR_LINE) {
        hlr_intersect_line_line(a->p0_2d, a->p1_2d, b->p0_2d, b->p1_2d, sa, sb, 0.0, 1.0, 0.0, 1.0);
    } else if (a->kind == BREP_HLR_LINE && b_ell) {
        hlr_intersect_line_ellipse(a->p0_2d, a->p1_2d, b, sa, sb, 0.0, 1.0);
    } else if (a_ell && b->kind == BREP_HLR_LINE) {
        hlr_intersect_line_ellipse(b->p0_2d, b->p1_2d, a, sb, sa, 0.0, 1.0);
    } else if (a_ell && b_ell) {
        hlr_intersect_ellipse_ellipse(a, b, sa, sb);
    } else if (a->kind == BREP_HLR_POLYLINE && b->kind == BREP_HLR_LINE) {
        for (u32 k = 0; k + 1u < a->n_pts; k++) {
            hlr_intersect_line_line(&a->pts_2d[2u * k], &a->pts_2d[2u * (k + 1u)],
                                    b->p0_2d, b->p1_2d, sa, sb,
                                    a->s_param[k], a->s_param[k + 1u], 0.0, 1.0);
        }
    } else if (a->kind == BREP_HLR_LINE && b->kind == BREP_HLR_POLYLINE) {
        for (u32 k = 0; k + 1u < b->n_pts; k++) {
            hlr_intersect_line_line(a->p0_2d, a->p1_2d,
                                    &b->pts_2d[2u * k], &b->pts_2d[2u * (k + 1u)], sa, sb,
                                    0.0, 1.0, b->s_param[k], b->s_param[k + 1u]);
        }
    } else if (a->kind == BREP_HLR_POLYLINE && b_ell) {
        for (u32 k = 0; k + 1u < a->n_pts; k++) {
            hlr_intersect_line_ellipse(&a->pts_2d[2u * k], &a->pts_2d[2u * (k + 1u)],
                                       b, sa, sb, a->s_param[k], a->s_param[k + 1u]);
        }
    } else if (a_ell && b->kind == BREP_HLR_POLYLINE) {
        for (u32 k = 0; k + 1u < b->n_pts; k++) {
            hlr_intersect_line_ellipse(&b->pts_2d[2u * k], &b->pts_2d[2u * (k + 1u)],
                                       a, sb, sa, b->s_param[k], b->s_param[k + 1u]);
        }
    } else if (a->kind == BREP_HLR_POLYLINE && b->kind == BREP_HLR_POLYLINE) {
        for (u32 ka = 0; ka + 1u < a->n_pts; ka++) {
            for (u32 kb = 0; kb + 1u < b->n_pts; kb++) {
                hlr_intersect_line_line(&a->pts_2d[2u * ka], &a->pts_2d[2u * (ka + 1u)],
                                        &b->pts_2d[2u * kb], &b->pts_2d[2u * (kb + 1u)],
                                        sa, sb,
                                        a->s_param[ka], a->s_param[ka + 1u],
                                        b->s_param[kb], b->s_param[kb + 1u]);
            }
        }
    }
}

/* ============================================================================
 * 4. Sub-Curve Extraction, Contiguous Merging & Coincident Deduplication
 * ============================================================================ */

static void hlr_emit_subcurve(HlrRawList *dst, const HlrRawCurve *src,
                              double ta, double tb, bool visible) {
    if (tb - ta < 1e-13) return;
    if (src->kind == BREP_HLR_LINE) {
        double q0[2], q1[2], p0[3], p1[3];
        hlr_raw_eval(src, ta, q0, p0);
        hlr_raw_eval(src, tb, q1, p1);
        if (hlr_dist2(q0, q1) < 1e-11) return;
        HlrRawCurve *c = hlr_raw_list_push(dst);
        *c = *src;
        c->pts_2d = NULL; c->pts_3d = NULL; c->s_param = NULL; c->n_pts = 0u;
        c->visible = visible;
        if (src->is_edgeon_circle) {
            double c0 = cos(src->a0), c1 = cos(src->a1);
            double ca = fmax(-1.0, fmin(1.0, c0 + ta * (c1 - c0)));
            double cb = fmax(-1.0, fmin(1.0, c0 + tb * (c1 - c0)));
            c->a0 = (src->edgeon_sin_sgn >= 0.0) ? acos(ca) : (BREP_HLR_TWO_PI - acos(ca));
            c->a1 = (src->edgeon_sin_sgn >= 0.0) ? acos(cb) : (BREP_HLR_TWO_PI - acos(cb));
        }
        memcpy(c->p0_2d, q0, 2u * sizeof(double));
        memcpy(c->p1_2d, q1, 2u * sizeof(double));
        memcpy(c->p0_3d, p0, 3u * sizeof(double));
        memcpy(c->p1_3d, p1, 3u * sizeof(double));
        hlr_raw_compute_bbox(c);
        return;
    }
    if (src->kind == BREP_HLR_ARC || src->kind == BREP_HLR_ELLIPSE) {
        double na0 = src->a0 + ta * (src->a1 - src->a0);
        double na1 = src->a0 + tb * (src->a1 - src->a0);
        if (fabs(na1 - na0) < 1e-13) return;
        /* STRICT PERIODIC-SLIVER INVARIANT: never wrap small spans by +2*pi! */
        HlrRawCurve *c = hlr_raw_list_push(dst);
        *c = *src;
        c->pts_2d = NULL; c->pts_3d = NULL; c->s_param = NULL; c->n_pts = 0u;
        c->visible = visible;
        c->a0 = na0;
        c->a1 = na1;
        hlr_raw_eval(c, 0.0, c->p0_2d, c->p0_3d);
        hlr_raw_eval(c, 1.0, c->p1_2d, c->p1_3d);
        hlr_raw_compute_bbox(c);
        return;
    }
    /* BREP_HLR_POLYLINE */
    u32 cap = src->n_pts + 2u;
    double *p2 = (double *)hlr_xcalloc((size_t)cap * 2u, sizeof(double));
    double *p3 = (double *)hlr_xcalloc((size_t)cap * 3u, sizeof(double));
    double *sp = (double *)hlr_xcalloc((size_t)cap, sizeof(double));
    u32 n = 0u;
    hlr_raw_eval(src, ta, &p2[0], &p3[0]);
    sp[0] = 0.0;
    n = 1u;
    for (u32 k = 0; k < src->n_pts; k++) {
        if (src->s_param[k] > ta + 1e-11 && src->s_param[k] < tb - 1e-11) {
            p2[2u * n] = src->pts_2d[2u * k];
            p2[2u * n + 1u] = src->pts_2d[2u * k + 1u];
            memcpy(&p3[3u * n], &src->pts_3d[3u * k], 3u * sizeof(double));
            sp[n] = sp[n - 1u] + hlr_dist2(&p2[2u * (n - 1u)], &p2[2u * n]);
            n++;
        }
    }
    hlr_raw_eval(src, tb, &p2[2u * n], &p3[3u * n]);
    double dl = hlr_dist2(&p2[2u * (n - 1u)], &p2[2u * n]);
    sp[n] = sp[n - 1u] + dl;
    n++;
    if (n < 2u || sp[n - 1u] < 1e-11) {
        free(p2); free(p3); free(sp);
        return;
    }
    double tot = sp[n - 1u];
    for (u32 k = 0; k < n; k++) sp[k] /= tot;
    sp[n - 1u] = 1.0;

    HlrRawCurve *c = hlr_raw_list_push(dst);
    *c = *src;
    c->visible = visible;
    c->n_pts = n;
    c->pts_2d = p2;
    c->pts_3d = p3;
    c->s_param = sp;
    c->p0_2d[0] = p2[0]; c->p0_2d[1] = p2[1];
    c->p1_2d[0] = p2[2u * (n - 1u)]; c->p1_2d[1] = p2[2u * (n - 1u) + 1u];
    memcpy(c->p0_3d, p3, 3u * sizeof(double));
    memcpy(c->p1_3d, &p3[3u * (n - 1u)], 3u * sizeof(double));
    hlr_raw_compute_bbox(c);
}

static int hlr_curve_priority(const HlrRawCurve *c) {
    int p = c->visible ? 10 : 0;
    if (c->edge_class == BREP_HLR_EDGE_SHARP) p += 3;
    else if (c->edge_class == BREP_HLR_EDGE_OUTLINE) p += 2;
    else p += 1;
    return p;
}

static bool hlr_curves_coincident_3d(const HlrRawCurve *a, const HlrRawCurve *b, double scale) {
    if (a->kind != b->kind) return false;
    double tol = 1e-6 * fmax(1.0, scale);
    double ma[3], mb[3];
    hlr_raw_eval(a, 0.5, NULL, ma);
    hlr_raw_eval(b, 0.5, NULL, mb);
    if (hlr_dist3(ma, mb) > tol) return false;
    bool fwd = (hlr_dist3(a->p0_3d, b->p0_3d) < tol && hlr_dist3(a->p1_3d, b->p1_3d) < tol);
    bool rev = (hlr_dist3(a->p0_3d, b->p1_3d) < tol && hlr_dist3(a->p1_3d, b->p0_3d) < tol);
    return fwd || rev;
}

static void hlr_dedup_curves_3d(HlrRawList *l, double scale) {
    bool *drop = (bool *)hlr_xcalloc(l->n ? l->n : 1u, sizeof(bool));
    for (u32 i = 0; i < l->n; i++) {
        if (drop[i]) continue;
        for (u32 j = i + 1u; j < l->n; j++) {
            if (drop[j]) continue;
            if (hlr_curves_coincident_3d(&l->items[i], &l->items[j], scale)) {
                /* Merge owning faces before dropping duplicate 3D curve (e.g. silhouette on seam!) */
                if (hlr_curve_priority(&l->items[j]) > hlr_curve_priority(&l->items[i])) {
                    for (u32 k = 0; k < l->items[i].n_own_faces; k++) {
                        hlr_raw_add_own_face(&l->items[j], l->items[i].own_faces[k]);
                    }
                    drop[i] = true;
                    break;
                } else {
                    for (u32 k = 0; k < l->items[j].n_own_faces; k++) {
                        hlr_raw_add_own_face(&l->items[i], l->items[j].own_faces[k]);
                    }
                    drop[j] = true;
                }
            }
        }
    }
    u32 w = 0u;
    for (u32 i = 0; i < l->n; i++) {
        if (drop[i]) {
            hlr_raw_curve_free(&l->items[i]);
        } else {
            if (w != i) l->items[w] = l->items[i];
            w++;
        }
    }
    l->n = w;
    free(drop);
}

static bool hlr_curves_coincident_2d(const HlrRawCurve *a, const HlrRawCurve *b, double scale) {
    if (a->kind != b->kind) return false;
    double tol = 1e-6 * fmax(1.0, scale);
    if (a->kind == BREP_HLR_LINE) {
        bool fwd = (hlr_dist2(a->p0_2d, b->p0_2d) < tol && hlr_dist2(a->p1_2d, b->p1_2d) < tol);
        bool rev = (hlr_dist2(a->p0_2d, b->p1_2d) < tol && hlr_dist2(a->p1_2d, b->p0_2d) < tol);
        return fwd || rev;
    }
    if (a->kind == BREP_HLR_ARC || a->kind == BREP_HLR_ELLIPSE) {
        if (hlr_dist2(a->center_2d, b->center_2d) > tol) return false;
        if (fabs(a->rx - b->rx) > tol || fabs(a->ry - b->ry) > tol) return false;
        if (fabs(fabs(a->a1 - a->a0) - fabs(b->a1 - b->a0)) > 1e-5) return false;
        double ma[2], mb[2];
        hlr_raw_eval(a, 0.5, ma, NULL);
        hlr_raw_eval(b, 0.5, mb, NULL);
        if (hlr_dist2(ma, mb) > tol) return false;
        bool fwd = (hlr_dist2(a->p0_2d, b->p0_2d) < tol && hlr_dist2(a->p1_2d, b->p1_2d) < tol);
        bool rev = (hlr_dist2(a->p0_2d, b->p1_2d) < tol && hlr_dist2(a->p1_2d, b->p0_2d) < tol);
        return fwd || rev;
    }
    /* POLYLINE: check start, mid, end */
    double ma[2], mb[2];
    hlr_raw_eval(a, 0.5, ma, NULL);
    hlr_raw_eval(b, 0.5, mb, NULL);
    if (hlr_dist2(ma, mb) > tol) return false;
    bool fwd = (hlr_dist2(a->p0_2d, b->p0_2d) < tol && hlr_dist2(a->p1_2d, b->p1_2d) < tol);
    bool rev = (hlr_dist2(a->p0_2d, b->p1_2d) < tol && hlr_dist2(a->p1_2d, b->p0_2d) < tol);
    return fwd || rev;
}

static void hlr_dedup_curves(HlrRawList *l, double scale) {
    bool *drop = (bool *)hlr_xcalloc(l->n ? l->n : 1u, sizeof(bool));
    for (u32 i = 0; i < l->n; i++) {
        if (drop[i]) continue;
        for (u32 j = i + 1u; j < l->n; j++) {
            if (drop[j]) continue;
            if (hlr_curves_coincident_2d(&l->items[i], &l->items[j], scale)) {
                if (hlr_curve_priority(&l->items[j]) > hlr_curve_priority(&l->items[i])) {
                    drop[i] = true;
                    break;
                } else {
                    drop[j] = true;
                }
            }
        }
    }
    u32 w = 0u;
    for (u32 i = 0; i < l->n; i++) {
        if (drop[i]) {
            hlr_raw_curve_free(&l->items[i]);
        } else {
            if (w != i) l->items[w] = l->items[i];
            w++;
        }
    }
    l->n = w;
    free(drop);
}

/* ============================================================================
 * 5. Exact 2D Planar-Graph Arrangement & Green's-Theorem Projected Area
 * ============================================================================ */

/* Exact signed Green's theorem line integral 0.5 * int (x dy - y dx) along curve c
 * traversed forward (rev=false) or backward (rev=true). */
static double hlr_curve_green_area(const HlrRawCurve *c, bool rev) {
    double a = 0.0;
    if (c->kind == BREP_HLR_LINE) {
        a = 0.5 * (c->p0_2d[0] * c->p1_2d[1] - c->p0_2d[1] * c->p1_2d[0]);
    } else if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double cx = c->center_2d[0], cy = c->center_2d[1];
        a = 0.5 * (cx * (c->p1_2d[1] - c->p0_2d[1]) - cy * (c->p1_2d[0] - c->p0_2d[0]))
            + 0.5 * c->rx * c->ry * (c->a1 - c->a0);
    } else if (c->kind == BREP_HLR_POLYLINE && c->n_pts >= 2u) {
        for (u32 k = 0; k + 1u < c->n_pts; k++) {
            double x0 = c->pts_2d[2u * k], y0 = c->pts_2d[2u * k + 1u];
            double x1 = c->pts_2d[2u * (k + 1u)], y1 = c->pts_2d[2u * (k + 1u) + 1u];
            a += 0.5 * (x0 * y1 - y0 * x1);
        }
    }
    return rev ? -a : a;
}

/* Outgoing unit tangent (tx, ty) and signed curvature kappa at start of directed curve (rev=false -> t=0, rev=true -> t=1) */
static void hlr_curve_start_kinematics(const HlrRawCurve *c, bool rev,
                                       double *ang_out, double *kappa_out) {
    double tx = 1.0, ty = 0.0, kap = 0.0;
    if (c->kind == BREP_HLR_LINE) {
        tx = rev ? (c->p0_2d[0] - c->p1_2d[0]) : (c->p1_2d[0] - c->p0_2d[0]);
        ty = rev ? (c->p0_2d[1] - c->p1_2d[1]) : (c->p1_2d[1] - c->p0_2d[1]);
        kap = 0.0;
    } else if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double a = rev ? c->a1 : c->a0;
        double dir = ((c->a1 - c->a0) >= 0.0 ? 1.0 : -1.0) * (rev ? -1.0 : 1.0);
        double ux = c->major_dir[0], uy = c->major_dir[1];
        double vx = -uy, vy = ux;
        double sa = sin(a), ca = cos(a);
        double dxl = -c->rx * sa * dir, dyl = c->ry * ca * dir;
        tx = dxl * ux + dyl * vx;
        ty = dxl * uy + dyl * vy;
        double spd = hypot(dxl, dyl);
        if (spd > 1e-18) {
            kap = dir * (c->rx * c->ry) / (spd * spd * spd);
        }
    } else if (c->kind == BREP_HLR_POLYLINE && c->n_pts >= 2u) {
        if (!rev) {
            tx = c->pts_2d[2] - c->pts_2d[0];
            ty = c->pts_2d[3] - c->pts_2d[1];
        } else {
            u32 last = c->n_pts - 1u;
            tx = c->pts_2d[2u * (last - 1u)] - c->pts_2d[2u * last];
            ty = c->pts_2d[2u * (last - 1u) + 1u] - c->pts_2d[2u * last + 1u];
        }
        kap = 0.0;
    }
    *ang_out = atan2(ty, tx);
    *kappa_out = kap;
}

/* Check whether a 2D screen point q2d is covered by ANY face of the 3D shells along view_dir */
static bool hlr_screen_pt_hits_any_shell(const HlrShellCache *caches, u32 n_shells,
                                         const BrepHlrProj *proj, const double q2d[2],
                                         double back_depth) {
    /* Place ray origin strictly behind the entire scene along -view_dir (P1-3 offset-safe!) */
    double orig[3];
    for (int c = 0; c < 3; c++) {
        orig[c] = proj->origin[c] + q2d[0] * proj->axis_u[c]
                + q2d[1] * proj->axis_v[c] + back_depth * proj->view_dir[c];
    }
    for (u32 si = 0; si < n_shells; si++) {
        const HlrShellCache *sc = &caches[si];
        if (!hlr_ray_hits_box3(orig, proj->view_dir, sc->bmin, sc->bmax, 0.0)) continue;
        for (u32 fi = 0; fi < sc->n_faces; fi++) {
            const HlrFaceCache *fc = &sc->faces[fi];
            if (fc->surf_id >= sc->n_surfs) continue;
            if (!hlr_ray_hits_box3(orig, proj->view_dir, fc->bmin, fc->bmax, 0.0)) continue;
            const HlrSurfCache *sf = &sc->surfs[fc->surf_id];
            double hits[4];
            int nh = hlr_ray_surf_hits(sf, orig, proj->view_dir, hits);
            for (int h = 0; h < nh; h++) {
                if (hits[h] <= 0.0) continue;
                double p3[3] = {
                    orig[0] + hits[h] * proj->view_dir[0],
                    orig[1] + hits[h] * proj->view_dir[1],
                    orig[2] + hits[h] * proj->view_dir[2]
                };
                double uu = 0.0, vv = 0.0;
                if (hlr_surf_inv_uv(sf, p3, &uu, &vv) && hlr_uv_point_in_face(fc, uu, vv, 1e-8) >= 0) {
                    return true;
                }
            }
        }
    }
    return false;
}

typedef struct {
    u32    v_from;
    u32    v_to;
    u32    curve_idx;
    bool   rev;
    double out_ang;
    double out_kap;
    u32    twin;
    u32    next_he;
    bool   visited;
} HlrGraphHe;

typedef struct {
    u32     n_pts;
    double *pts;      /* sampled boundary polygon for 2D nesting tests */
    double  area;     /* > 0 for bounded face, < 0 for component outer loop */
    u32     comp_id;
    double  rep_pt[2];
    double  probe_base[2]; /* midpoint on a boundary edge for thin-wall adaptive halving */
    double  probe_nrm[2];  /* unit inward normal at probe_base */
    double  probe_span;    /* initial step scale */
    bool    have_rep;
    double  bmin[2], bmax[2];
} HlrFaceLoop2D;

static void hlr_sample_curve_poly(const HlrRawCurve *c, bool rev,
                                  double **pts, u32 *n, u32 *cap) {
    u32 nseg = (c->kind == BREP_HLR_LINE) ? 1u
             : ((c->kind == BREP_HLR_POLYLINE) ? (c->n_pts > 1u ? c->n_pts - 1u : 1u) : 16u);
    for (u32 s = 0; s < nseg; s++) {
        double t = (double)s / (double)nseg;
        if (rev) t = 1.0 - t;
        double q[2];
        hlr_raw_eval(c, t, q, NULL);
        if (*n == *cap) {
            u32 nc = (*cap) ? (*cap) * 2u : 32u;
            *pts = (double *)hlr_xrealloc(*pts, (size_t)nc * 2u * sizeof(double));
            *cap = nc;
        }
        (*pts)[2u * (*n) + 0u] = q[0];
        (*pts)[2u * (*n) + 1u] = q[1];
        (*n)++;
    }
}

static bool hlr_pt_in_poly2d(const double p[2], const double *poly, u32 n) {
    if (n < 3u) return false;
    bool inside = false;
    for (u32 i = 0, j = n - 1u; i < n; j = i++) {
        double xi = poly[2u * i], yi = poly[2u * i + 1u];
        double xj = poly[2u * j], yj = poly[2u * j + 1u];
        if (((yi > p[1]) != (yj > p[1])) &&
            (p[0] < (xj - xi) * (p[1] - yi) / (yj - yi) + xi)) {
            inside = !inside;
        }
    }
    return inside;
}

static double hlr_compute_projected_area(const HlrRawList *vis_list,
                                         const HlrShellCache *caches, u32 n_shells,
                                         const BrepHlrProj *proj, double scene_scale,
                                         double back_depth) {
    /* Collect visible curves */
    u32 *vidx = (u32 *)hlr_xcalloc(vis_list->n ? vis_list->n : 1u, sizeof(u32));
    u32 nv_crv = 0u;
    for (u32 i = 0; i < vis_list->n; i++) {
        if (vis_list->items[i].visible) vidx[nv_crv++] = i;
    }
    if (nv_crv == 0u) { free(vidx); return 0.0; }

    double v_tol = 1e-7 * fmax(1.0, scene_scale);
    u32 max_v = 2u * nv_crv + 4u;
    double *vx = (double *)hlr_xcalloc(max_v, sizeof(double));
    double *vy = (double *)hlr_xcalloc(max_v, sizeof(double));
    u32 n_verts = 0u;

    HlrGraphHe *hes = (HlrGraphHe *)hlr_xcalloc(2u * nv_crv + 2u, sizeof(HlrGraphHe));
    u32 n_hes = 0u;

    /* Store all bounded faces AND component outer loops for exact nested-hole subtraction! */
    u32 max_loops = nv_crv + 16u;
    HlrFaceLoop2D *bfaces = (HlrFaceLoop2D *)hlr_xcalloc(max_loops, sizeof(HlrFaceLoop2D));
    u32 n_bfaces = 0u;
    HlrFaceLoop2D *outers = (HlrFaceLoop2D *)hlr_xcalloc(max_loops, sizeof(HlrFaceLoop2D));
    u32 n_outers = 0u;
    u32 next_comp_id = 0u;

    for (u32 ci = 0; ci < nv_crv; ci++) {
        const HlrRawCurve *c = &vis_list->items[vidx[ci]];
        if (hlr_dist2(c->p0_2d, c->p1_2d) < v_tol) {
            /* Isolated closed self-loop (e.g. full circle / full ellipse) */
            double area = fabs(hlr_curve_green_area(c, false));
            if (area > 1e-12 && n_bfaces < max_loops && n_outers < max_loops) {
                bool flip = (hlr_curve_green_area(c, false) < 0.0);
                double *pts = NULL; u32 np = 0u, cap = 0u;
                hlr_sample_curve_poly(c, flip, &pts, &np, &cap);
                double q0[2], qm[2];
                hlr_raw_eval(c, 0.0, q0, NULL);
                hlr_raw_eval(c, 0.5, qm, NULL);
                double rep[2], pbase[2], pnrm[2] = { 0.0, 0.0 }, pspan = 0.0;
                if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
                    pbase[0] = q0[0]; pbase[1] = q0[1];
                    double dx = c->center_2d[0] - q0[0], dy = c->center_2d[1] - q0[1];
                    double dl = hypot(dx, dy);
                    if (dl > 1e-14) { pnrm[0] = dx / dl; pnrm[1] = dy / dl; pspan = 0.25 * dl; }
                    rep[0] = pbase[0] + 0.01 * pspan * pnrm[0];
                    rep[1] = pbase[1] + 0.01 * pspan * pnrm[1];
                } else {
                    pbase[0] = q0[0]; pbase[1] = q0[1];
                    rep[0] = 0.5 * (q0[0] + qm[0]);
                    rep[1] = 0.5 * (q0[1] + qm[1]);
                    double dx = rep[0] - q0[0], dy = rep[1] - q0[1], dl = hypot(dx, dy);
                    if (dl > 1e-14) { pnrm[0] = dx / dl; pnrm[1] = dy / dl; pspan = dl; }
                }
                u32 cid = next_comp_id++;
                HlrFaceLoop2D bf = {
                    np, pts, area, cid,
                    { rep[0], rep[1] }, { pbase[0], pbase[1] }, { pnrm[0], pnrm[1] }, pspan,
                    true, {1e300,1e300}, {-1e300,-1e300}
                };
                for (u32 k = 0; k < np; k++) {
                    if (pts[2u*k] < bf.bmin[0]) bf.bmin[0] = pts[2u*k];
                    if (pts[2u*k] > bf.bmax[0]) bf.bmax[0] = pts[2u*k];
                    if (pts[2u*k+1u] < bf.bmin[1]) bf.bmin[1] = pts[2u*k+1u];
                    if (pts[2u*k+1u] > bf.bmax[1]) bf.bmax[1] = pts[2u*k+1u];
                }
                bfaces[n_bfaces++] = bf;
                /* Matching outer boundary record (shares no pointer ownership: copy 1st pt only) */
                HlrFaceLoop2D out = bf;
                out.pts = NULL; out.n_pts = 0u;
                out.rep_pt[0] = pts[0]; out.rep_pt[1] = pts[1];
                outers[n_outers++] = out;
            }
            continue;
        }
        /* Find or insert endpoint vertices */
        u32 v0 = UINT32_MAX, v1 = UINT32_MAX;
        for (u32 k = 0; k < n_verts; k++) {
            if (hypot(vx[k] - c->p0_2d[0], vy[k] - c->p0_2d[1]) < v_tol) { v0 = k; break; }
        }
        if (v0 == UINT32_MAX) { v0 = n_verts++; vx[v0] = c->p0_2d[0]; vy[v0] = c->p0_2d[1]; }
        for (u32 k = 0; k < n_verts; k++) {
            if (hypot(vx[k] - c->p1_2d[0], vy[k] - c->p1_2d[1]) < v_tol) { v1 = k; break; }
        }
        if (v1 == UINT32_MAX) { v1 = n_verts++; vx[v1] = c->p1_2d[0]; vy[v1] = c->p1_2d[1]; }
        if (v0 == v1) continue;

        u32 h0 = n_hes++, h1 = n_hes++;
        hes[h0].v_from = v0; hes[h0].v_to = v1; hes[h0].curve_idx = vidx[ci]; hes[h0].rev = false;
        hes[h0].twin = h1; hes[h0].next_he = UINT32_MAX; hes[h0].visited = false;
        hlr_curve_start_kinematics(c, false, &hes[h0].out_ang, &hes[h0].out_kap);

        hes[h1].v_from = v1; hes[h1].v_to = v0; hes[h1].curve_idx = vidx[ci]; hes[h1].rev = true;
        hes[h1].twin = h0; hes[h1].next_he = UINT32_MAX; hes[h1].visited = false;
        hlr_curve_start_kinematics(c, true, &hes[h1].out_ang, &hes[h1].out_kap);
    }

    /* Compute connected components of vertices (BFS) so nested-hole inclusion knows component IDs */
    u32 *v_comp = (u32 *)hlr_xcalloc(n_verts ? n_verts : 1u, sizeof(u32));
    for (u32 v = 0; v < n_verts; v++) v_comp[v] = UINT32_MAX;

    u32 *deg = (u32 *)hlr_xcalloc(n_verts ? n_verts : 1u, sizeof(u32));
    for (u32 h = 0; h < n_hes; h++) deg[hes[h].v_from]++;
    u32 *off = (u32 *)hlr_xcalloc(n_verts + 1u, sizeof(u32));
    for (u32 v = 0; v < n_verts; v++) off[v + 1u] = off[v] + deg[v];
    u32 *adj = (u32 *)hlr_xcalloc(n_hes ? n_hes : 1u, sizeof(u32));
    u32 *cur = (u32 *)hlr_xcalloc(n_verts ? n_verts : 1u, sizeof(u32));
    for (u32 h = 0; h < n_hes; h++) {
        u32 v = hes[h].v_from;
        adj[off[v] + cur[v]++] = h;
    }

    u32 *bfs_q = (u32 *)hlr_xcalloc(n_verts ? n_verts : 1u, sizeof(u32));
    for (u32 v = 0; v < n_verts; v++) {
        if (v_comp[v] != UINT32_MAX) continue;
        u32 cid = next_comp_id++;
        u32 qh = 0u, qt = 0u;
        v_comp[v] = cid;
        bfs_q[qt++] = v;
        while (qh < qt) {
            u32 u = bfs_q[qh++];
            for (u32 ei = off[u]; ei < off[u + 1u]; ei++) {
                u32 w = hes[adj[ei]].v_to;
                if (v_comp[w] == UINT32_MAX) { v_comp[w] = cid; bfs_q[qt++] = w; }
            }
        }
    }
    free(bfs_q);

    for (u32 v = 0; v < n_verts; v++) {
        u32 s = off[v], e = off[v + 1u];
        for (u32 i = s + 1u; i < e; i++) {
            u32 key = adj[i];
            double ka = hes[key].out_ang, kk = hes[key].out_kap;
            u32 j = i;
            while (j > s) {
                u32 prev = adj[j - 1u];
                double pa = hes[prev].out_ang, pk = hes[prev].out_kap;
                bool less = (ka < pa - 1e-7) || (fabs(ka - pa) <= 1e-7 && kk < pk);
                if (!less) break;
                adj[j] = prev;
                j--;
            }
            adj[j] = key;
        }
        u32 d = e - s;
        for (u32 k = 0; k < d; k++) {
            u32 hk = adj[s + k];
            u32 h_prev = adj[s + ((k + d - 1u) % d)];
            hes[hes[hk].twin].next_he = h_prev;
        }
    }

    /* Walk all faces of the planar graph */
    for (u32 h = 0; h < n_hes; h++) {
        if (hes[h].visited || hes[h].next_he == UINT32_MAX) continue;
        double f_area = 0.0;
        u32 steps = 0u, w = h;
        double rep_pt[2] = { 0.0, 0.0 }, pbase[2] = { 0.0, 0.0 }, pnrm[2] = { 0.0, 0.0 };
        double pspan = 0.0;
        bool have_rep = false;
        double *pts = NULL; u32 np = 0u, cap = 0u;
        u32 cid = v_comp[hes[h].v_from];
        while (!hes[w].visited && steps <= n_hes) {
            hes[w].visited = true;
            const HlrRawCurve *c = &vis_list->items[hes[w].curve_idx];
            f_area += hlr_curve_green_area(c, hes[w].rev);
            hlr_sample_curve_poly(c, hes[w].rev, &pts, &np, &cap);
            if (!have_rep) {
                double qm[2], qm2[2];
                hlr_raw_eval(c, 0.5, qm, NULL);
                hlr_raw_eval(c, hes[w].rev ? 0.49 : 0.51, qm2, NULL);
                double tx = qm2[0] - qm[0], ty = qm2[1] - qm[1];
                double tl = hypot(tx, ty);
                if (tl > 1e-14) {
                    double nx = -ty / tl, ny = tx / tl;
                    double eps = 1e-3 * fmax(hlr_dist2(c->p0_2d, c->p1_2d), 1e-4 * scene_scale);
                    pbase[0] = qm[0]; pbase[1] = qm[1];
                    pnrm[0] = nx; pnrm[1] = ny;
                    pspan = fmax(0.05 * hlr_dist2(c->p0_2d, c->p1_2d), 1e-3 * scene_scale);
                    rep_pt[0] = qm[0] + eps * nx;
                    rep_pt[1] = qm[1] + eps * ny;
                    have_rep = true;
                }
            }
            w = hes[w].next_he;
            steps++;
            if (w == h) break;
        }
        if (w == h && fabs(f_area) > 1e-11 && np >= 3u) {
            HlrFaceLoop2D rec = {
                np, pts, fabs(f_area), cid,
                { rep_pt[0], rep_pt[1] }, { pbase[0], pbase[1] }, { pnrm[0], pnrm[1] }, pspan,
                have_rep, {1e300,1e300}, {-1e300,-1e300}
            };
            for (u32 k = 0; k < np; k++) {
                if (pts[2u*k] < rec.bmin[0]) rec.bmin[0] = pts[2u*k];
                if (pts[2u*k] > rec.bmax[0]) rec.bmax[0] = pts[2u*k];
                if (pts[2u*k+1u] < rec.bmin[1]) rec.bmin[1] = pts[2u*k+1u];
                if (pts[2u*k+1u] > rec.bmax[1]) rec.bmax[1] = pts[2u*k+1u];
            }
            if (f_area > 0.0) {
                if (n_bfaces == max_loops) {
                    max_loops *= 2u;
                    bfaces = (HlrFaceLoop2D *)hlr_xrealloc(bfaces, (size_t)max_loops * sizeof(HlrFaceLoop2D));
                    outers = (HlrFaceLoop2D *)hlr_xrealloc(outers, (size_t)max_loops * sizeof(HlrFaceLoop2D));
                }
                bfaces[n_bfaces++] = rec;
            } else {
                /* Unbounded outer boundary of component cid! Use a vertex on it as containment probe */
                rec.rep_pt[0] = pts[0]; rec.rep_pt[1] = pts[1];
                free(pts);
                rec.pts = NULL; rec.n_pts = 0u;
                if (n_outers == max_loops) {
                    max_loops *= 2u;
                    bfaces = (HlrFaceLoop2D *)hlr_xrealloc(bfaces, (size_t)max_loops * sizeof(HlrFaceLoop2D));
                    outers = (HlrFaceLoop2D *)hlr_xrealloc(outers, (size_t)max_loops * sizeof(HlrFaceLoop2D));
                }
                outers[n_outers++] = rec;
            }
        } else {
            free(pts);
        }
    }

    /* Exact nested-component hole subtraction:
     * Each disconnected component outer boundary O_j has a unique SMALLEST enclosing bounded
     * face f_parent (from a different component)! Subtract O_j.area from f_parent.area! */
    double *net_area = (double *)hlr_xcalloc(n_bfaces ? n_bfaces : 1u, sizeof(double));
    for (u32 i = 0; i < n_bfaces; i++) net_area[i] = bfaces[i].area;

    for (u32 j = 0; j < n_outers; j++) {
        u32 best_parent = UINT32_MAX;
        double best_area = 1e300;
        for (u32 i = 0; i < n_bfaces; i++) {
            if (bfaces[i].comp_id == outers[j].comp_id) continue;
            if (bfaces[i].area <= outers[j].area + 1e-9) continue;
            if (outers[j].rep_pt[0] < bfaces[i].bmin[0] - 1e-6 || outers[j].rep_pt[0] > bfaces[i].bmax[0] + 1e-6 ||
                outers[j].rep_pt[1] < bfaces[i].bmin[1] - 1e-6 || outers[j].rep_pt[1] > bfaces[i].bmax[1] + 1e-6) {
                continue;
            }
            if (hlr_pt_in_poly2d(outers[j].rep_pt, bfaces[i].pts, bfaces[i].n_pts)) {
                if (bfaces[i].area < best_area) {
                    best_area = bfaces[i].area;
                    best_parent = i;
                }
            }
        }
        if (best_parent != UINT32_MAX) {
            net_area[best_parent] -= outers[j].area;
        }
    }

    /* Sum exact net_area of all solid-covered minimal bounded faces!
     * P2-1 thin-wall fix: adaptively halve inward probe offset eps until rep_pt lies
     * strictly inside bfaces[i] AND strictly outside every nested child bounded face! */
    double total_area = 0.0;
    for (u32 i = 0; i < n_bfaces; i++) {
        if (net_area[i] <= 1e-11) continue;
        double probe[2] = { bfaces[i].rep_pt[0], bfaces[i].rep_pt[1] };
        if (bfaces[i].have_rep && bfaces[i].probe_span > 1e-14) {
            double eps = bfaces[i].probe_span;
            for (int it = 0; it < 44; it++) {
                double cand[2] = {
                    bfaces[i].probe_base[0] + eps * bfaces[i].probe_nrm[0],
                    bfaces[i].probe_base[1] + eps * bfaces[i].probe_nrm[1]
                };
                bool in_self = hlr_pt_in_poly2d(cand, bfaces[i].pts, bfaces[i].n_pts);
                bool in_child = false;
                if (in_self) {
                    for (u32 c = 0; c < n_bfaces; c++) {
                        if (c == i || bfaces[c].comp_id == bfaces[i].comp_id) continue;
                        if (bfaces[c].area >= bfaces[i].area) continue;
                        if (cand[0] < bfaces[c].bmin[0] - 1e-9 || cand[0] > bfaces[c].bmax[0] + 1e-9 ||
                            cand[1] < bfaces[c].bmin[1] - 1e-9 || cand[1] > bfaces[c].bmax[1] + 1e-9) {
                            continue;
                        }
                        if (hlr_pt_in_poly2d(cand, bfaces[c].pts, bfaces[c].n_pts)) { in_child = true; break; }
                    }
                }
                if (in_self && !in_child) {
                    probe[0] = cand[0]; probe[1] = cand[1];
                    break;
                }
                eps *= 0.5;
            }
        }
        bool covered = true;
        if (caches && bfaces[i].have_rep) {
            covered = hlr_screen_pt_hits_any_shell(caches, n_shells, proj, probe, back_depth);
        }
        if (covered) total_area += net_area[i];
    }

    for (u32 i = 0; i < n_bfaces; i++) free(bfaces[i].pts);
    free(net_area); free(bfaces); free(outers);
    free(v_comp); free(adj); free(cur); free(off); free(deg);
    free(hes); free(vx); free(vy); free(vidx);
    return fmax(0.0, total_area);
}

/* ============================================================================
 * 6. Public Lifecycle, Main HLR Pipeline, Evaluation & SVG Export
 * ============================================================================ */

void brep_hlr_result_init(BrepHlrResult *res) {
    if (!res) return;
    memset(res, 0, sizeof(*res));
    res->bbox_min[0] = res->bbox_min[1] = 0.0;
    res->bbox_max[0] = res->bbox_max[1] = 0.0;
}

void brep_hlr_result_free(BrepHlrResult *res) {
    if (!res) return;
    for (u32 i = 0; i < res->n_curves; i++) {
        free(res->curves[i].pts_2d);
        free(res->curves[i].pts_3d);
    }
    free(res->curves);
    memset(res, 0, sizeof(*res));
}

void brep_hlr_curve_eval_2d(const BrepHlrCurve2D *c, double t, double out_2d[2]) {
    if (!c || !out_2d) return;
    if (c->kind == BREP_HLR_LINE) {
        out_2d[0] = c->p0[0] + t * (c->p1[0] - c->p0[0]);
        out_2d[1] = c->p0[1] + t * (c->p1[1] - c->p0[1]);
        return;
    }
    if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double a = c->a0 + t * (c->a1 - c->a0);
        double ux = c->major_dir[0], uy = c->major_dir[1];
        double vx = -uy, vy = ux;
        out_2d[0] = c->center[0] + c->rx * cos(a) * ux + c->ry * sin(a) * vx;
        out_2d[1] = c->center[1] + c->rx * cos(a) * uy + c->ry * sin(a) * vy;
        return;
    }
    if (c->n_pts >= 2u && c->pts_2d) {
        double ft = fmax(0.0, fmin(1.0, t)) * (double)(c->n_pts - 1u);
        u32 idx = (u32)ft;
        if (idx + 1u >= c->n_pts) {
            out_2d[0] = c->pts_2d[2u * (c->n_pts - 1u)];
            out_2d[1] = c->pts_2d[2u * (c->n_pts - 1u) + 1u];
            return;
        }
        double f = ft - (double)idx;
        out_2d[0] = c->pts_2d[2u * idx] + f * (c->pts_2d[2u * (idx + 1u)] - c->pts_2d[2u * idx]);
        out_2d[1] = c->pts_2d[2u * idx + 1u] + f * (c->pts_2d[2u * (idx + 1u) + 1u] - c->pts_2d[2u * idx + 1u]);
        return;
    }
    out_2d[0] = c->p0[0]; out_2d[1] = c->p0[1];
}

double brep_hlr_projected_area(const BrepHlrResult *res) {
    return res ? res->projected_area : 0.0;
}

u64 brep_hlr_project_shell(const BrepShell *sh,
                           const BrepHlrProj *proj,
                           BrepHlrResult *out) {
    if (!sh) return BREP_ERR_DEGENERATE;
    const BrepShell *arr[1] = { sh };
    return brep_hlr_project_shells(arr, 1u, proj, out);
}

u64 brep_hlr_project_shells(const BrepShell *const *shells,
                            u32 n_shells,
                            const BrepHlrProj *proj_in,
                            BrepHlrResult *out) {
    if (!shells || n_shells == 0u || !proj_in || !out) return BREP_ERR_DEGENERATE;
    if (!hlr_vec3_finite(proj_in->origin) || !hlr_vec3_finite(proj_in->axis_u) ||
        !hlr_vec3_finite(proj_in->axis_v) || !hlr_vec3_finite(proj_in->view_dir) ||
        !(hlr_norm3(proj_in->view_dir) > 1e-12) ||
        !(hlr_norm3(proj_in->axis_u) > 1e-12) ||
        !(hlr_norm3(proj_in->axis_v) > 1e-12)) {
        return BREP_ERR_DEGENERATE;
    }
    brep_hlr_result_init(out);

    BrepHlrProj proj = *proj_in;
    if (!isfinite(proj.crease_cos_tol) || proj.crease_cos_tol <= 0.0 || proj.crease_cos_tol >= 1.0) {
        proj.crease_cos_tol = 0.9995;
    }
    if (proj.curve_subdivs < 8u) proj.curve_subdivs = 48u;
    if (proj.curve_subdivs > 250u) proj.curve_subdivs = 250u;

    /* 1. Build double-precision surface + face UV caches, scene scale, & exact min depth (P1-3) */
    HlrShellCache *caches = (HlrShellCache *)hlr_xcalloc(n_shells, sizeof(HlrShellCache));
    double g_min[3] = {  1e300,  1e300,  1e300 };
    double g_max[3] = { -1e300, -1e300, -1e300 };
    double min_depth = 1e300;
    for (u32 si = 0; si < n_shells; si++) {
        if (!shells[si]) continue;
        hlr_build_shell_cache(shells[si], &caches[si]);
        for (int c = 0; c < 3; c++) {
            if (caches[si].bmin[c] < g_min[c]) g_min[c] = caches[si].bmin[c];
            if (caches[si].bmax[c] > g_max[c]) g_max[c] = caches[si].bmax[c];
        }
        for (int mask = 0; mask < 8; mask++) {
            double corner[3] = {
                (mask & 1) ? caches[si].bmax[0] : caches[si].bmin[0],
                (mask & 2) ? caches[si].bmax[1] : caches[si].bmin[1],
                (mask & 4) ? caches[si].bmax[2] : caches[si].bmin[2]
            };
            double rel[3] = {
                corner[0] - proj.origin[0],
                corner[1] - proj.origin[1],
                corner[2] - proj.origin[2]
            };
            double dep = hlr_dot3(rel, proj.view_dir);
            if (dep < min_depth) min_depth = dep;
        }
    }
    double scene_scale = 1.0;
    if (g_max[0] >= g_min[0]) {
        double dx = g_max[0] - g_min[0], dy = g_max[1] - g_min[1], dz = g_max[2] - g_min[2];
        scene_scale = fmax(1.0, sqrt(dx * dx + dy * dy + dz * dz));
    }
    double back_depth = (min_depth < 1e200) ? (min_depth - scene_scale - 1.0) : (-10.0 * scene_scale - 100.0);

    /* 2. Extract analytical B-Rep edges + exact analytical silhouettes */
    HlrRawList raw;
    hlr_raw_list_init(&raw);
    for (u32 si = 0; si < n_shells; si++) {
        if (!shells[si] || caches[si].n_faces == 0u) continue;
        hlr_extract_brep_edges(&caches[si], si, &proj, &raw);
        hlr_extract_silhouettes(&caches[si], si, &proj, &raw);
    }

    /* 3. Pre-merge contiguous quadrant/octant circle arcs & dedup identical 3D curves ONLY!
     *    (NEVER dedup in 2D before visibility — front vs back edges share 2D projection!) */
    hlr_premerge_same_circle_arcs(&raw);
    hlr_dedup_curves_3d(&raw, scene_scale);

    /* 4. Compute exact 2D curve-curve intersections & analytical self-visibility splits */
    HlrSplitList *splits = (HlrSplitList *)hlr_xcalloc(raw.n ? raw.n : 1u, sizeof(HlrSplitList));
    for (u32 i = 0; i < raw.n; i++) {
        const HlrRawCurve *c = &raw.items[i];
        /* For curved ellipses/arcs, always add exact analytical fold angles a = 0, pi
         * (guarantees machine-precision tangency splits on cylinders & hemispheres!) */
        if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
            double t0 = 0.0, t1 = 0.0;
            if (hlr_ellipse_angle_to_t(c, 0.0, &t0)) hlr_splits_push(&splits[i], t0);
            if (hlr_ellipse_angle_to_t(c, BREP_HLR_PI, &t1)) hlr_splits_push(&splits[i], t1);
        }
        for (u32 j = i + 1u; j < raw.n; j++) {
            hlr_intersect_pair(&raw.items[i], &raw.items[j], &splits[i], &splits[j]);
        }
    }

    /* 5. Single-pass split, 3D visibility classification, merged output & split area list (P2-2) */
    HlrRawList final_list, area_list;
    hlr_raw_list_init(&final_list);
    hlr_raw_list_init(&area_list);
    u32 total_splits = 0u;
    for (u32 i = 0; i < raw.n; i++) {
        HlrSplitList *sl = &splits[i];
        u32 nt = sl->n + 2u;
        double *ts = (double *)hlr_xcalloc(nt, sizeof(double));
        ts[0] = 0.0;
        for (u32 k = 0; k < sl->n; k++) ts[k + 1u] = sl->ts[k];
        ts[sl->n + 1u] = 1.0;
        for (u32 a = 0; a < nt; a++)
            for (u32 b = a + 1u; b < nt; b++)
                if (ts[b] < ts[a]) { double tmp = ts[a]; ts[a] = ts[b]; ts[b] = tmp; }
        u32 nu = 0u;
        for (u32 a = 0; a < nt; a++) {
            if (nu == 0u || ts[a] - ts[nu - 1u] > 1e-10) ts[nu++] = ts[a];
        }
        if (nu < 2u) { free(ts); free(sl->ts); continue; }
        if (nu > 2u) total_splits += (nu - 2u);

        bool *seg_vis = (bool *)hlr_xcalloc(nu - 1u, sizeof(bool));
        for (u32 k = 0; k + 1u < nu; k++) {
            seg_vis[k] = hlr_subseg_is_visible(caches, n_shells, &raw.items[i],
                                               ts[k], ts[k + 1u], proj.view_dir, scene_scale);
            if (seg_vis[k]) {
                hlr_emit_subcurve(&area_list, &raw.items[i], ts[k], ts[k + 1u], true);
            }
        }

        /* Merge contiguous sub-intervals with identical visibility for clean output */
        u32 k = 0u;
        while (k + 1u < nu) {
            u32 run_end = k + 1u;
            while (run_end + 1u < nu && seg_vis[run_end] == seg_vis[k]) {
                run_end++;
            }
            hlr_emit_subcurve(&final_list, &raw.items[i], ts[k], ts[run_end], seg_vis[k]);
            k = run_end;
        }
        free(seg_vis);
        free(ts);
        free(sl->ts);
    }
    free(splits);

    hlr_dedup_curves(&final_list, scene_scale);
    hlr_dedup_curves(&area_list, scene_scale);
    double proj_area = hlr_compute_projected_area(&area_list, caches, n_shells, &proj, scene_scale, back_depth);
    hlr_raw_list_free(&area_list);

    /* 6. Copy into public BrepHlrResult */
    out->projected_area = proj_area;
    out->n_splits = total_splits;
    out->cap_curves = final_list.n ? final_list.n : 1u;
    out->curves = (BrepHlrCurve2D *)hlr_xcalloc(out->cap_curves, sizeof(BrepHlrCurve2D));
    bool have_bb = false;
    for (u32 i = 0; i < final_list.n; i++) {
        const HlrRawCurve *src = &final_list.items[i];
        if (!src->visible && !proj.include_hidden) continue;
        BrepHlrCurve2D *dst = &out->curves[out->n_curves++];
        memset(dst, 0, sizeof(*dst));
        dst->kind = src->kind;
        dst->edge_class = src->edge_class;
        dst->visible = src->visible;
        memcpy(dst->p0, src->p0_2d, 2u * sizeof(double));
        memcpy(dst->p1, src->p1_2d, 2u * sizeof(double));
        memcpy(dst->center, src->center_2d, 2u * sizeof(double));
        memcpy(dst->major_dir, src->major_dir, 2u * sizeof(double));
        dst->rx = src->rx;
        dst->ry = src->ry;
        dst->a0 = src->a0;
        dst->a1 = src->a1;
        dst->shell_idx = src->shell_idx;
        dst->face_a = src->face_a;
        dst->face_b = src->face_b;
        dst->geom_curve_id = src->geom_curve_id;
        if (src->kind == BREP_HLR_POLYLINE && src->n_pts >= 2u) {
            dst->n_pts = src->n_pts;
            dst->pts_2d = (double *)hlr_xcalloc((size_t)src->n_pts * 2u, sizeof(double));
            dst->pts_3d = (double *)hlr_xcalloc((size_t)src->n_pts * 3u, sizeof(double));
            memcpy(dst->pts_2d, src->pts_2d, (size_t)src->n_pts * 2u * sizeof(double));
            memcpy(dst->pts_3d, src->pts_3d, (size_t)src->n_pts * 3u * sizeof(double));
        }

        if (dst->visible) out->n_visible++; else out->n_hidden++;
        if (dst->edge_class == BREP_HLR_EDGE_OUTLINE) out->n_outlines++;
        else if (dst->edge_class == BREP_HLR_EDGE_SHARP) out->n_sharp_edges++;
        else out->n_smooth_edges++;

        if (!have_bb) {
            out->bbox_min[0] = src->bmin[0]; out->bbox_min[1] = src->bmin[1];
            out->bbox_max[0] = src->bmax[0]; out->bbox_max[1] = src->bmax[1];
            have_bb = true;
        } else {
            if (src->bmin[0] < out->bbox_min[0]) out->bbox_min[0] = src->bmin[0];
            if (src->bmin[1] < out->bbox_min[1]) out->bbox_min[1] = src->bmin[1];
            if (src->bmax[0] > out->bbox_max[0]) out->bbox_max[0] = src->bmax[0];
            if (src->bmax[1] > out->bbox_max[1]) out->bbox_max[1] = src->bmax[1];
        }
    }

    hlr_raw_list_free(&final_list);
    hlr_raw_list_free(&raw);
    for (u32 si = 0; si < n_shells; si++) hlr_free_shell_cache(&caches[si]);
    free(caches);
    return BREP_OK;
}

/* ============================================================================
 * 7. Clean Standalone 2D SVG Export (Exact <line>, <path A>, <polyline>)
 * ============================================================================ */

static void hlr_svg_emit_curve(FILE *fp, const BrepHlrCurve2D *c, double ymax_flip) {
    /* SVG Y points down -> map (x, y) -> (x, ymax_flip - y) */
    if (c->kind == BREP_HLR_LINE) {
        fprintf(fp, "    <line x1=\"%.6f\" y1=\"%.6f\" x2=\"%.6f\" y2=\"%.6f\" />\n",
                c->p0[0], ymax_flip - c->p0[1], c->p1[0], ymax_flip - c->p1[1]);
        return;
    }
    if (c->kind == BREP_HLR_ARC || c->kind == BREP_HLR_ELLIPSE) {
        double span = fabs(c->a1 - c->a0);
        double rot_deg = -atan2(c->major_dir[1], c->major_dir[0]) * (180.0 / BREP_HLR_PI);
        int sweep = (c->a1 >= c->a0) ? 0 : 1; /* Y-flip reverses CCW(1) -> 0 */
        if (span >= BREP_HLR_TWO_PI - 1e-6) {
            /* Split full closed circle/ellipse into two 180-deg SVG arcs */
            double pm[2];
            brep_hlr_curve_eval_2d(c, 0.5, pm);
            fprintf(fp, "    <path d=\"M %.6f %.6f A %.6f %.6f %.6f 0 %d %.6f %.6f A %.6f %.6f %.6f 0 %d %.6f %.6f\" />\n",
                    c->p0[0], ymax_flip - c->p0[1],
                    c->rx, c->ry, rot_deg, sweep, pm[0], ymax_flip - pm[1],
                    c->rx, c->ry, rot_deg, sweep, c->p0[0], ymax_flip - c->p0[1]);
        } else {
            int large_arc = (span > BREP_HLR_PI) ? 1 : 0;
            fprintf(fp, "    <path d=\"M %.6f %.6f A %.6f %.6f %.6f %d %d %.6f %.6f\" />\n",
                    c->p0[0], ymax_flip - c->p0[1],
                    c->rx, c->ry, rot_deg, large_arc, sweep,
                    c->p1[0], ymax_flip - c->p1[1]);
        }
        return;
    }
    if (c->kind == BREP_HLR_POLYLINE && c->n_pts >= 2u && c->pts_2d) {
        fprintf(fp, "    <polyline points=\"");
        for (u32 k = 0; k < c->n_pts; k++) {
            fprintf(fp, "%s%.6f,%.6f", (k > 0u) ? " " : "",
                    c->pts_2d[2u * k], ymax_flip - c->pts_2d[2u * k + 1u]);
        }
        fprintf(fp, "\" />\n");
    }
}

u64 brep_hlr_export_svg(const BrepHlrResult *res,
                        const char *path,
                        double stroke_width,
                        bool draw_hidden_dashed) {
    if (!res || !path) return BREP_ERR_DEGENERATE;
    FILE *fp = fopen(path, "w");
    if (!fp) return BREP_ERR_DEGENERATE;

    double w = res->bbox_max[0] - res->bbox_min[0];
    double h = res->bbox_max[1] - res->bbox_min[1];
    double pad = 0.08 * fmax(1.0, fmax(w, h));
    double sw = (stroke_width > 0.0) ? stroke_width : (0.004 * fmax(1.0, fmax(w, h)));
    double vx = res->bbox_min[0] - pad;
    double vy = -pad;
    double vw = w + 2.0 * pad;
    double vh = h + 2.0 * pad;
    double ymax_flip = res->bbox_max[1];

    fprintf(fp, "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    fprintf(fp, "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"%.6f %.6f %.6f %.6f\">\n",
            vx, vy, vw, vh);
    if (draw_hidden_dashed) {
        fprintf(fp, "  <g id=\"hidden\" fill=\"none\" stroke=\"#888888\" stroke-width=\"%.6f\" "
                    "stroke-dasharray=\"%.6f,%.6f\" stroke-linecap=\"round\">\n",
                0.7 * sw, 3.0 * sw, 2.0 * sw);
        for (u32 i = 0; i < res->n_curves; i++) {
            if (!res->curves[i].visible) hlr_svg_emit_curve(fp, &res->curves[i], ymax_flip);
        }
        fprintf(fp, "  </g>\n");
    }
    fprintf(fp, "  <g id=\"visible\" fill=\"none\" stroke=\"#000000\" stroke-width=\"%.6f\" "
                "stroke-linecap=\"round\">\n", sw);
    for (u32 i = 0; i < res->n_curves; i++) {
        if (res->curves[i].visible) hlr_svg_emit_curve(fp, &res->curves[i], ymax_flip);
    }
    fprintf(fp, "  </g>\n");
    fprintf(fp, "</svg>\n");
    bool io_err = (ferror(fp) != 0);
    if (fclose(fp) != 0) io_err = true;
    return io_err ? BREP_ERR_DEGENERATE : BREP_OK;
}
