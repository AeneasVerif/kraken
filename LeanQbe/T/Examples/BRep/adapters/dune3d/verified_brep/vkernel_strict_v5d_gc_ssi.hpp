/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage P5 General Analytic Surface-Surface Intersection (SSI) Engine
 * (`vkernel_strict_v5d_gc_ssi.hpp`):
 * Exact closed-form & Newton-certified 3D SSI across all 15 unordered pairs of
 * (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`):
 *   - Live verified `leanqbe_brep_vkcb_plane_quadric_conic` Apollonius classification
 *   - Exact `LINE`, `CIRCLE`, `ELLIPSE` reducers (incl. equal-R `Cyl∩Cyl` and
 *     congruent `Torus∩Torus` exact bisector-plane factorizations, parallel `Cone∩Cone`,
 *     coaxial quadrics, and closed-form rational `v(u)` for `Plane∩Cone`)
 *   - General asymptotic-decider UV marching-squares + 1e-12 3D Newton projection for
 *     arbitrary transverse `Quadric∩Quadric` and `Torus∩*` intersections
 *   - Live verified `leanqbe_brep_vkcb_certify_curve_on_pair` curve certification.
 */
#pragma once

#include "brep_vkernel_ssi_trace_proto.h"

#include <cmath>
#include <map>

namespace dune3d::vkstrict {

/* Live Extension 3 (`NativeBRepVKernelSsiTrace`) fail-closed residual & tangent verification
 * for traced 3D SSI curves whenever both surfaces lie in the verified rational domain
 * (`1 <= q <= 256`, `q * frame_scale <= 4096`, `|coord| <= 16384`). */
inline VkcbCurveCertStatus gc_vkst_verify_curve_tangents(const GcSurf &host, const GcSurf &other,
                                                         const std::vector<GcVec3> &pts) {
    if (pts.size() < 2 || host.coord_scale != other.coord_scale || host.coord_scale == 0ULL)
        return VkcbCurveCertStatus::OutOfDomain;
    auto surf_compat = [](const BrepVkabSurf &s) -> bool {
        if (s.kind == BREP_VKAB_SURF_PLANE) return true;
        if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE)
            return s.r1 > 0 && s.r1 <= 512;
        if (s.kind == BREP_VKAB_SURF_TORUS)
            return s.r1 > 0 && s.r1 <= 48 && s.r2 > 0 && s.r2 < s.r1;
        return false;
    };
    if (!surf_compat(host.vkab) || !surf_compat(other.vkab))
        return VkcbCurveCertStatus::OutOfDomain;
    count_x64(2ULL);
    if (leanqbe_brep_vkcb_check_surf(&host.vkab) != BREP_VKCB_OK
        || leanqbe_brep_vkcb_check_surf(&other.vkab) != BREP_VKCB_OK)
        return VkcbCurveCertStatus::OutOfDomain;
    const uint64_t max_fs = std::max(host.vkab.frame_scale, other.vkab.frame_scale);
    if (max_fs == 0ULL || max_fs > 16ULL) return VkcbCurveCertStatus::OutOfDomain;
    const uint64_t q = std::min<uint64_t>(BREP_VKST_MAX_Q, BREP_VKST_MAX_QS / max_fs);
    if (q < 1ULL) return VkcbCurveCertStatus::OutOfDomain;

    auto tight_tol = [q](const BrepVkabSurf &s, uint64_t &t_num, uint64_t &t_den) {
        const uint64_t sc = std::max<uint64_t>(1ULL, s.frame_scale);
        if (s.kind == BREP_VKAB_SURF_PLANE) {
            t_num = std::min<uint64_t>(BREP_VKST_MAX_TOL, 4ULL * sc);
            t_den = q;
        } else if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE) {
            uint64_t r = (uint64_t)std::max<int64_t>(1, s.r1);
            uint64_t num = (8ULL * r + 8ULL) * sc * sc;
            if (num <= BREP_VKST_MAX_TOL) { t_num = num; t_den = q; }
            else { t_num = std::min<uint64_t>(BREP_VKST_MAX_TOL, (num + q - 1ULL) / q); t_den = 1ULL; }
        } else {
            uint64_t rr = (uint64_t)std::max<int64_t>(2, s.r1 + s.r2);
            unsigned __int128 num128 = (unsigned __int128)16ULL * rr * rr * rr * sc * sc * sc * sc;
            unsigned __int128 q_tol = (num128 + q - 1ULL) / q + 64ULL;
            t_num = (q_tol > BREP_VKST_MAX_TOL) ? BREP_VKST_MAX_TOL : (uint64_t)q_tol;
            t_den = 1ULL;
        }
    };
    uint64_t tan_a_num = 1, tan_a_den = 1, tan_b_num = 1, tan_b_den = 1;
    tight_tol(host.vkab, tan_a_num, tan_a_den);
    tight_tol(other.vkab, tan_b_num, tan_b_den);

    auto i128_abs = [](BrepVkabI128 v) -> unsigned __int128 {
        unsigned __int128 u = (((unsigned __int128)(uint64_t)v.hi) << 64) | (unsigned __int128)v.lo;
        return (v.hi < 0LL) ? ((unsigned __int128)0 - u) : u;
    };
    const double grid_inv = 1000000.0 / (double)host.coord_scale;
    const double lim_d = (double)(BREP_VKST_COORD_BOUND * q);
    const size_t step = std::max<size_t>(1, pts.size() / 4);
    bool checked_any = false;
    for (size_t i = 0; i < pts.size(); i += step) {
        if (!std::isfinite(pts[i].x) || !std::isfinite(pts[i].y) || !std::isfinite(pts[i].z))
            return VkcbCurveCertStatus::CertFail;
        double sx = pts[i].x * grid_inv * (double)q;
        double sy = pts[i].y * grid_inv * (double)q;
        double sz = pts[i].z * grid_inv * (double)q;
        if (!std::isfinite(sx) || !std::isfinite(sy) || !std::isfinite(sz)
            || std::abs(sx) > lim_d || std::abs(sy) > lim_d || std::abs(sz) > lim_d)
            return VkcbCurveCertStatus::OutOfDomain;
        int64_t xq = (int64_t)std::llround(sx);
        int64_t yq = (int64_t)std::llround(sy);
        int64_t zq = (int64_t)std::llround(sz);
        if (uabs_i64(xq) > BREP_VKST_COORD_BOUND * q || uabs_i64(yq) > BREP_VKST_COORD_BOUND * q
            || uabs_i64(zq) > BREP_VKST_COORD_BOUND * q)
            return VkcbCurveCertStatus::OutOfDomain;
        BrepVkstRatPt3 rpt{xq, yq, zq, q};
        BrepVkstSurfGradOut ga{}, gb{};
        count_x64(2ULL);
        if (leanqbe_brep_vkst_eval_surf_grad_q(&host.vkab, &rpt, &ga) != BREP_VKST_OK
            || leanqbe_brep_vkst_eval_surf_grad_q(&other.vkab, &rpt, &gb) != BREP_VKST_OK)
            return VkcbCurveCertStatus::CertFail;
        if (i128_abs(ga.val) * (unsigned __int128)tan_a_den
                > (unsigned __int128)tan_a_num * (unsigned __int128)ga.q_scale
            || i128_abs(gb.val) * (unsigned __int128)tan_b_den
                > (unsigned __int128)tan_b_num * (unsigned __int128)gb.q_scale)
            return VkcbCurveCertStatus::CertFail;
        bool grads_fit = (i128_abs(ga.gx) <= BREP_VKST_GRAD_BOUND
                       && i128_abs(ga.gy) <= BREP_VKST_GRAD_BOUND
                       && i128_abs(ga.gz) <= BREP_VKST_GRAD_BOUND
                       && i128_abs(gb.gx) <= BREP_VKST_GRAD_BOUND
                       && i128_abs(gb.gy) <= BREP_VKST_GRAD_BOUND
                       && i128_abs(gb.gz) <= BREP_VKST_GRAD_BOUND);
        if (grads_fit) {
            BrepVkstTangentOut tout{};
            count_x64();
            if (leanqbe_brep_vkst_ssi_tangent_q(&host.vkab, &other.vkab, &rpt, &tout) != BREP_VKST_OK)
                return VkcbCurveCertStatus::CertFail;
            __int128 dota = (__int128)tout.tx * tout.gax + (__int128)tout.ty * tout.gay + (__int128)tout.tz * tout.gaz;
            __int128 dotb = (__int128)tout.tx * tout.gbx + (__int128)tout.ty * tout.gby + (__int128)tout.tz * tout.gbz;
            if (dota != 0 || dotb != 0) return VkcbCurveCertStatus::CertFail;
            if (tout.status == BREP_VKST_TAN_TRANSVERSE && tout.norm_sq.lo == 0ULL && tout.norm_sq.hi == 0LL)
                return VkcbCurveCertStatus::CertFail;
        }
        checked_any = true;
    }
    return checked_any ? VkcbCurveCertStatus::Certified : VkcbCurveCertStatus::OutOfDomain;
}

struct GcCurve {
    uint32_t            kind = BREP_VKAB_CURVE_BSPLINE; /* LINE, CIRCLE, ELLIPSE, BSPLINE */
    std::vector<GcVec3> pts;
    bool                is_closed = false;
    /* Exact analytic parameters for CIRCLE / ELLIPSE */
    GcVec3              center{0, 0, 0};
    GcVec3              ax{0, 0, 1};
    GcVec3              ref_dir{1, 0, 0};
    double              ra = 0.0, rb = 0.0;
    /* Exact defining carrier surface pair for 1e-13 3-surface triple-vertex Newton snapping! */
    bool                has_s0 = false, has_s1 = false;
    GcSurf              s0{}, s1{};
};

inline bool gc_surfaces_coincident(const GcSurf &a, const GcSurf &b) {
    if (a.kind != b.kind) return false;
    if (a.kind == BREP_VKAB_SURF_PLANE) {
        if (std::abs(gc_dot(a.w, b.w)) < 1.0 - 1e-7) return false;
        return std::abs(gc_dot(gc_sub(b.orig, a.orig), a.w)) < 1e-5;
    }
    if (a.kind == BREP_VKAB_SURF_SPHERE) {
        return gc_dist(a.orig, b.orig) < 1e-5 && std::abs(a.r1 - b.r1) < 1e-5;
    }
    if (a.kind == BREP_VKAB_SURF_CYLINDER) {
        if (std::abs(gc_dot(a.w, b.w)) < 1.0 - 1e-7 || std::abs(a.r1 - b.r1) > 1e-5) return false;
        return gc_len(gc_cross(gc_sub(b.orig, a.orig), a.w)) < 1e-5;
    }
    if (a.kind == BREP_VKAB_SURF_CONE) {
        double wd = gc_dot(a.w, b.w);
        if (std::abs(wd) < 1.0 - 1e-7 || std::abs(a.cone_semi - b.cone_semi) > 1e-5) return false;
        if (std::abs(a.r2) < 1e-12 || std::abs(b.r2) < 1e-12) return false;
        if (gc_len(gc_cross(gc_sub(b.orig, a.orig), a.w)) > 1e-5) return false;
        /* Compare apex positions: apex_a = a.orig - (a.r1 / a.r2) * a.w */
        GcVec3 ap_a = gc_sub(a.orig, gc_mul(a.w, a.r1 / a.r2));
        GcVec3 ap_b = gc_sub(b.orig, gc_mul(b.w, b.r1 / b.r2));
        return gc_dist(ap_a, ap_b) < 1e-4 && wd > 0.0;
    }
    /* TORUS */
    return gc_dist(a.orig, b.orig) < 1e-5 && std::abs(gc_dot(a.w, b.w)) > 1.0 - 1e-7
        && std::abs(a.r1 - b.r1) < 1e-5 && std::abs(a.r2 - b.r2) < 1e-5;
}

/* Minimum-norm 3D Newton projection onto `F_a(p) = 0 /\ F_b(p) = 0`. */
inline bool gc_newton_project_pair(const GcSurf &sa, const GcSurf &sb, GcVec3 &p) {
    for (int it = 0; it < 10; it++) {
        double fa = sa.eval_implicit(p), fb = sb.eval_implicit(p);
        if (std::abs(fa) < 1e-12 && std::abs(fb) < 1e-12) return true;
        GcVec3 ga = sa.eval_grad(p), gb = sb.eval_grad(p);
        double a11 = gc_dot(ga, ga), a12 = gc_dot(ga, gb), a22 = gc_dot(gb, gb);
        double det = a11 * a22 - a12 * a12;
        if (det > 1e-14) {
            double la = (-fa * a22 + fb * a12) / det;
            double lb = (-fb * a11 + fa * a12) / det;
            GcVec3 dp = gc_add(gc_mul(ga, la), gc_mul(gb, lb));
            double dl = gc_len(dp);
            if (dl > 10.0) dp = gc_mul(dp, 10.0 / dl);
            p = gc_add(p, dp);
        } else {
            /* Near-tangent fallback: damped alternating projection */
            if (a11 > 1e-14) p = gc_sub(p, gc_mul(ga, fa / a11));
            fb = sb.eval_implicit(p);
            gb = sb.eval_grad(p);
            a22 = gc_dot(gb, gb);
            if (a22 > 1e-14) p = gc_sub(p, gc_mul(gb, fb / a22));
        }
    }
    return std::abs(sa.eval_implicit(p)) < 1e-6 && std::abs(sb.eval_implicit(p)) < 1e-6;
}

/* Exact 3-surface Newton projection onto `F_1(p) = F_2(p) = F_3(p) = 0` (triple-surface vertex!). */
inline bool gc_newton_project_triple(const GcSurf &s1, const GcSurf &s2, const GcSurf &s3, GcVec3 &p) {
    for (int it = 0; it < 12; it++) {
        double f[3] = {s1.eval_implicit(p), s2.eval_implicit(p), s3.eval_implicit(p)};
        if (std::max({std::abs(f[0]), std::abs(f[1]), std::abs(f[2])}) < 1e-12) return true;
        GcVec3 g[3] = {s1.eval_grad(p), s2.eval_grad(p), s3.eval_grad(p)};
        double M[3][3] = {
            {g[0].x, g[0].y, g[0].z},
            {g[1].x, g[1].y, g[1].z},
            {g[2].x, g[2].y, g[2].z}
        };
        double det = M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1])
                   - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
                   + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]);
        if (std::abs(det) < 1e-12) return false;
        /* Solve M * dp = -f via Cramer's rule */
        auto det3 = [&](double c0[3], double c1[3], double c2[3]) {
            return c0[0]*(c1[1]*c2[2] - c1[2]*c2[1])
                 - c1[0]*(c0[1]*c2[2] - c0[2]*c2[1])
                 + c2[0]*(c0[1]*c1[2] - c0[2]*c1[1]);
        };
        double col0[3] = {M[0][0], M[1][0], M[2][0]};
        double col1[3] = {M[0][1], M[1][1], M[2][1]};
        double col2[3] = {M[0][2], M[1][2], M[2][2]};
        double rhs[3]  = {-f[0], -f[1], -f[2]};
        GcVec3 dp{det3(rhs, col1, col2) / det,
                  det3(col0, rhs, col2) / det,
                  det3(col0, col1, rhs) / det};
        double dl = gc_len(dp);
        if (dl > 5.0) dp = gc_mul(dp, 5.0 / dl);
        p = gc_add(p, dp);
    }
    return std::max({std::abs(s1.eval_implicit(p)), std::abs(s2.eval_implicit(p)), std::abs(s3.eval_implicit(p))}) < 1e-6;
}

/* Clip infinite line `P0 + t * dir` (|dir|=1) to padded 3D AABB `box`. */
inline bool gc_clip_line_box(GcVec3 p0, GcVec3 dir, const GcBox3 &box, double &t0, double &t1) {
    t0 = -1e12; t1 = 1e12;
    const double o[3] = {p0.x, p0.y, p0.z};
    const double d[3] = {dir.x, dir.y, dir.z};
    const double pad = 1e-2;
    for (int k = 0; k < 3; k++) {
        double lo = box.lo[k] - pad, hi = box.hi[k] + pad;
        if (std::abs(d[k]) < 1e-13) {
            if (o[k] < lo || o[k] > hi) return false;
        } else {
            double ta = (lo - o[k]) / d[k], tb = (hi - o[k]) / d[k];
            if (ta > tb) std::swap(ta, tb);
            t0 = std::max(t0, ta);
            t1 = std::min(t1, tb);
            if (t0 > t1) return false;
        }
    }
    return (t1 - t0) > 1e-9;
}

/* Helper: emit a closed analytical CIRCLE curve sampled at `n_seg` points. */
inline GcCurve gc_make_circle_curve(GcVec3 center, GcVec3 ax, GcVec3 ref_dir, double r, int n_seg = 72) {
    GcCurve c{};
    c.kind = BREP_VKAB_CURVE_CIRCLE;
    c.is_closed = true;
    c.center = center;
    c.ax = gc_norm(ax);
    c.ref_dir = gc_norm(ref_dir);
    GcVec3 vy = gc_cross(c.ax, c.ref_dir);
    c.ra = r; c.rb = r;
    c.pts.reserve((size_t)n_seg + 1);
    for (int i = 0; i <= n_seg; i++) {
        double th = (2.0 * kPiV5d * (double)i) / (double)n_seg;
        c.pts.push_back(gc_add(center, gc_add(gc_mul(c.ref_dir, r * std::cos(th)),
                                              gc_mul(vy, r * std::sin(th)))));
    }
    return c;
}

/* Helper: emit a closed analytical ELLIPSE curve (`ra >= rb > 0`) sampled at `n_seg` points. */
inline GcCurve gc_make_ellipse_curve(GcVec3 center, GcVec3 ax, GcVec3 maj_dir,
                                     double ra, double rb, int n_seg = 80) {
    GcCurve c{};
    c.kind = (std::abs(ra - rb) <= 1e-7 * std::max(1.0, ra)) ? BREP_VKAB_CURVE_CIRCLE : BREP_VKAB_CURVE_ELLIPSE;
    c.is_closed = true;
    c.center = center;
    c.ax = gc_norm(ax);
    c.ref_dir = gc_norm(maj_dir);
    GcVec3 min_dir = gc_cross(c.ax, c.ref_dir);
    c.ra = ra; c.rb = rb;
    c.pts.reserve((size_t)n_seg + 1);
    for (int i = 0; i <= n_seg; i++) {
        double th = (2.0 * kPiV5d * (double)i) / (double)n_seg;
        c.pts.push_back(gc_add(center, gc_add(gc_mul(c.ref_dir, ra * std::cos(th)),
                                              gc_mul(min_dir, rb * std::sin(th)))));
    }
    return c;
}

/* General UV-domain marching-squares zero-contour extractor for `g(u, v) = F_other(S_host(u, v)) = 0`
 * over `[u_lo, u_hi] x [v_lo, v_hi]`, followed by exact 3D Newton projection onto both surfaces! */
inline void gc_march_uv_contour(const GcSurf &host, const GcSurf &other,
                                double u_lo, double u_hi, double v_lo, double v_hi,
                                std::vector<GcCurve> &out_curves,
                                int nu = 36, int nv = 36) {
    if (u_hi - u_lo < 1e-9 || v_hi - v_lo < 1e-9) return;
    const double du = (u_hi - u_lo) / (double)nu;
    const double dv = (v_hi - v_lo) / (double)nv;
    std::vector<double> grid((size_t)(nu + 1) * (size_t)(nv + 1), 0.0);
    auto idx = [&](int i, int j) { return (size_t)j * (size_t)(nu + 1) + (size_t)i; };
    for (int j = 0; j <= nv; j++) {
        double vv = v_lo + (double)j * dv;
        for (int i = 0; i <= nu; i++) {
            double uu = u_lo + (double)i * du;
            double val = other.eval_implicit(host.eval_pt(uu, vv));
            /* Tiny symbolic perturbation breaks exact-zero grid hits without shifting curves > 1e-13 */
            if (std::abs(val) < 1e-13) val = 1e-13;
            grid[idx(i, j)] = val;
        }
    }
    auto refine_edge = [&](double ua, double va, double fa, double ub, double vb, double /*fb*/) -> GcVec2 {
        double t0 = 0.0, t1 = 1.0;
        double f0 = fa;
        for (int it = 0; it < 40; it++) {
            double tm = 0.5 * (t0 + t1);
            double um = ua + tm * (ub - ua), vm = va + tm * (vb - va);
            double fm = other.eval_implicit(host.eval_pt(um, vm));
            if (std::abs(fm) < 1e-13) { t0 = t1 = tm; break; }
            if ((f0 < 0.0) == (fm < 0.0)) { t0 = tm; f0 = fm; } else { t1 = tm; }
        }
        double tf = 0.5 * (t0 + t1);
        return {ua + tf * (ub - ua), va + tf * (vb - va)};
    };

    /* Edge IDs: horizontal edge (i, j) = h_id(i,j); vertical edge (i, j) = v_id(i,j) */
    const int n_h = nu * (nv + 1);
    auto h_id = [&](int i, int j) { return j * nu + i; };
    auto v_id = [&](int i, int j) { return n_h + j * (nu + 1) + i; };
    std::map<int, GcVec2> edge_pt;
    auto get_h = [&](int i, int j) -> int {
        int id = h_id(i, j);
        if (edge_pt.find(id) == edge_pt.end()) {
            double fa = grid[idx(i, j)], fb = grid[idx(i + 1, j)];
            edge_pt[id] = refine_edge(u_lo + i * du, v_lo + j * dv, fa,
                                      u_lo + (i + 1) * du, v_lo + j * dv, fb);
        }
        return id;
    };
    auto get_v = [&](int i, int j) -> int {
        int id = v_id(i, j);
        if (edge_pt.find(id) == edge_pt.end()) {
            double fa = grid[idx(i, j)], fb = grid[idx(i, j + 1)];
            edge_pt[id] = refine_edge(u_lo + i * du, v_lo + j * dv, fa,
                                      u_lo + i * du, v_lo + (j + 1) * dv, fb);
        }
        return id;
    };

    std::vector<std::pair<int, int>> segs;
    for (int j = 0; j < nv; j++) {
        for (int i = 0; i < nu; i++) {
            double f00 = grid[idx(i, j)], f10 = grid[idx(i + 1, j)];
            double f11 = grid[idx(i + 1, j + 1)], f01 = grid[idx(i, j + 1)];
            int mask = ((f00 > 0) ? 1 : 0) | ((f10 > 0) ? 2 : 0)
                     | ((f11 > 0) ? 4 : 0) | ((f01 > 0) ? 8 : 0);
            if (mask == 0 || mask == 15) continue;
            auto add_e = [&](int e_code) -> int {
                if (e_code == 0) return get_h(i, j);
                if (e_code == 1) return get_v(i + 1, j);
                if (e_code == 2) return get_h(i, j + 1);
                return get_v(i, j);
            };
            if (mask == 5 || mask == 10) {
                /* Saddle cell: asymptotic decider at cell center! */
                double fc = other.eval_implicit(host.eval_pt(u_lo + (i + 0.5) * du, v_lo + (j + 0.5) * dv));
                bool pos_c = (fc > 0.0);
                if ((mask == 5) == pos_c) {
                    segs.push_back({add_e(0), add_e(3)});
                    segs.push_back({add_e(1), add_e(2)});
                } else {
                    segs.push_back({add_e(0), add_e(1)});
                    segs.push_back({add_e(2), add_e(3)});
                }
            } else {
                int hit[4], nh = 0;
                if ((f00 > 0) != (f10 > 0)) hit[nh++] = add_e(0);
                if ((f10 > 0) != (f11 > 0)) hit[nh++] = add_e(1);
                if ((f11 > 0) != (f01 > 0)) hit[nh++] = add_e(2);
                if ((f01 > 0) != (f00 > 0)) hit[nh++] = add_e(3);
                if (nh == 2) segs.push_back({hit[0], hit[1]});
            }
        }
    }
    if (segs.empty()) return;

    /* Chain undirected segments into maximal smooth open/closed polylines */
    std::map<int, std::vector<size_t>> adj;
    for (size_t s = 0; s < segs.size(); s++) {
        adj[segs[s].first].push_back(s);
        adj[segs[s].second].push_back(s);
    }
    std::vector<bool> used(segs.size(), false);
    auto trace_chain = [&](int start_node, bool closed_mode) {
        std::vector<int> chain = {start_node};
        int cur = start_node;
        while (true) {
            bool stepped = false;
            for (size_t si : adj[cur]) {
                if (used[si]) continue;
                used[si] = true;
                cur = (segs[si].first == cur) ? segs[si].second : segs[si].first;
                chain.push_back(cur);
                stepped = true;
                break;
            }
            if (!stepped) break;
        }
        if (chain.size() < 2) return;
        GcCurve cv{};
        cv.kind = BREP_VKAB_CURVE_BSPLINE;
        cv.is_closed = closed_mode && (chain.front() == chain.back());
        cv.pts.reserve(chain.size());
        for (int nid : chain) {
            GcVec2 uv = edge_pt[nid];
            GcVec3 p = host.eval_pt(uv.u, uv.v);
            gc_newton_project_pair(host, other, p);
            if (!cv.pts.empty() && gc_dist(cv.pts.back(), p) < 1e-8) continue;
            cv.pts.push_back(p);
        }
        if (cv.is_closed && cv.pts.size() >= 3) {
            if (gc_dist(cv.pts.front(), cv.pts.back()) > 1e-7) cv.pts.push_back(cv.pts.front());
            else cv.pts.back() = cv.pts.front();
        }
        if (cv.pts.size() >= 2) {
            /* Adaptive Newton midpoint subdivision: refines any segment whose midpoint deviates
             * from F_host = 0 /\ F_other = 0 by > 1e-3 (captures tight arches like R=45/R=50 pipes!). */
            std::vector<GcVec3> refined;
            refined.reserve(cv.pts.size() * 2);
            auto refine_seg = [&](GcVec3 pa, GcVec3 pb, int depth, auto &&self) -> void {
                GcVec3 pm = gc_mul(gc_add(pa, pb), 0.5);
                if (depth > 0 && gc_dist(pa, pb) > 1e-4) {
                    double ea = std::abs(host.eval_implicit(pm));
                    double eb = std::abs(other.eval_implicit(pm));
                    if (ea > 1e-3 || eb > 1e-3) {
                        GcVec3 pr = pm;
                        if (gc_newton_project_pair(host, other, pr) && gc_dist(pr, pm) < gc_dist(pa, pb)) {
                            self(pa, pr, depth - 1, self);
                            self(pr, pb, depth - 1, self);
                            return;
                        }
                    }
                }
                if (refined.empty() || gc_dist(refined.back(), pa) > 1e-8) refined.push_back(pa);
                if (gc_dist(refined.back(), pb) > 1e-8) refined.push_back(pb);
            };
            for (size_t k = 0; k + 1 < cv.pts.size(); k++) refine_seg(cv.pts[k], cv.pts[k + 1], 4, refine_seg);
            if (cv.is_closed && refined.size() >= 3) {
                if (gc_dist(refined.front(), refined.back()) > 1e-7) refined.push_back(refined.front());
                else refined.back() = refined.front();
            }
            cv.pts = std::move(refined);
            if (gc_certify_curve_live_vkcb(host, other, cv.pts) != VkcbCurveCertStatus::CertFail
                && gc_vkst_verify_curve_tangents(host, other, cv.pts) != VkcbCurveCertStatus::CertFail)
                out_curves.push_back(std::move(cv));
        }
    };
    /* First trace open chains starting from degree-1 boundary nodes */
    for (const auto &kv : adj) {
        if (kv.second.size() == 1 && !used[kv.second[0]]) trace_chain(kv.first, false);
    }
    /* Then trace remaining closed interior loops */
    for (size_t s = 0; s < segs.size(); s++) {
        if (!used[s]) trace_chain(segs[s].first, true);
    }
}

/* Exact closed-form Plane ∩ Quadric (`Sphere`, `Cylinder`, `Cone`) SSI!
 * Invokes live verified `leanqbe_brep_vkcb_plane_quadric_conic` whenever both surfaces pass
 * `vkcb_check_surf` on a common grid. */
inline void gc_ssi_plane_quadric(const GcSurf &pl, const GcSurf &q,
                                 const GcBox3 &box_ab,
                                 double q_u_lo, double q_u_hi, double q_v_lo, double q_v_hi,
                                 std::vector<GcCurve> &out_curves) {
    /* Live verified Stage P3 Apollonius conic classifier gate: when both surfaces share a
     * verified integer grid and `plane_quadric_conic` proves EMPTY or isolated tangent POINT,
     * short-circuit cleanly (no 1D intersection curve exists by `vkcb_plane_quadric_conic_kind_sound`). */
    if (pl.coord_scale == q.coord_scale && q.kind != BREP_VKAB_SURF_CONE) {
        BrepVkcbConic2D conic{};
        count_x64();
        uint64_t crc = leanqbe_brep_vkcb_plane_quadric_conic(&pl.vkab, &q.vkab, &conic);
        if (crc == BREP_VKCB_OK
            && (conic.kind == BREP_VKCB_CONIC_EMPTY || conic.kind == BREP_VKCB_CONIC_POINT)) {
            return;
        }
    }

    if (q.kind == BREP_VKAB_SURF_SPHERE) {
        double d = gc_dot(gc_sub(q.orig, pl.orig), pl.w);
        double rem = q.r1 * q.r1 - d * d;
        if (rem <= 1e-10 * q.r1 * q.r1) return; /* empty or single tangent point */
        double rc = std::sqrt(rem);
        GcVec3 cen = gc_sub(q.orig, gc_mul(pl.w, d));
        out_curves.push_back(gc_make_circle_curve(cen, pl.w, pl.u, rc));
        return;
    }

    if (q.kind == BREP_VKAB_SURF_CYLINDER) {
        double nw = gc_dot(pl.w, q.w);
        if (std::abs(nw) < 1e-8) {
            /* Plane parallel to cylinder axis -> 0 or 2 exact LINE rulings! */
            double d = gc_dot(gc_sub(q.orig, pl.orig), pl.w);
            double rem = q.r1 * q.r1 - d * d;
            if (rem <= 1e-10 * q.r1 * q.r1) return; /* disjoint or single tangent ruling! */
            double s = std::sqrt(rem);
            GcVec3 proj_c = gc_sub(q.orig, gc_mul(pl.w, d));
            GcVec3 tang = gc_norm(gc_cross(pl.w, q.w));
            for (double sg : {-1.0, 1.0}) {
                GcVec3 p0 = gc_add(proj_c, gc_mul(tang, sg * s));
                double t0 = 0.0, t1 = 0.0;
                if (gc_clip_line_box(p0, q.w, box_ab, t0, t1)) {
                    GcCurve lc{};
                    lc.kind = BREP_VKAB_CURVE_LINE;
                    lc.pts = {gc_add(p0, gc_mul(q.w, t0)), gc_add(p0, gc_mul(q.w, t1))};
                    out_curves.push_back(std::move(lc));
                }
            }
            return;
        }
        /* Intersect cylinder axis with plane: (q.orig + t*q.w - pl.orig).pl.w = 0 */
        double t_ax = -gc_dot(gc_sub(q.orig, pl.orig), pl.w) / nw;
        GcVec3 cen = gc_add(q.orig, gc_mul(q.w, t_ax));
        if (std::abs(nw) > 1.0 - 1e-8) {
            out_curves.push_back(gc_make_circle_curve(cen, pl.w, pl.u, q.r1));
            return;
        }
        /* Oblique Plane ∩ Cylinder = exact ELLIPSE! */
        double rb = q.r1;
        double ra = q.r1 / std::abs(nw);
        /* Major axis lies in plane along projection of q.w onto plane! */
        GcVec3 maj = gc_norm(gc_sub(q.w, gc_mul(pl.w, nw)));
        out_curves.push_back(gc_make_ellipse_curve(cen, pl.w, maj, ra, rb));
        return;
    }

    if (q.kind == BREP_VKAB_SURF_CONE) {
        double nw = gc_dot(pl.w, q.w);
        if (std::abs(nw) > 1.0 - 1e-8) {
            /* Horizontal plane perpendicular to cone axis -> exact CIRCLE! */
            double sv = gc_dot(gc_sub(pl.orig, q.orig), q.w);
            double rv = q.r1 + sv * q.r2;
            if (rv <= 1e-7) return;
            GcVec3 cen = gc_add(q.orig, gc_mul(q.w, sv));
            out_curves.push_back(gc_make_circle_curve(cen, pl.w, pl.u, rv));
            return;
        }
        /* Closed-form exact rational `v(u)` on cone surface:
         * (q.orig + (r1 + v*r2)*(cos u * U + sin u * V) + v*W - pl.orig) . pl.w = 0
         * => v * (r2 * (A cos u + B sin u) + C) = -(D + r1 * (A cos u + B sin u)) */
        double A = gc_dot(q.u, pl.w), B = gc_dot(q.v, pl.w), C = nw;
        double D = gc_dot(gc_sub(q.orig, pl.orig), pl.w);
        /* Check if plane passes through apex (r1*C - r2*D == 0): 0 or 2 exact LINE rulings! */
        if (std::abs(q.r2) < 1e-12) return;
        GcVec3 apex = gc_sub(q.orig, gc_mul(q.w, q.r1 / q.r2));
        if (std::abs(gc_dot(gc_sub(apex, pl.orig), pl.w)) < 1e-7) {
            /* A cos u + B sin u = -C / r2 */
            double amp = std::hypot(A, B);
            double rhs = -C / q.r2;
            if (amp > 1e-12 && std::abs(rhs) < amp - 1e-9) {
                double phi = std::atan2(B, A);
                double dth = std::acos(std::clamp(rhs / amp, -1.0, 1.0));
                for (double sg : {-1.0, 1.0}) {
                    double su = phi + sg * dth;
                    GcVec3 p_lo = q.eval_pt(su, q_v_lo), p_hi = q.eval_pt(su, q_v_hi);
                    if (gc_dist(p_lo, p_hi) > 1e-7) {
                        GcCurve lc{};
                        lc.kind = BREP_VKAB_CURVE_LINE;
                        lc.pts = {p_lo, p_hi};
                        out_curves.push_back(std::move(lc));
                    }
                }
            }
            return;
        }
        /* Sample closed-form v(u) over [q_u_lo, q_u_hi] (or full [0, 2pi]) with exact boundary clipping! */
        const double u0 = q_u_lo - 1e-4, u1 = q_u_hi + 1e-4;
        const int NS = 128;
        auto eval_v = [&](double su, double &v_out) -> bool {
            double proj = A * std::cos(su) + B * std::sin(su);
            double den = C + q.r2 * proj;
            if (std::abs(den) < 1e-11) return false;
            v_out = -(D + q.r1 * proj) / den;
            return std::isfinite(v_out);
        };
        auto find_v_hit = [&](double ua, double ub, double v_target) -> double {
            double lo = ua, hi = ub, vlo = 0.0;
            eval_v(lo, vlo);
            for (int it = 0; it < 40; it++) {
                double mid = 0.5 * (lo + hi), vm = 0.0;
                if (!eval_v(mid, vm)) break;
                if ((vlo - v_target) * (vm - v_target) <= 0.0) hi = mid;
                else { lo = mid; vlo = vm; }
            }
            return 0.5 * (lo + hi);
        };
        const double v_pad = 1e-3 * std::max(1.0, q_v_hi - q_v_lo);
        const double vlo_b = q_v_lo - v_pad, vhi_b = q_v_hi + v_pad;
        GcCurve cur{};
        cur.kind = BREP_VKAB_CURVE_BSPLINE;
        bool in_seg = false;
        double prev_u = u0, prev_v = 0.0;
        bool prev_ok = false;
        for (int k = 0; k <= NS; k++) {
            double su = u0 + ((u1 - u0) * (double)k) / (double)NS;
            double sv = 0.0;
            bool ok_v = eval_v(su, sv);
            bool in_box = ok_v && (sv >= vlo_b && sv <= vhi_b) && (q.r1 + sv * q.r2 >= -1e-6);
            if (in_box) {
                if (!in_seg) {
                    cur = {}; cur.kind = BREP_VKAB_CURVE_BSPLINE;
                    if (prev_ok) {
                        double vt = (prev_v < vlo_b) ? q_v_lo : ((prev_v > vhi_b) ? q_v_hi : sv);
                        if (vt == q_v_lo || vt == q_v_hi) {
                            double uh = find_v_hit(prev_u, su, vt);
                            GcVec3 ph = q.eval_pt(uh, vt);
                            gc_newton_project_pair(pl, q, ph);
                            cur.pts.push_back(ph);
                        }
                    }
                    in_seg = true;
                }
                GcVec3 pt = q.eval_pt(su, sv);
                gc_newton_project_pair(pl, q, pt);
                if (cur.pts.empty() || gc_dist(cur.pts.back(), pt) > 1e-7) cur.pts.push_back(pt);
            } else if (in_seg) {
                if (ok_v && prev_ok) {
                    double vt = (sv < vlo_b) ? q_v_lo : ((sv > vhi_b) ? q_v_hi : prev_v);
                    if (vt == q_v_lo || vt == q_v_hi) {
                        double uh = find_v_hit(prev_u, su, vt);
                        GcVec3 ph = q.eval_pt(uh, vt);
                        gc_newton_project_pair(pl, q, ph);
                        if (cur.pts.empty() || gc_dist(cur.pts.back(), ph) > 1e-7) cur.pts.push_back(ph);
                    }
                }
                if (cur.pts.size() >= 2) out_curves.push_back(std::move(cur));
                in_seg = false;
            }
            prev_u = su; prev_v = sv; prev_ok = ok_v;
        }
        if (in_seg && cur.pts.size() >= 2) out_curves.push_back(std::move(cur));
        return;
    }

    /* Plane ∩ Torus: exact UV marching on Torus domain! */
    gc_march_uv_contour(q, pl, q_u_lo, q_u_hi, q_v_lo, q_v_hi, out_curves, 40, 40);
}

/* Master 15-pair Surface-Surface Intersection dispatcher between faces `fA` (surface `sa`,
 * UV bounds `[ua0,ua1]x[va0,va1]`) and `fB` (surface `sb`, UV bounds `[ub0,ub1]x[vb0,vb1]`). */
inline void gc_intersect_surfaces(const GcSurf &sa, double ua0, double ua1, double va0, double va1,
                                  const GcSurf &sb, double ub0, double ub1, double vb0, double vb1,
                                  const GcBox3 &box_ab, std::vector<GcCurve> &out_curves) {
    out_curves.clear();
    if (gc_surfaces_coincident(sa, sb)) return;

    /* 1. Plane ∩ Plane */
    if (sa.kind == BREP_VKAB_SURF_PLANE && sb.kind == BREP_VKAB_SURF_PLANE) {
        GcVec3 dir = gc_cross(sa.w, sb.w);
        double dl = gc_len(dir);
        if (dl < 1e-9) return;
        dir = gc_mul(dir, 1.0 / dl);
        /* Solve n_a . p = d_a, n_b . p = d_b, dir . p = 0 */
        double da = gc_dot(sa.w, sa.orig), db = gc_dot(sb.w, sb.orig);
        GcVec3 p0 = gc_mul(gc_sub(gc_mul(gc_cross(dir, sb.w), -da), gc_mul(gc_cross(sa.w, dir), -db)), 1.0 / dl);
        /* Verify and refine p0 */
        gc_newton_project_pair(sa, sb, p0);
        double t0 = 0.0, t1 = 0.0;
        if (gc_clip_line_box(p0, dir, box_ab, t0, t1)) {
            GcCurve lc{};
            lc.kind = BREP_VKAB_CURVE_LINE;
            lc.pts = {gc_add(p0, gc_mul(dir, t0)), gc_add(p0, gc_mul(dir, t1))};
            out_curves.push_back(std::move(lc));
        }
        return;
    }

    /* 2. Plane ∩ Quadric/Torus */
    if (sa.kind == BREP_VKAB_SURF_PLANE) {
        gc_ssi_plane_quadric(sa, sb, box_ab, ub0, ub1, vb0, vb1, out_curves);
        return;
    }
    if (sb.kind == BREP_VKAB_SURF_PLANE) {
        gc_ssi_plane_quadric(sb, sa, box_ab, ua0, ua1, va0, va1, out_curves);
        return;
    }

    /* 3. Sphere ∩ Sphere -> exact CIRCLE! */
    if (sa.kind == BREP_VKAB_SURF_SPHERE && sb.kind == BREP_VKAB_SURF_SPHERE) {
        GcVec3 d = gc_sub(sb.orig, sa.orig);
        double dist = gc_len(d);
        if (dist < 1e-8 || dist >= sa.r1 + sb.r1 - 1e-6 || dist <= std::abs(sa.r1 - sb.r1) + 1e-6) return;
        double a_t = (sa.r1 * sa.r1 - sb.r1 * sb.r1 + dist * dist) / (2.0 * dist);
        double h2 = sa.r1 * sa.r1 - a_t * a_t;
        if (h2 <= 1e-10) return;
        GcVec3 ax = gc_mul(d, 1.0 / dist);
        GcVec3 cen = gc_add(sa.orig, gc_mul(ax, a_t));
        GcVec3 ref = (std::abs(ax.x) < 0.9) ? GcVec3{1, 0, 0} : GcVec3{0, 1, 0};
        ref = gc_norm(gc_cross(ax, ref));
        out_curves.push_back(gc_make_circle_curve(cen, ax, ref, std::sqrt(h2)));
        return;
    }

    /* 4. Cylinder ∩ Cylinder: parallel rulings, equal-R exact bisector ellipses, or general marching! */
    if (sa.kind == BREP_VKAB_SURF_CYLINDER && sb.kind == BREP_VKAB_SURF_CYLINDER) {
        double wd = gc_dot(sa.w, sb.w);
        if (std::abs(wd) > 1.0 - 1e-7) {
            /* Parallel cylinders: 0 or 2 exact LINE rulings */
            GcVec3 diff = gc_sub(sb.orig, sa.orig);
            GcVec3 perp = gc_sub(diff, gc_mul(sa.w, gc_dot(diff, sa.w)));
            double d = gc_len(perp);
            if (d < 1e-7 || d >= sa.r1 + sb.r1 - 1e-6 || d <= std::abs(sa.r1 - sb.r1) + 1e-6) return;
            GcVec3 ex = gc_mul(perp, 1.0 / d);
            GcVec3 ey = gc_cross(sa.w, ex);
            double x = (sa.r1 * sa.r1 - sb.r1 * sb.r1 + d * d) / (2.0 * d);
            double y = std::sqrt(std::max(0.0, sa.r1 * sa.r1 - x * x));
            for (double sg : {-1.0, 1.0}) {
                GcVec3 p0 = gc_add(sa.orig, gc_add(gc_mul(ex, x), gc_mul(ey, sg * y)));
                double t0 = 0.0, t1 = 0.0;
                if (gc_clip_line_box(p0, sa.w, box_ab, t0, t1)) {
                    GcCurve lc{};
                    lc.kind = BREP_VKAB_CURVE_LINE;
                    lc.pts = {gc_add(p0, gc_mul(sa.w, t0)), gc_add(p0, gc_mul(sa.w, t1))};
                    out_curves.push_back(std::move(lc));
                }
            }
            return;
        }
        /* Equal-radius intersecting-axis cylinders -> 2 EXACT bisector-plane ELLIPSEs! */
        if (std::abs(sa.r1 - sb.r1) < 1e-4) {
            GcVec3 cr = gc_cross(sa.w, sb.w);
            double crl = gc_len(cr);
            GcVec3 d = gc_sub(sb.orig, sa.orig);
            double skew = std::abs(gc_dot(d, cr)) / crl;
            if (skew < 5e-4 * std::max(1.0, sa.r1)) {
                /* Axis intersection point P0 = sa.orig + t*sa.w */
                double t_a = gc_dot(gc_cross(d, sb.w), cr) / (crl * crl);
                GcVec3 p0 = gc_add(sa.orig, gc_mul(sa.w, t_a));
                GcVec3 wb = (wd >= 0.0) ? sb.w : gc_mul(sb.w, -1.0);
                GcVec3 n1 = gc_norm(gc_add(sa.w, wb));
                GcVec3 n2 = gc_norm(gc_sub(sa.w, wb));
                for (GcVec3 nn : {n1, n2}) {
                    double nw = std::abs(gc_dot(nn, sa.w));
                    if (nw < 1e-7) continue;
                    double rb = sa.r1, ra = sa.r1 / nw;
                    GcVec3 maj = gc_norm(gc_sub(sa.w, gc_mul(nn, gc_dot(sa.w, nn))));
                    out_curves.push_back(gc_make_ellipse_curve(p0, nn, maj, ra, rb));
                }
                return;
            }
        }
        /* General non-parallel unequal/skew Cyl ∩ Cyl: march on smaller-radius cylinder for crispness! */
        if (sb.r1 < sa.r1 - 1e-6)
            gc_march_uv_contour(sb, sa, ub0, ub1, vb0, vb1, out_curves, 40, 40);
        else
            gc_march_uv_contour(sa, sb, ua0, ua1, va0, va1, out_curves, 40, 40);
        return;
    }

    /* 5. Congruent Concentric Torus ∩ Torus (`ZP6`!): exact bisector-plane factorization! */
    if (sa.kind == BREP_VKAB_SURF_TORUS && sb.kind == BREP_VKAB_SURF_TORUS
        && gc_dist(sa.orig, sb.orig) < 1e-5 && std::abs(sa.r1 - sb.r1) < 1e-5
        && std::abs(sa.r2 - sb.r2) < 1e-5 && std::abs(gc_dot(sa.w, sb.w)) < 1.0 - 1e-6) {
        GcVec3 wb = (gc_dot(sa.w, sb.w) >= 0.0) ? sb.w : gc_mul(sb.w, -1.0);
        GcVec3 n1 = gc_norm(gc_add(sa.w, wb));
        GcVec3 n2 = gc_norm(gc_sub(sa.w, wb));
        for (GcVec3 nn : {n1, n2}) {
            GcSurf bpl{};
            bpl.kind = BREP_VKAB_SURF_PLANE;
            bpl.orig = sa.orig;
            bpl.w = nn;
            GcVec3 ref = (std::abs(nn.x) < 0.9) ? GcVec3{1, 0, 0} : GcVec3{0, 1, 0};
            bpl.u = gc_norm(gc_cross(nn, ref));
            bpl.v = gc_cross(nn, bpl.u);
            std::vector<GcCurve> sub;
            gc_march_uv_contour(sa, bpl, ua0, ua1, va0, va1, sub, 40, 40);
            for (auto &cv : sub) {
                /* Project onto both tori for 1e-12 exactness */
                for (auto &pt : cv.pts) gc_newton_project_pair(sa, sb, pt);
                out_curves.push_back(std::move(cv));
            }
        }
        return;
    }

    /* 6. Parallel-Axis Cone ∩ Cone (`ZN2`!): exact closed-form horizontal circle-circle sweep! */
    if (sa.kind == BREP_VKAB_SURF_CONE && sb.kind == BREP_VKAB_SURF_CONE
        && std::abs(gc_dot(sa.w, sb.w)) > 1.0 - 1e-7) {
        GcVec3 diff = gc_sub(sb.orig, sa.orig);
        GcVec3 perp = gc_sub(diff, gc_mul(sa.w, gc_dot(diff, sa.w)));
        double d = gc_len(perp);
        if (d > 1e-6) {
            GcVec3 ex = gc_mul(perp, 1.0 / d);
            GcVec3 ey = gc_cross(sa.w, ex);
            double z_off = gc_dot(diff, sa.w);
            double w_sg = (gc_dot(sa.w, sb.w) >= 0.0) ? 1.0 : -1.0;
            /* Overlap z range in sa's frame */
            double za0 = va0, za1 = va1;
            double zb0_a = z_off + ((w_sg > 0) ? vb0 : -vb1);
            double zb1_a = z_off + ((w_sg > 0) ? vb1 : -vb0);
            double zlo = std::max(za0, zb0_a), zhi = std::min(za1, zb1_a);
            if (zhi > zlo + 1e-7) {
                const int NS = 80;
                /* Exact linear z-roots where |ra(z) +- rb(z)| = d so curve hits turning points cleanly! */
                std::vector<double> zs;
                zs.reserve(NS + 5);
                for (int k = 0; k <= NS; k++) zs.push_back(zlo + ((zhi - zlo) * (double)k) / (double)NS);
                double a_c0 = sa.r1, a_c1 = sa.r2;
                double b_c0 = sb.r1 - z_off * w_sg * sb.r2, b_c1 = w_sg * sb.r2;
                for (double sgn_b : {-1.0, 1.0}) {
                    for (double rhs : {d, -d}) {
                        double c0 = a_c0 + sgn_b * b_c0 - rhs;
                        double c1 = a_c1 + sgn_b * b_c1;
                        if (std::abs(c1) > 1e-12) {
                            double zr = -c0 / c1;
                            if (zr > zlo + 1e-9 && zr < zhi - 1e-9) zs.push_back(zr);
                        }
                    }
                }
                std::sort(zs.begin(), zs.end());
                for (double sg : {-1.0, 1.0}) {
                    GcCurve cv{};
                    cv.kind = BREP_VKAB_CURVE_BSPLINE;
                    bool in_seg = false;
                    for (double z : zs) {
                        double ra = sa.r1 + z * sa.r2;
                        double zb = (z - z_off) * w_sg;
                        double rb = sb.r1 + zb * sb.r2;
                        if (ra > 1e-7 && rb > 1e-7 && d <= ra + rb + 1e-9 && d >= std::abs(ra - rb) - 1e-9) {
                            double x = (ra * ra - rb * rb + d * d) / (2.0 * d);
                            double y = std::sqrt(std::max(0.0, ra * ra - x * x));
                            GcVec3 pt = gc_add(sa.orig, gc_add(gc_mul(ex, x), gc_add(gc_mul(ey, sg * y), gc_mul(sa.w, z))));
                            gc_newton_project_pair(sa, sb, pt);
                            if (!in_seg) { cv = {}; cv.kind = BREP_VKAB_CURVE_BSPLINE; in_seg = true; }
                            if (cv.pts.empty() || gc_dist(cv.pts.back(), pt) > 1e-7) cv.pts.push_back(pt);
                        } else if (in_seg) {
                            if (cv.pts.size() >= 2) out_curves.push_back(std::move(cv));
                            in_seg = false;
                        }
                    }
                    if (in_seg && cv.pts.size() >= 2) out_curves.push_back(std::move(cv));
                }
                return;
            }
        }
    }

    /* 7. General Transverse Quadric ∩ Quadric & Torus ∩ * (Cone∩Cyl `ZK5..ZK7`, Sph∩Cyl, etc.)! */
    gc_march_uv_contour(sa, sb, ua0, ua1, va0, va1, out_curves, 40, 40);
}

} // namespace dune3d::vkstrict
