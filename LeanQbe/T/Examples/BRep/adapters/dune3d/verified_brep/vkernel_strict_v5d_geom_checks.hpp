/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Geometry Validation & Exact Closed-Form Analytic Containment
 * (`vkernel_strict_v5d_geom_checks.hpp`):
 *   - [P0-5 / P1-3] Exact 2D loop simplicity, non-degeneracy, and inter-loop
 *     non-intersection validator (Line-Line, Line-Arc/Circle, Arc-Arc/Circle,
 *     plus verified `earclip_face_2d` on sampled polygonalization).
 *   - [P0-1] Exact closed-form analytic containment `strictly_contained_in_convex_analytic`
 *     restricted strictly to convex single-shell outer solids A in {BOX, CYLINDER, SPHERE}.
 *   - [P0-3] Exact Pythagorean rational azimuth snapper (`snap_revolve_endcap_frame`)
 *     guaranteeing partial revolve end-cap vertices lie on the snapped `PLANE` within <= 1e-6 mm.
 */
#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace dune3d::vkstrict {

/* ============================================================================
 * A. [P0-3] Exact Pythagorean Partial-Revolve End-Cap Frame Snapper
 * ============================================================================ */

/* Given right-handed revolve base frame `fr` (`fr.u=rd, fr.v=td, fr.w=ad, fr.s<=1024`)
 * and target sweep angle `sweep_rad in (0, 2*pi)`, find exact integer `(a, b, h)` with
 * `a^2 + b^2 = h^2`, `h * fr.s <= BREP_VKAB_FRAME_SCALE_MAX (1024)`, and
 * `|atan2(b, a) - sweep_rad| <= max_ang_rad` (default 1e-3 rad).
 * Emits exact right-handed `f1` with `f1.w = (-b*u + a*v)` (outward end-cap normal),
 * `f1.u = (a*u + b*v)` (end-cap radial), `f1.v = -h*w`, `f1.s = h * fr.s`. */
inline bool snap_revolve_endcap_frame(const VkabIntFrame &fr, double sweep_rad,
                                      double max_ang_rad, VkabIntFrame &out_f1,
                                      double &out_ce, double &out_se, double &out_sweep_eff,
                                      std::string &err) {
    if (fr.s < 1ULL || fr.s > BREP_VKAB_FRAME_SCALE_MAX)
        return fail(err, "invalid revolve base frame scale");
    const int64_t max_h = (int64_t)(BREP_VKAB_FRAME_SCALE_MAX / fr.s);
    if (max_h < 1LL) return fail(err, "revolve base frame scale leaves no headroom for end-cap");

    double best_err = 1e30;
    int64_t ba = 0, bb = 0, bh = 0;

    auto consider = [&](int64_t a, int64_t b, int64_t h) {
        if (h < 1LL || h > max_h) return;
        double ang = std::atan2((double)b, (double)a);
        if (ang <= 1e-12) ang += 2.0 * kPiV5d;
        double diff = std::abs(ang - sweep_rad);
        if (diff > kPiV5d) diff = 2.0 * kPiV5d - diff;
        if (diff < best_err - 1e-15 || (std::abs(diff - best_err) <= 1e-15 && h < bh)) {
            best_err = diff; ba = a; bb = b; bh = h;
        }
    };

    /* Exact cardinal quadrant angles (h = 1). */
    consider( 0,  1, 1); /*  90 deg */
    consider(-1,  0, 1); /* 180 deg */
    consider( 0, -1, 1); /* 270 deg */

    /* All primitive Pythagorean triples a = m^2 - n^2, b = 2mn, h = m^2 + n^2 <= max_h. */
    for (int64_t m = 2; m * m < max_h; m++) {
        for (int64_t n = 1; n < m; n++) {
            int64_t h = m * m + n * n;
            if (h > max_h) break;
            if (((m - n) & 1LL) == 0LL || gcd_u64((uint64_t)m, (uint64_t)n) != 1ULL) continue;
            int64_t p = m * m - n * n, q = 2 * m * n;
            consider( p,  q, h); consider( q,  p, h);
            consider(-p,  q, h); consider(-q,  p, h);
            consider(-p, -q, h); consider(-q, -p, h);
            consider( p, -q, h); consider( q, -p, h);
        }
    }

    if (bh < 1LL || best_err > max_ang_rad)
        return fail(err, "partial revolve sweep angle cannot be represented within 1e-3 rad exact snapped end-cap plane (s<=1024)");

    /* Exact right-handed integer end-cap plane frame:
     *   u1 =  a*u + b*v  (radial at sweep_eff)
     *   v1 = -h*w        (-axis_dir)
     *   w1 = -b*u + a*v  (outward cap normal = et(sweep_eff))
     * Check: u1 x v1 = (a*u + b*v) x (-h*w) = a*h*v - b*h*u = h * w1, |u1|=|v1|=|w1|=h*fr.s! */
    for (int k = 0; k < 3; k++) {
        out_f1.u[k] = ba * fr.u[k] + bb * fr.v[k];
        out_f1.v[k] = -bh * fr.w[k];
        out_f1.w[k] = -bb * fr.u[k] + ba * fr.v[k];
    }
    out_f1.s = (uint64_t)bh * fr.s;

    BrepVkabSurf probe{0u, BREP_VKAB_SURF_PLANE, out_f1.s, 0, 0, 0,
                       out_f1.u[0], out_f1.u[1], out_f1.u[2],
                       out_f1.v[0], out_f1.v[1], out_f1.v[2],
                       out_f1.w[0], out_f1.w[1], out_f1.w[2], 0, 0};
    count_x64();
    if (leanqbe_brep_vkab_check_surf(&probe) != BREP_VKAB_OK)
        return fail(err, "snapped partial revolve end-cap frame rejected by vkab_check_surf");

    out_ce = (double)ba / (double)bh;
    out_se = (double)bb / (double)bh;
    out_sweep_eff = std::atan2(out_se, out_ce);
    if (out_sweep_eff <= 1e-12) out_sweep_eff += 2.0 * kPiV5d;
    return true;
}

/* ============================================================================
 * B. [P0-5 / P1-3] Exact 2D Analytic Loop Simplicity & Non-Intersection Gate
 * ============================================================================ */

namespace geom2d {

inline double wrap_angle_pos(double a) {
    while (a < 0.0) a += 2.0 * kPiV5d;
    while (a >= 2.0 * kPiV5d) a -= 2.0 * kPiV5d;
    return a;
}

inline bool pt_on_arc(double px, double py, const AnalyticSeg2D &arc, double tol_ang = 1e-7) {
    double a0 = std::atan2(arc.y0 - arc.cy, arc.x0 - arc.cx);
    double a1 = std::atan2(arc.y1 - arc.cy, arc.x1 - arc.cx);
    double ap = std::atan2(py - arc.cy, px - arc.cx);
    double span = arc.ccw ? wrap_angle_pos(a1 - a0) : wrap_angle_pos(a0 - a1);
    if (span <= 1e-9) span = 2.0 * kPiV5d;
    double off = arc.ccw ? wrap_angle_pos(ap - a0) : wrap_angle_pos(a0 - ap);
    if (off > 2.0 * kPiV5d - tol_ang) off = 0.0;
    return off <= span + tol_ang;
}

inline bool near_pt(double ax, double ay, double bx, double by, double tol = 1e-5) {
    return std::hypot(ax - bx, ay - by) <= tol;
}

inline bool is_shared_endpt(double px, double py, const AnalyticSeg2D &a, const AnalyticSeg2D &b,
                            bool adjacent, double tol = 1e-5) {
    if (!adjacent) return false;
    bool on_a = near_pt(px, py, a.x0, a.y0, tol) || near_pt(px, py, a.x1, a.y1, tol);
    bool on_b = near_pt(px, py, b.x0, b.y0, tol) || near_pt(px, py, b.x1, b.y1, tol);
    return on_a && on_b;
}

inline bool seg_line_line_bad(const AnalyticSeg2D &a, const AnalyticSeg2D &b, bool adjacent) {
    double ax = a.x1 - a.x0, ay = a.y1 - a.y0;
    double bx = b.x1 - b.x0, by = b.y1 - b.y0;
    double la = std::hypot(ax, ay), lb = std::hypot(bx, by);
    if (la < 1e-9 || lb < 1e-9) return true;
    double den = ax * by - ay * bx;
    double rx = b.x0 - a.x0, ry = b.y0 - a.y0;
    if (std::abs(den) <= 1e-11 * la * lb) {
        /* Parallel / collinear: check perpendicular distance. */
        double perp = std::abs(rx * ay - ry * ax) / la;
        if (perp > 1e-6) return false;
        double u0 = (rx * ax + ry * ay) / (la * la);
        double u1 = ((b.x1 - a.x0) * ax + (b.y1 - a.y0) * ay) / (la * la);
        double lo = std::min(u0, u1), hi = std::max(u0, u1);
        if (adjacent) {
            /* Adjacent collinear segments are only OK if they continue forward (overlap <= 0), not fold back! */
            return (std::min(hi, 1.0) - std::max(lo, 0.0)) > 1e-5;
        }
        return hi >= -1e-6 && lo <= 1.0 + 1e-6;
    }
    double t = (rx * by - ry * bx) / den;
    double u = (rx * ay - ry * ax) / den;
    if (t < -1e-6 || t > 1.0 + 1e-6 || u < -1e-6 || u > 1.0 + 1e-6) return false;
    double px = a.x0 + t * ax, py = a.y0 + t * ay;
    return !is_shared_endpt(px, py, a, b, adjacent);
}

inline bool seg_line_arc_bad(const AnalyticSeg2D &ln, const AnalyticSeg2D &arc,
                             bool is_full_circle, bool adjacent) {
    double dx = ln.x1 - ln.x0, dy = ln.y1 - ln.y0;
    double fx = ln.x0 - arc.cx, fy = ln.y0 - arc.cy;
    double A = dx * dx + dy * dy;
    if (A < 1e-14) return true;
    double B = 2.0 * (fx * dx + fy * dy);
    double C = fx * fx + fy * fy - arc.r * arc.r;
    double disc = B * B - 4.0 * A * C;
    if (disc < -1e-8 * A) return false;
    double sd = (disc > 0.0) ? std::sqrt(disc) : 0.0;
    double ts[2] = {(-B - sd) / (2.0 * A), (-B + sd) / (2.0 * A)};
    for (int k = 0; k < 2; k++) {
        if (ts[k] < -1e-6 || ts[k] > 1.0 + 1e-6) continue;
        double px = ln.x0 + ts[k] * dx, py = ln.y0 + ts[k] * dy;
        if (!is_full_circle && !pt_on_arc(px, py, arc)) continue;
        if (is_shared_endpt(px, py, ln, arc, adjacent)) continue;
        return true;
    }
    return false;
}

inline bool seg_arc_arc_bad(const AnalyticSeg2D &a, bool a_circ,
                            const AnalyticSeg2D &b, bool b_circ, bool adjacent) {
    double dx = b.cx - a.cx, dy = b.cy - a.cy;
    double d = std::hypot(dx, dy);
    if (d < 1e-6) {
        if (std::abs(a.r - b.r) > 1e-5) return false;
        if (a_circ || b_circ) return true;
        /* Co-circular arcs: check if midpoint of either lies strictly on the other. */
        auto mid_pt = [](const AnalyticSeg2D &s, double &mx, double &my) {
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double span = s.ccw ? wrap_angle_pos(a1 - a0) : wrap_angle_pos(a0 - a1);
            double am = a0 + (s.ccw ? 0.5 * span : -0.5 * span);
            mx = s.cx + s.r * std::cos(am); my = s.cy + s.r * std::sin(am);
        };
        double mx, my;
        mid_pt(a, mx, my); if (pt_on_arc(mx, my, b)) return true;
        mid_pt(b, mx, my); if (pt_on_arc(mx, my, a)) return true;
        if (!adjacent) {
            if (pt_on_arc(a.x0, a.y0, b) || pt_on_arc(a.x1, a.y1, b)) return true;
        }
        return false;
    }
    if (d > a.r + b.r + 1e-5 || d < std::abs(a.r - b.r) - 1e-5) return false;
    double ex = (a.r * a.r - b.r * b.r + d * d) / (2.0 * d);
    double h2 = a.r * a.r - ex * ex;
    double h = (h2 > 0.0) ? std::sqrt(h2) : 0.0;
    double xm = a.cx + ex * dx / d, ym = a.cy + ex * dy / d;
    double rx = -dy * h / d, ry = dx * h / d;
    double pts[2][2] = {{xm + rx, ym + ry}, {xm - rx, ym - ry}};
    int np = (h > 1e-8) ? 2 : 1;
    for (int k = 0; k < np; k++) {
        double px = pts[k][0], py = pts[k][1];
        if (!a_circ && !pt_on_arc(px, py, a)) continue;
        if (!b_circ && !pt_on_arc(px, py, b)) continue;
        if (is_shared_endpt(px, py, a, b, adjacent)) continue;
        return true;
    }
    return false;
}

inline bool pt_in_sampled_poly(double px, double py, const std::vector<std::pair<double, double>> &poly) {
    bool in = false;
    const size_t n = poly.size();
    for (size_t i = 0, j = n - 1; i < n; j = i++) {
        double xi = poly[i].first, yi = poly[i].second;
        double xj = poly[j].first, yj = poly[j].second;
        if (((yi > py) != (yj > py)) && (px < (xj - xi) * (py - yi) / (yj - yi) + xi)) in = !in;
    }
    return in;
}

} // namespace geom2d

/* Validate 2D simplicity, closure, non-degeneracy, inter-loop disjointness, and verified
 * `earclip_face_2d` triangulability of `loops` (`loops[0]` = outer CCW, `loops[1..]` = CW holes).
 * Wave G5: delegates exact integer Line/Arc/Circle loop validation LIVE to kernel-verified
 * `leanqbe_brep_vkcad3d_check_2d_loop_simple` (fail-closed on any rejection!). */
inline bool validate_analytic_loops_2d(const std::vector<AnalyticLoop2D> &loops,
                                       bool require_positive_area, std::string &err) {
    if (loops.empty()) return fail(err, "empty 2D analytic loop list");

    struct PrimRec {
        size_t loop_idx;
        size_t seg_idx;
        size_t loop_len;
        bool is_circle;
        AnalyticSeg2D seg;
    };
    std::vector<PrimRec> prims;
    std::vector<std::vector<std::pair<double, double>>> polys(loops.size());

    /* Collect all numeric values to test whether loops admit an exact integer `vkcad3d` grid. */
    double max_coord = 0.0;
    bool has_non_circle_arc = false;
    for (size_t li = 0; li < loops.size(); li++) {
        const auto &lp = loops[li];
        if (lp.is_circle) {
            if (!std::isfinite(lp.cx) || !std::isfinite(lp.cy) || !std::isfinite(lp.r) || !(lp.r > 1e-5))
                return fail(err, "degenerate or non-finite 2D circle loop");
            max_coord = std::max({max_coord, std::abs(lp.cx) + lp.r, std::abs(lp.cy) + lp.r, lp.r});
            AnalyticSeg2D cs{true, lp.cx + lp.r, lp.cy, lp.cx + lp.r, lp.cy, lp.cx, lp.cy, lp.r, !lp.is_hole};
            prims.push_back({li, 0, 1, true, cs});
            const int N = 24;
            for (int k = 0; k < N; k++) {
                double a = (lp.is_hole ? -1.0 : 1.0) * (2.0 * kPiV5d * (double)k / (double)N);
                polys[li].emplace_back(lp.cx + lp.r * std::cos(a), lp.cy + lp.r * std::sin(a));
            }
        } else {
            const size_t n = lp.segs.size();
            if (n < 2) return fail(err, "2D contour has < 2 segments");
            for (size_t i = 0; i < n; i++) {
                const auto &s = lp.segs[i];
                const auto &sn = lp.segs[(i + 1) % n];
                if (!std::isfinite(s.x0) || !std::isfinite(s.y0) || !std::isfinite(s.x1) || !std::isfinite(s.y1))
                    return fail(err, "non-finite 2D contour coordinate");
                if (std::hypot(s.x1 - sn.x0, s.y1 - sn.y0) > 1e-3)
                    return fail(err, "open or disconnected 2D analytic contour");
                max_coord = std::max({max_coord, std::abs(s.x0), std::abs(s.y0), std::abs(s.x1), std::abs(s.y1)});
                if (!s.is_arc) {
                    if (std::hypot(s.x1 - s.x0, s.y1 - s.y0) <= 1e-6)
                        return fail(err, "collapsed zero-length 2D line segment");
                    polys[li].emplace_back(s.x0, s.y0);
                } else {
                    has_non_circle_arc = true;
                    if (!std::isfinite(s.cx) || !std::isfinite(s.cy) || !std::isfinite(s.r) || !(s.r > 1e-5))
                        return fail(err, "degenerate or non-finite 2D arc");
                    max_coord = std::max({max_coord, std::abs(s.cx), std::abs(s.cy), s.r});
                    double r0 = std::hypot(s.x0 - s.cx, s.y0 - s.cy);
                    double r1 = std::hypot(s.x1 - s.cx, s.y1 - s.cy);
                    if (std::abs(r0 - s.r) > 2e-3 * std::max(1.0, s.r) || std::abs(r1 - s.r) > 2e-3 * std::max(1.0, s.r))
                        return fail(err, "inconsistent 2D arc endpoint radius");
                    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                    double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
                    double da = a1 - a0;
                    if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
                    else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
                    if (std::abs(da) <= 1e-5)
                        return fail(err, "collapsed zero-sweep 2D circular arc");
                    const int M = 8;
                    for (int k = 0; k < M; k++) {
                        double a = a0 + da * (double)k / (double)M;
                        polys[li].emplace_back(s.cx + s.r * std::cos(a), s.cy + s.r * std::sin(a));
                    }
                }
                prims.push_back({li, i, n, false, s});
            }
        }
    }

    /* Wave G5 Primary Verified Gate: marshal exact integer Line/Arc/Circle loops directly to
     * kernel-verified `leanqbe_brep_vkcad3d_check_2d_loop_simple`! */
    bool vkcad3d_exact_verified = false;
    if (loops.size() <= BREP_VKCAD3D_MAX_LOOPS2D && prims.size() <= BREP_VKCAD3D_MAX_SEGS2D
        && max_coord <= (double)BREP_VKCAD3D_COORD_BOUND) {
        static constexpr int64_t kGridCands[] = {1, 2, 4, 10, 100};
        for (int64_t gd : kGridCands) {
            if (max_coord * (double)gd > (double)BREP_VKCAD3D_COORD_BOUND) continue;
            auto is_exact = [&](double v, int64_t &iv) -> bool {
                double sv = v * (double)gd;
                double rv = std::round(sv);
                if (std::abs(sv - rv) > 1e-6 || std::abs(rv) > (double)BREP_VKCAD3D_COORD_BOUND) return false;
                iv = (int64_t)rv;
                return true;
            };
            std::vector<BrepVkcad3dLoop2D> clps;
            std::vector<BrepVkcad3dSeg2D>  csegs;
            bool exact_ok = true;
            for (size_t li = 0; li < loops.size() && exact_ok; li++) {
                const auto &lp = loops[li];
                if ((li == 0 && lp.is_hole) || (li > 0 && !lp.is_hole)) { exact_ok = false; break; }
                uint64_t st = csegs.size();
                if (lp.is_circle) {
                    int64_t cx = 0, cy = 0, r = 0;
                    if (!is_exact(lp.cx, cx) || !is_exact(lp.cy, cy) || !is_exact(lp.r, r)
                        || r <= 0 || uabs_i64(cx + r) > BREP_VKCAD3D_COORD_BOUND) {
                        exact_ok = false; break;
                    }
                    csegs.push_back({BREP_VKCAD3D_SEG_CIRCLE, li, cx + r, cy, cx + r, cy, cx, cy, r,
                                     lp.is_hole ? 0ULL : 1ULL});
                    clps.push_back({st, 1ULL, lp.is_hole ? 1ULL : 0ULL, 0ULL});
                } else {
                    for (size_t i = 0; i < lp.segs.size() && exact_ok; i++) {
                        const auto &s = lp.segs[i];
                        int64_t x0 = 0, y0 = 0, x1 = 0, y1 = 0, cx = 0, cy = 0, r = 0;
                        if (!is_exact(s.x0, x0) || !is_exact(s.y0, y0)
                            || !is_exact(s.x1, x1) || !is_exact(s.y1, y1)) {
                            exact_ok = false; break;
                        }
                        if (s.is_arc) {
                            if (!is_exact(s.cx, cx) || !is_exact(s.cy, cy) || !is_exact(s.r, r) || r <= 0) {
                                exact_ok = false; break;
                            }
                            int64_t dx0 = x0 - cx, dy0 = y0 - cy, dx1 = x1 - cx, dy1 = y1 - cy;
                            if (dx0*dx0 + dy0*dy0 != r*r || dx1*dx1 + dy1*dy1 != r*r) {
                                exact_ok = false; break;
                            }
                            csegs.push_back({BREP_VKCAD3D_SEG_ARC, li, x0, y0, x1, y1, cx, cy, r,
                                             s.ccw ? 1ULL : 0ULL});
                        } else {
                            csegs.push_back({BREP_VKCAD3D_SEG_LINE, li, x0, y0, x1, y1, 0, 0, 0, 1ULL});
                        }
                    }
                    if (exact_ok) clps.push_back({st, lp.segs.size(), lp.is_hole ? 1ULL : 0ULL, 0ULL});
                }
            }
            if (!exact_ok) continue;
            /* Check for >2 concentric split arcs on same circle (unsupported by full-circle arc rule). */
            bool has_split_concentric = false;
            for (size_t i = 0; i < csegs.size() && !has_split_concentric; i++) {
                if (csegs[i].kind != BREP_VKCAD3D_SEG_ARC) continue;
                for (size_t j = i + 1; j < csegs.size(); j++) {
                    if (csegs[j].kind == BREP_VKCAD3D_SEG_ARC && csegs[i].loop_id == csegs[j].loop_id
                        && csegs[i].cx == csegs[j].cx && csegs[i].cy == csegs[j].cy
                        && clps[csegs[i].loop_id].seg_count > 2ULL) {
                        has_split_concentric = true; break;
                    }
                }
            }
            if (has_split_concentric) break;
            /* Require exact positive chord/circle area on pure-line & circle-only loops
             * (2-seg semicircles have zero chord area and are verified by earclip_face_2d below). */
            uint64_t req_pos = (require_positive_area && !has_non_circle_arc) ? 1ULL : 0ULL;
            count_x64();
            uint64_t rc = leanqbe_brep_vkcad3d_check_2d_loop_simple(
                clps.data(), clps.size(), csegs.data(), csegs.size(), req_pos);
            if (rc != BREP_VKCAD3D_OK) {
                return fail(err, "2D analytic contour rejected fail-closed by verified vkcad3d_check_2d_loop_simple");
            }
            vkcad3d_exact_verified = true;
            break;
        }
    }

    if (!vkcad3d_exact_verified) {
        /* General non-Pythagorean arc fallback: pairwise floating-point arc check + verified earclip below. */
        for (size_t i = 0; i < prims.size(); i++) {
            for (size_t j = i + 1; j < prims.size(); j++) {
                const auto &pa = prims[i];
                const auto &pb = prims[j];
                bool same_lp = (pa.loop_idx == pb.loop_idx);
                bool adj = same_lp && !pa.is_circle && !pb.is_circle
                    && ((pa.seg_idx + 1) % pa.loop_len == pb.seg_idx
                     || (pb.seg_idx + 1) % pa.loop_len == pa.seg_idx);
                bool bad = false;
                if (!pa.seg.is_arc && !pb.seg.is_arc) {
                    bad = geom2d::seg_line_line_bad(pa.seg, pb.seg, adj);
                } else if (!pa.seg.is_arc && pb.seg.is_arc) {
                    bad = geom2d::seg_line_arc_bad(pa.seg, pb.seg, pb.is_circle, adj);
                } else if (pa.seg.is_arc && !pb.seg.is_arc) {
                    bad = geom2d::seg_line_arc_bad(pb.seg, pa.seg, pa.is_circle, adj);
                } else {
                    bad = geom2d::seg_arc_arc_bad(pa.seg, pa.is_circle, pb.seg, pb.is_circle, adj);
                }
                if (bad)
                    return fail(err, same_lp ? "self-intersecting 2D analytic contour rejected fail-closed"
                                             : "intersecting 2D analytic loops rejected fail-closed");
            }
        }
    }

    /* Verify strict hole nesting (incl. hole-inside-hole rejection when loops.size() > 2). */
    for (size_t h = 1; h < loops.size(); h++) {
        if (!loops[h].is_hole) return fail(err, "secondary loop must be marked as hole");
        if (polys[h].empty()) return fail(err, "empty hole polygon");
        if (!vkcad3d_exact_verified
            && !geom2d::pt_in_sampled_poly(polys[h][0].first, polys[h][0].second, polys[0]))
            return fail(err, "hole loop lies outside outer contour");
        for (size_t h2 = 1; h2 < loops.size(); h2++) {
            if (h != h2 && geom2d::pt_in_sampled_poly(polys[h][0].first, polys[h][0].second, polys[h2]))
                return fail(err, "nested hole inside hole rejected fail-closed");
        }
    }

    /* Cross-check via verified x64 `earclip_face_2d` (and `vkcad3d_check_2d_loop_simple` on
     * polygonalization when non-Pythagorean arcs prevented direct exact-arc verification). */
    double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
    for (const auto &pl : polys) {
        for (const auto &pt : pl) {
            umin = std::min(umin, pt.first); umax = std::max(umax, pt.first);
            vmin = std::min(vmin, pt.second); vmax = std::max(vmax, pt.second);
        }
    }
    double span = std::max({umax - umin, vmax - vmin, 1e-9});
    double sc = 65536.0 / span;
    double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
    std::vector<VkPolyPt2> pts2;
    std::vector<VkPolyLoop2> lps2;
    for (size_t li = 0; li < polys.size(); li++) {
        lps2.push_back({pts2.size(), polys[li].size()});
        for (const auto &pt : polys[li]) {
            pts2.push_back({(int64_t)std::llround((pt.first - uc) * sc),
                            (int64_t)std::llround((pt.second - vc) * sc)});
        }
    }
    if (!vkcad3d_exact_verified && lps2.size() <= BREP_VKCAD3D_MAX_LOOPS2D
        && pts2.size() <= BREP_VKCAD3D_MAX_SEGS2D) {
        double psc = 8192.0 / span;
        std::vector<BrepVkcad3dLoop2D> plps;
        std::vector<BrepVkcad3dSeg2D>  psegs;
        bool p_ok = true;
        for (size_t li = 0; li < polys.size() && p_ok; li++) {
            const auto &pl = polys[li];
            if (pl.size() < 3) { p_ok = false; break; }
            uint64_t st = psegs.size();
            for (size_t k = 0; k < pl.size(); k++) {
                size_t kn = (k + 1) % pl.size();
                int64_t x0 = (int64_t)std::llround((pl[k].first - uc) * psc);
                int64_t y0 = (int64_t)std::llround((pl[k].second - vc) * psc);
                int64_t x1 = (int64_t)std::llround((pl[kn].first - uc) * psc);
                int64_t y1 = (int64_t)std::llround((pl[kn].second - vc) * psc);
                if (x0 == x1 && y0 == y1) { p_ok = false; break; }
                psegs.push_back({BREP_VKCAD3D_SEG_LINE, li, x0, y0, x1, y1, 0, 0, 0, 1ULL});
            }
            plps.push_back({st, pl.size(), (li > 0) ? 1ULL : 0ULL, 0ULL});
        }
        if (p_ok) {
            count_x64();
            if (leanqbe_brep_vkcad3d_check_2d_loop_simple(
                    plps.data(), plps.size(), psegs.data(), psegs.size(),
                    require_positive_area ? 1ULL : 0ULL) != BREP_VKCAD3D_OK) {
                return fail(err, "sampled 2D polygon rejected fail-closed by verified vkcad3d_check_2d_loop_simple");
            }
        }
    }
    std::vector<VkPolyTri2> tris;
    int64_t a2 = 0;
    if (!earclip_face_2d(pts2, lps2, tris, a2))
        return fail(err, "2D analytic contour failed verified earclip_face_2d simplicity check");
    if (require_positive_area && a2 <= 0)
        return fail(err, "2D analytic contour has non-positive signed area (reversed or degenerate)");
    return true;
}

/* ============================================================================
 * C. [P0-1 / Wave G5] Verified Closed-Form Convex Containment (`B ⊂ int(A)`)
 *    Delegates LIVE to kernel-verified `leanqbe_brep_vkcad3d_check_convex_containment`
 *    using conservative integer enclosures (`A_int ⊂ A`, `B ⊂ B_int`) and exact
 *    orthonormal frames (`haOrtho` / `hbOrtho`).
 * ============================================================================ */

inline bool vkcad3d_ortho_frame_ok(int64_t ux, int64_t uy, int64_t uz,
                                   int64_t vx, int64_t vy, int64_t vz,
                                   int64_t wx, int64_t wy, int64_t wz, uint64_t s) {
    if (s < 1ULL || s > BREP_VKAB_FRAME_SCALE_MAX) return false;
    int64_t s2 = (int64_t)s * (int64_t)s;
    return (ux*ux + uy*uy + uz*uz == s2) && (vx*vx + vy*vy + vz*vz == s2)
        && (wx*wx + wy*wy + wz*wz == s2) && (ux*vx + uy*vy + uz*vz == 0)
        && (vx*wx + vy*wy + vz*wz == 0) && (wx*ux + wy*uy + wz*uz == 0);
}

inline bool vkcad3d_extract_exact_frame(const StrictAnalyticSolid &sol, uint32_t surf_kind,
                                        VkabIntFrame &out) {
    auto match_fr = [&](const VkabIntFrame &fr) -> bool {
        if (!vkcad3d_ortho_frame_ok(fr.u[0], fr.u[1], fr.u[2], fr.v[0], fr.v[1], fr.v[2],
                                    fr.w[0], fr.w[1], fr.w[2], fr.s))
            return false;
        double inv = 1.0 / (double)fr.s;
        for (int k = 0; k < 3; k++) {
            if (std::abs(fr.u[k] * inv - sol.u[k]) > 1e-8
                || std::abs(fr.v[k] * inv - sol.v[k]) > 1e-8
                || std::abs(fr.w[k] * inv - sol.w[k]) > 1e-8)
                return false;
        }
        return true;
    };
    for (const auto &sf : sol.surfs) {
        if (sf.kind != surf_kind) continue;
        VkabIntFrame fr{{sf.ux, sf.uy, sf.uz}, {sf.vx, sf.vy, sf.vz}, {sf.wx, sf.wy, sf.wz}, sf.frame_scale};
        if (match_fr(fr)) { out = fr; return true; }
    }
    std::string ign;
    VkabIntFrame snapped{};
    if (snap_vkab_frame(sol.u, sol.v, sol.w, snapped, ign) && match_fr(snapped)) {
        out = snapped; return true;
    }
    return false;
}

inline bool strictly_contained_in_convex_analytic(const StrictAnalyticSolid &a,
                                                  const StrictAnalyticSolid &b,
                                                  double eps = 1e-4) {
    if (a.solids.size() != 1u || a.shells.size() != 1u || !std::isfinite(eps) || eps < 0.0)
        return false;
    if (a.prim_kind != AnalyticPrimKind::BOX
        && a.prim_kind != AnalyticPrimKind::CYLINDER
        && a.prim_kind != AnalyticPrimKind::SPHERE)
        return false;

    double max_abs = eps;
    for (int k = 0; k < 3; k++) {
        max_abs = std::max({max_abs, std::abs(a.bbox_min[k]), std::abs(a.bbox_max[k]),
                            std::abs(b.bbox_min[k]), std::abs(b.bbox_max[k]),
                            std::abs(a.orig[k]), std::abs(b.orig[k])});
    }
    max_abs = std::max({max_abs, std::abs(a.r1), std::abs(a.r2), std::abs(a.z0), std::abs(a.z1),
                        std::abs(b.r1), std::abs(b.r2), std::abs(b.z0), std::abs(b.z1)});
    if (!std::isfinite(max_abs)) return false;

    static constexpr int64_t kGds[] = {1000, 500, 200, 100, 50, 20, 10, 4, 2, 1};
    int64_t gd = 0;
    for (int64_t cand : kGds) {
        if (max_abs * (double)cand + 4.0 <= (double)BREP_VKCAD3D_COORD_BOUND) {
            gd = cand; break;
        }
    }
    if (gd <= 0) return false;
    const double gdf = (double)gd;

    auto set_id_frame = [](BrepVkcad3dPrimDesc &p) {
        p.frame_scale = 1ULL;
        p.ux = 1; p.uy = 0; p.uz = 0;
        p.vx = 0; p.vy = 1; p.vz = 0;
        p.wx = 0; p.wy = 0; p.wz = 1;
    };
    auto set_fr = [](BrepVkcad3dPrimDesc &p, const VkabIntFrame &fr) {
        p.frame_scale = fr.s;
        p.ux = fr.u[0]; p.uy = fr.u[1]; p.uz = fr.u[2];
        p.vx = fr.v[0]; p.vy = fr.v[1]; p.vz = fr.v[2];
        p.wx = fr.w[0]; p.wy = fr.w[1]; p.wz = fr.w[2];
    };
    auto round_origin = [&](const double orig[3], int64_t &cx, int64_t &cy, int64_t &cz) -> double {
        cx = (int64_t)std::llround(orig[0] * gdf);
        cy = (int64_t)std::llround(orig[1] * gdf);
        cz = (int64_t)std::llround(orig[2] * gdf);
        double dx = (double)cx / gdf - orig[0];
        double dy = (double)cy / gdf - orig[1];
        double dz = (double)cz / gdf - orig[2];
        return std::sqrt(dx*dx + dy*dy + dz*dz);
    };

    /* Conservative inner-shrunk outer primitive `pa` (`pa ⊂ A`) with exact orthonormal frame (`haOrtho`). */
    BrepVkcad3dPrimDesc pa{};
    set_id_frame(pa);
    if (a.prim_kind == AnalyticPrimKind::BOX) {
        pa.kind = BREP_VKCAD3D_PRIM_BOX;
        pa.bmin_x = (int64_t)std::ceil(a.bbox_min[0] * gdf - 1e-9);
        pa.bmin_y = (int64_t)std::ceil(a.bbox_min[1] * gdf - 1e-9);
        pa.bmin_z = (int64_t)std::ceil(a.bbox_min[2] * gdf - 1e-9);
        pa.bmax_x = (int64_t)std::floor(a.bbox_max[0] * gdf + 1e-9);
        pa.bmax_y = (int64_t)std::floor(a.bbox_max[1] * gdf + 1e-9);
        pa.bmax_z = (int64_t)std::floor(a.bbox_max[2] * gdf + 1e-9);
    } else if (a.prim_kind == AnalyticPrimKind::SPHERE) {
        pa.kind = BREP_VKCAD3D_PRIM_SPHERE;
        double dc = round_origin(a.orig, pa.cx, pa.cy, pa.cz);
        pa.r1 = (int64_t)std::floor((a.r1 - dc) * gdf + 1e-9);
        pa.bmin_x = pa.cx - pa.r1; pa.bmax_x = pa.cx + pa.r1;
        pa.bmin_y = pa.cy - pa.r1; pa.bmax_y = pa.cy + pa.r1;
        pa.bmin_z = pa.cz - pa.r1; pa.bmax_z = pa.cz + pa.r1;
    } else {
        VkabIntFrame fr{};
        if (!vkcad3d_extract_exact_frame(a, BREP_VKAB_SURF_CYLINDER, fr)) return false;
        pa.kind = BREP_VKCAD3D_PRIM_CYLINDER;
        set_fr(pa, fr);
        double dc = round_origin(a.orig, pa.cx, pa.cy, pa.cz);
        pa.r1 = (int64_t)std::floor((a.r1 - dc) * gdf + 1e-9);
        pa.z0 = (int64_t)std::ceil((a.z0 + dc) * gdf - 1e-9);
        pa.z1 = (int64_t)std::floor((a.z1 - dc) * gdf + 1e-9);
        pa.bmin_x = (int64_t)std::ceil(a.bbox_min[0] * gdf - 1e-9);
        pa.bmin_y = (int64_t)std::ceil(a.bbox_min[1] * gdf - 1e-9);
        pa.bmin_z = (int64_t)std::ceil(a.bbox_min[2] * gdf - 1e-9);
        pa.bmax_x = (int64_t)std::floor(a.bbox_max[0] * gdf + 1e-9);
        pa.bmax_y = (int64_t)std::floor(a.bbox_max[1] * gdf + 1e-9);
        pa.bmax_z = (int64_t)std::floor(a.bbox_max[2] * gdf + 1e-9);
    }

    /* Conservative outer-expanded inner primitive `pb` (`B ⊂ pb`) with exact orthonormal frame (`hbOrtho`). */
    BrepVkcad3dPrimDesc pb{};
    set_id_frame(pb);
    auto fill_b_aabb = [&]() {
        pb.bmin_x = (int64_t)std::floor(b.bbox_min[0] * gdf + 1e-9);
        pb.bmin_y = (int64_t)std::floor(b.bbox_min[1] * gdf + 1e-9);
        pb.bmin_z = (int64_t)std::floor(b.bbox_min[2] * gdf + 1e-9);
        pb.bmax_x = (int64_t)std::ceil(b.bbox_max[0] * gdf - 1e-9);
        pb.bmax_y = (int64_t)std::ceil(b.bbox_max[1] * gdf - 1e-9);
        pb.bmax_z = (int64_t)std::ceil(b.bbox_max[2] * gdf - 1e-9);
    };
    if (b.prim_kind == AnalyticPrimKind::SPHERE) {
        pb.kind = BREP_VKCAD3D_PRIM_SPHERE;
        double dc = round_origin(b.orig, pb.cx, pb.cy, pb.cz);
        pb.r1 = (int64_t)std::ceil((b.r1 + dc) * gdf - 1e-9);
        pb.bmin_x = pb.cx - pb.r1; pb.bmax_x = pb.cx + pb.r1;
        pb.bmin_y = pb.cy - pb.r1; pb.bmax_y = pb.cy + pb.r1;
        pb.bmin_z = pb.cz - pb.r1; pb.bmax_z = pb.cz + pb.r1;
    } else if (b.prim_kind == AnalyticPrimKind::CYLINDER || b.prim_kind == AnalyticPrimKind::HOLLOW_CYL) {
        VkabIntFrame fr{};
        if (vkcad3d_extract_exact_frame(b, BREP_VKAB_SURF_CYLINDER, fr)) {
            pb.kind = BREP_VKCAD3D_PRIM_CYLINDER;
            set_fr(pb, fr);
            double dc = round_origin(b.orig, pb.cx, pb.cy, pb.cz);
            pb.r1 = (int64_t)std::ceil((b.r1 + dc) * gdf - 1e-9);
            pb.z0 = (int64_t)std::floor((b.z0 - dc) * gdf + 1e-9);
            pb.z1 = (int64_t)std::ceil((b.z1 + dc) * gdf - 1e-9);
            int64_t sb = (int64_t)fr.s;
            auto cyl_lo = [&](int64_t c, int64_t w) -> int64_t {
                int64_t m = std::min(pb.z0 * w, pb.z1 * w) - sb * pb.r1;
                return c + ((m >= 0) ? (m / sb) : ((m - sb + 1) / sb));
            };
            auto cyl_hi = [&](int64_t c, int64_t w) -> int64_t {
                int64_t m = std::max(pb.z0 * w, pb.z1 * w) + sb * pb.r1;
                return c + ((m >= 0) ? ((m + sb - 1) / sb) : (m / sb));
            };
            pb.bmin_x = cyl_lo(pb.cx, pb.wx); pb.bmax_x = cyl_hi(pb.cx, pb.wx);
            pb.bmin_y = cyl_lo(pb.cy, pb.wy); pb.bmax_y = cyl_hi(pb.cy, pb.wy);
            pb.bmin_z = cyl_lo(pb.cz, pb.wz); pb.bmax_z = cyl_hi(pb.cz, pb.wz);
        } else {
            pb.kind = BREP_VKCAD3D_PRIM_BOX;
            fill_b_aabb();
        }
    } else if (b.prim_kind == AnalyticPrimKind::TORUS) {
        VkabIntFrame fr{};
        if (vkcad3d_extract_exact_frame(b, BREP_VKAB_SURF_TORUS, fr)) {
            pb.kind = BREP_VKCAD3D_PRIM_TORUS;
            set_fr(pb, fr);
            double dc = round_origin(b.orig, pb.cx, pb.cy, pb.cz);
            pb.r1 = (int64_t)std::llround(b.r1 * gdf);
            double dr1 = std::abs((double)pb.r1 / gdf - b.r1);
            pb.r2 = (int64_t)std::ceil((b.r2 + dc + dr1) * gdf - 1e-9);
            int64_t rad = pb.r1 + pb.r2;
            pb.bmin_x = pb.cx - rad; pb.bmax_x = pb.cx + rad;
            pb.bmin_y = pb.cy - rad; pb.bmax_y = pb.cy + rad;
            pb.bmin_z = pb.cz - rad; pb.bmax_z = pb.cz + rad;
        } else {
            pb.kind = BREP_VKCAD3D_PRIM_BOX;
            fill_b_aabb();
        }
    } else {
        pb.kind = BREP_VKCAD3D_PRIM_BOX;
        fill_b_aabb();
    }

    int64_t eps_int = (int64_t)std::ceil(eps * gdf);
    if (eps_int < 0 || eps_int > (int64_t)BREP_VKCAD3D_COORD_BOUND) return false;
    count_x64();
    return leanqbe_brep_vkcad3d_check_convex_containment(&pa, &pb, eps_int) == BREP_VKCAD3D_OK;
}

} // namespace dune3d::vkstrict
