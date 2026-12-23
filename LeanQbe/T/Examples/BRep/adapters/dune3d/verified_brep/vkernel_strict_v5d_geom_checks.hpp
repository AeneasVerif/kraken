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
 * `earclip_face_2d` triangulability of `loops` (`loops[0]` = outer CCW, `loops[1..]` = CW holes). */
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

    for (size_t li = 0; li < loops.size(); li++) {
        const auto &lp = loops[li];
        if (lp.is_circle) {
            if (!std::isfinite(lp.cx) || !std::isfinite(lp.cy) || !std::isfinite(lp.r) || !(lp.r > 1e-5))
                return fail(err, "degenerate or non-finite 2D circle loop");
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
                if (!s.is_arc) {
                    if (std::hypot(s.x1 - s.x0, s.y1 - s.y0) <= 1e-6)
                        return fail(err, "collapsed zero-length 2D line segment");
                    polys[li].emplace_back(s.x0, s.y0);
                } else {
                    if (!std::isfinite(s.cx) || !std::isfinite(s.cy) || !std::isfinite(s.r) || !(s.r > 1e-5))
                        return fail(err, "degenerate or non-finite 2D arc");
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

    /* Exact pairwise self-intersection & inter-loop crossing check across all primitives! */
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

    /* Verify strict hole nesting (every hole strictly inside outer loop & disjoint from other holes). */
    for (size_t h = 1; h < loops.size(); h++) {
        if (!loops[h].is_hole) return fail(err, "secondary loop must be marked as hole");
        if (polys[h].empty()) return fail(err, "empty hole polygon");
        if (!geom2d::pt_in_sampled_poly(polys[h][0].first, polys[h][0].second, polys[0]))
            return fail(err, "hole loop lies outside outer contour");
        for (size_t h2 = 1; h2 < loops.size(); h2++) {
            if (h != h2 && geom2d::pt_in_sampled_poly(polys[h][0].first, polys[h][0].second, polys[h2]))
                return fail(err, "nested hole inside hole rejected fail-closed");
        }
    }

    /* Cross-check via verified x64 `earclip_face_2d` on sampled 2D polygonalization! */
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
    std::vector<VkPolyTri2> tris;
    int64_t a2 = 0;
    if (!earclip_face_2d(pts2, lps2, tris, a2))
        return fail(err, "2D analytic contour failed verified earclip_face_2d simplicity check");
    if (require_positive_area && a2 <= 0)
        return fail(err, "2D analytic contour has non-positive signed area (reversed or degenerate)");
    return true;
}

/* ============================================================================
 * C. [P0-1] Exact Closed-Form Analytic Containment (`B ⊂ int(A)`)
 * ============================================================================ */

inline bool pt_strictly_inside_convex_a(const StrictAnalyticSolid &a, const double p[3], double margin) {
    if (a.prim_kind == AnalyticPrimKind::BOX) {
        for (int k = 0; k < 3; k++)
            if (!(p[k] > a.bbox_min[k] + margin && p[k] < a.bbox_max[k] - margin)) return false;
        return true;
    }
    if (a.prim_kind == AnalyticPrimKind::SPHERE) {
        double d = std::hypot(p[0] - a.orig[0], std::hypot(p[1] - a.orig[1], p[2] - a.orig[2]));
        return d < a.r1 - margin;
    }
    if (a.prim_kind == AnalyticPrimKind::CYLINDER) {
        double d[3] = {p[0] - a.orig[0], p[1] - a.orig[1], p[2] - a.orig[2]};
        double z = v3_dot(d, a.w);
        if (!(z > a.z0 + margin && z < a.z1 - margin)) return false;
        double perp[3] = {d[0] - z * a.w[0], d[1] - z * a.w[1], d[2] - z * a.w[2]};
        return std::sqrt(v3_dot(perp, perp)) < a.r1 - margin;
    }
    return false;
}

/* Exact check that cylinder `Cyl(orig, w, [z0, z1], R)` lies strictly inside convex `A`. */
inline bool cyl_envelope_strictly_inside_convex_a(const StrictAnalyticSolid &a,
                                                  const double orig[3], const double w[3],
                                                  double z0, double z1, double r, double eps) {
    double c0[3], c1[3];
    for (int k = 0; k < 3; k++) { c0[k] = orig[k] + z0 * w[k]; c1[k] = orig[k] + z1 * w[k]; }
    if (a.prim_kind == AnalyticPrimKind::BOX) {
        for (int k = 0; k < 3; k++) {
            double ext = r * std::sqrt(std::max(0.0, 1.0 - w[k] * w[k]));
            double lo = std::min(c0[k], c1[k]) - ext;
            double hi = std::max(c0[k], c1[k]) + ext;
            if (!(lo > a.bbox_min[k] + eps && hi < a.bbox_max[k] - eps)) return false;
        }
        return true;
    }
    if (a.prim_kind == AnalyticPrimKind::SPHERE) {
        for (const double *c : {c0, c1}) {
            double d[3] = {c[0] - a.orig[0], c[1] - a.orig[1], c[2] - a.orig[2]};
            double dp = v3_dot(d, w);
            double perp[3] = {d[0] - dp * w[0], d[1] - dp * w[1], d[2] - dp * w[2]};
            double dr = std::sqrt(v3_dot(perp, perp)) + r;
            if (!(std::hypot(dp, dr) < a.r1 - eps)) return false;
        }
        return true;
    }
    if (a.prim_kind == AnalyticPrimKind::CYLINDER) {
        double cos_th = v3_dot(w, a.w);
        double sin_th = std::sqrt(std::max(0.0, 1.0 - cos_th * cos_th));
        double ext_z = r * sin_th;
        for (const double *c : {c0, c1}) {
            double d[3] = {c[0] - a.orig[0], c[1] - a.orig[1], c[2] - a.orig[2]};
            double z = v3_dot(d, a.w);
            if (!(z - ext_z > a.z0 + eps && z + ext_z < a.z1 - eps)) return false;
            double perp[3] = {d[0] - z * a.w[0], d[1] - z * a.w[1], d[2] - z * a.w[2]};
            if (!(std::sqrt(v3_dot(perp, perp)) + r < a.r1 - eps)) return false;
        }
        return true;
    }
    return false;
}

/* [P0-1] Exact closed-form proof that solid `B` lies strictly inside convex single-shell `A`.
 * NEVER relies on sparse vertices alone; fails closed for non-convex `A` (TORUS, HOLLOW_CYL, etc.). */
inline bool strictly_contained_in_convex_analytic(const StrictAnalyticSolid &a,
                                                  const StrictAnalyticSolid &b,
                                                  double eps = 1e-4) {
    if (a.solids.size() != 1u || a.shells.size() != 1u) return false;
    if (a.prim_kind != AnalyticPrimKind::BOX
        && a.prim_kind != AnalyticPrimKind::CYLINDER
        && a.prim_kind != AnalyticPrimKind::SPHERE)
        return false;

    if (b.prim_kind == AnalyticPrimKind::SPHERE) {
        return pt_strictly_inside_convex_a(a, b.orig, b.r1 + eps);
    }
    if (b.prim_kind == AnalyticPrimKind::BOX) {
        for (int ix = 0; ix < 2; ix++)
            for (int iy = 0; iy < 2; iy++)
                for (int iz = 0; iz < 2; iz++) {
                    double p[3] = {ix ? b.bbox_max[0] : b.bbox_min[0],
                                   iy ? b.bbox_max[1] : b.bbox_min[1],
                                   iz ? b.bbox_max[2] : b.bbox_min[2]};
                    if (!pt_strictly_inside_convex_a(a, p, eps)) return false;
                }
        return true;
    }
    if (b.prim_kind == AnalyticPrimKind::CYLINDER || b.prim_kind == AnalyticPrimKind::HOLLOW_CYL) {
        return cyl_envelope_strictly_inside_convex_a(a, b.orig, b.w, b.z0, b.z1, b.r1, eps);
    }
    if (b.prim_kind == AnalyticPrimKind::TORUS) {
        if (a.prim_kind == AnalyticPrimKind::BOX) {
            for (int k = 0; k < 3; k++) {
                double ext = b.r1 * std::sqrt(std::max(0.0, 1.0 - b.w[k] * b.w[k])) + b.r2;
                if (!(b.orig[k] - ext > a.bbox_min[k] + eps && b.orig[k] + ext < a.bbox_max[k] - eps))
                    return false;
            }
            return true;
        }
        if (a.prim_kind == AnalyticPrimKind::SPHERE) {
            double d[3] = {b.orig[0] - a.orig[0], b.orig[1] - a.orig[1], b.orig[2] - a.orig[2]};
            double dp = v3_dot(d, b.w);
            double perp[3] = {d[0] - dp * b.w[0], d[1] - dp * b.w[1], d[2] - dp * b.w[2]};
            double max_d = std::hypot(dp, std::sqrt(v3_dot(perp, perp)) + b.r1) + b.r2;
            return max_d < a.r1 - eps;
        }
        return cyl_envelope_strictly_inside_convex_a(a, b.orig, b.w, -b.r2, b.r2, b.r1 + b.r2, eps);
    }

    /* General B: sound sufficient check via all 8 corners of B's exact perpendicular AABB! */
    for (int ix = 0; ix < 2; ix++)
        for (int iy = 0; iy < 2; iy++)
            for (int iz = 0; iz < 2; iz++) {
                double p[3] = {ix ? b.bbox_max[0] : b.bbox_min[0],
                               iy ? b.bbox_max[1] : b.bbox_min[1],
                               iz ? b.bbox_max[2] : b.bbox_min[2]};
                if (!pt_strictly_inside_convex_a(a, p, eps)) return false;
            }
    return true;
}

} // namespace dune3d::vkstrict
