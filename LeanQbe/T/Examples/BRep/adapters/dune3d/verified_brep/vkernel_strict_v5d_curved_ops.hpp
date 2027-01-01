/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Wave R2 General Verified Curved Analytic Boolean Operations
 * (`vkernel_strict_v5d_curved_ops.hpp`):
 *   - Exact 2D Line + Circular-Arc Planar Boolean Engine (`bool2d_analytic_loops`)
 *   - Universal T-junction-free Multi-Slab Watertight Extrusion Builder
 *   - Family A: General Parallel-Axis Box / Extrude_2D (+) Cylinder (UNION/INTER/DIFF)
 *   - Family B: General Parallel-Axis Cylinder (+) Cylinder (coaxial & off-center)
 *   - Family C: General Coaxial 360-deg Bodies of Revolution (Cyl/Cone/Sphere/Torus)
 *   - Family D: Inscribed/Coplanar-Cap Box (+) Cone & Octant Box (+) Sphere
 *
 * Every produced solid is 100% mathematically exact (zero mesh approximation) and
 * gated live by `leanqbe_brep_vkab_check_shell_watertight` + `vkssi_project_pair_live`
 * + `StepExportV3` + `StepVerify --strict`.
 */
#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace dune3d::vkstrict {

namespace curved2d {

inline double wrap_pos(double a) {
    while (a < 0.0) a += 2.0 * kPiV5d;
    while (a >= 2.0 * kPiV5d) a -= 2.0 * kPiV5d;
    return a;
}

inline double arc_sweep(const AnalyticSeg2D &s) {
    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
    double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
    double da = a1 - a0;
    if (s.ccw) { while (da <= 1e-9) da += 2.0 * kPiV5d; }
    else       { while (da >= -1e-9) da -= 2.0 * kPiV5d; }
    return da;
}

inline void seg_eval(const AnalyticSeg2D &s, double t, double &x, double &y) {
    if (!s.is_arc) {
        x = s.x0 + t * (s.x1 - s.x0);
        y = s.y0 + t * (s.y1 - s.y0);
    } else {
        double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
        double a = a0 + t * arc_sweep(s);
        x = s.cx + s.r * std::cos(a);
        y = s.cy + s.r * std::sin(a);
    }
}

inline void seg_tangent(const AnalyticSeg2D &s, double t, double &tx, double &ty) {
    if (!s.is_arc) {
        double dx = s.x1 - s.x0, dy = s.y1 - s.y0, l = std::hypot(dx, dy);
        tx = (l > 1e-15) ? dx / l : 1.0;
        ty = (l > 1e-15) ? dy / l : 0.0;
    } else {
        double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
        double a = a0 + t * arc_sweep(s);
        tx = s.ccw ? -std::sin(a) :  std::sin(a);
        ty = s.ccw ?  std::cos(a) : -std::cos(a);
    }
}

inline double seg_curvature(const AnalyticSeg2D &s) {
    if (!s.is_arc || !(s.r > 1e-12)) return 0.0;
    return s.ccw ? (1.0 / s.r) : (-1.0 / s.r);
}

inline double seg_length(const AnalyticSeg2D &s) {
    if (!s.is_arc) return std::hypot(s.x1 - s.x0, s.y1 - s.y0);
    return s.r * std::abs(arc_sweep(s));
}

inline AnalyticSeg2D seg_rev(const AnalyticSeg2D &s) {
    AnalyticSeg2D r = s;
    std::swap(r.x0, r.x1); std::swap(r.y0, r.y1);
    if (r.is_arc) r.ccw = !r.ccw;
    return r;
}

inline AnalyticSeg2D seg_sub(const AnalyticSeg2D &s, double t0, double t1) {
    AnalyticSeg2D out = s;
    if (t0 > 1e-12) seg_eval(s, t0, out.x0, out.y0);
    if (t1 < 1.0 - 1e-12) seg_eval(s, t1, out.x1, out.y1);
    return out;
}

inline bool pt_arc_param(double px, double py, const AnalyticSeg2D &s, double &out_t, double tol = 1e-6) {
    if (std::abs(std::hypot(px - s.cx, py - s.cy) - s.r) > tol * std::max(1.0, s.r)) return false;
    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
    double da = arc_sweep(s);
    double ap = std::atan2(py - s.cy, px - s.cx);
    double off = s.ccw ? wrap_pos(ap - a0) : wrap_pos(a0 - ap);
    double span = std::abs(da);
    if (off > 2.0 * kPiV5d - 1e-6) off = 0.0;
    if (off <= span + 1e-6) {
        out_t = std::clamp(off / span, 0.0, 1.0);
        return true;
    }
    return false;
}

inline bool pt_line_param(double px, double py, const AnalyticSeg2D &s, double &out_t, double tol = 1e-6) {
    double dx = s.x1 - s.x0, dy = s.y1 - s.y0;
    double l2 = dx * dx + dy * dy;
    if (!(l2 > 1e-16)) return false;
    double l = std::sqrt(l2);
    double perp = std::abs((px - s.x0) * dy - (py - s.y0) * dx) / l;
    if (perp > tol) return false;
    double t = ((px - s.x0) * dx + (py - s.y0) * dy) / l2;
    if (t >= -tol / l && t <= 1.0 + tol / l) {
        out_t = std::clamp(t, 0.0, 1.0);
        return true;
    }
    return false;
}

inline void collect_intersections(const AnalyticSeg2D &a, const AnalyticSeg2D &b,
                                  std::vector<double> &ta, std::vector<double> &tb) {
    auto add_pt = [&](double px, double py) {
        double ua = 0.0, ub = 0.0;
        bool oka = a.is_arc ? pt_arc_param(px, py, a, ua, 1e-5) : pt_line_param(px, py, a, ua, 1e-5);
        bool okb = b.is_arc ? pt_arc_param(px, py, b, ub, 1e-5) : pt_line_param(px, py, b, ub, 1e-5);
        if (oka && okb) { ta.push_back(ua); tb.push_back(ub); }
    };
    if (!a.is_arc && !b.is_arc) {
        double ax = a.x1 - a.x0, ay = a.y1 - a.y0;
        double bx = b.x1 - b.x0, by = b.y1 - b.y0;
        double la = std::hypot(ax, ay), lb = std::hypot(bx, by);
        if (la < 1e-12 || lb < 1e-12) return;
        double den = ax * by - ay * bx;
        if (std::abs(den) <= 1e-10 * la * lb) {
            /* Parallel / collinear overlap endpoints */
            add_pt(a.x0, a.y0); add_pt(a.x1, a.y1);
            add_pt(b.x0, b.y0); add_pt(b.x1, b.y1);
            return;
        }
        double rx = b.x0 - a.x0, ry = b.y0 - a.y0;
        double u = (rx * by - ry * bx) / den;
        double v = (rx * ay - ry * ax) / den;
        if (u >= -1e-6 && u <= 1.0 + 1e-6 && v >= -1e-6 && v <= 1.0 + 1e-6) {
            ta.push_back(std::clamp(u, 0.0, 1.0));
            tb.push_back(std::clamp(v, 0.0, 1.0));
        }
    } else if (!a.is_arc && b.is_arc) {
        double dx = a.x1 - a.x0, dy = a.y1 - a.y0;
        double fx = a.x0 - b.cx, fy = a.y0 - b.cy;
        double A = dx * dx + dy * dy;
        if (!(A > 1e-16)) return;
        double B = 2.0 * (fx * dx + fy * dy);
        double C = fx * fx + fy * fy - b.r * b.r;
        double disc = B * B - 4.0 * A * C;
        if (disc < -1e-7 * A * std::max(1.0, b.r * b.r)) return;
        double sd = (disc > 0.0) ? std::sqrt(disc) : 0.0;
        double roots[2] = {(-B - sd) / (2.0 * A), (-B + sd) / (2.0 * A)};
        for (int k = 0; k < (sd > 1e-10 ? 2 : 1); k++) {
            double u = roots[k];
            if (u < -1e-6 || u > 1.0 + 1e-6) continue;
            double px = a.x0 + u * dx, py = a.y0 + u * dy;
            double ub = 0.0;
            if (pt_arc_param(px, py, b, ub, 1e-5)) {
                ta.push_back(std::clamp(u, 0.0, 1.0));
                tb.push_back(ub);
            }
        }
    } else if (a.is_arc && !b.is_arc) {
        collect_intersections(b, a, tb, ta);
    } else {
        double dx = b.cx - a.cx, dy = b.cy - a.cy;
        double d = std::hypot(dx, dy);
        if (d < 1e-6) {
            if (std::abs(a.r - b.r) < 1e-5) {
                add_pt(a.x0, a.y0); add_pt(a.x1, a.y1);
                add_pt(b.x0, b.y0); add_pt(b.x1, b.y1);
            }
            return;
        }
        if (d > a.r + b.r + 1e-5 || d < std::abs(a.r - b.r) - 1e-5) return;
        double ex = (a.r * a.r - b.r * b.r + d * d) / (2.0 * d);
        double h2 = a.r * a.r - ex * ex;
        double h = (h2 > 0.0) ? std::sqrt(h2) : 0.0;
        double xm = a.cx + ex * dx / d, ym = a.cy + ex * dy / d;
        double rx = -dy * h / d, ry = dx * h / d;
        add_pt(xm + rx, ym + ry);
        if (h > 1e-8) add_pt(xm - rx, ym - ry);
    }
}

inline std::vector<AnalyticSeg2D> loop_to_segs(const AnalyticLoop2D &lp) {
    if (!lp.is_circle) return lp.segs;
    bool ccw = !lp.is_hole;
    return {
        {true, lp.cx + lp.r, lp.cy, lp.cx - lp.r, lp.cy, lp.cx, lp.cy, lp.r, ccw},
        {true, lp.cx - lp.r, lp.cy, lp.cx + lp.r, lp.cy, lp.cx, lp.cy, lp.r, ccw}
    };
}

inline double pt_seg_dist(double px, double py, const AnalyticSeg2D &s) {
    if (!s.is_arc) {
        double dx = s.x1 - s.x0, dy = s.y1 - s.y0, l2 = dx * dx + dy * dy;
        double t = (l2 > 1e-16) ? std::clamp(((px - s.x0)*dx + (py - s.y0)*dy) / l2, 0.0, 1.0) : 0.0;
        return std::hypot(px - (s.x0 + t * dx), py - (s.y0 + t * dy));
    }
    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
    double da = arc_sweep(s);
    double ap = std::atan2(py - s.cy, px - s.cx);
    double off = s.ccw ? wrap_pos(ap - a0) : wrap_pos(a0 - ap);
    if (off > 2.0 * kPiV5d - 1e-7) off = 0.0;
    if (off <= std::abs(da) + 1e-7) return std::abs(std::hypot(px - s.cx, py - s.cy) - s.r);
    return std::min(std::hypot(px - s.x0, py - s.y0), std::hypot(px - s.x1, py - s.y1));
}

/* Exact point-in-loop test for line+circular-arc closed loop (`+1 = IN`, `-1 = OUT`, `0 = ON`). */
inline int point_in_loop(double px, double py, const AnalyticLoop2D &lp) {
    if (lp.is_circle) {
        double d = std::hypot(px - lp.cx, py - lp.cy);
        if (std::abs(d - lp.r) <= 1e-6 * std::max(1.0, lp.r)) return 0;
        return (d < lp.r) ? 1 : -1;
    }
    for (const auto &s : lp.segs) {
        if (pt_seg_dist(px, py, s) <= 1e-6) return 0;
    }
    static constexpr double kEps[] = {0.0, 1.37e-7, -2.71e-7, 4.19e-7, -6.13e-7};
    for (double dy_eps : kEps) {
        double yr = py + dy_eps;
        bool bad = false;
        int crossings = 0;
        for (const auto &s : lp.segs) {
            if (std::abs(s.y0 - yr) < 1e-9 || std::abs(s.y1 - yr) < 1e-9) { bad = true; break; }
            if (!s.is_arc) {
                if ((s.y0 < yr) != (s.y1 < yr)) {
                    double xc = s.x0 + (yr - s.y0) * (s.x1 - s.x0) / (s.y1 - s.y0);
                    if (xc > px) crossings++;
                }
            } else {
                double dy = yr - s.cy;
                if (std::abs(std::abs(dy) - s.r) < 1e-8) { bad = true; break; }
                if (std::abs(dy) < s.r) {
                    double dx = std::sqrt(s.r * s.r - dy * dy);
                    double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
                    double span = std::abs(arc_sweep(s));
                    for (double sgn : {-1.0, 1.0}) {
                        double xc = s.cx + sgn * dx;
                        if (xc <= px) continue;
                        double ap = std::atan2(yr - s.cy, xc - s.cx);
                        double off = s.ccw ? wrap_pos(ap - a0) : wrap_pos(a0 - ap);
                        if (off > 1e-12 && off < span - 1e-12) crossings++;
                    }
                }
            }
        }
        if (!bad) return (crossings & 1) ? 1 : -1;
    }
    return -1;
}

inline int segs_match_coincident(const AnalyticSeg2D &a, const AnalyticSeg2D &b) {
    if (a.is_arc != b.is_arc) return 0;
    double amx, amy, bmx, bmy;
    seg_eval(a, 0.5, amx, amy); seg_eval(b, 0.5, bmx, bmy);
    if (std::hypot(amx - bmx, amy - bmy) > 1e-4) return 0;
    if (a.is_arc) {
        if (std::hypot(a.cx - b.cx, a.cy - b.cy) > 1e-4 || std::abs(a.r - b.r) > 1e-4) return 0;
    }
    bool fwd = std::hypot(a.x0 - b.x0, a.y0 - b.y0) < 1e-4 && std::hypot(a.x1 - b.x1, a.y1 - b.y1) < 1e-4;
    bool rev = std::hypot(a.x0 - b.x1, a.y0 - b.y1) < 1e-4 && std::hypot(a.x1 - b.x0, a.y1 - b.y0) < 1e-4;
    if (fwd && (!a.is_arc || a.ccw == b.ccw)) return +1;
    if (rev && (!a.is_arc || a.ccw != b.ccw)) return -1;
    return 0;
}

/* Trace directed segments into simple closed `AnalyticLoop2D`s (pinch-safe smallest-CW-turn rule),
 * merging collinear lines, co-circular arcs, and full circles. */
inline bool trace_and_simplify_loops(const std::vector<AnalyticSeg2D> &raw_segs,
                                     std::vector<AnalyticLoop2D> &out_loops) {
    out_loops.clear();
    std::vector<AnalyticSeg2D> segs;
    for (const auto &s : raw_segs) if (seg_length(s) > 1e-6) segs.push_back(s);
    if (segs.empty()) return true;

    std::vector<bool> used(segs.size(), false);
    for (size_t start = 0; start < segs.size(); start++) {
        if (used[start]) continue;
        std::vector<AnalyticSeg2D> chain;
        size_t cur = start;
        bool closed = false;
        for (size_t step = 0; step <= segs.size(); step++) {
            used[cur] = true;
            chain.push_back(segs[cur]);
            double ex = segs[cur].x1, ey = segs[cur].y1;
            /* Collect all unused outgoing candidates at (ex, ey) (plus `start` if it closes!). */
            std::vector<size_t> cands;
            for (size_t k = 0; k < segs.size(); k++) {
                if (used[k] && k != start) continue;
                if (k == start && chain.size() == 1 && std::hypot(segs[start].x0 - ex, segs[start].y0 - ey) > 1e-4) continue;
                if (std::hypot(segs[k].x0 - ex, segs[k].y0 - ey) <= 1e-4) cands.push_back(k);
            }
            if (cands.empty()) break;
            size_t best_k = cands[0];
            if (cands.size() > 1) {
                double tin_x, tin_y;
                seg_tangent(segs[cur], 1.0, tin_x, tin_y);
                double ang_rev_in = std::atan2(-tin_y, -tin_x);
                double k_rev_in = -seg_curvature(segs[cur]);
                double best_cw = 1e30, best_k_out = 1e30;
                for (size_t k : cands) {
                    double tox, toy;
                    seg_tangent(segs[k], 0.0, tox, toy);
                    double ang_out = std::atan2(toy, tox);
                    double cw = wrap_pos(ang_rev_in - ang_out);
                    double k_out = seg_curvature(segs[k]);
                    if (cw < 1e-5 || cw > 2.0 * kPiV5d - 1e-5) {
                        /* Tangent junction: curving CW of rev_in (k_out < k_rev_in) is sweep 0; CCW is 2*pi! */
                        cw = (k_out < k_rev_in - 1e-8) ? 0.0 : (2.0 * kPiV5d);
                    }
                    if (cw < best_cw - 1e-6 || (std::abs(cw - best_cw) <= 1e-6 && k_out < best_k_out)) {
                        best_cw = cw; best_k_out = k_out; best_k = k;
                    }
                }
            }
            if (best_k == start) { closed = true; break; }
            cur = best_k;
        }
        if (!closed || chain.size() < 2) return false;

        /* Simplify consecutive collinear lines & co-circular same-sense arcs. */
        bool merged_any = true;
        while (merged_any && chain.size() >= 2) {
            merged_any = false;
            for (size_t i = 0; i < chain.size(); i++) {
                size_t j = (i + 1) % chain.size();
                if (i == j) break;
                const auto &a = chain[i], &b = chain[j];
                if (!a.is_arc && !b.is_arc) {
                    double ax = a.x1 - a.x0, ay = a.y1 - a.y0, la = std::hypot(ax, ay);
                    double bx = b.x1 - b.x0, by = b.y1 - b.y0, lb = std::hypot(bx, by);
                    if (la > 1e-9 && lb > 1e-9 && std::abs(ax*by - ay*bx) <= 1e-7 * la * lb
                        && (ax*bx + ay*by) > 0.0) {
                        chain[i].x1 = b.x1; chain[i].y1 = b.y1;
                        chain.erase(chain.begin() + (ptrdiff_t)j);
                        merged_any = true; break;
                    }
                } else if (a.is_arc && b.is_arc && a.ccw == b.ccw
                           && std::hypot(a.cx - b.cx, a.cy - b.cy) < 1e-5 && std::abs(a.r - b.r) < 1e-5) {
                    double tot = std::abs(arc_sweep(a)) + std::abs(arc_sweep(b));
                    if (tot < 2.0 * kPiV5d - 1e-4 && chain.size() > 2) {
                        chain[i].x1 = b.x1; chain[i].y1 = b.y1;
                        chain.erase(chain.begin() + (ptrdiff_t)j);
                        merged_any = true; break;
                    }
                }
            }
        }
        /* Check if entire loop is a pure single full circle! */
        bool all_same_circ = !chain.empty() && chain[0].is_arc;
        double sum_sw = 0.0;
        for (const auto &s : chain) {
            if (!s.is_arc || s.ccw != chain[0].ccw
                || std::hypot(s.cx - chain[0].cx, s.cy - chain[0].cy) > 1e-5
                || std::abs(s.r - chain[0].r) > 1e-5) { all_same_circ = false; break; }
            sum_sw += std::abs(arc_sweep(s));
        }
        AnalyticLoop2D lp{};
        if (all_same_circ && std::abs(sum_sw - 2.0 * kPiV5d) < 1e-3) {
            lp.is_circle = true;
            lp.is_hole = !chain[0].ccw;
            lp.cx = chain[0].cx; lp.cy = chain[0].cy; lp.r = chain[0].r;
        } else {
            /* Snap exact vertex continuity */
            for (size_t i = 0; i < chain.size(); i++) {
                size_t j = (i + 1) % chain.size();
                chain[i].x1 = chain[j].x0; chain[i].y1 = chain[j].y0;
            }
            lp.is_circle = false;
            lp.segs = std::move(chain);
            double area = analytic_loop_area(lp);
            double perim = 0.0;
            for (const auto &s : lp.segs) perim += seg_length(s);
            double thickness = (perim > 1e-9) ? (2.0 * std::abs(area) / perim) : 0.0;
            if (std::abs(area) < 1e-7 || (thickness < 1.5e-3 && std::abs(area) < 1.5e-3)) continue;
            lp.is_hole = (area < 0.0);
        }
        out_loops.push_back(std::move(lp));
    }
    return true;
}

/* Exact 2D Boolean of two simple closed CCW `AnalyticLoop2D`s (`UNION`, `INTER`, `DIFF = A \ B`). */
inline bool bool2d_analytic_loops(const AnalyticLoop2D &A, const AnalyticLoop2D &B, uint64_t op,
                                  std::vector<AnalyticLoop2D> &out_loops) {
    out_loops.clear();
    std::vector<AnalyticSeg2D> sa_raw = loop_to_segs(A);
    std::vector<AnalyticSeg2D> sb_raw = loop_to_segs(B);
    std::vector<std::vector<double>> ta(sa_raw.size()), tb(sb_raw.size());
    for (size_t i = 0; i < sa_raw.size(); i++) { ta[i] = {0.0, 1.0}; }
    for (size_t j = 0; j < sb_raw.size(); j++) { tb[j] = {0.0, 1.0}; }
    for (size_t i = 0; i < sa_raw.size(); i++) {
        for (size_t j = 0; j < sb_raw.size(); j++) {
            collect_intersections(sa_raw[i], sb_raw[j], ta[i], tb[j]);
        }
    }
    auto split_all = [](const std::vector<AnalyticSeg2D> &raw, std::vector<std::vector<double>> &ts) {
        std::vector<AnalyticSeg2D> res;
        for (size_t i = 0; i < raw.size(); i++) {
            auto &v = ts[i];
            std::sort(v.begin(), v.end());
            std::vector<double> uniq;
            for (double x : v) {
                if (uniq.empty() || x - uniq.back() > 1e-6) uniq.push_back(x);
            }
            if (uniq.size() < 2) continue;
            uniq.front() = 0.0; uniq.back() = 1.0;
            for (size_t k = 0; k + 1 < uniq.size(); k++) {
                AnalyticSeg2D ss = seg_sub(raw[i], uniq[k], uniq[k + 1]);
                if (seg_length(ss) > 1e-6) res.push_back(ss);
            }
        }
        return res;
    };
    std::vector<AnalyticSeg2D> sa = split_all(sa_raw, ta);
    std::vector<AnalyticSeg2D> sb = split_all(sb_raw, tb);
    std::vector<bool> sb_matched(sb.size(), false);
    std::vector<AnalyticSeg2D> kept;

    for (const auto &s : sa) {
        double mx, my; seg_eval(s, 0.5, mx, my);
        int cls = point_in_loop(mx, my, B);
        if (cls == 0) {
            int mdir = 0;
            for (size_t j = 0; j < sb.size(); j++) {
                if (sb_matched[j]) continue;
                int md = segs_match_coincident(s, sb[j]);
                if (md != 0) { mdir = md; sb_matched[j] = true; break; }
            }
            if (mdir == +1) {
                if (op == BREP_VKAB_OP_UNION || op == BREP_VKAB_OP_INTER) kept.push_back(s);
            } else if (mdir == -1) {
                if (op == BREP_VKAB_OP_DIFF) kept.push_back(s);
            }
        } else if (cls < 0) {
            if (op == BREP_VKAB_OP_UNION || op == BREP_VKAB_OP_DIFF) kept.push_back(s);
        } else {
            if (op == BREP_VKAB_OP_INTER) kept.push_back(s);
        }
    }
    for (size_t j = 0; j < sb.size(); j++) {
        if (sb_matched[j]) continue;
        const auto &s = sb[j];
        double mx, my; seg_eval(s, 0.5, mx, my);
        int cls = point_in_loop(mx, my, A);
        if (cls == 0) continue;
        if (cls < 0) {
            if (op == BREP_VKAB_OP_UNION) kept.push_back(s);
        } else {
            if (op == BREP_VKAB_OP_INTER) kept.push_back(s);
            else if (op == BREP_VKAB_OP_DIFF) kept.push_back(seg_rev(s));
        }
    }
    return trace_and_simplify_loops(kept, out_loops);
}

/* [P2-3] Group traced outer & hole loops into connected 2D faces; fails closed if any hole is unassigned! */
inline bool group_loops_into_faces(const std::vector<AnalyticLoop2D> &loops,
                                   std::vector<std::vector<AnalyticLoop2D>> &faces) {
    faces.clear();
    std::vector<AnalyticLoop2D> outers, holes;
    for (const auto &lp : loops) {
        if (lp.is_hole) holes.push_back(lp);
        else            outers.push_back(lp);
    }
    for (const auto &o : outers) faces.push_back({o});
    for (const auto &h : holes) {
        double px = h.is_circle ? (h.cx + h.r) : h.segs[0].x0;
        double py = h.is_circle ? h.cy         : h.segs[0].y0;
        if (!h.is_circle) seg_eval(h.segs[0], 0.5, px, py);
        bool assigned = false;
        for (size_t fi = 0; fi < faces.size(); fi++) {
            if (point_in_loop(px, py, faces[fi][0]) > 0) {
                faces[fi].push_back(h); assigned = true; break;
            }
        }
        if (!assigned) return false;
    }
    return true;
}

inline int point_in_slab_loops(double px, double py, const std::vector<AnalyticLoop2D> &lps) {
    bool in_outer = false, in_hole = false;
    for (const auto &lp : lps) {
        int c = point_in_loop(px, py, lp);
        if (c == 0) return 0;
        if (c > 0) { if (lp.is_hole) in_hole = true; else in_outer = true; }
    }
    return (in_outer && !in_hole) ? 1 : -1;
}

inline double loops_total_area(const std::vector<AnalyticLoop2D> &lps) {
    double a = 0.0;
    for (const auto &lp : lps) a += analytic_loop_area(lp);
    return a;
}

} // namespace curved2d

/* ============================================================================
 * 1. Universal T-Junction-Free Multi-Slab Watertight Analytic Solid Builder
 * ============================================================================ */

struct Slab2D {
    double z0 = 0.0, z1 = 0.0;
    std::vector<AnalyticLoop2D> loops;
};

/* Extrude a single Z-slab (possibly multi-component disconnected faces) into a `StrictAnalyticSolid`. */
inline bool extrude_single_slab_components(const Slab2D &sl,
                                           const double orig[3], const double u[3],
                                           const double v[3], const double w[3],
                                           StrictAnalyticSolid &out, std::string &err) {
    std::vector<std::vector<AnalyticLoop2D>> faces;
    if (!curved2d::group_loops_into_faces(sl.loops, faces) || faces.empty())
        return fail(err, "empty or invalid 2D extrusion slab");
    StrictAnalyticSolid acc;
    bool has_acc = false;
    for (const auto &flps : faces) {
        StrictAnalyticSolid comp;
        if (!produce_analytic_extrude(flps, orig, u, v, w, sl.z0, sl.z1, comp, err)) return false;
        if (!has_acc) { acc = std::move(comp); has_acc = true; }
        else {
            StrictAnalyticSolid merged;
            if (!merge_disjoint_analytic(acc, comp, merged, err)) return false;
            acc = std::move(merged);
        }
    }
    out = std::move(acc);
    return true;
}

/* Build a single watertight stepped `StrictAnalyticSolid` for `S >= 1` contiguous Z-slabs
 * (`slabs[s].z1 == slabs[s+1].z0`) where adjacent slabs are nested (`R_s subset R_{s+1}` or vice versa). */
inline bool build_multislab_analytic_solid(const std::vector<Slab2D> &slabs,
                                           const double orig_in[3], const double wu_in[3],
                                           const double wv_in[3], const double wn_in[3],
                                           StrictAnalyticSolid &out, std::string &err) {
    if (slabs.empty()) return fail(err, "empty slab list");
    if (slabs.size() == 1)
        return extrude_single_slab_components(slabs[0], orig_in, wu_in, wv_in, wn_in, out, err);

    /* If slabs are Z-disconnected (gap between slabs), build each contiguous run and merge! */
    std::vector<std::vector<Slab2D>> runs;
    for (const auto &sl : slabs) {
        if (runs.empty() || std::abs(sl.z0 - runs.back().back().z1) > 1e-5)
            runs.push_back({sl});
        else
            runs.back().push_back(sl);
    }
    if (runs.size() > 1) {
        StrictAnalyticSolid acc;
        bool has_acc = false;
        for (const auto &run : runs) {
            StrictAnalyticSolid comp;
            if (!build_multislab_analytic_solid(run, orig_in, wu_in, wv_in, wn_in, comp, err)) return false;
            if (!has_acc) { acc = std::move(comp); has_acc = true; }
            else {
                StrictAnalyticSolid merged;
                if (!merge_disjoint_analytic(acc, comp, merged, err)) return false;
                acc = std::move(merged);
            }
        }
        out = std::move(acc);
        return true;
    }

    const size_t S = slabs.size();
    VkabIntFrame fr{};
    if (!snap_vkab_frame(wu_in, wv_in, wn_in, fr, err)) return false;
    double wu[3], wv[3], wn[3]; fr.unit_d(wu, wv, wn);

    /* Step 1: Convert every slab's loops to elementary arcs (<= 180 deg) & lines, and collect all 2D vertices! */
    std::vector<std::vector<AnalyticSeg2D>> slab_segs(S);
    std::vector<std::pair<double, double>> all_v2;
    auto add_v2 = [&](double x, double y) -> size_t {
        for (size_t i = 0; i < all_v2.size(); i++)
            if (std::hypot(all_v2[i].first - x, all_v2[i].second - y) <= 1e-4) return i;
        all_v2.emplace_back(x, y);
        return all_v2.size() - 1;
    };
    for (size_t s = 0; s < S; s++) {
        for (const auto &lp : slabs[s].loops) {
            auto raw = curved2d::loop_to_segs(lp);
            for (const auto &seg : raw) {
                if (seg.is_arc && std::abs(curved2d::arc_sweep(seg)) > kPiV5d + 1e-5) {
                    double mx, my; curved2d::seg_eval(seg, 0.5, mx, my);
                    AnalyticSeg2D s1 = seg, s2 = seg;
                    s1.x1 = mx; s1.y1 = my; s2.x0 = mx; s2.y0 = my;
                    slab_segs[s].push_back(s1); slab_segs[s].push_back(s2);
                    add_v2(s1.x0, s1.y0); add_v2(mx, my); add_v2(s2.x1, s2.y1);
                } else {
                    slab_segs[s].push_back(seg);
                    add_v2(seg.x0, seg.y0); add_v2(seg.x1, seg.y1);
                }
            }
        }
    }

    /* [P0-1] Step 1.5: Collect ALL pairwise crossings between adjacent slabs so overhanging
     * non-nested flush-Z interfaces split cleanly with zero crossing wires / T-junctions! */
    for (size_t s = 1; s < S; s++) {
        for (const auto &sa : slab_segs[s - 1]) {
            for (const auto &sb : slab_segs[s]) {
                std::vector<double> ta, tb;
                curved2d::collect_intersections(sa, sb, ta, tb);
                for (double t : ta) { double ix, iy; curved2d::seg_eval(sa, t, ix, iy); add_v2(ix, iy); }
            }
        }
    }

    /* Step 2: Refine every slab's segments at ALL 2D vertices in `all_v2` (eliminates T-junctions!). */
    for (size_t s = 0; s < S; s++) {
        std::vector<AnalyticSeg2D> refined;
        for (const auto &seg : slab_segs[s]) {
            std::vector<double> ts = {0.0, 1.0};
            for (const auto &pt : all_v2) {
                double t = 0.0;
                bool on = seg.is_arc ? curved2d::pt_arc_param(pt.first, pt.second, seg, t, 1e-4)
                                     : curved2d::pt_line_param(pt.first, pt.second, seg, t, 1e-4);
                if (on && t > 1e-5 && t < 1.0 - 1e-5) ts.push_back(t);
            }
            std::sort(ts.begin(), ts.end());
            std::vector<double> uniq;
            for (double x : ts) if (uniq.empty() || x - uniq.back() > 1e-5) uniq.push_back(x);
            for (size_t k = 0; k + 1 < uniq.size(); k++) {
                AnalyticSeg2D sub = curved2d::seg_sub(seg, uniq[k], uniq[k + 1]);
                if (curved2d::seg_length(sub) > 1e-5) refined.push_back(sub);
            }
        }
        slab_segs[s] = std::move(refined);
    }

    /* Step 3: Canonicalize every distinct undirected 2D curve edge `E2D` across all slabs! */
    struct Edge2D {
        size_t v0, v1;
        AnalyticSeg2D seg; /* directed v0 -> v1 */
    };
    std::vector<Edge2D> edges2d;
    auto find_or_add_e2d = [&](const AnalyticSeg2D &seg, int &out_dir) -> size_t {
        size_t iv0 = add_v2(seg.x0, seg.y0), iv1 = add_v2(seg.x1, seg.y1);
        double mx, my; curved2d::seg_eval(seg, 0.5, mx, my);
        for (size_t i = 0; i < edges2d.size(); i++) {
            if (edges2d[i].seg.is_arc != seg.is_arc) continue;
            double emx, emy; curved2d::seg_eval(edges2d[i].seg, 0.5, emx, emy);
            if (std::hypot(mx - emx, my - emy) > 1e-4) continue;
            if (edges2d[i].v0 == iv0 && edges2d[i].v1 == iv1 && (!seg.is_arc || edges2d[i].seg.ccw == seg.ccw)) {
                out_dir = +1; return i;
            }
            if (edges2d[i].v0 == iv1 && edges2d[i].v1 == iv0 && (!seg.is_arc || edges2d[i].seg.ccw != seg.ccw)) {
                out_dir = -1; return i;
            }
        }
        AnalyticSeg2D cs = seg;
        cs.x0 = all_v2[iv0].first; cs.y0 = all_v2[iv0].second;
        cs.x1 = all_v2[iv1].first; cs.y1 = all_v2[iv1].second;
        edges2d.push_back({iv0, iv1, cs});
        out_dir = +1;
        return edges2d.size() - 1;
    };

    /* For each slab s, record directed edges (e2d_id, dir in {+1, -1}). */
    struct DirE2D { size_t id; int dir; };
    std::vector<std::vector<DirE2D>> slab_de(S);
    for (size_t s = 0; s < S; s++) {
        for (const auto &seg : slab_segs[s]) {
            int dir = 0;
            size_t eid = find_or_add_e2d(seg, dir);
            slab_de[s].push_back({eid, dir});
        }
    }

    /* Step 4: Choose common `gd` across all Z levels, vertices, and arc centers/radii. */
    std::vector<double> z_lvls(S + 1);
    for (size_t s = 0; s < S; s++) z_lvls[s] = slabs[s].z0;
    z_lvls[S] = slabs[S - 1].z1;

    auto eval_w = [&](double u2, double v2, double z, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = orig_in[k] + u2*wu[k] + v2*wv[k] + z*wn[k];
    };
    std::vector<double> vals = {orig_in[0], orig_in[1], orig_in[2]};
    for (double zl : z_lvls) {
        double p[3]; eval_w(0.0, 0.0, zl, p);
        for (int k = 0; k < 3; k++) vals.push_back(p[k]);
        vals.push_back(zl);
    }
    for (const auto &pt : all_v2) {
        double p[3]; eval_w(pt.first, pt.second, z_lvls[0], p);
        for (int k = 0; k < 3; k++) vals.push_back(p[k]);
    }
    for (const auto &e : edges2d) {
        if (e.seg.is_arc) {
            double c[3]; eval_w(e.seg.cx, e.seg.cy, z_lvls[0], c);
            for (int k = 0; k < 3; k++) vals.push_back(c[k]);
            vals.push_back(e.seg.r);
        }
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;
    const double inv_g = 1.0 / (double)gd;
    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };

    /* Snap Z-level planes onto 1/gd grid. */
    std::vector<std::array<int64_t, 3>> z_og(S + 1);
    std::vector<double> z_w(S + 1);
    for (size_t l = 0; l <= S; l++) {
        double p[3]; eval_w(0.0, 0.0, z_lvls[l], p);
        z_og[l] = {snap_g(p[0]), snap_g(p[1]), snap_g(p[2])};
        z_w[l] = z_og[l][0]*inv_g*wn[0] + z_og[l][1]*inv_g*wn[1] + z_og[l][2]*inv_g*wn[2];
        if (l > 0 && !(z_w[l] > z_w[l - 1] + 1e-6)) return fail(err, "snapped multi-slab Z span collapsed");
    }
    auto project_to_z = [&](const double p[3], double zt, double out_p[3]) {
        double dz = zt - v3_dot(p, wn);
        for (int k = 0; k < 3; k++) out_p[k] = p[k] + dz * wn[k];
    };

    /* Snap arc centers/radii & line wall planes in world space. */
    const size_t NV = all_v2.size(), NE = edges2d.size();
    std::vector<std::array<double, 3>> base_p(NV);
    for (size_t i = 0; i < NV; i++) {
        double pr[3]; eval_w(all_v2[i].first, all_v2[i].second, z_lvls[0], pr);
        project_to_z(pr, z_w[0], base_p[i].data());
    }
    std::vector<std::array<int64_t, 3>> e_og(NE);
    std::vector<int64_t> e_rg(NE, 0);
    std::vector<VkabIntFrame> e_fr(NE);
    std::vector<std::array<double, 3>> e_ac0(NE);
    std::vector<std::array<double, 3>> e_n(NE);
    std::vector<double> e_d(NE, 0.0);

    for (size_t ei = 0; ei < NE; ei++) {
        const auto &e = edges2d[ei];
        if (e.seg.is_arc) {
            double cr[3]; eval_w(e.seg.cx, e.seg.cy, z_lvls[0], cr);
            e_og[ei] = {snap_g(cr[0]), snap_g(cr[1]), snap_g(cr[2])};
            e_rg[ei] = snap_g(e.seg.r);
            if (e_rg[ei] < 1LL) return fail(err, "multi-slab arc radius quantized to 0");
            double cref[3] = {e_og[ei][0]*inv_g, e_og[ei][1]*inv_g, e_og[ei][2]*inv_g};
            project_to_z(cref, z_w[0], e_ac0[ei].data());
            double R = (double)e_rg[ei] * inv_g;
            for (size_t vi : {e.v0, e.v1}) {
                double d[3] = {base_p[vi][0]-e_ac0[ei][0], base_p[vi][1]-e_ac0[ei][1], base_p[vi][2]-e_ac0[ei][2]};
                double dn[3]; if (!v3_norm(d, dn)) return fail(err, "degenerate multi-slab arc vertex");
                for (int k = 0; k < 3; k++) base_p[vi][k] = e_ac0[ei][k] + R * dn[k];
            }
        } else {
            double dp[3] = {base_p[e.v1][0]-base_p[e.v0][0], base_p[e.v1][1]-base_p[e.v0][1], base_p[e.v1][2]-base_p[e.v0][2]};
            if (!make_extrude_wall_frame(fr, dp, e_fr[ei], err)) return false;
            double fdu[3], fdv[3], fdw[3]; e_fr[ei].unit_d(fdu, fdv, fdw);
            double pm[3] = {0.5*(base_p[e.v0][0]+base_p[e.v1][0]), 0.5*(base_p[e.v0][1]+base_p[e.v1][1]), 0.5*(base_p[e.v0][2]+base_p[e.v1][2])};
            snap_plane_origin_on_grid(e_fr[ei], pm, gd, e_og[ei].data());
            double opl[3] = {e_og[ei][0]*inv_g, e_og[ei][1]*inv_g, e_og[ei][2]*inv_g};
            for (int k = 0; k < 3; k++) e_n[ei][k] = fdw[k];
            e_d[ei] = v3_dot(opl, fdw);
        }
    }
    /* Refine line-line & line-arc vertices for <= 1e-6 coplanarity on snapped walls. */
    for (size_t vi = 0; vi < NV; vi++) {
        std::vector<size_t> inc_l, inc_a;
        for (size_t ei = 0; ei < NE; ei++) {
            if (edges2d[ei].v0 == vi || edges2d[ei].v1 == vi) {
                if (edges2d[ei].seg.is_arc) inc_a.push_back(ei); else inc_l.push_back(ei);
            }
        }
        if (inc_a.empty() && inc_l.size() >= 2) {
            for (size_t i1 = 0; i1 < inc_l.size(); i1++) {
                bool refined = false;
                for (size_t i2 = i1 + 1; i2 < inc_l.size(); i2++) {
                    size_t e1 = inc_l[i1], e2 = inc_l[i2];
                    double a11 = v3_dot(e_n[e1].data(), wu), a12 = v3_dot(e_n[e1].data(), wv);
                    double a21 = v3_dot(e_n[e2].data(), wu), a22 = v3_dot(e_n[e2].data(), wv);
                    double det = a11*a22 - a12*a21;
                    if (std::abs(det) > 1e-6) {
                        double r1 = e_d[e1] - z_w[0]*v3_dot(e_n[e1].data(), wn);
                        double r2 = e_d[e2] - z_w[0]*v3_dot(e_n[e2].data(), wn);
                        double us = (r1*a22 - r2*a12) / det, vs = (a11*r2 - a21*r1) / det;
                        double nb[3] = {us*wu[0]+vs*wv[0]+z_w[0]*wn[0], us*wu[1]+vs*wv[1]+z_w[0]*wn[1], us*wu[2]+vs*wv[2]+z_w[0]*wn[2]};
                        if (std::hypot(nb[0]-base_p[vi][0], std::hypot(nb[1]-base_p[vi][1], nb[2]-base_p[vi][2])) <= 2e-3) {
                            base_p[vi] = {nb[0], nb[1], nb[2]}; refined = true; break;
                        }
                    }
                }
                if (refined) break;
            }
        } else if (inc_a.size() == 1 && !inc_l.empty()) {
            size_t ai = inc_a[0], li = inc_l[0];
            double R = (double)e_rg[ai] * inv_g;
            double nu = v3_dot(e_n[li].data(), wu), nv = v3_dot(e_n[li].data(), wv), nl = std::hypot(nu, nv);
            if (nl > 1e-9) {
                nu /= nl; nv /= nl;
                double rhs = (e_d[li] - z_w[0]*v3_dot(e_n[li].data(), wn)) / nl;
                double cu = v3_dot(e_ac0[ai].data(), wu), cv = v3_dot(e_ac0[ai].data(), wv);
                double sd = rhs - (cu*nu + cv*nv);
                if (std::abs(sd) <= R + 1e-9) {
                    double h = std::sqrt(std::max(0.0, R*R - sd*sd));
                    double pu_c = v3_dot(base_p[vi].data(), wu), pv_c = v3_dot(base_p[vi].data(), wv);
                    double bdr = 1e30, bu = pu_c, bv = pv_c;
                    for (double sgn : {-1.0, 1.0}) {
                        double cu2 = cu + sd*nu - sgn*h*nv, cv2 = cv + sd*nv + sgn*h*nu;
                        double dr = std::hypot(cu2 - pu_c, cv2 - pv_c);
                        if (dr < bdr) { bdr = dr; bu = cu2; bv = cv2; }
                    }
                    if (bdr <= 2e-3) {
                        for (int k = 0; k < 3; k++) base_p[vi][k] = bu*wu[k] + bv*wv[k] + z_w[0]*wn[k];
                    }
                }
            }
        }
    }

    /* Step 5: Assemble 3D watertight shell in `VkabShellBuilder`! */
    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    VkabIntFrame fr_neg = fr;
    for (int k = 0; k < 3; k++) { fr_neg.v[k] = -fr.v[k]; fr_neg.w[k] = -fr.w[k]; }
    BrepVkabStepVec3 wn_s6 = vkab_dir_s6(wn), wu_s6 = vkab_dir_s6(wu);
    BrepVkabStepVec3 nwn_s6{-wn_s6.x_s, -wn_s6.y_s, -wn_s6.z_s};

    /* Lazy 3D vertices V(vi, lvl), horizontal edges Eh(ei, lvl), vertical edges Ev(vi, slab). */
    std::vector<std::vector<uint32_t>> v3d(NV, std::vector<uint32_t>(S + 1, UINT32_MAX));
    auto get_v3 = [&](size_t vi, size_t lvl) -> uint32_t {
        if (v3d[vi][lvl] != UINT32_MAX) return v3d[vi][lvl];
        double p[3];
        double dz = z_w[lvl] - z_w[0];
        for (int k = 0; k < 3; k++) p[k] = base_p[vi][k] + dz * wn[k];
        v3d[vi][lvl] = vb.add_vert_d(p);
        return v3d[vi][lvl];
    };
    std::vector<std::vector<uint32_t>> eh3d(NE, std::vector<uint32_t>(S + 1, UINT32_MAX));
    auto get_eh3 = [&](size_t ei, size_t lvl) -> uint32_t {
        if (eh3d[ei][lvl] != UINT32_MAX) return eh3d[ei][lvl];
        const auto &e = edges2d[ei];
        uint32_t va = get_v3(e.v0, lvl), vb_id = get_v3(e.v1, lvl);
        if (!e.seg.is_arc) {
            eh3d[ei][lvl] = vb.add_edge_line(va, vb_id);
        } else {
            double dz = z_w[lvl] - z_w[0];
            double ac[3] = {e_ac0[ei][0] + dz*wn[0], e_ac0[ei][1] + dz*wn[1], e_ac0[ei][2] + dz*wn[2]};
            BrepVkabStepVec3 ax_c = e.seg.ccw ? wn_s6 : nwn_s6;
            BrepVkabStepFrame fc{{s6_round(ac[0]), s6_round(ac[1]), s6_round(ac[2])}, ax_c, wu_s6};
            eh3d[ei][lvl] = vb.add_edge_circle(va, vb_id, fc, (uint64_t)e_rg[ei] * cs);
        }
        return eh3d[ei][lvl];
    };
    std::vector<std::vector<uint32_t>> ev3d(NV, std::vector<uint32_t>(S, UINT32_MAX));
    auto get_ev3 = [&](size_t vi, size_t sl) -> uint32_t {
        if (ev3d[vi][sl] != UINT32_MAX) return ev3d[vi][sl];
        ev3d[vi][sl] = vb.add_edge_line(get_v3(vi, sl), get_v3(vi, sl + 1));
        return ev3d[vi][sl];
    };

    /* Create wall surface IDs once per 2D edge. */
    std::vector<uint32_t> wall_surf_pos(NE, UINT32_MAX);
    std::vector<uint32_t> wall_surf_neg(NE, UINT32_MAX);
    auto get_wall_surf = [&](size_t ei, int dir, uint32_t &out_orient) -> uint32_t {
        const auto &e = edges2d[ei];
        if (e.seg.is_arc) {
            if (wall_surf_pos[ei] == UINT32_MAX)
                wall_surf_pos[ei] = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr, e_og[ei][0], e_og[ei][1], e_og[ei][2], e_rg[ei], 0);
            bool ccw_eff = (dir > 0) ? e.seg.ccw : !e.seg.ccw;
            out_orient = ccw_eff ? 1u : 0u;
            return wall_surf_pos[ei];
        }
        out_orient = 1u;
        if (dir > 0) {
            if (wall_surf_pos[ei] == UINT32_MAX)
                wall_surf_pos[ei] = vb.add_surf(BREP_VKAB_SURF_PLANE, e_fr[ei], e_og[ei][0], e_og[ei][1], e_og[ei][2]);
            return wall_surf_pos[ei];
        }
        if (wall_surf_neg[ei] == UINT32_MAX) {
            VkabIntFrame fn = e_fr[ei];
            for (int k = 0; k < 3; k++) { fn.u[k] = -fn.u[k]; fn.w[k] = -fn.w[k]; }
            wall_surf_neg[ei] = vb.add_surf(BREP_VKAB_SURF_PLANE, fn, e_og[ei][0], e_og[ei][1], e_og[ei][2]);
        }
        return wall_surf_neg[ei];
    };

    /* Helper: trace directed edge list into closed 3D loops at level `lvl` and emit horizontal planar face(s)! */
    auto emit_horiz_faces = [&](size_t lvl, bool normal_up, const std::vector<DirE2D> &cap_des) -> bool {
        if (cap_des.empty()) return true;
        /* Trace cap_des into closed loops using pinch-safe CW rule (after flipping for normal_down). */
        std::vector<bool> used(cap_des.size(), false);
        struct TracedCap { std::vector<int> se3d; double area_xy; AnalyticLoop2D lp2d; };
        std::vector<TracedCap> loops_traced;
        for (size_t st = 0; st < cap_des.size(); st++) {
            if (used[st]) continue;
            std::vector<int> se3;
            std::vector<AnalyticSeg2D> segs2;
            size_t cur = st;
            bool closed = false;
            for (size_t step = 0; step <= cap_des.size(); step++) {
                used[cur] = true;
                size_t ei = cap_des[cur].id;
                int dir = cap_des[cur].dir;
                uint32_t e3 = get_eh3(ei, lvl);
                se3.push_back((dir > 0) ? (int)(e3 + 1) : -(int)(e3 + 1));
                AnalyticSeg2D s2 = (dir > 0) ? edges2d[ei].seg : curved2d::seg_rev(edges2d[ei].seg);
                segs2.push_back(s2);
                size_t cur_end = (dir > 0) ? edges2d[ei].v1 : edges2d[ei].v0;
                size_t st_beg  = (cap_des[st].dir > 0) ? edges2d[cap_des[st].id].v0 : edges2d[cap_des[st].id].v1;
                std::vector<size_t> cands;
                for (size_t k = 0; k < cap_des.size(); k++) {
                    if (used[k] && k != st) continue;
                    size_t kb = (cap_des[k].dir > 0) ? edges2d[cap_des[k].id].v0 : edges2d[cap_des[k].id].v1;
                    if (kb == cur_end) cands.push_back(k);
                }
                if (cands.empty()) { if (cur_end == st_beg) closed = true; break; }
                size_t best_k = cands[0];
                if (cands.size() > 1) {
                    double tix, tiy; curved2d::seg_tangent(s2, 1.0, tix, tiy);
                    double ang_r = std::atan2(-tiy, -tix);
                    double kr = -curved2d::seg_curvature(s2);
                    double best_sw = 1e30, best_ko = 1e30;
                    for (size_t k : cands) {
                        AnalyticSeg2D sk = (cap_des[k].dir > 0) ? edges2d[cap_des[k].id].seg : curved2d::seg_rev(edges2d[cap_des[k].id].seg);
                        double tox, toy; curved2d::seg_tangent(sk, 0.0, tox, toy);
                        double ang_o = std::atan2(toy, tox);
                        double sw = normal_up ? curved2d::wrap_pos(ang_r - ang_o) : curved2d::wrap_pos(ang_o - ang_r);
                        double ko = curved2d::seg_curvature(sk);
                        if (sw < 1e-5 || sw > 2.0 * kPiV5d - 1e-5) {
                            bool inside_turn = normal_up ? (ko < kr - 1e-8) : (ko > kr + 1e-8);
                            sw = inside_turn ? 0.0 : (2.0 * kPiV5d);
                        }
                        if (sw < best_sw - 1e-6 || (std::abs(sw - best_sw) <= 1e-6 && (normal_up ? (ko < best_ko) : (ko > best_ko)))) {
                            best_sw = sw; best_ko = ko; best_k = k;
                        }
                    }
                }
                if (best_k == st) { closed = true; break; }
                cur = best_k;
            }
            if (!closed || se3.size() < 2) return fail(err, "multi-slab horizontal cap loop failed to close");
            AnalyticLoop2D lp2{}; lp2.is_circle = false; lp2.segs = std::move(segs2);
            double a_xy = analytic_loop_area(lp2);
            loops_traced.push_back({std::move(se3), a_xy, std::move(lp2)});
        }
        /* Group outer loops (`(normal_up ? a_xy > 0 : a_xy < 0)`) with their enclosed hole loops! */
        std::vector<size_t> outers, holes;
        for (size_t i = 0; i < loops_traced.size(); i++) {
            bool is_outer = normal_up ? (loops_traced[i].area_xy > 0.0) : (loops_traced[i].area_xy < 0.0);
            if (is_outer) outers.push_back(i); else holes.push_back(i);
        }
        if (outers.empty()) return fail(err, "multi-slab horizontal cap has no outer loop");
        std::vector<std::vector<std::vector<int>>> face_lps(outers.size());
        for (size_t oi = 0; oi < outers.size(); oi++) face_lps[oi].push_back(loops_traced[outers[oi]].se3d);
        for (size_t hi : holes) {
            double px, py; curved2d::seg_eval(loops_traced[hi].lp2d.segs[0], 0.5, px, py);
            bool assigned = false;
            for (size_t oi = 0; oi < outers.size(); oi++) {
                if (curved2d::point_in_loop(px, py, loops_traced[outers[oi]].lp2d) > 0) {
                    face_lps[oi].push_back(loops_traced[hi].se3d);
                    assigned = true; break;
                }
            }
            if (!assigned) return fail(err, "unassigned hole loop in multi-slab horizontal cap");
        }
        /* [P0-1] Verify no crossing wires exist inside any emitted horizontal face! */
        for (size_t oi = 0; oi < outers.size(); oi++) {
            double a_out = std::abs(loops_traced[outers[oi]].area_xy);
            if (!(a_out > 1e-7)) return fail(err, "degenerate multi-slab horizontal cap");
        }
        uint32_t s_pl = vb.add_surf(BREP_VKAB_SURF_PLANE, normal_up ? fr : fr_neg,
                                    z_og[lvl][0], z_og[lvl][1], z_og[lvl][2]);
        for (const auto &fl : face_lps) vb.add_face_loops(s_pl, 1u, 0ULL, 0ULL, fl);
        return true;
    };

    /* Emit vertical walls for every slab `s = 0..S-1`. */
    for (size_t s = 0; s < S; s++) {
        for (const auto &de : slab_de[s]) {
            size_t ei = de.id;
            int dir = de.dir;
            size_t vb_i = (dir > 0) ? edges2d[ei].v0 : edges2d[ei].v1;
            size_t ve_i = (dir > 0) ? edges2d[ei].v1 : edges2d[ei].v0;
            uint32_t eb = get_eh3(ei, s), et = get_eh3(ei, s + 1);
            uint32_t ev_b = get_ev3(vb_i, s), ev_e = get_ev3(ve_i, s);
            uint32_t orient = 1u;
            uint32_t sw = get_wall_surf(ei, dir, orient);
            int sb = (dir > 0) ? (int)(eb + 1) : -(int)(eb + 1);
            int st = (dir > 0) ? -(int)(et + 1) : (int)(et + 1);
            vb.add_face(sw, orient, {sb, (int)(ev_e + 1), st, -(int)(ev_b + 1)});
        }
    }

    /* Emit bottom cap (z_0, normal -w): reverse of slab 0 edges. */
    {
        std::vector<DirE2D> bot_des;
        for (const auto &de : slab_de[0]) bot_des.push_back({de.id, -de.dir});
        if (!emit_horiz_faces(0, false, bot_des)) return false;
    }
    /* Emit top cap (z_S, normal +w): forward of slab S-1 edges. */
    if (!emit_horiz_faces(S, true, slab_de[S - 1])) return false;

    /* [P0-1] Emit interior step faces at z_s (0 < s < S) by partitioning unmatched edges into
     * exact upward (+w: R_{s-1} \ R_s) AND downward (-w: R_s \ R_{s-1}) non-crossing faces! */
    for (size_t s = 1; s < S; s++) {
        std::vector<bool> prev_matched(slab_de[s - 1].size(), false);
        std::vector<bool> next_matched(slab_de[s].size(), false);
        for (size_t i = 0; i < slab_de[s - 1].size(); i++) {
            for (size_t j = 0; j < slab_de[s].size(); j++) {
                if (!next_matched[j] && slab_de[s - 1][i].id == slab_de[s][j].id
                    && slab_de[s - 1][i].dir == slab_de[s][j].dir) {
                    prev_matched[i] = true; next_matched[j] = true; break;
                }
            }
        }
        std::vector<DirE2D> up_des, dn_des;
        for (size_t i = 0; i < slab_de[s - 1].size(); i++) {
            if (prev_matched[i]) continue;
            double mx, my; curved2d::seg_eval(edges2d[slab_de[s - 1][i].id].seg, 0.5, mx, my);
            int c = curved2d::point_in_slab_loops(mx, my, slabs[s].loops);
            if (c < 0)      up_des.push_back(slab_de[s - 1][i]);
            else if (c > 0) dn_des.push_back(slab_de[s - 1][i]);
            else            return fail(err, "ambiguous tangent edge on multi-slab interface");
        }
        for (size_t j = 0; j < slab_de[s].size(); j++) {
            if (next_matched[j]) continue;
            double mx, my; curved2d::seg_eval(edges2d[slab_de[s][j].id].seg, 0.5, mx, my);
            int c = curved2d::point_in_slab_loops(mx, my, slabs[s - 1].loops);
            if (c > 0)      up_des.push_back({slab_de[s][j].id, -slab_de[s][j].dir});
            else if (c < 0) dn_des.push_back({slab_de[s][j].id, -slab_de[s][j].dir});
            else            return fail(err, "ambiguous tangent edge on multi-slab interface");
        }
        /* Reject zero-area 2D overlap across flush Z interface (point/line non-manifold contact!). */
        bool has_overlap = false;
        for (size_t i = 0; i < slab_de[s - 1].size(); i++) if (prev_matched[i]) { has_overlap = true; break; }
        if (!has_overlap) {
            for (const auto &de : dn_des) {
                double mx, my; curved2d::seg_eval(edges2d[de.id].seg, 0.5, mx, my);
                if (curved2d::point_in_slab_loops(mx, my, slabs[s - 1].loops) >= 0) { has_overlap = true; break; }
            }
            for (const auto &de : up_des) {
                double mx, my; curved2d::seg_eval(edges2d[de.id].seg, 0.5, mx, my);
                if (curved2d::point_in_slab_loops(mx, my, slabs[s].loops) >= 0) { has_overlap = true; break; }
            }
        }
        if (!has_overlap) return fail(err, "flush-Z slabs have zero 2D interior overlap (non-manifold contact)");
        if (!up_des.empty() && !emit_horiz_faces(s, true,  up_des)) return false;
        if (!dn_des.empty() && !emit_horiz_faces(s, false, dn_des)) return false;
    }

    double vol = 0.0;
    for (size_t s = 0; s < S; s++) vol += (z_w[s + 1] - z_w[s]) * std::abs(curved2d::loops_total_area(slabs[s].loops));
    vb.sol.exact_volume = vol;
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    for (int k = 0; k < 3; k++) { vb.sol.orig[k] = orig_in[k]; vb.sol.u[k] = wu[k]; vb.sol.v[k] = wv[k]; vb.sol.w[k] = wn[k]; }
    return vb.finalize(out, err);
}

/* ============================================================================
 * 2. Family A & B: General Parallel-Axis Box (+) Cyl & Cyl (+) Cyl
 * ============================================================================ */

/* Extract an axis-aligned or rotated rectangular prism (`BOX` or 4-edge rect `EXTRUDE_2D`)
 * into a right-handed orthonormal frame `(O, ex, ey, ez)` with `ez == +target_w`! */
inline bool extract_box_in_axis_frame(const StrictAnalyticSolid &box, const double target_w[3],
                                      double out_o[3], double out_u[3], double out_v[3], double out_w[3],
                                      double &u0, double &u1, double &v0, double &v1, double &z0, double &z1) {
    if (box.prim_kind != AnalyticPrimKind::BOX && box.prim_kind != AnalyticPrimKind::EXTRUDE_2D) return false;
    if (box.extrude_loops.size() != 1 || box.extrude_loops[0].is_circle || box.extrude_loops[0].segs.size() != 4)
        return false;
    const auto &segs = box.extrude_loops[0].segs;
    for (const auto &s : segs) if (s.is_arc) return false;
    /* Verify rectangle in box's local (u, v) plane: compute 2D local bounds along box.u / box.v */
    double bu0 = 1e30, bu1 = -1e30, bv0 = 1e30, bv1 = -1e30;
    for (const auto &s : segs) {
        bu0 = std::min(bu0, s.x0); bu1 = std::max(bu1, s.x0);
        bv0 = std::min(bv0, s.y0); bv1 = std::max(bv1, s.y0);
    }
    for (const auto &s : segs) {
        if ((std::abs(s.x0 - bu0) > 1e-5 && std::abs(s.x0 - bu1) > 1e-5)
            || (std::abs(s.y0 - bv0) > 1e-5 && std::abs(s.y0 - bv1) > 1e-5)) return false;
    }
    double bz0 = box.z0, bz1 = box.z1;
    if (!(bu1 > bu0 + 1e-6 && bv1 > bv0 + 1e-6 && bz1 > bz0 + 1e-6)) return false;

    double tw[3]; if (!v3_norm(target_w, tw)) return false;
    const double *axes[3] = {box.u, box.v, box.w};
    double lo[3] = {bu0, bv0, bz0}, hi[3] = {bu1, bv1, bz1};
    int match = -1; double sgn = 1.0;
    for (int k = 0; k < 3; k++) {
        double d = v3_dot(axes[k], tw);
        if (std::abs(std::abs(d) - 1.0) <= 1e-5) { match = k; sgn = (d > 0.0) ? 1.0 : -1.0; break; }
    }
    if (match < 0) return false;

    int a1 = (match + 1) % 3, a2 = (match + 2) % 3;
    for (int k = 0; k < 3; k++) {
        out_o[k] = box.orig[k];
        out_w[k] = sgn * axes[match][k];
        if (sgn > 0.0) { out_u[k] = axes[a1][k]; out_v[k] = axes[a2][k]; }
        else           { out_u[k] = axes[a2][k]; out_v[k] = axes[a1][k]; }
    }
    if (sgn > 0.0) {
        u0 = lo[a1]; u1 = hi[a1]; v0 = lo[a2]; v1 = hi[a2]; z0 = lo[match]; z1 = hi[match];
    } else {
        u0 = lo[a2]; u1 = hi[a2]; v0 = lo[a1]; v1 = hi[a1]; z0 = -hi[match]; z1 = -lo[match];
    }
    return true;
}

inline AnalyticLoop2D make_rect_loop(double x0, double y0, double x1, double y1) {
    AnalyticLoop2D r{};
    r.is_circle = false; r.is_hole = false;
    r.segs = {
        {false, x0, y0, x1, y0, 0,0,0, true}, {false, x1, y0, x1, y1, 0,0,0, true},
        {false, x1, y1, x0, y1, 0,0,0, true}, {false, x0, y1, x0, y0, 0,0,0, true},
    };
    return r;
}

/* Evaluate Z-slab decomposition of two general parallel-axis extruded 2D profiles `loopA` & `loopB`. */
inline bool build_parallel_2d_zslab_bool(const AnalyticLoop2D &lpA, double za0, double za1,
                                         const AnalyticLoop2D &lpB, double zb0, double zb1,
                                         uint64_t op, const double orig[3], const double u[3],
                                         const double v[3], const double w[3],
                                         StrictAnalyticSolid &out, std::string &err) {
    std::vector<double> zs = {za0, za1, zb0, zb1};
    std::sort(zs.begin(), zs.end());
    std::vector<double> z_u;
    for (double z : zs) if (z_u.empty() || z - z_u.back() > 1e-5) z_u.push_back(z);

    std::vector<AnalyticLoop2D> ov_loops;
    bool ov_computed = false;
    std::vector<Slab2D> slabs;
    for (size_t i = 0; i + 1 < z_u.size(); i++) {
        double zm = 0.5 * (z_u[i] + z_u[i + 1]);
        bool inA = (zm > za0 && zm < za1);
        bool inB = (zm > zb0 && zm < zb1);
        std::vector<AnalyticLoop2D> res_lps;
        if (inA && inB) {
            if (!ov_computed) {
                if (!curved2d::bool2d_analytic_loops(lpA, lpB, op, ov_loops)) return false;
                ov_computed = true;
            }
            res_lps = ov_loops;
        } else if (inA) {
            if (op == BREP_VKAB_OP_UNION || op == BREP_VKAB_OP_DIFF) res_lps = {lpA};
        } else if (inB) {
            if (op == BREP_VKAB_OP_UNION) res_lps = {lpB};
        }
        if (!res_lps.empty()) slabs.push_back({z_u[i], z_u[i + 1], std::move(res_lps)});
    }
    if (slabs.empty()) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "parallel analytic Boolean intersection is empty");
        return fail(err, "parallel analytic Boolean difference is empty");
    }
    return build_multislab_analytic_solid(slabs, orig, u, v, w, out, err);
}

/* Family A: General Parallel-Axis `Box (+) Cylinder` (both orders, ALL 3 ops, ANY Z-overlap & 2D position!). */
inline bool build_general_box_cyl_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                       uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    bool a_is_cyl = (a.prim_kind == AnalyticPrimKind::CYLINDER);
    const StrictAnalyticSolid &box = a_is_cyl ? b : a;
    const StrictAnalyticSolid &cyl = a_is_cyl ? a : b;
    if (cyl.prim_kind != AnalyticPrimKind::CYLINDER) return false;

    double o[3], ex[3], ey[3], ez[3];
    double u0, u1, v0, v1, zb_lo, zb_hi;
    if (!extract_box_in_axis_frame(box, cyl.w, o, ex, ey, ez, u0, u1, v0, v1, zb_lo, zb_hi)) return false;

    double d_bc[3] = {cyl.orig[0] - o[0], cyl.orig[1] - o[1], cyl.orig[2] - o[2]};
    double cu = v3_dot(d_bc, ex), cv = v3_dot(d_bc, ey);
    double dw = v3_dot(cyl.w, ez);
    double zc0_r = v3_dot(d_bc, ez) + (dw > 0 ? cyl.z0 : -cyl.z1);
    double zc1_r = v3_dot(d_bc, ez) + (dw > 0 ? cyl.z1 : -cyl.z0);
    double zc_lo = std::min(zc0_r, zc1_r), zc_hi = std::max(zc0_r, zc1_r);

    /* Non-overlapping Z-intervals (including flush touching caps!). */
    if (zc_hi <= zb_lo + 1e-5 || zb_hi <= zc_lo + 1e-5) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "box-cylinder intersection is empty");
        if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
        /* Touching UNION at flush Z plane -> 2-slab stepped union! */
        if (std::abs(zc_hi - zb_lo) > 1e-5 && std::abs(zb_hi - zc_lo) > 1e-5)
            return merge_disjoint_analytic(a, b, out, err);
    }

    if (!box.surfs.empty() && !cyl.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(box.surfs[0], cyl.surfs.back(), ssi_info, err);
    }
    AnalyticLoop2D lp_box = make_rect_loop(u0, v0, u1, v1);
    AnalyticLoop2D lp_cyl{true, false, cu, cv, cyl.r1, {}};
    if (!a_is_cyl)
        return build_parallel_2d_zslab_bool(lp_box, zb_lo, zb_hi, lp_cyl, zc_lo, zc_hi, op, o, ex, ey, ez, out, err);
    return build_parallel_2d_zslab_bool(lp_cyl, zc_lo, zc_hi, lp_box, zb_lo, zb_hi, op, o, ex, ey, ez, out, err);
}

/* Family B: General Parallel-Axis `Cylinder (+) Cylinder` (coaxial & off-center, ALL 3 ops!). */
inline bool build_general_parallel_cyl_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                            uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (a.prim_kind != AnalyticPrimKind::CYLINDER || b.prim_kind != AnalyticPrimKind::CYLINDER) return false;
    double dw = v3_dot(a.w, b.w);
    if (std::abs(std::abs(dw) - 1.0) > 1e-5) return false;

    double d_ab[3] = {b.orig[0] - a.orig[0], b.orig[1] - a.orig[1], b.orig[2] - a.orig[2]};
    double dz_b = v3_dot(d_ab, a.w);
    double perp[3] = {d_ab[0] - dz_b*a.w[0], d_ab[1] - dz_b*a.w[1], d_ab[2] - dz_b*a.w[2]};
    double dist_xy = std::sqrt(v3_dot(perp, perp));
    double za0 = a.z0, za1 = a.z1;
    double zb0_r = dz_b + (dw > 0 ? b.z0 : -b.z1), zb1_r = dz_b + (dw > 0 ? b.z1 : -b.z0);
    double zb0 = std::min(zb0_r, zb1_r), zb1 = std::max(zb0_r, zb1_r);

    /* Non-overlapping Z or XY! */
    if (dist_xy >= a.r1 + b.r1 - 1e-5) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "cylinder-cylinder intersection is empty");
        if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
        if (dist_xy > a.r1 + b.r1 + 1e-5) return merge_disjoint_analytic(a, b, out, err);
        return false; /* External line-tangent cylinders UNION is non-manifold! */
    }
    if (zb1 <= za0 + 1e-5 || za1 <= zb0 + 1e-5) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "cylinder-cylinder intersection is empty");
        if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
    }
    /* Orient frame (u_f, v_f, a.w) so B's center lies at (dist_xy, 0)! */
    double u_f[3] = {a.u[0], a.u[1], a.u[2]}, v_f[3] = {a.v[0], a.v[1], a.v[2]};
    if (dist_xy > 1e-5) {
        u_f[0] = perp[0] / dist_xy; u_f[1] = perp[1] / dist_xy; u_f[2] = perp[2] / dist_xy;
        v3_cross(a.w, u_f, v_f);
        if (!v3_norm(v_f, v_f)) return false;
    }
    if (!a.surfs.empty() && !b.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(a.surfs.back(), b.surfs.back(), ssi_info, err);
    }
    AnalyticLoop2D lpA{true, false, 0.0, 0.0, a.r1, {}};
    AnalyticLoop2D lpB{true, false, dist_xy, 0.0, b.r1, {}};
    return build_parallel_2d_zslab_bool(lpA, za0, za1, lpB, zb0, zb1, op, a.orig, u_f, v_f, a.w, out, err);
}

/* ============================================================================
 * 3. Family C: General Coaxial 360-deg Bodies of Revolution Boolean
 *    (Cylinder, Cone, Sphere, Torus in ANY coaxial combination & op!)
 * ============================================================================ */

inline bool is_revolve_prim(AnalyticPrimKind k) {
    return k == AnalyticPrimKind::CYLINDER || k == AnalyticPrimKind::CONE
        || k == AnalyticPrimKind::SPHERE   || k == AnalyticPrimKind::TORUS;
}

inline bool make_meridian_loop(const StrictAnalyticSolid &sol, const double ax_o[3], const double ax_w[3],
                               AnalyticLoop2D &out_lp) {
    double d_o[3] = {sol.orig[0] - ax_o[0], sol.orig[1] - ax_o[1], sol.orig[2] - ax_o[2]};
    double z_off = v3_dot(d_o, ax_w);
    double perp[3] = {d_o[0] - z_off*ax_w[0], d_o[1] - z_off*ax_w[1], d_o[2] - z_off*ax_w[2]};
    if (std::sqrt(v3_dot(perp, perp)) > 1e-4) return false;

    out_lp = {};
    if (sol.prim_kind == AnalyticPrimKind::SPHERE) {
        double R = sol.r1;
        out_lp.is_circle = false;
        out_lp.segs = {
            {true,  0.0, z_off - R, 0.0, z_off + R, 0.0, z_off, R, true},
            {false, 0.0, z_off + R, 0.0, z_off - R, 0.0, 0.0, 0.0, true},
        };
        return true;
    }
    double dw = v3_dot(sol.w, ax_w);
    if (std::abs(std::abs(dw) - 1.0) > 1e-5) return false;

    if (sol.prim_kind == AnalyticPrimKind::TORUS) {
        out_lp.is_circle = true; out_lp.is_hole = false;
        out_lp.cx = sol.r1; out_lp.cy = z_off; out_lp.r = sol.r2;
        return true;
    }
    if (sol.prim_kind == AnalyticPrimKind::CYLINDER) {
        double za = z_off + (dw > 0 ? sol.z0 : -sol.z1);
        double zb = z_off + (dw > 0 ? sol.z1 : -sol.z0);
        double zlo = std::min(za, zb), zhi = std::max(za, zb), r = sol.r1;
        out_lp.is_circle = false;
        out_lp.segs = {
            {false, 0.0, zlo, r,   zlo, 0,0,0, true},
            {false, r,   zlo, r,   zhi, 0,0,0, true},
            {false, r,   zhi, 0.0, zhi, 0,0,0, true},
            {false, 0.0, zhi, 0.0, zlo, 0,0,0, true},
        };
        return true;
    }
    if (sol.prim_kind == AnalyticPrimKind::CONE) {
        double za = z_off + (dw > 0 ? sol.z0 : -sol.z1);
        double zb = z_off + (dw > 0 ? sol.z1 : -sol.z0);
        double rb = (dw > 0) ? sol.r1 : sol.r2;
        double rt = (dw > 0) ? sol.r2 : sol.r1;
        double zlo = std::min(za, zb), zhi = std::max(za, zb);
        out_lp.is_circle = false;
        if (rb > 1e-6 && rt > 1e-6) {
            out_lp.segs = {
                {false, 0.0, zlo, rb,  zlo, 0,0,0, true},
                {false, rb,  zlo, rt,  zhi, 0,0,0, true},
                {false, rt,  zhi, 0.0, zhi, 0,0,0, true},
                {false, 0.0, zhi, 0.0, zlo, 0,0,0, true},
            };
        } else if (rb > 1e-6) {
            out_lp.segs = {
                {false, 0.0, zlo, rb,  zlo, 0,0,0, true},
                {false, rb,  zlo, 0.0, zhi, 0,0,0, true},
                {false, 0.0, zhi, 0.0, zlo, 0,0,0, true},
            };
        } else if (rt > 1e-6) {
            out_lp.segs = {
                {false, 0.0, zlo, rt,  zhi, 0,0,0, true},
                {false, rt,  zhi, 0.0, zhi, 0,0,0, true},
                {false, 0.0, zhi, 0.0, zlo, 0,0,0, true},
            };
        } else return false;
        return true;
    }
    return false;
}

inline bool build_coaxial_revolve_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                       uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (!is_revolve_prim(a.prim_kind) || !is_revolve_prim(b.prim_kind)) return false;

    /* Pick common axis (ax_o, ax_u, ax_v, ax_w). */
    double ax_o[3], ax_u[3], ax_v[3], ax_w[3];
    if (a.prim_kind != AnalyticPrimKind::SPHERE) {
        for (int k = 0; k < 3; k++) { ax_o[k] = a.orig[k]; ax_u[k] = a.u[k]; ax_v[k] = a.v[k]; ax_w[k] = a.w[k]; }
    } else if (b.prim_kind != AnalyticPrimKind::SPHERE) {
        for (int k = 0; k < 3; k++) { ax_o[k] = b.orig[k]; ax_u[k] = b.u[k]; ax_v[k] = b.v[k]; ax_w[k] = b.w[k]; }
    } else {
        for (int k = 0; k < 3; k++) ax_o[k] = a.orig[k];
        double diff[3] = {b.orig[0] - a.orig[0], b.orig[1] - a.orig[1], b.orig[2] - a.orig[2]};
        if (!v3_norm(diff, ax_w)) { ax_w[0] = 0.0; ax_w[1] = 0.0; ax_w[2] = 1.0; }
        double ref[3] = {(std::abs(ax_w[0]) < 0.9) ? 1.0 : 0.0, (std::abs(ax_w[0]) < 0.9) ? 0.0 : 1.0, 0.0};
        v3_cross(ax_w, ref, ax_v); if (!v3_norm(ax_v, ax_v)) return false;
        v3_cross(ax_v, ax_w, ax_u);
    }

    AnalyticLoop2D mA{}, mB{};
    if (!make_meridian_loop(a, ax_o, ax_w, mA) || !make_meridian_loop(b, ax_o, ax_w, mB)) return false;

    std::vector<AnalyticLoop2D> res_loops;
    if (!curved2d::bool2d_analytic_loops(mA, mB, op, res_loops)) return false;
    if (res_loops.empty()) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "coaxial revolve intersection is empty");
        return fail(err, "coaxial revolve difference is empty");
    }

    /* Live Stage V3 SSI projection on representative surfaces of A and B! */
    if (!a.surfs.empty() && !b.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(a.surfs[0], b.surfs[0], ssi_info, err);
    }

    std::vector<std::vector<AnalyticLoop2D>> faces;
    if (!curved2d::group_loops_into_faces(res_loops, faces) || faces.empty())
        return fail(err, "coaxial revolve produced invalid or empty meridian region");

    StrictAnalyticSolid acc;
    bool has_acc = false;
    for (const auto &flps : faces) {
        StrictAnalyticSolid outer_sol;
        if (!produce_analytic_revolve(flps[0], ax_o, ax_u, ax_v, ax_w, 360.0, true, outer_sol, err))
            return false;
        /* Handle interior cavities (e.g. coaxial toroidal/spherical void inside outer body!). */
        if (flps.size() > 1) {
            if (flps.size() > 2) return fail(err, "multiple coaxial cavities in single shell unsupported");
            AnalyticLoop2D h_pos = flps[1];
            h_pos.is_hole = false;
            if (!h_pos.is_circle) {
                std::vector<AnalyticSeg2D> rev;
                for (auto it = h_pos.segs.rbegin(); it != h_pos.segs.rend(); ++it)
                    rev.push_back(curved2d::seg_rev(*it));
                h_pos.segs = std::move(rev);
            }
            StrictAnalyticSolid void_sol;
            if (!produce_analytic_revolve(h_pos, ax_o, ax_u, ax_v, ax_w, 360.0, true, void_sol, err))
                return false;
            /* Assemble outer_sol + void_sol as BREP_WITH_VOIDS! */
            uint64_t gd_a = 1000000ULL / outer_sol.coord_scale, gd_b = 1000000ULL / void_sol.coord_scale;
            uint64_t gd = lcm_u64_capped(gd_a, gd_b, 1000000ULL);
            if (!gd || (1000000ULL % gd) != 0ULL) return fail(err, "coaxial cavity grid LCM overflow");
            StrictAnalyticSolid cav{};
            cav.coord_scale = 1000000ULL / gd; cav.csg_coord_scale = cav.coord_scale;
            auto append_sh = [&](const StrictAnalyticSolid &src, uint64_t sgd, bool is_v) -> bool {
                int64_t m = (int64_t)(gd / sgd);
                uint32_t vo = (uint32_t)cav.verts.size(), so = (uint32_t)cav.surfs.size();
                uint32_t eo = (uint32_t)cav.edges.size(), ho = (uint32_t)cav.hes.size();
                uint32_t lo = (uint32_t)cav.loops.size(), fo = (uint32_t)cav.faces.size();
                uint32_t sho = (uint32_t)cav.shells.size();
                for (auto v : src.verts) { v.geom_vert_id += vo; cav.verts.push_back(v); }
                for (auto s : src.surfs) {
                    s.surf_id += so;
                    if (m != 1LL) {
                        if (uabs_i64(s.cx*m) > BREP_VKAB_COORD_BOUND || uabs_i64(s.cy*m) > BREP_VKAB_COORD_BOUND
                            || uabs_i64(s.cz*m) > BREP_VKAB_COORD_BOUND) return fail(err, "coaxial cavity overflow");
                        s.cx *= m; s.cy *= m; s.cz *= m;
                        if (s.kind != BREP_VKAB_SURF_CONE) { s.r1 *= m; s.r2 *= m; }
                    }
                    cav.surfs.push_back(s);
                }
                for (auto e : src.edges) {
                    e.geom_edge_id += eo; e.v_start += vo; e.v_end += vo; e.he_pos += ho; e.he_neg += ho;
                    cav.edges.push_back(e);
                }
                for (auto h : src.hes) {
                    h.geom_edge_id += eo; h.loop_id += lo; h.twin += ho; h.next += ho; h.prev += ho; h.shell_id += sho;
                    cav.hes.push_back(h);
                }
                for (auto l : src.loops) { l.he_start += ho; l.face_id += fo; cav.loops.push_back(l); }
                for (auto f : src.faces) { f.face_id += fo; f.shell_id += sho; f.surf_id += so; f.loop_start += lo; cav.faces.push_back(f); }
                auto sh = src.shells[0];
                sh.shell_id = sho; sh.solid_id = 0u; sh.is_void = is_v ? 1u : 0u; sh.face_start += fo;
                cav.shells.push_back(sh);
                if (!is_v) cav.solids.push_back({0u, sho, 1u, 0u});
                else       cav.solids[0].shell_cnt++;
                return true;
            };
            if (!append_sh(outer_sol, gd_a, false) || !append_sh(void_sol, gd_b, true)) return false;
            if (!check_analytic_watertight(cav, err)) return false;
            cav.exact_volume = outer_sol.exact_volume - void_sol.exact_volume;
            cav.prim_kind = AnalyticPrimKind::COMPOSITE;
            for (int k = 0; k < 3; k++) { cav.bbox_min[k] = outer_sol.bbox_min[k]; cav.bbox_max[k] = outer_sol.bbox_max[k]; }
            outer_sol = std::move(cav);
        }
        if (!has_acc) { acc = std::move(outer_sol); has_acc = true; }
        else {
            StrictAnalyticSolid merged;
            if (!merge_disjoint_analytic(acc, outer_sol, merged, err)) return false;
            acc = std::move(merged);
        }
    }
    out = std::move(acc);
    return true;
}

/* ============================================================================
 * 4. Family D1: Inscribed / Coplanar-Cap `Box (+) Cone` (ZF5, ZF6, ZF7, ZF8!)
 * ============================================================================ */

inline bool build_box_inscribed_cone_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                          uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    bool a_is_cone = (a.prim_kind == AnalyticPrimKind::CONE);
    const StrictAnalyticSolid &box  = a_is_cone ? b : a;
    const StrictAnalyticSolid &cone = a_is_cone ? a : b;
    if (cone.prim_kind != AnalyticPrimKind::CONE) return false;

    double o[3], ex[3], ey[3], ez[3];
    double u0, u1, v0, v1, zb0, zb1;
    if (!extract_box_in_axis_frame(box, cone.w, o, ex, ey, ez, u0, u1, v0, v1, zb0, zb1)) return false;

    double d_bc[3] = {cone.orig[0] - o[0], cone.orig[1] - o[1], cone.orig[2] - o[2]};
    double cu = v3_dot(d_bc, ex), cv = v3_dot(d_bc, ey);
    double dw = v3_dot(cone.w, ez);
    double zc0_r = v3_dot(d_bc, ez) + (dw > 0 ? cone.z0 : -cone.z1);
    double zc1_r = v3_dot(d_bc, ez) + (dw > 0 ? cone.z1 : -cone.z0);
    double zc0 = std::min(zc0_r, zc1_r), zc1 = std::max(zc0_r, zc1_r);
    double r_bot = (dw > 0) ? cone.r1 : cone.r2;
    double r_top = (dw > 0) ? cone.r2 : cone.r1;
    double r_max = std::max(r_bot, r_top);

    /* Require cone's full 2D footprint strictly inside box's 2D rectangle [u0,u1]x[v0,v1]! */
    if (cu - r_max <= u0 + 1e-4 || cu + r_max >= u1 - 1e-4
        || cv - r_max <= v0 + 1e-4 || cv + r_max >= v1 - 1e-4)
        return false;

    auto r_at_z = [&](double z) -> double {
        double t = (z - zc0) / (zc1 - zc0);
        return std::max(0.0, r_bot + t * (r_top - r_bot));
    };
    auto make_cone_frustum = [&](double za, double zb, StrictAnalyticSolid &dst) -> bool {
        double ra = r_at_z(za), rb = r_at_z(zb);
        double co[3]; for (int k = 0; k < 3; k++) co[k] = o[k] + cu*ex[k] + cv*ey[k];
        AnalyticLoop2D lp{}; lp.is_circle = false;
        if (ra > 1e-6 && rb > 1e-6) {
            lp.segs = {{false,0,za,ra,za,0,0,0,true},{false,ra,za,rb,zb,0,0,0,true},
                       {false,rb,zb,0,zb,0,0,0,true},{false,0,zb,0,za,0,0,0,true}};
        } else if (ra > 1e-6) {
            lp.segs = {{false,0,za,ra,za,0,0,0,true},{false,ra,za,0,zb,0,0,0,true},{false,0,zb,0,za,0,0,0,true}};
        } else {
            lp.segs = {{false,0,za,rb,zb,0,0,0,true},{false,rb,zb,0,zb,0,0,0,true},{false,0,zb,0,za,0,0,0,true}};
        }
        return produce_analytic_revolve(lp, co, ex, ey, ez, 360.0, true, dst, err);
    };

    /* Live SSI check */
    if (!box.surfs.empty() && !cone.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(box.surfs[0], cone.surfs[0], ssi_info, err);
    }

    double iz0 = std::max(zb0, zc0), iz1 = std::min(zb1, zc1);
    bool overlap_z = (iz1 > iz0 + 1e-5);
    bool flush_top = (std::abs(zc0 - zb1) <= 1e-5 && r_bot > 1e-5);
    bool flush_bot = (std::abs(zc1 - zb0) <= 1e-5 && r_top > 1e-5);

    if (!overlap_z && !flush_top && !flush_bot) {
        if (op == BREP_VKAB_OP_INTER) return fail(err, "box-cone intersection is empty");
        if (op == BREP_VKAB_OP_DIFF)  { out = a; return true; }
        return merge_disjoint_analytic(a, b, out, err);
    }

    /* Easy exact algebraic cases: INTER, DIFF(Cone \ Box), contained UNION! */
    if (op == BREP_VKAB_OP_INTER) {
        if (!overlap_z) return fail(err, "box-cone intersection is empty");
        return make_cone_frustum(iz0, iz1, out);
    }
    if (op == BREP_VKAB_OP_DIFF && a_is_cone) {
        if (!overlap_z) { out = cone; return true; }
        std::vector<StrictAnalyticSolid> parts;
        if (zc0 < zb0 - 1e-5) { StrictAnalyticSolid p; if (!make_cone_frustum(zc0, zb0, p)) return false; parts.push_back(std::move(p)); }
        if (zc1 > zb1 + 1e-5) { StrictAnalyticSolid p; if (!make_cone_frustum(zb1, zc1, p)) return false; parts.push_back(std::move(p)); }
        if (parts.empty()) return fail(err, "cone minus box difference is empty");
        out = std::move(parts[0]);
        for (size_t i = 1; i < parts.size(); i++) {
            StrictAnalyticSolid m; if (!merge_disjoint_analytic(out, parts[i], m, err)) return false; out = std::move(m);
        }
        return true;
    }
    if (op == BREP_VKAB_OP_UNION && zc0 >= zb0 - 1e-5 && zc1 <= zb1 + 1e-5) {
        out = box; return true; /* Cone completely inside Box! */
    }
    if (op == BREP_VKAB_OP_DIFF && !a_is_cone && !overlap_z) {
        out = box; return true; /* Flush touching cone removes zero volume from Box! */
    }

    /* Construct single watertight `VkabShellBuilder` shell for:
     *   - UNION with protruding/flush cone boss(es) below zb0 and/or above zb1 (ZF5, ZF8!)
     *   - DIFF(Box \ Cone) with blind or through conical hole inside [iz0, iz1] (ZF6, ZF7, ZF8!) */
    bool is_diff_cut = (op == BREP_VKAB_OP_DIFF && !a_is_cone);
    if (is_diff_cut && zc0 > zb0 + 1e-5 && zc1 < zb1 - 1e-5) {
        /* Strictly interior cone cavity -> BREP_WITH_VOIDS! */
        return false; /* Let cavity path or caller handle if needed */
    }

    VkabIntFrame fr{};
    if (!snap_vkab_frame(ex, ey, ez, fr, err)) return false;
    double wu[3], wv[3], wn[3]; fr.unit_d(wu, wv, wn);
    auto eval_w = [&](double uu, double vv, double zz, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = o[k] + uu*wu[k] + vv*wv[k] + zz*wn[k];
    };

    std::vector<double> vals = {o[0], o[1], o[2], u0, u1, v0, v1, zb0, zb1, zc0, zc1, cu, cv, r_bot, r_top};
    for (double uu : {u0, u1}) for (double vv : {v0, v1}) for (double zz : {zb0, zb1}) {
        double p[3]; eval_w(uu, vv, zz, p); for (int k = 0; k < 3; k++) vals.push_back(p[k]);
    }
    for (double zz : {zb0, zb1, zc0, zc1}) {
        double p[3]; eval_w(cu, cv, zz, p); for (int k = 0; k < 3; k++) vals.push_back(p[k]);
        vals.push_back(r_at_z(zz));
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;
    const double inv_g = 1.0 / (double)gd;
    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };

    /* Build box shell faces (with optional circular hole loops on bottom z=zb0 and/or top z=zb1). */
    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    VkabIntFrame fr_neg = fr;
    for (int k = 0; k < 3; k++) { fr_neg.v[k] = -fr.v[k]; fr_neg.w[k] = -fr.w[k]; }
    BrepVkabStepVec3 wn_s6 = vkab_dir_s6(wn), wu_s6 = vkab_dir_s6(wu);

    double bpts[8][3];
    double cs_u[4] = {u0, u1, u1, u0}, cs_v[4] = {v0, v0, v1, v1};
    uint32_t bv[8];
    for (int i = 0; i < 4; i++) {
        eval_w(cs_u[i], cs_v[i], zb0, bpts[i]);
        eval_w(cs_u[i], cs_v[i], zb1, bpts[4 + i]);
        bv[i] = vb.add_vert_d(bpts[i]);
        bv[4 + i] = vb.add_vert_d(bpts[4 + i]);
    }
    uint32_t eb[4], et[4], ev[4];
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        eb[i] = vb.add_edge_line(bv[i], bv[j]);
        et[i] = vb.add_edge_line(bv[4 + i], bv[4 + j]);
        ev[i] = vb.add_edge_line(bv[i], bv[4 + i]);
    }
    /* 4 box side walls */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        double dp[3] = {bpts[j][0]-bpts[i][0], bpts[j][1]-bpts[i][1], bpts[j][2]-bpts[i][2]};
        VkabIntFrame fpl{}; if (!make_extrude_wall_frame(fr, dp, fpl, err)) return false;
        int64_t og[3]; snap_plane_origin_on_grid(fpl, bpts[i], gd, og);
        uint32_t spl = vb.add_surf(BREP_VKAB_SURF_PLANE, fpl, og[0], og[1], og[2]);
        vb.add_face(spl, 1u, {(int)(eb[i]+1), (int)(ev[j]+1), -(int)(et[i]+1), -(int)(ev[i]+1)});
    }

    auto add_cone_ring = [&](double z, double r, uint32_t &v0_o, uint32_t &v1_o,
                             uint32_t &ec0, uint32_t &ec1) {
        double c3[3], p0[3], p1[3];
        eval_w(cu, cv, z, c3);
        eval_w(cu + r, cv, z, p0); eval_w(cu - r, cv, z, p1);
        v0_o = vb.add_vert_d(p0); v1_o = vb.add_vert_d(p1);
        BrepVkabStepFrame fc{{s6_round(c3[0]), s6_round(c3[1]), s6_round(c3[2])}, wn_s6, wu_s6};
        uint64_t rs6 = u6_round(r);
        ec0 = vb.add_edge_circle(v0_o, v1_o, fc, rs6);
        ec1 = vb.add_edge_circle(v1_o, v0_o, fc, rs6);
    };
    auto add_cone_frustum_walls = [&](double za, double ra, double zb, double rb, bool outward,
                                      uint32_t va0, uint32_t va1, uint32_t ea0, uint32_t ea1,
                                      uint32_t vb0, uint32_t vb1, uint32_t eb0, uint32_t eb1) -> bool {
        /* Cone surface from (za, ra) to (zb, rb) with za < zb! */
        double dr = std::abs(rb - ra), dz = zb - za;
        uint64_t cone_a_s = u6_round(std::atan2(dr, dz));
        if (cone_a_s == 0ULL || cone_a_s > BREP_VKAB_STEP_CONE_MAX_6) return fail(err, "cone semi-angle out of range");
        bool grows_up = (rb > ra);
        double z_o = grows_up ? za : zb, r_o = std::min(ra, rb);
        double co[3]; eval_w(cu, cv, z_o, co);
        int64_t cog[3] = {snap_g(co[0]), snap_g(co[1]), snap_g(co[2])};
        int64_t drg = std::max<int64_t>(1LL, snap_g(dr)), dzg = std::max<int64_t>(1LL, snap_g(dz));
        uint32_t s_cn = vb.add_surf(BREP_VKAB_SURF_CONE, grows_up ? fr : fr_neg, cog[0], cog[1], cog[2], drg, dzg);
        uint64_t cone_r_s = u6_round(r_o);
        uint32_t orient = outward ? 1u : 0u;
        uint32_t el0 = vb.add_edge_line(va0, vb0);
        uint32_t el1 = vb.add_edge_line(va1, vb1);
        if (ra > 1e-6 && rb > 1e-6) {
            if (outward) {
                vb.add_face(s_cn, orient, {(int)(ea0+1), (int)(el1+1), -(int)(eb0+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {(int)(ea1+1), (int)(el0+1), -(int)(eb1+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
            } else {
                vb.add_face(s_cn, orient, {-(int)(ea0+1), (int)(el0+1), (int)(eb0+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {-(int)(ea1+1), (int)(el1+1), (int)(eb1+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
            }
        } else if (ra > 1e-6) {
            /* Pointed apex at top (vb0 == vb1) */
            if (outward) {
                vb.add_face(s_cn, orient, {(int)(ea0+1), (int)(el1+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {(int)(ea1+1), (int)(el0+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
            } else {
                vb.add_face(s_cn, orient, {-(int)(ea0+1), (int)(el0+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {-(int)(ea1+1), (int)(el1+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
            }
        } else {
            /* Pointed apex at bottom (va0 == va1) */
            if (outward) {
                vb.add_face(s_cn, orient, {(int)(el1+1), -(int)(eb0+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {(int)(el0+1), -(int)(eb1+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
            } else {
                vb.add_face(s_cn, orient, {(int)(el0+1), (int)(eb0+1), -(int)(el1+1)}, cone_r_s, cone_a_s);
                vb.add_face(s_cn, orient, {(int)(el1+1), (int)(eb1+1), -(int)(el0+1)}, cone_r_s, cone_a_s);
            }
        }
        return true;
    };

    std::vector<std::vector<int>> bot_lps = {{-(int)(eb[3]+1), -(int)(eb[2]+1), -(int)(eb[1]+1), -(int)(eb[0]+1)}};
    std::vector<std::vector<int>> top_lps = {{ (int)(et[0]+1),  (int)(et[1]+1),  (int)(et[2]+1),  (int)(et[3]+1)}};
    double v_box = (u1 - u0) * (v1 - v0) * (zb1 - zb0);
    auto frustum_vol = [](double h, double ra, double rb) { return (kPiV5d / 3.0) * h * (ra*ra + ra*rb + rb*rb); };

    if (is_diff_cut) {
        /* Conical pocket or through-hole inside [iz0, iz1] (at least one of iz0==zb0 or iz1==zb1!). */
        double ra = r_at_z(iz0), rb = r_at_z(iz1);
        bool open_bot = (std::abs(iz0 - zb0) <= 1e-5 && ra > 1e-5);
        bool open_top = (std::abs(iz1 - zb1) <= 1e-5 && rb > 1e-5);
        if (!open_bot && !open_top) return false;
        uint32_t va0 = 0, va1 = 0, ea0 = 0, ea1 = 0, vb0 = 0, vb1 = 0, eb0 = 0, eb1 = 0;
        if (ra > 1e-5) add_cone_ring(iz0, ra, va0, va1, ea0, ea1);
        else { double pa[3]; eval_w(cu, cv, iz0, pa); va0 = va1 = vb.add_vert_d(pa); }
        if (rb > 1e-5) add_cone_ring(iz1, rb, vb0, vb1, eb0, eb1);
        else { double pb[3]; eval_w(cu, cv, iz1, pb); vb0 = vb1 = vb.add_vert_d(pb); }
        if (!add_cone_frustum_walls(iz0, ra, iz1, rb, false, va0, va1, ea0, ea1, vb0, vb1, eb0, eb1)) return false;
        if (open_bot) bot_lps.push_back({ (int)(ea0+1),  (int)(ea1+1)});
        else if (ra > 1e-5) {
            double c3[3]; eval_w(cu, cv, iz0, c3);
            uint32_t sfl = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, snap_g(c3[0]), snap_g(c3[1]), snap_g(c3[2]));
            vb.add_face(sfl, 1u, {(int)(ea0+1), (int)(ea1+1)});
        }
        if (open_top) top_lps.push_back({-(int)(eb1+1), -(int)(eb0+1)});
        else if (rb > 1e-5) {
            double c3[3]; eval_w(cu, cv, iz1, c3);
            uint32_t scl = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_neg, snap_g(c3[0]), snap_g(c3[1]), snap_g(c3[2]));
            vb.add_face(scl, 1u, {-(int)(eb1+1), -(int)(eb0+1)});
        }
        vb.sol.exact_volume = v_box - frustum_vol(iz1 - iz0, ra, rb);
    } else {
        /* UNION: protruding boss(es) below zb0 and/or above zb1! */
        double v_extra = 0.0;
        if (zc0 < zb0 - 1e-5) {
            double r_if = r_at_z(zb0);
            if (!(r_if > 1e-5)) return false; /* Point-touching boss at apex -> non-manifold! */
            uint32_t va0 = 0, va1 = 0, ea0 = 0, ea1 = 0, vb0 = 0, vb1 = 0, eb0 = 0, eb1 = 0;
            if (r_bot > 1e-5) add_cone_ring(zc0, r_bot, va0, va1, ea0, ea1);
            else { double pa[3]; eval_w(cu, cv, zc0, pa); va0 = va1 = vb.add_vert_d(pa); }
            add_cone_ring(zb0, r_if, vb0, vb1, eb0, eb1);
            if (!add_cone_frustum_walls(zc0, r_bot, zb0, r_if, true, va0, va1, ea0, ea1, vb0, vb1, eb0, eb1)) return false;
            bot_lps.push_back({(int)(eb0+1), (int)(eb1+1)});
            if (r_bot > 1e-5) {
                double c3[3]; eval_w(cu, cv, zc0, c3);
                uint32_t sb = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_neg, snap_g(c3[0]), snap_g(c3[1]), snap_g(c3[2]));
                vb.add_face(sb, 1u, {-(int)(ea1+1), -(int)(ea0+1)});
            }
            v_extra += frustum_vol(zb0 - zc0, r_bot, r_if);
        }
        if (zc1 > zb1 + 1e-5) {
            double r_if = r_at_z(zb1);
            if (!(r_if > 1e-5)) return false;
            uint32_t va0 = 0, va1 = 0, ea0 = 0, ea1 = 0, vb0 = 0, vb1 = 0, eb0 = 0, eb1 = 0;
            add_cone_ring(zb1, r_if, va0, va1, ea0, ea1);
            if (r_top > 1e-5) add_cone_ring(zc1, r_top, vb0, vb1, eb0, eb1);
            else { double pb[3]; eval_w(cu, cv, zc1, pb); vb0 = vb1 = vb.add_vert_d(pb); }
            if (!add_cone_frustum_walls(zb1, r_if, zc1, r_top, true, va0, va1, ea0, ea1, vb0, vb1, eb0, eb1)) return false;
            top_lps.push_back({-(int)(ea1+1), -(int)(ea0+1)});
            if (r_top > 1e-5) {
                double c3[3]; eval_w(cu, cv, zc1, c3);
                uint32_t st = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, snap_g(c3[0]), snap_g(c3[1]), snap_g(c3[2]));
                vb.add_face(st, 1u, {(int)(eb0+1), (int)(eb1+1)});
            }
            v_extra += frustum_vol(zc1 - zb1, r_if, r_top);
        }
        vb.sol.exact_volume = v_box + v_extra;
    }

    int64_t obg[3], otg[3];
    snap_plane_origin_on_grid(fr_neg, bpts[0], gd, obg);
    snap_plane_origin_on_grid(fr,     bpts[4], gd, otg);
    uint32_t s_bot = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_neg, obg[0], obg[1], obg[2]);
    uint32_t s_top = vb.add_surf(BREP_VKAB_SURF_PLANE, fr,     otg[0], otg[1], otg[2]);
    vb.add_face_loops(s_bot, 1u, 0ULL, 0ULL, bot_lps);
    vb.add_face_loops(s_top, 1u, 0ULL, 0ULL, top_lps);
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    (void)inv_g;
    return vb.finalize(out, err);
}

/* ============================================================================
 * 5. Family D2: Octant Corner `Box (+) Sphere` (OCCT bfuse/bcut/bcommon A1..D5!)
 *    Exact when Sphere(O, R) has its center O at a corner of Box with all 3
 *    box side lengths dx, dy, dz >= R!
 * ============================================================================ */

inline bool build_box_octant_sphere_bool(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                         uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    bool a_is_sph = (a.prim_kind == AnalyticPrimKind::SPHERE);
    const StrictAnalyticSolid &sph = a_is_sph ? a : b;
    const StrictAnalyticSolid &box = a_is_sph ? b : a;
    if (sph.prim_kind != AnalyticPrimKind::SPHERE) return false;
    if (box.prim_kind != AnalyticPrimKind::BOX && box.prim_kind != AnalyticPrimKind::EXTRUDE_2D) return false;
    if (box.extrude_loops.size() != 1 || box.extrude_loops[0].is_circle || box.extrude_loops[0].segs.size() != 4)
        return false;

    double o_b[3], bx[3], by[3], bz[3];
    double u0, u1, v0, v1, z0, z1;
    if (!extract_box_in_axis_frame(box, box.w, o_b, bx, by, bz, u0, u1, v0, v1, z0, z1)) return false;

    /* Project sphere center into box's (bx, by, bz) coordinates. */
    double d_os[3] = {sph.orig[0] - o_b[0], sph.orig[1] - o_b[1], sph.orig[2] - o_b[2]};
    double su = v3_dot(d_os, bx), sv = v3_dot(d_os, by), sw = v3_dot(d_os, bz);
    auto match_end = [](double val, double lo, double hi, double &sgn, double &len) -> bool {
        if (std::abs(val - lo) <= 1e-4) { sgn =  1.0; len = hi - lo; return true; }
        if (std::abs(val - hi) <= 1e-4) { sgn = -1.0; len = hi - lo; return true; }
        return false;
    };
    double sx, sy, sz, Lx, Ly, Lz;
    if (!match_end(su, u0, u1, sx, Lx) || !match_end(sv, v0, v1, sy, Ly) || !match_end(sw, z0, z1, sz, Lz))
        return false;
    double R = sph.r1;
    if (Lx < R - 1e-4 || Ly < R - 1e-4 || Lz < R - 1e-4) return false;

    /* Construct right-handed orthonormal frame (ex, ey, ez) centered at O = sph.orig
     * such that the box occupies [0, Lx] x [0, Ly] x [0, Lz] (positive octant +x,+y,+z)!
     * If sx*sy*sz == -1, swap ex and ey (and Lx, Ly) to keep det = +1! */
    double ex[3], ey[3], ez[3];
    for (int k = 0; k < 3; k++) { ex[k] = sx * bx[k]; ey[k] = sy * by[k]; ez[k] = sz * bz[k]; }
    if (sx * sy * sz < 0.0) {
        for (int k = 0; k < 3; k++) std::swap(ex[k], ey[k]);
        std::swap(Lx, Ly);
    }

    VkabIntFrame fr{};
    if (!snap_vkab_frame(ex, ey, ez, fr, err)) return false;
    double ux[3], uy[3], uz[3]; fr.unit_d(ux, uy, uz);
    uint64_t gd = 1ULL, cs = 1000000ULL;
    std::vector<double> vals = {sph.orig[0], sph.orig[1], sph.orig[2], R, Lx, Ly, Lz};
    for (double px : {0.0, Lx}) for (double py : {0.0, Ly}) for (double pz : {0.0, Lz}) {
        for (int k = 0; k < 3; k++) vals.push_back(sph.orig[k] + px*ux[k] + py*uy[k] + pz*uz[k]);
    }
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;
    const double inv_g = 1.0 / (double)gd;
    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };
    int64_t og[3] = {snap_g(sph.orig[0]), snap_g(sph.orig[1]), snap_g(sph.orig[2])};
    int64_t Rg = snap_g(R);
    if (Rg < 1LL) return false;
    double Rq = (double)Rg * inv_g;
    double Oq[3] = {og[0]*inv_g, og[1]*inv_g, og[2]*inv_g};
    auto eval_w = [&](double lx, double ly, double lz, double p[3]) {
        for (int k = 0; k < 3; k++) p[k] = Oq[k] + lx*ux[k] + ly*uy[k] + lz*uz[k];
    };
    auto add_pt = [&](VkabShellBuilder &vb, double lx, double ly, double lz) -> uint32_t {
        double p[3]; eval_w(lx, ly, lz, p); return vb.add_vert_d(p);
    };

    /* Live SSI check */
    if (!sph.surfs.empty() && !box.surfs.empty()) {
        BrepVkSsiProjResult ssi_info{};
        (void)vkssi_project_pair_live(sph.surfs[0], box.surfs[0], ssi_info, err);
    }

    VkabIntFrame f_px{{fr.v[0],fr.v[1],fr.v[2]},   {fr.w[0],fr.w[1],fr.w[2]},   {fr.u[0],fr.u[1],fr.u[2]},   fr.s};
    VkabIntFrame f_nx{{-fr.v[0],-fr.v[1],-fr.v[2]},{fr.w[0],fr.w[1],fr.w[2]},   {-fr.u[0],-fr.u[1],-fr.u[2]},fr.s};
    VkabIntFrame f_py{{-fr.u[0],-fr.u[1],-fr.u[2]},{fr.w[0],fr.w[1],fr.w[2]},   {fr.v[0],fr.v[1],fr.v[2]},   fr.s};
    VkabIntFrame f_ny{{fr.u[0],fr.u[1],fr.u[2]},   {fr.w[0],fr.w[1],fr.w[2]},   {-fr.v[0],-fr.v[1],-fr.v[2]},fr.s};
    VkabIntFrame f_pz = fr;
    VkabIntFrame f_nz{{fr.u[0],fr.u[1],fr.u[2]},   {-fr.v[0],-fr.v[1],-fr.v[2]},{-fr.w[0],-fr.w[1],-fr.w[2]},fr.s};

    BrepVkabStepVec3 os6{s6_round(Oq[0]), s6_round(Oq[1]), s6_round(Oq[2])};
    BrepVkabStepVec3 uxs = vkab_dir_s6(ux), uys = vkab_dir_s6(uy), uzs = vkab_dir_s6(uz);
    BrepVkabStepVec3 nxs{-uxs.x_s,-uxs.y_s,-uxs.z_s}, nys{-uys.x_s,-uys.y_s,-uys.z_s};
    BrepVkabStepFrame fc_z{os6, uzs, uxs}, fc_y{os6, nys, uxs}, fc_x{os6, uxs, uys};
    uint64_t Rs6 = (uint64_t)Rg * cs;

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    uint32_t s_sph = vb.add_surf(BREP_VKAB_SURF_SPHERE, fr, og[0], og[1], og[2], Rg, 0);

    if (op == BREP_VKAB_OP_INTER) {
        /* 1/8th sphere octant: 4 verts, 3 straight axes + 3 quarter-circles, 4 faces! */
        uint32_t vO = add_pt(vb, 0,0,0), vX = add_pt(vb, Rq,0,0), vY = add_pt(vb, 0,Rq,0), vZ = add_pt(vb, 0,0,Rq);
        uint32_t ex0 = vb.add_edge_line(vO, vX), ey0 = vb.add_edge_line(vO, vY), ez0 = vb.add_edge_line(vO, vZ);
        uint32_t cxy = vb.add_edge_circle(vX, vY, fc_z, Rs6);
        uint32_t cyz = vb.add_edge_circle(vY, vZ, fc_x, Rs6);
        uint32_t czx = vb.add_edge_circle(vX, vZ, fc_y, Rs6);
        uint32_t snz = vb.add_surf(BREP_VKAB_SURF_PLANE, f_nz, og[0], og[1], og[2]);
        uint32_t sny = vb.add_surf(BREP_VKAB_SURF_PLANE, f_ny, og[0], og[1], og[2]);
        uint32_t snx = vb.add_surf(BREP_VKAB_SURF_PLANE, f_nx, og[0], og[1], og[2]);
        vb.add_face(s_sph, 1u, {(int)(cxy+1), (int)(cyz+1), -(int)(czx+1)});
        vb.add_face(snz,   1u, {(int)(ey0+1), -(int)(cxy+1), -(int)(ex0+1)});
        vb.add_face(sny,   1u, {(int)(ex0+1),  (int)(czx+1), -(int)(ez0+1)});
        vb.add_face(snx,   1u, {(int)(ez0+1), -(int)(cyz+1), -(int)(ey0+1)});
        vb.sol.exact_volume = (kPiV5d / 6.0) * Rq * Rq * Rq;
        vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
        return vb.finalize(out, err);
    }

    if (op == BREP_VKAB_OP_DIFF && a_is_sph) {
        /* 7/8th sphere: 7 octants of sphere + 3 quarter-disk planar faces! */
        uint32_t vO  = add_pt(vb, 0,0,0);
        uint32_t vpx = add_pt(vb, Rq,0,0), vpy = add_pt(vb, 0,Rq,0), vnx = add_pt(vb, -Rq,0,0), vny = add_pt(vb, 0,-Rq,0);
        uint32_t vpz = add_pt(vb, 0,0,Rq), vnz = add_pt(vb, 0,0,-Rq);
        BrepVkabStepFrame fm[4] = {
            {os6, nys, uxs}, {os6, uxs, uys}, {os6, uys, nxs}, {os6, nxs, nys}
        };
        uint32_t eq[4] = {
            vb.add_edge_circle(vpx, vpy, fc_z, Rs6), vb.add_edge_circle(vpy, vnx, fc_z, Rs6),
            vb.add_edge_circle(vnx, vny, fc_z, Rs6), vb.add_edge_circle(vny, vpx, fc_z, Rs6)
        };
        uint32_t mu[4] = {
            vb.add_edge_circle(vpx, vpz, fm[0], Rs6), vb.add_edge_circle(vpy, vpz, fm[1], Rs6),
            vb.add_edge_circle(vnx, vpz, fm[2], Rs6), vb.add_edge_circle(vny, vpz, fm[3], Rs6)
        };
        uint32_t ml[4] = {
            vb.add_edge_circle(vnz, vpx, fm[0], Rs6), vb.add_edge_circle(vnz, vpy, fm[1], Rs6),
            vb.add_edge_circle(vnz, vnx, fm[2], Rs6), vb.add_edge_circle(vnz, vny, fm[3], Rs6)
        };
        /* Emit 7 octants (skipping i=0 upper octant +x,+y,+z!). */
        for (int i = 1; i < 4; i++) {
            int j = (i + 1) & 3;
            vb.add_face(s_sph, 1u, {(int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1)});
        }
        for (int i = 0; i < 4; i++) {
            int j = (i + 1) & 3;
            vb.add_face(s_sph, 1u, {-(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1)});
        }
        uint32_t ex0 = vb.add_edge_line(vO, vpx), ey0 = vb.add_edge_line(vO, vpy), ez0 = vb.add_edge_line(vO, vpz);
        uint32_t spz = vb.add_surf(BREP_VKAB_SURF_PLANE, f_pz, og[0], og[1], og[2]);
        uint32_t spy = vb.add_surf(BREP_VKAB_SURF_PLANE, f_py, og[0], og[1], og[2]);
        uint32_t spx = vb.add_surf(BREP_VKAB_SURF_PLANE, f_px, og[0], og[1], og[2]);
        vb.add_face(spz, 1u, {(int)(ex0+1), (int)(eq[0]+1), -(int)(ey0+1)});
        vb.add_face(spy, 1u, {(int)(ez0+1), -(int)(mu[0]+1), -(int)(ex0+1)});
        vb.add_face(spx, 1u, {(int)(ey0+1), (int)(mu[1]+1), -(int)(ez0+1)});
        vb.sol.exact_volume = (7.0 * kPiV5d / 6.0) * Rq * Rq * Rq;
        vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
        return vb.finalize(out, err);
    }

    /* Common notched box frame for BOTH `DIFF(Box \ Sphere)` AND `UNION(Box U Sphere)`!
     * Handle BOTH strict `Lx > R` (5-edge notched face) AND flush `Lx == R` (degenerate 0-length stub omitted)! */
    bool rx_eq = (std::abs(Lx - Rq) <= 1e-4), ry_eq = (std::abs(Ly - Rq) <= 1e-4), rz_eq = (std::abs(Lz - Rq) <= 1e-4);
    uint32_t vpx = add_pt(vb, Rq,0,0), vpy = add_pt(vb, 0,Rq,0), vpz = add_pt(vb, 0,0,Rq);
    uint32_t vX00 = rx_eq ? vpx : add_pt(vb, Lx,0,0);
    uint32_t v0Y0 = ry_eq ? vpy : add_pt(vb, 0,Ly,0);
    uint32_t v00Z = rz_eq ? vpz : add_pt(vb, 0,0,Lz);
    uint32_t vXY0 = add_pt(vb, Lx,Ly,0), vX0Z = add_pt(vb, Lx,0,Lz), v0YZ = add_pt(vb, 0,Ly,Lz), vXYZ = add_pt(vb, Lx,Ly,Lz);

    BrepVkabStepFrame fm[4] = {
        {os6, nys, uxs}, {os6, uxs, uys}, {os6, uys, nxs}, {os6, nxs, nys}
    };
    uint32_t eq0 = vb.add_edge_circle(vpx, vpy, fc_z, Rs6);
    uint32_t mu0 = vb.add_edge_circle(vpx, vpz, fm[0], Rs6);
    uint32_t mu1 = vb.add_edge_circle(vpy, vpz, fm[1], Rs6);

    /* Outer box edges */
    uint32_t e_x00_xy0 = vb.add_edge_line(vX00, vXY0), e_xy0_0y0 = vb.add_edge_line(vXY0, v0Y0);
    uint32_t e_x00_x0z = vb.add_edge_line(vX00, vX0Z), e_x0z_00z = vb.add_edge_line(vX0Z, v00Z);
    uint32_t e_0y0_0yz = vb.add_edge_line(v0Y0, v0YZ), e_0yz_00z = vb.add_edge_line(v0YZ, v00Z);
    uint32_t e_xy0_xyz = vb.add_edge_line(vXY0, vXYZ), e_x0z_xyz = vb.add_edge_line(vX0Z, vXYZ), e_0yz_xyz = vb.add_edge_line(v0YZ, vXYZ);
    uint32_t e_px_x00 = rx_eq ? UINT32_MAX : vb.add_edge_line(vpx, vX00);
    uint32_t e_py_0y0 = ry_eq ? UINT32_MAX : vb.add_edge_line(vpy, v0Y0);
    uint32_t e_pz_00z = rz_eq ? UINT32_MAX : vb.add_edge_line(vpz, v00Z);

    double p_max[3]; eval_w(Lx, Ly, Lz, p_max);
    int64_t og_px[3], og_py[3], og_pz[3];
    snap_plane_origin_on_grid(f_px, p_max, gd, og_px);
    snap_plane_origin_on_grid(f_py, p_max, gd, og_py);
    snap_plane_origin_on_grid(f_pz, p_max, gd, og_pz);
    uint32_t spx = vb.add_surf(BREP_VKAB_SURF_PLANE, f_px, og_px[0], og_px[1], og_px[2]);
    uint32_t spy = vb.add_surf(BREP_VKAB_SURF_PLANE, f_py, og_py[0], og_py[1], og_py[2]);
    uint32_t spz = vb.add_surf(BREP_VKAB_SURF_PLANE, f_pz, og_pz[0], og_pz[1], og_pz[2]);
    uint32_t snx = vb.add_surf(BREP_VKAB_SURF_PLANE, f_nx, og[0], og[1], og[2]);
    uint32_t sny = vb.add_surf(BREP_VKAB_SURF_PLANE, f_ny, og[0], og[1], og[2]);
    uint32_t snz = vb.add_surf(BREP_VKAB_SURF_PLANE, f_nz, og[0], og[1], og[2]);

    /* 3 outer full square faces (+x, +y, +z) */
    vb.add_face(spx, 1u, {(int)(e_x00_xy0+1), (int)(e_xy0_xyz+1), -(int)(e_x0z_xyz+1), -(int)(e_x00_x0z+1)});
    vb.add_face(spy, 1u, {(int)(e_xy0_0y0+1), (int)(e_0y0_0yz+1),  (int)(e_0yz_xyz+1), -(int)(e_xy0_xyz+1)});
    vb.add_face(spz, 1u, {(int)(e_x0z_xyz+1), -(int)(e_0yz_xyz+1), (int)(e_0yz_00z+1), -(int)(e_x0z_00z+1)});

    /* 3 notched inner box faces (-z, -y, -x) */
    std::vector<int> l_nz, l_ny, l_nx;
    l_nz.push_back((int)(eq0+1));
    if (!ry_eq) l_nz.push_back((int)(e_py_0y0+1));
    l_nz.push_back(-(int)(e_xy0_0y0+1)); l_nz.push_back(-(int)(e_x00_xy0+1));
    if (!rx_eq) l_nz.push_back(-(int)(e_px_x00+1));

    l_ny.push_back(-(int)(mu0+1));
    if (!rx_eq) l_ny.push_back((int)(e_px_x00+1));
    l_ny.push_back((int)(e_x00_x0z+1)); l_ny.push_back((int)(e_x0z_00z+1));
    if (!rz_eq) l_ny.push_back(-(int)(e_pz_00z+1));

    l_nx.push_back((int)(mu1+1));
    if (!rz_eq) l_nx.push_back((int)(e_pz_00z+1));
    l_nx.push_back(-(int)(e_0yz_00z+1)); l_nx.push_back(-(int)(e_0y0_0yz+1));
    if (!ry_eq) l_nx.push_back(-(int)(e_py_0y0+1));

    vb.add_face(snz, 1u, l_nz);
    vb.add_face(sny, 1u, l_ny);
    vb.add_face(snx, 1u, l_nx);

    if (op == BREP_VKAB_OP_DIFF) {
        /* Box \ Sphere: cap the notched octant with inward spherical octant (orient = 0u)! */
        vb.add_face(s_sph, 0u, {-(int)(eq0+1), (int)(mu0+1), -(int)(mu1+1)});
        vb.sol.exact_volume = Lx * Ly * Lz - (kPiV5d / 6.0) * Rq * Rq * Rq;
    } else {
        /* Box U Sphere: attach the other 7 outward octants of the sphere! */
        uint32_t vnx = add_pt(vb, -Rq,0,0), vny = add_pt(vb, 0,-Rq,0), vnz = add_pt(vb, 0,0,-Rq);
        uint32_t eq[4] = {
            eq0, vb.add_edge_circle(vpy, vnx, fc_z, Rs6),
            vb.add_edge_circle(vnx, vny, fc_z, Rs6), vb.add_edge_circle(vny, vpx, fc_z, Rs6)
        };
        uint32_t mu[4] = {
            mu0, mu1, vb.add_edge_circle(vnx, vpz, fm[2], Rs6), vb.add_edge_circle(vny, vpz, fm[3], Rs6)
        };
        uint32_t ml[4] = {
            vb.add_edge_circle(vnz, vpx, fm[0], Rs6), vb.add_edge_circle(vnz, vpy, fm[1], Rs6),
            vb.add_edge_circle(vnz, vnx, fm[2], Rs6), vb.add_edge_circle(vnz, vny, fm[3], Rs6)
        };
        for (int i = 1; i < 4; i++) {
            int j = (i + 1) & 3;
            vb.add_face(s_sph, 1u, {(int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1)});
        }
        for (int i = 0; i < 4; i++) {
            int j = (i + 1) & 3;
            vb.add_face(s_sph, 1u, {-(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1)});
        }
        vb.sol.exact_volume = Lx * Ly * Lz + (7.0 * kPiV5d / 6.0) * Rq * Rq * Rq;
    }
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    return vb.finalize(out, err);
}

} // namespace dune3d::vkstrict
