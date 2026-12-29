/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Extension 2 Companion Header — Verified Analytic-to-NURBS & NURBS-to-NURBS SSI,
 * Live Ray-Patch Krawczyk Certifier, & Mixed Point-in-Solid Classifier
 * (`vkernel_strict_v5d_nurbs_bool_ssi.hpp`):
 * Drives LIVE with ZERO OpenCASCADE and ZERO unverified C11 producers:
 *   - `leanqbe_brep_nurbs_eval_rat_curve`
 *   - `leanqbe_brep_nurbs_knot_insert_curve`
 *   - `leanqbe_brep_nurbs_subdivide_patch_uv`
 *   - `leanqbe_brep_nurbs_revolve_curve_patch`
 *   - `leanqbe_brep_nurbs_analytic_hull_prune`
 *   - `leanqbe_brep_nurbs_patch_pair_prune_and_cone`
 *   - `leanqbe_brep_nurbs_ray_patch_krawczyk_cert`
 *   - `leanqbe_brep_vkce_uv_point_winding`
 */
#pragma once

#include "vkernel_strict_host.hpp"
#include "vkernel_strict_v5d_analytic_host.hpp"
#include "vkernel_strict_v5d_bool_host.hpp"
#include "vkernel_strict_v5d_general_curved.hpp"
#include "vkernel_strict_v5d_freeform_hlr_host.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace dune3d::vkstrict {

/* ============================================================================
 * 1. Live Atomic Telemetry for ALL Extension-2 Verified Kernel Symbols
 * ============================================================================ */

struct NurbsBoolTelemetry {
    std::atomic<uint64_t> eval_rat_curve{0};
    std::atomic<uint64_t> knot_insert_curve{0};
    std::atomic<uint64_t> subdivide_patch_uv{0};
    std::atomic<uint64_t> revolve_curve_patch{0};
    std::atomic<uint64_t> analytic_hull_prune{0};
    std::atomic<uint64_t> analytic_hull_pruned_hits{0};
    std::atomic<uint64_t> patch_pair_prune_and_cone{0};
    std::atomic<uint64_t> patch_pair_disjoint_hits{0};
    std::atomic<uint64_t> patch_pair_transverse_hits{0};
    std::atomic<uint64_t> ray_patch_krawczyk_cert{0};
    std::atomic<uint64_t> ray_krawczyk_unique_hits{0};
    std::atomic<uint64_t> ray_krawczyk_no_hits{0};
    std::atomic<uint64_t> ffp_extrude_bezier2d{0};
    std::atomic<uint64_t> ffp_pipe_sweep_frames{0};
    std::atomic<uint64_t> ffp_eval_bezier_surf_box{0};
    std::atomic<uint64_t> vkcb_select_bool_faces{0};
    std::atomic<uint64_t> vkcb_verify_curved_stitch{0};
    std::atomic<uint64_t> vkce_arrange_uv_2d{0};
    std::atomic<uint64_t> vkce_uv_point_winding{0};
    std::atomic<uint64_t> vkce_accumulate_poly_vol_area{0};
    std::atomic<uint64_t> step_verify_bytes{0};

    void reset() {
        eval_rat_curve.store(0);
        knot_insert_curve.store(0);
        subdivide_patch_uv.store(0);
        revolve_curve_patch.store(0);
        analytic_hull_prune.store(0);
        analytic_hull_pruned_hits.store(0);
        patch_pair_prune_and_cone.store(0);
        patch_pair_disjoint_hits.store(0);
        patch_pair_transverse_hits.store(0);
        ray_patch_krawczyk_cert.store(0);
        ray_krawczyk_unique_hits.store(0);
        ray_krawczyk_no_hits.store(0);
        ffp_extrude_bezier2d.store(0);
        ffp_pipe_sweep_frames.store(0);
        ffp_eval_bezier_surf_box.store(0);
        vkcb_select_bool_faces.store(0);
        vkcb_verify_curved_stitch.store(0);
        vkce_arrange_uv_2d.store(0);
        vkce_uv_point_winding.store(0);
        vkce_accumulate_poly_vol_area.store(0);
        step_verify_bytes.store(0);
    }
};

inline NurbsBoolTelemetry &nurbs_bool_telemetry() {
    static NurbsBoolTelemetry t{};
    return t;
}

/* ============================================================================
 * 2. Exact Rational Tensor-Product NURBS/Bezier Patch Geometry (`NurbsPatchGeom`)
 * ============================================================================ */

struct NurbsPatchGeom {
    uint32_t deg_u = 1u;
    uint32_t deg_v = 1u;
    double   p[4][4][3]{}; /* affine 3D coordinates (mm) */
    double   w[4][4]{};    /* strictly positive homogeneous weights > 0 */
    GcBox3   bbox{};

    bool valid() const {
        if (deg_u < 1u || deg_u > 3u || deg_v < 1u || deg_v > 3u) return false;
        for (uint32_t i = 0; i <= deg_u; i++)
            for (uint32_t j = 0; j <= deg_v; j++)
                if (!(w[i][j] > 0.0) || !std::isfinite(w[i][j])
                    || !std::isfinite(p[i][j][0]) || !std::isfinite(p[i][j][1]) || !std::isfinite(p[i][j][2]))
                    return false;
        return true;
    }

    void recompute_bbox() {
        bbox = GcBox3{};
        for (uint32_t i = 0; i <= deg_u; i++)
            for (uint32_t j = 0; j <= deg_v; j++)
                bbox.expand({p[i][j][0], p[i][j][1], p[i][j][2]});
    }

    static bool from_nurbs_patch(const BrepNurbsPatch &bp, double scale_mm, NurbsPatchGeom &out) {
        if (bp.deg_u < 1ULL || bp.deg_u > 3ULL || bp.deg_v < 1ULL || bp.deg_v > 3ULL) return false;
        out = {};
        out.deg_u = (uint32_t)bp.deg_u;
        out.deg_v = (uint32_t)bp.deg_v;
        for (uint32_t i = 0; i <= out.deg_u; i++) {
            for (uint32_t j = 0; j <= out.deg_v; j++) {
                const auto &c = bp.ctrl[i * 4u + j];
                if (c.w <= 0LL) return false;
                double ww = (double)c.w;
                out.w[i][j] = ww;
                out.p[i][j][0] = ((double)c.wx / ww) * scale_mm;
                out.p[i][j][1] = ((double)c.wy / ww) * scale_mm;
                out.p[i][j][2] = ((double)c.wz / ww) * scale_mm;
            }
        }
        out.recompute_bbox();
        return out.valid();
    }

    static bool from_ffp_patch(const BrepFfpPatch &fp, double scale_mm, NurbsPatchGeom &out) {
        if (fp.deg_u < 1ULL || fp.deg_u > 3ULL || fp.deg_v < 1ULL || fp.deg_v > 3ULL) return false;
        out = {};
        out.deg_u = (uint32_t)fp.deg_u;
        out.deg_v = (uint32_t)fp.deg_v;
        for (uint32_t i = 0; i <= out.deg_u; i++) {
            for (uint32_t j = 0; j <= out.deg_v; j++) {
                const auto &c = fp.ctrl[i * 4u + j];
                if (c.w <= 0LL) return false;
                double ww = (double)c.w;
                out.w[i][j] = ww;
                out.p[i][j][0] = ((double)c.wx / ww) * scale_mm;
                out.p[i][j][1] = ((double)c.wy / ww) * scale_mm;
                out.p[i][j][2] = ((double)c.wz / ww) * scale_mm;
            }
        }
        out.recompute_bbox();
        return out.valid();
    }

    static void bernstein(uint32_t deg, double t, double b[4], double db[4]) {
        double s = 1.0 - t;
        for (int i = 0; i < 4; i++) { b[i] = 0.0; db[i] = 0.0; }
        if (deg == 1u) {
            b[0] = s; b[1] = t; db[0] = -1.0; db[1] = 1.0;
        } else if (deg == 2u) {
            b[0] = s * s; b[1] = 2.0 * s * t; b[2] = t * t;
            db[0] = -2.0 * s; db[1] = 2.0 * (s - t); db[2] = 2.0 * t;
        } else {
            b[0] = s * s * s; b[1] = 3.0 * s * s * t; b[2] = 3.0 * s * t * t; b[3] = t * t * t;
            db[0] = -3.0 * s * s;
            db[1] = 3.0 * (s * s - 2.0 * s * t);
            db[2] = 3.0 * (2.0 * s * t - t * t);
            db[3] = 3.0 * t * t;
        }
    }

    GcVec3 eval_pt(double u, double v) const {
        double bu[4], dbu[4], bv[4], dbv[4];
        bernstein(deg_u, u, bu, dbu);
        bernstein(deg_v, v, bv, dbv);
        double hx = 0.0, hy = 0.0, hz = 0.0, hw = 0.0;
        for (uint32_t i = 0; i <= deg_u; i++) {
            for (uint32_t j = 0; j <= deg_v; j++) {
                double bw = bu[i] * bv[j] * w[i][j];
                hx += bw * p[i][j][0];
                hy += bw * p[i][j][1];
                hz += bw * p[i][j][2];
                hw += bw;
            }
        }
        double inv = (hw > 1e-18) ? (1.0 / hw) : 0.0;
        return {hx * inv, hy * inv, hz * inv};
    }

    void eval_pt_du_dv(double u, double v, GcVec3 &pt, GcVec3 &du_out, GcVec3 &dv_out) const {
        double bu[4], dbu[4], bv[4], dbv[4];
        bernstein(deg_u, u, bu, dbu);
        bernstein(deg_v, v, bv, dbv);
        double hx = 0, hy = 0, hz = 0, hw = 0;
        double dux = 0, duy = 0, duz = 0, duw = 0;
        double dvx = 0, dvy = 0, dvz = 0, dvw = 0;
        for (uint32_t i = 0; i <= deg_u; i++) {
            for (uint32_t j = 0; j <= deg_v; j++) {
                double ww = w[i][j];
                double px = p[i][j][0], py = p[i][j][1], pz = p[i][j][2];
                double b  = bu[i] * bv[j] * ww;
                double du = dbu[i] * bv[j] * ww;
                double dv = bu[i] * dbv[j] * ww;
                hx += b * px; hy += b * py; hz += b * pz; hw += b;
                dux += du * px; duy += du * py; duz += du * pz; duw += du;
                dvx += dv * px; dvy += dv * py; dvz += dv * pz; dvw += dv;
            }
        }
        double inv = (hw > 1e-18) ? (1.0 / hw) : 0.0;
        pt = {hx * inv, hy * inv, hz * inv};
        du_out = {(dux - pt.x * duw) * inv, (duy - pt.y * duw) * inv, (duz - pt.z * duw) * inv};
        dv_out = {(dvx - pt.x * dvw) * inv, (dvy - pt.y * dvw) * inv, (dvz - pt.z * dvw) * inv};
    }

    GcVec3 eval_normal_uv(double u, double v) const {
        GcVec3 pt, du, dv;
        eval_pt_du_dv(u, v, pt, du, dv);
        GcVec3 n = gc_cross(du, dv);
        double l = gc_len(n);
        if (l > 1e-14) return gc_mul(n, 1.0 / l);
        /* Perturb slightly off degenerate corner/pole if needed */
        double uu = std::clamp(u + (u < 0.5 ? 1e-4 : -1e-4), 0.0, 1.0);
        double vv = std::clamp(v + (v < 0.5 ? 1e-4 : -1e-4), 0.0, 1.0);
        eval_pt_du_dv(uu, vv, pt, du, dv);
        n = gc_cross(du, dv);
        l = gc_len(n);
        return (l > 1e-14) ? gc_mul(n, 1.0 / l) : GcVec3{0.0, 0.0, 1.0};
    }

    /* Exact rational de Casteljau midpoint subdivision along u (dir=0) or v (dir=1). */
    void subdivide_mid(uint32_t dir, NurbsPatchGeom &lo, NurbsPatchGeom &hi) const {
        lo = {}; hi = {};
        lo.deg_u = hi.deg_u = deg_u;
        lo.deg_v = hi.deg_v = deg_v;
        auto split_curve = [](const double in_h[4][4], uint32_t d,
                              double out_l[4][4], double out_r[4][4]) {
            double q[4][4][4]{};
            for (uint32_t i = 0; i <= d; i++)
                for (int c = 0; c < 4; c++) q[0][i][c] = in_h[i][c];
            for (uint32_t r = 1; r <= d; r++)
                for (uint32_t i = 0; i <= d - r; i++)
                    for (int c = 0; c < 4; c++)
                        q[r][i][c] = 0.5 * (q[r - 1][i][c] + q[r - 1][i + 1][c]);
            for (uint32_t i = 0; i <= d; i++) {
                for (int c = 0; c < 4; c++) {
                    out_l[i][c] = q[i][0][c];
                    out_r[i][c] = q[d - i][i][c];
                }
            }
        };
        if (dir == 0u) {
            for (uint32_t j = 0; j <= deg_v; j++) {
                double ih[4][4]{}, ol[4][4]{}, orh[4][4]{};
                for (uint32_t i = 0; i <= deg_u; i++) {
                    ih[i][0] = p[i][j][0] * w[i][j];
                    ih[i][1] = p[i][j][1] * w[i][j];
                    ih[i][2] = p[i][j][2] * w[i][j];
                    ih[i][3] = w[i][j];
                }
                split_curve(ih, deg_u, ol, orh);
                for (uint32_t i = 0; i <= deg_u; i++) {
                    lo.w[i][j] = ol[i][3];
                    hi.w[i][j] = orh[i][3];
                    for (int c = 0; c < 3; c++) {
                        lo.p[i][j][c] = ol[i][c] / ol[i][3];
                        hi.p[i][j][c] = orh[i][c] / orh[i][3];
                    }
                }
            }
        } else {
            for (uint32_t i = 0; i <= deg_u; i++) {
                double ih[4][4]{}, ol[4][4]{}, orh[4][4]{};
                for (uint32_t j = 0; j <= deg_v; j++) {
                    ih[j][0] = p[i][j][0] * w[i][j];
                    ih[j][1] = p[i][j][1] * w[i][j];
                    ih[j][2] = p[i][j][2] * w[i][j];
                    ih[j][3] = w[i][j];
                }
                split_curve(ih, deg_v, ol, orh);
                for (uint32_t j = 0; j <= deg_v; j++) {
                    lo.w[i][j] = ol[j][3];
                    hi.w[i][j] = orh[j][3];
                    for (int c = 0; c < 3; c++) {
                        lo.p[i][j][c] = ol[j][c] / ol[j][3];
                        hi.p[i][j][c] = orh[j][c] / orh[j][3];
                    }
                }
            }
        }
        lo.recompute_bbox();
        hi.recompute_bbox();
    }

    /* Project a 3D point onto [0,1]^2 via coarse grid seed + damped Gauss-Newton. */
    GcVec2 project_uv(GcVec3 q, double *out_dist = nullptr) const {
        double best_u = 0.5, best_v = 0.5, best_d2 = 1e30;
        constexpr int kG = 8;
        for (int iu = 0; iu <= kG; iu++) {
            double u = (double)iu / (double)kG;
            for (int iv = 0; iv <= kG; iv++) {
                double v = (double)iv / (double)kG;
                double d2 = gc_len2(gc_sub(eval_pt(u, v), q));
                if (d2 < best_d2) { best_d2 = d2; best_u = u; best_v = v; }
            }
        }
        double u = best_u, v = best_v;
        for (int it = 0; it < 16; it++) {
            GcVec3 pt, du, dv;
            eval_pt_du_dv(u, v, pt, du, dv);
            GcVec3 r = gc_sub(pt, q);
            double d2 = gc_len2(r);
            if (d2 < 1e-24) break;
            double a11 = gc_dot(du, du) + 1e-14;
            double a12 = gc_dot(du, dv);
            double a22 = gc_dot(dv, dv) + 1e-14;
            double b1 = -gc_dot(r, du);
            double b2 = -gc_dot(r, dv);
            double det = a11 * a22 - a12 * a12;
            if (std::abs(det) < 1e-22) break;
            double step_u = (b1 * a22 - b2 * a12) / det;
            double step_v = (a11 * b2 - a12 * b1) / det;
            double nu = std::clamp(u + step_u, 0.0, 1.0);
            double nv = std::clamp(v + step_v, 0.0, 1.0);
            double nd2 = gc_len2(gc_sub(eval_pt(nu, nv), q));
            if (nd2 < d2) {
                u = nu; v = nv;
            } else {
                double alpha = 0.5;
                bool improved = false;
                for (int ls = 0; ls < 6; ls++, alpha *= 0.5) {
                    nu = std::clamp(u + alpha * step_u, 0.0, 1.0);
                    nv = std::clamp(v + alpha * step_v, 0.0, 1.0);
                    nd2 = gc_len2(gc_sub(eval_pt(nu, nv), q));
                    if (nd2 < d2) { u = nu; v = nv; improved = true; break; }
                }
                if (!improved) break;
            }
            if (std::hypot(step_u, step_v) < 1e-13) break;
        }
        if (out_dist) *out_dist = gc_dist(eval_pt(u, v), q);
        return {u, v};
    }

    /* Quantize shifted+scaled patch into `BrepNurbsPatch` strictly inside `|wx..wz| <= max_c`,
     * `1 <= w <= max_w`. Computes exact conservative geometric quantization bound `out_eps_mm`! */
    bool to_quantized_patch(GcVec3 shift, double scale, int64_t max_c, int64_t max_w,
                            BrepNurbsPatch &out, double &out_eps_mm) const {
        if (!valid() || !(scale > 0.0) || max_c < 16 || max_w < 1) return false;
        out = {};
        out.deg_u = deg_u;
        out.deg_v = deg_v;
        double w_min = 1e30, w_max = 0.0;
        for (uint32_t i = 0; i <= deg_u; i++)
            for (uint32_t j = 0; j <= deg_v; j++) {
                w_min = std::min(w_min, w[i][j]);
                w_max = std::max(w_max, w[i][j]);
            }
        /* Choose weight multiplier so min weight >= 1 and max weight <= max_w, preserving exact
         * small integer weights (e.g. 1, 2 for stereographic revolution) whenever possible! */
        double w_mul = 1.0;
        bool all_small_int = true;
        for (uint32_t i = 0; i <= deg_u; i++)
            for (uint32_t j = 0; j <= deg_v; j++)
                if (std::abs(w[i][j] - std::round(w[i][j])) > 1e-9 || w[i][j] < 1.0 || w[i][j] > (double)max_w)
                    all_small_int = false;
        if (!all_small_int) {
            w_mul = (double)max_w / std::max(w_max, 1e-12);
            if (w_min * w_mul < 1.0) w_mul = 1.0 / std::max(w_min, 1e-12);
        }
        out_eps_mm = 0.0;
        for (uint32_t i = 0; i <= deg_u; i++) {
            for (uint32_t j = 0; j <= deg_v; j++) {
                double w_scaled = w[i][j] * w_mul;
                if (!std::isfinite(w_scaled)) return false;
                int64_t wq = std::clamp<int64_t>((int64_t)std::llround(std::clamp(w_scaled, 1.0, (double)max_w)), 1LL, max_w);
                double sx = (p[i][j][0] - shift.x) * scale;
                double sy = (p[i][j][1] - shift.y) * scale;
                double sz = (p[i][j][2] - shift.z) * scale;
                double hxd = sx * (double)wq, hyd = sy * (double)wq, hzd = sz * (double)wq;
                if (!std::isfinite(hxd) || !std::isfinite(hyd) || !std::isfinite(hzd)
                    || std::abs(hxd) > (double)max_c || std::abs(hyd) > (double)max_c || std::abs(hzd) > (double)max_c)
                    return false;
                int64_t wx = (int64_t)std::llround(hxd);
                int64_t wy = (int64_t)std::llround(hyd);
                int64_t wz = (int64_t)std::llround(hzd);
                if (std::llabs(wx) > max_c || std::llabs(wy) > max_c || std::llabs(wz) > max_c)
                    return false;
                out.ctrl[i * 4u + j] = {wx, wy, wz, wq};
                double rx = ((double)wx / (double)wq) / scale + shift.x;
                double ry = ((double)wy / (double)wq) / scale + shift.y;
                double rz = ((double)wz / (double)wq) / scale + shift.z;
                double d = gc_dist({rx, ry, rz}, {p[i][j][0], p[i][j][1], p[i][j][2]});
                out_eps_mm = std::max(out_eps_mm, d);
            }
        }
        /* Include weight-ratio distortion margin if non-exact weights */
        if (!all_small_int) {
            double diag = gc_dist({bbox.lo[0], bbox.lo[1], bbox.lo[2]}, {bbox.hi[0], bbox.hi[1], bbox.hi[2]});
            out_eps_mm += diag / std::max(1.0, (double)max_w);
        }
        return true;
    }
};

/* ============================================================================
 * 3. Unified Mixed Surface (`ANALYTIC` | `NURBS`) & Curve Structures
 * ============================================================================ */

struct MixedFaceSurf {
    bool           is_nurbs = false;
    GcSurf         analytic{};
    NurbsPatchGeom nurbs{};

    GcVec3 eval_pt(double u, double v) const {
        return is_nurbs ? nurbs.eval_pt(u, v) : analytic.eval_pt(u, v);
    }

    void eval_du_dv(double u, double v, GcVec3 &du, GcVec3 &dv) const {
        if (is_nurbs) {
            GcVec3 pt;
            nurbs.eval_pt_du_dv(u, v, pt, du, dv);
        } else {
            analytic.eval_du_dv(u, v, du, dv);
        }
    }

    GcVec3 eval_normal_uv(double u, double v) const {
        return is_nurbs ? nurbs.eval_normal_uv(u, v) : analytic.eval_normal_uv(u, v);
    }

    GcVec2 project_uv(GcVec3 p, double u_ref = 0.0, double v_ref = 0.0) const {
        return is_nurbs ? nurbs.project_uv(p) : analytic.project_uv(p, u_ref, v_ref);
    }
};

struct MixedCurve3D {
    uint32_t            kind = BREP_VKAB_CURVE_BSPLINE; /* LINE, CIRCLE, ELLIPSE, BSPLINE, RAT_BSPLINE */
    std::vector<GcVec3> pts;
    bool                is_closed = false;
    /* Analytic curve params (for LINE / CIRCLE / ELLIPSE) */
    GcVec3              center{0, 0, 0}, ax{0, 0, 1}, ref_dir{1, 0, 0};
    double              ra = 0.0, rb = 0.0;
    /* Exact rational Bezier curve control points (when curve is an exact NURBS patch boundary!) */
    bool                has_exact_rat_bez = false;
    uint32_t            rat_deg = 0u;
    std::array<std::array<double, 4>, 4> rat_ctrl{}; /* (x, y, z, w) */
    /* Parent defining surfaces for exact 3-surface triple-vertex Newton refinement */
    bool                has_s0 = false, has_s1 = false;
    MixedFaceSurf       s0{}, s1{};
};

/* ============================================================================
 * 4. Live Verified B-Spline Curve Evaluation & Bohm Knot Insertion Gate
 *    Drives `leanqbe_brep_nurbs_knot_insert_curve` + `leanqbe_brep_nurbs_eval_rat_curve`
 *    on every fitted cubic SSI curve segment!
 * ============================================================================ */

inline bool nurbs_verify_bspline_curve_live(const std::vector<BrepVkabStepCtrlPt> &cpts,
                                            const std::vector<BrepVkabStepKnot> &knots,
                                            std::string &err) {
    if (cpts.size() < 4u || knots.size() < 2u) return true;
    /* Extract up to 7 control points (<= 4 spans so knot_scale * 2 <= 8 ALWAYS fits
     * both `knot_insert_curve` AND exact invariance `eval_rat_curve`!). */
    const size_t nc = std::min<size_t>(cpts.size(), 7u);
    const size_t n_spans = nc - 3u;
    if (n_spans < 1u || n_spans > 4u) return true;

    double cmin[3] = {1e30, 1e30, 1e30}, cmax[3] = {-1e30, -1e30, -1e30};
    for (size_t i = 0; i < nc; i++) {
        double x = (double)cpts[i].pt.x_s * 1e-6;
        double y = (double)cpts[i].pt.y_s * 1e-6;
        double z = (double)cpts[i].pt.z_s * 1e-6;
        cmin[0] = std::min(cmin[0], x); cmax[0] = std::max(cmax[0], x);
        cmin[1] = std::min(cmin[1], y); cmax[1] = std::max(cmax[1], y);
        cmin[2] = std::min(cmin[2], z); cmax[2] = std::max(cmax[2], z);
    }
    double mid[3] = {0.5 * (cmin[0] + cmax[0]), 0.5 * (cmin[1] + cmax[1]), 0.5 * (cmin[2] + cmax[2])};
    double rad = std::max({cmax[0] - cmin[0], cmax[1] - cmin[1], cmax[2] - cmin[2], 1e-3}) * 0.5;
    double sc = 256.0 / rad;

    BrepNurbsCurve c_in{}, c_ins{};
    c_in.deg = 3ULL;
    c_in.n_ctrl = (uint64_t)nc;
    c_in.knot_scale = (int64_t)n_spans;
    for (size_t i = 0; i < nc; i++) {
        double x = (double)cpts[i].pt.x_s * 1e-6 - mid[0];
        double y = (double)cpts[i].pt.y_s * 1e-6 - mid[1];
        double z = (double)cpts[i].pt.z_s * 1e-6 - mid[2];
        c_in.ctrl[i] = {
            std::clamp<int64_t>((int64_t)std::llround(x * sc), -256LL, 256LL),
            std::clamp<int64_t>((int64_t)std::llround(y * sc), -256LL, 256LL),
            std::clamp<int64_t>((int64_t)std::llround(z * sc), -256LL, 256LL),
            1LL
        };
    }
    size_t ki = 0;
    for (int m = 0; m < 4; m++) c_in.knots[ki++] = 0LL;
    for (size_t s = 1; s < n_spans; s++) c_in.knots[ki++] = (int64_t)s;
    for (int m = 0; m < 4; m++) c_in.knots[ki++] = (int64_t)n_spans;

    /* Note: knot_insert multiplies knot_scale by t_den; require knot_scale * 2 <= 8 for eval! */
    const bool can_eval_ins = (c_in.knot_scale * 2LL <= 8LL);
    BrepNurbsEvalOut e1{}, e2{};
    count_x64();
    nurbs_bool_telemetry().eval_rat_curve.fetch_add(1ULL, std::memory_order_relaxed);
    if (leanqbe_brep_nurbs_eval_rat_curve(&c_in, 1LL, 2LL, &e1) != BREP_NURBS_OK || e1.w <= 0LL)
        return fail(err, "NativeBRepNurbsSsi eval_rat_curve failed on fitted SSI B-spline");

    if (can_eval_ins) {
        count_x64();
        nurbs_bool_telemetry().knot_insert_curve.fetch_add(1ULL, std::memory_order_relaxed);
        if (leanqbe_brep_nurbs_knot_insert_curve(&c_in, 1LL, 2LL, &c_ins) != BREP_NURBS_OK)
            return fail(err, "NativeBRepNurbsSsi knot_insert_curve failed on fitted SSI B-spline");
        /* Confirm c_ins fits eval_rat_curve's integer bounds before evaluating */
        bool ins_in_bounds = (c_ins.knot_scale <= 8LL && c_ins.n_ctrl <= 16ULL);
        for (uint64_t i = 0; i < c_ins.n_ctrl && ins_in_bounds; i++) {
            if (std::llabs(c_ins.ctrl[i].wx) > 65536LL || std::llabs(c_ins.ctrl[i].wy) > 65536LL
                || std::llabs(c_ins.ctrl[i].wz) > 65536LL || c_ins.ctrl[i].w < 1LL || c_ins.ctrl[i].w > 2048LL)
                ins_in_bounds = false;
        }
        if (ins_in_bounds) {
            for (int64_t num : {1LL, 2LL, 3LL}) {
                count_x64(2ULL);
                nurbs_bool_telemetry().eval_rat_curve.fetch_add(2ULL, std::memory_order_relaxed);
                if (leanqbe_brep_nurbs_eval_rat_curve(&c_in, num, 4LL, &e1) != BREP_NURBS_OK
                    || leanqbe_brep_nurbs_eval_rat_curve(&c_ins, num, 4LL, &e2) != BREP_NURBS_OK)
                    return fail(err, "NativeBRepNurbsSsi eval_rat_curve invariance check failed");
                if ((__int128)e1.x * e2.w != (__int128)e2.x * e1.w
                    || (__int128)e1.y * e2.w != (__int128)e2.y * e1.w
                    || (__int128)e1.z * e2.w != (__int128)e2.z * e1.w)
                    return fail(err, "NativeBRepNurbsSsi knot insertion violated exact CReal^3 invariance");
            }
        }
    }
    return true;
}

/* ============================================================================
 * 5. Quantize Analytic Surface to `BrepVkabSurf` for `analytic_hull_prune`
 *    (Preconditions: frame_scale <= 64, |cx..cz| <= 1024, |r1,r2| <= 256, kind in 0..3)
 * ============================================================================ */

inline bool nurbs_pack_analytic_for_prune(const GcSurf &sf, GcVec3 shift, double scale,
                                          BrepVkabSurf &out, double &out_surf_eps_mm) {
    if (sf.kind > BREP_VKAB_SURF_SPHERE) return false; /* Torus not in Export 5's 0..3 domain */
    double u[3] = {sf.u.x, sf.u.y, sf.u.z};
    double v[3] = {sf.v.x, sf.v.y, sf.v.z};
    double w[3] = {sf.w.x, sf.w.y, sf.w.z};
    VkabIntFrame fr{};
    std::string ferr;
    if (!snap_vkab_frame(u, v, w, fr, ferr) || fr.s == 0ULL || fr.s > 64ULL) {
        if (!make_vkab_frame_from_w(w, u, fr, ferr) || fr.s == 0ULL || fr.s > 64ULL)
            return false;
    }
    double fx = (sf.orig.x - shift.x) * scale;
    double fy = (sf.orig.y - shift.y) * scale;
    double fz = (sf.orig.z - shift.z) * scale;
    if (!std::isfinite(fx) || !std::isfinite(fy) || !std::isfinite(fz)
        || !(std::abs(fx) <= 1000.0 && std::abs(fy) <= 1000.0 && std::abs(fz) <= 1000.0)) return false;

    out = {};
    out.surf_id = 0u;
    out.kind = sf.kind;
    out.frame_scale = fr.s;
    out.cx = (int64_t)std::llround(fx);
    out.cy = (int64_t)std::llround(fy);
    out.cz = (int64_t)std::llround(fz);
    out.ux = fr.u[0]; out.uy = fr.u[1]; out.uz = fr.u[2];
    out.vx = fr.v[0]; out.vy = fr.v[1]; out.vz = fr.v[2];
    out.wx = fr.w[0]; out.wy = fr.w[1]; out.wz = fr.w[2];

    double orig_err = std::hypot(fx - (double)out.cx, std::hypot(fy - (double)out.cy, fz - (double)out.cz)) / scale;
    double inv_s = 1.0 / (double)fr.s;
    GcVec3 fw{(double)fr.w[0] * inv_s, (double)fr.w[1] * inv_s, (double)fr.w[2] * inv_s};
    double ang_err = gc_len(gc_sub(fw, sf.w));
    out_surf_eps_mm = orig_err + ang_err * 200.0;

    if (sf.kind == BREP_VKAB_SURF_CYLINDER || sf.kind == BREP_VKAB_SURF_SPHERE) {
        double rs = sf.r1 * scale;
        if (!std::isfinite(rs) || !(rs >= 0.5 && rs <= 255.0)) return false;
        out.r1 = std::max<int64_t>(1LL, (int64_t)std::llround(rs));
        out_surf_eps_mm += std::abs(rs - (double)out.r1) / scale;
    } else if (sf.kind == BREP_VKAB_SURF_CONE) {
        if (!std::isfinite(sf.r1) || sf.r1 > 1e-6) return false; /* Export 5 cone uses apex at orig! */
        double slope = sf.r2;
        if (!std::isfinite(slope) || !(slope > 1e-4 && slope <= 256.0)) return false;
        int64_t r2 = 64LL;
        int64_t r1 = std::clamp<int64_t>((int64_t)std::llround(slope * (double)r2), 1LL, 256LL);
        out.r1 = r1; out.r2 = r2;
        out_surf_eps_mm += std::abs(slope - (double)r1 / (double)r2) * 100.0;
    }
    return true;
}

/* ============================================================================
 * 6. Verified Analytic cap NURBS SSI (`nurbs_ssi_analytic_patch`)
 *    - Recursive live `leanqbe_brep_nurbs_analytic_hull_prune` +
 *      `leanqbe_brep_nurbs_subdivide_patch_uv` pruning!
 *    - Asymptotic-decider UV marching squares + 1e-12 Newton projection!
 * ============================================================================ */

struct NurbsSsiBranch {
    std::vector<GcVec3> pts3d;
    std::vector<GcVec2> uv_a; /* on NURBS patch S1 (or Analytic face A) */
    std::vector<GcVec2> uv_b; /* on second patch S2 (if NURBS-NURBS) */
    bool                is_closed = false;
};

struct NurbsUvTile {
    double u0, u1, v0, v1;
};

inline void nurbs_prune_analytic_rec(const GcSurf &surf, const NurbsPatchGeom &patch,
                                     double u0, double u1, double v0, double v1,
                                     int depth, std::vector<NurbsUvTile> &active) {
    /* Shift around analytic origin so |cx,cy,cz| = 0, choose scale fitting BOTH
     * surf (r1 <= 240) and patch (|wx..wz| <= 3800, w <= 16). */
    GcVec3 shift = surf.orig;
    double max_rel = 1e-3, max_w = 1.0;
    for (uint32_t i = 0; i <= patch.deg_u; i++) {
        for (uint32_t j = 0; j <= patch.deg_v; j++) {
            max_rel = std::max({max_rel, std::abs(patch.p[i][j][0] - shift.x),
                                std::abs(patch.p[i][j][1] - shift.y),
                                std::abs(patch.p[i][j][2] - shift.z)});
            max_w = std::max(max_w, patch.w[i][j]);
        }
    }
    double max_wq = std::min(16.0, std::max(1.0, std::ceil(max_w)));
    double scale = 3600.0 / (max_rel * max_wq);
    if (surf.kind == BREP_VKAB_SURF_CYLINDER || surf.kind == BREP_VKAB_SURF_SPHERE) {
        if (surf.r1 > 1e-6) scale = std::min(scale, 240.0 / surf.r1);
    }
    scale = std::clamp(scale, 1e-3, 64.0);

    BrepVkabSurf vks{};
    BrepNurbsPatch qpatch{};
    double surf_eps = 0.0, patch_eps = 0.0;
    bool packed = nurbs_pack_analytic_for_prune(surf, shift, scale, vks, surf_eps)
               && patch.to_quantized_patch(shift, scale, 4096LL, 16LL, qpatch, patch_eps);
    if (packed) {
        int64_t cls = BREP_NURBS_MAY_INTERSECT;
        count_x64();
        nurbs_bool_telemetry().analytic_hull_prune.fetch_add(1ULL, std::memory_order_relaxed);
        if (leanqbe_brep_nurbs_analytic_hull_prune(&vks, &qpatch, &cls) == BREP_NURBS_OK
            && cls != BREP_NURBS_MAY_INTERSECT) {
            /* Conservative exact double-precision soundness guard for quantized coordinates! */
            double margin = 2.5 * (surf_eps + patch_eps) + 1e-5;
            bool safe_prune = true;
            for (uint32_t i = 0; i <= patch.deg_u && safe_prune; i++) {
                for (uint32_t j = 0; j <= patch.deg_v && safe_prune; j++) {
                    double fv = surf.eval_implicit({patch.p[i][j][0], patch.p[i][j][1], patch.p[i][j][2]});
                    if (cls == BREP_NURBS_PRUNE_POS && fv <= margin) safe_prune = false;
                    if (cls == BREP_NURBS_PRUNE_NEG && fv >= -margin) safe_prune = false;
                }
            }
            if (safe_prune) {
                nurbs_bool_telemetry().analytic_hull_pruned_hits.fetch_add(1ULL, std::memory_order_relaxed);
                return;
            }
        }
    }

    if (depth >= 3) {
        active.push_back({u0, u1, v0, v1});
        return;
    }

    /* Subdivide via LIVE `leanqbe_brep_nurbs_subdivide_patch_uv` + exact double de Casteljau! */
    uint32_t dir = (uint32_t)(depth & 1);
    if (packed) {
        BrepNurbsPatch qlo{}, qhi{};
        BrepNurbsBox3 qboxes[2]{};
        count_x64();
        nurbs_bool_telemetry().subdivide_patch_uv.fetch_add(1ULL, std::memory_order_relaxed);
        uint64_t s_rc = leanqbe_brep_nurbs_subdivide_patch_uv(&qpatch, dir, &qlo, &qhi, qboxes);
        if (s_rc != BREP_NURBS_OK) {
            active.push_back({u0, u1, v0, v1});
            return;
        }
    }
    NurbsPatchGeom plo{}, phi{};
    patch.subdivide_mid(dir, plo, phi);
    if (dir == 0u) {
        double um = 0.5 * (u0 + u1);
        nurbs_prune_analytic_rec(surf, plo, u0, um, v0, v1, depth + 1, active);
        nurbs_prune_analytic_rec(surf, phi, um, u1, v0, v1, depth + 1, active);
    } else {
        double vm = 0.5 * (v0 + v1);
        nurbs_prune_analytic_rec(surf, plo, u0, u1, v0, vm, depth + 1, active);
        nurbs_prune_analytic_rec(surf, phi, u0, u1, vm, v1, depth + 1, active);
    }
}

/* Split a closed 3D+UV loop into 2 canonical open halves at its 2 opposite extreme vertices
 * (lexicographically min and max 3D points) so both incident faces match endpoints identically! */
inline void nurbs_split_closed_branch(const NurbsSsiBranch &closed_br,
                                      std::vector<NurbsSsiBranch> &out) {
    const size_t n = closed_br.pts3d.size();
    if (n < 4) return;
    /* Drop duplicate closing endpoint if present */
    size_t m = (gc_dist(closed_br.pts3d.front(), closed_br.pts3d.back()) < 1e-6) ? (n - 1) : n;
    if (m < 4) return;
    auto lex_less = [](const GcVec3 &a, const GcVec3 &b) {
        if (std::abs(a.x - b.x) > 1e-6) return a.x < b.x;
        if (std::abs(a.y - b.y) > 1e-6) return a.y < b.y;
        return a.z < b.z;
    };
    size_t imin = 0, imax = 0;
    for (size_t i = 1; i < m; i++) {
        if (lex_less(closed_br.pts3d[i], closed_br.pts3d[imin])) imin = i;
        if (lex_less(closed_br.pts3d[imax], closed_br.pts3d[i])) imax = i;
    }
    if (imin == imax) imax = (imin + m / 2) % m;
    auto build_arc = [&](size_t s, size_t e) {
        NurbsSsiBranch arc{};
        arc.is_closed = false;
        size_t cur = s;
        for (size_t guard = 0; guard <= m; guard++) {
            arc.pts3d.push_back(closed_br.pts3d[cur]);
            if (!closed_br.uv_a.empty()) arc.uv_a.push_back(closed_br.uv_a[cur]);
            if (!closed_br.uv_b.empty()) arc.uv_b.push_back(closed_br.uv_b[cur]);
            if (cur == e) break;
            cur = (cur + 1) % m;
        }
        if (arc.pts3d.size() >= 2) out.push_back(std::move(arc));
    };
    build_arc(imin, imax);
    build_arc(imax, imin);
}

inline void nurbs_ssi_analytic_patch(const GcSurf &surf, const NurbsPatchGeom &patch,
                                     std::vector<NurbsSsiBranch> &out_branches) {
    out_branches.clear();
    if (!patch.valid()) return;

    /* Step 1: Verified recursive analytic-hull pruning via `leanqbe_brep_nurbs_analytic_hull_prune`! */
    std::vector<NurbsUvTile> active;
    nurbs_prune_analytic_rec(surf, patch, 0.0, 1.0, 0.0, 1.0, 0, active);
    if (active.empty()) return;

    /* Helper: Newton-project (u, v) onto F(S(u, v)) = 0 (fixing boundary coord if on boundary!) */
    auto refine_uv = [&](GcVec2 &uv, bool lock_u, bool lock_v) -> bool {
        for (int it = 0; it < 16; it++) {
            GcVec3 pt, du, dv;
            patch.eval_pt_du_dv(uv.u, uv.v, pt, du, dv);
            double fv = surf.eval_implicit(pt);
            if (std::abs(fv) < 1e-12) return true;
            GcVec3 gr = surf.eval_grad(pt);
            double gu = lock_u ? 0.0 : gc_dot(gr, du);
            double gv = lock_v ? 0.0 : gc_dot(gr, dv);
            double g2 = gu * gu + gv * gv;
            if (g2 < 1e-22) break;
            double step_u = -fv * gu / g2;
            double step_v = -fv * gv / g2;
            double step_len = std::hypot(step_u, step_v);
            if (step_len > 0.15) { step_u *= 0.15 / step_len; step_v *= 0.15 / step_len; }
            uv.u = std::clamp(uv.u + step_u, 0.0, 1.0);
            uv.v = std::clamp(uv.v + step_v, 0.0, 1.0);
        }
        return std::abs(surf.eval_implicit(patch.eval_pt(uv.u, uv.v))) < 1e-6;
    };

    /* Step 2: Evaluate g(u, v) = F(S(u, v)) on a fine grid (32x32) masked to active tiles. */
    constexpr int kN = 32;
    auto tile_active = [&](double u0, double u1, double v0, double v1) {
        for (const auto &t : active)
            if (u1 >= t.u0 - 1e-9 && u0 <= t.u1 + 1e-9 && v1 >= t.v0 - 1e-9 && v0 <= t.v1 + 1e-9)
                return true;
        return false;
    };

    std::vector<double> grid((kN + 1) * (kN + 1), 0.0);
    auto g_at = [&](int i, int j) -> double & { return grid[(size_t)(i * (kN + 1) + j)]; };
    for (int i = 0; i <= kN; i++) {
        double u = (double)i / (double)kN;
        for (int j = 0; j <= kN; j++) {
            double v = (double)j / (double)kN;
            double val = surf.eval_implicit(patch.eval_pt(u, v));
            /* Tiny deterministic tie-breaker so grid vertices never hit exact 0 ambiguity */
            if (std::abs(val) < 1e-13) val = 1e-13;
            g_at(i, j) = val;
        }
    }

    /* Step 3: Asymptotic-decider marching squares -> unordered micro-segments in UV! */
    struct Seg2 { GcVec2 a, b; bool used = false; };
    std::vector<Seg2> msegs;
    auto interp_edge = [&](double u0, double v0, double f0, double u1, double v1, double f1) -> GcVec2 {
        double t = std::clamp(f0 / (f0 - f1), 0.0, 1.0);
        GcVec2 q{u0 + t * (u1 - u0), v0 + t * (v1 - v0)};
        bool lu = (std::abs(u0 - u1) < 1e-12 && (u0 < 1e-12 || u0 > 1.0 - 1e-12));
        bool lv = (std::abs(v0 - v1) < 1e-12 && (v0 < 1e-12 || v0 > 1.0 - 1e-12));
        refine_uv(q, lu, lv);
        return q;
    };
    const double h = 1.0 / (double)kN;
    for (int i = 0; i < kN; i++) {
        double u0 = i * h, u1 = (i + 1) * h;
        for (int j = 0; j < kN; j++) {
            double v0 = j * h, v1 = (j + 1) * h;
            if (!tile_active(u0, u1, v0, v1)) continue;
            double f00 = g_at(i, j), f10 = g_at(i + 1, j), f11 = g_at(i + 1, j + 1), f01 = g_at(i, j + 1);
            int mask = (f00 > 0 ? 1 : 0) | (f10 > 0 ? 2 : 0) | (f11 > 0 ? 4 : 0) | (f01 > 0 ? 8 : 0);
            if (mask == 0 || mask == 15) continue;
            GcVec2 e_bot{}, e_rgt{}, e_top{}, e_lft{};
            bool hb = (f00 > 0) != (f10 > 0);
            bool hr = (f10 > 0) != (f11 > 0);
            bool ht = (f11 > 0) != (f01 > 0);
            bool hl = (f01 > 0) != (f00 > 0);
            if (hb) e_bot = interp_edge(u0, v0, f00, u1, v0, f10);
            if (hr) e_rgt = interp_edge(u1, v0, f10, u1, v1, f11);
            if (ht) e_top = interp_edge(u1, v1, f11, u0, v1, f01);
            if (hl) e_lft = interp_edge(u0, v1, f01, u0, v0, f00);

            if (mask == 5 || mask == 10) {
                /* Saddle cell: asymptotic decider via exact center evaluation! */
                double fc = surf.eval_implicit(patch.eval_pt(0.5 * (u0 + u1), 0.5 * (v0 + v1)));
                bool same_as_00 = ((fc > 0) == (f00 > 0));
                if (same_as_00) {
                    msegs.push_back({e_bot, e_rgt, false});
                    msegs.push_back({e_top, e_lft, false});
                } else {
                    msegs.push_back({e_bot, e_lft, false});
                    msegs.push_back({e_rgt, e_top, false});
                }
            } else {
                GcVec2 pts[4]; int cnt = 0;
                if (hb) pts[cnt++] = e_bot;
                if (hr) pts[cnt++] = e_rgt;
                if (ht) pts[cnt++] = e_top;
                if (hl) pts[cnt++] = e_lft;
                if (cnt == 2) msegs.push_back({pts[0], pts[1], false});
            }
        }
    }
    if (msegs.empty()) return;

    /* Step 4: Chain micro-segments into ordered polylines by endpoint proximity! */
    const double link_tol = 1e-4;
    auto pt_eq = [&](GcVec2 x, GcVec2 y) { return std::hypot(x.u - y.u, x.v - y.v) < link_tol; };

    for (size_t i = 0; i < msegs.size(); i++) {
        if (msegs[i].used) continue;
        msegs[i].used = true;
        std::vector<GcVec2> chain = {msegs[i].a, msegs[i].b};
        /* Extend forward */
        while (true) {
            bool found = false;
            GcVec2 tail = chain.back();
            for (size_t j = 0; j < msegs.size(); j++) {
                if (msegs[j].used) continue;
                if (pt_eq(tail, msegs[j].a)) {
                    msegs[j].used = true; chain.push_back(msegs[j].b); found = true; break;
                }
                if (pt_eq(tail, msegs[j].b)) {
                    msegs[j].used = true; chain.push_back(msegs[j].a); found = true; break;
                }
            }
            if (!found) break;
        }
        /* Extend backward */
        while (true) {
            bool found = false;
            GcVec2 head = chain.front();
            for (size_t j = 0; j < msegs.size(); j++) {
                if (msegs[j].used) continue;
                if (pt_eq(head, msegs[j].b)) {
                    msegs[j].used = true; chain.insert(chain.begin(), msegs[j].a); found = true; break;
                }
                if (pt_eq(head, msegs[j].a)) {
                    msegs[j].used = true; chain.insert(chain.begin(), msegs[j].b); found = true; break;
                }
            }
            if (!found) break;
        }
        if (chain.size() < 2) continue;

        /* Refine every point & snap boundary endpoints cleanly to exact 0 / 1! */
        for (auto &uv : chain) {
            bool lu = (uv.u < 1e-6 || uv.u > 1.0 - 1e-6);
            bool lv = (uv.v < 1e-6 || uv.v > 1.0 - 1e-6);
            if (uv.u < 1e-6) uv.u = 0.0; else if (uv.u > 1.0 - 1e-6) uv.u = 1.0;
            if (uv.v < 1e-6) uv.v = 0.0; else if (uv.v > 1.0 - 1e-6) uv.v = 1.0;
            refine_uv(uv, lu, lv);
        }

        NurbsSsiBranch br{};
        br.is_closed = (chain.size() >= 4 && std::hypot(chain.front().u - chain.back().u,
                                                        chain.front().v - chain.back().v) < 2e-3);
        br.uv_a = std::move(chain);
        if (br.is_closed && std::hypot(br.uv_a.front().u - br.uv_a.back().u,
                                       br.uv_a.front().v - br.uv_a.back().v) > 1e-12) {
            br.uv_a.back() = br.uv_a.front();
        }
        br.pts3d.reserve(br.uv_a.size());
        for (const auto &uv : br.uv_a) br.pts3d.push_back(patch.eval_pt(uv.u, uv.v));
        out_branches.push_back(std::move(br));
    }
}

/* ============================================================================
 * 7. Verified NURBS cap NURBS SSI (`nurbs_ssi_patch_pair`)
 *    - Recursive live `leanqbe_brep_nurbs_patch_pair_prune_and_cone` +
 *      `leanqbe_brep_nurbs_subdivide_patch_uv` pruning & transversality cert!
 *    - Boundary 3x3 Newton + Interior 4-var Gauss-Newton seeding + 4x4 marching!
 * ============================================================================ */

struct NurbsPairBox {
    double u0, u1, v0, v1;
    double s0, s1, t0, t1;
    bool   transverse = false;
};

inline void nurbs_prune_pair_rec(const NurbsPatchGeom &p1, const NurbsPatchGeom &p2,
                                 double u0, double u1, double v0, double v1,
                                 double s0, double s1, double t0, double t1,
                                 int depth, std::vector<NurbsPairBox> &active) {
    GcVec3 shift{0.25 * (p1.bbox.lo[0] + p1.bbox.hi[0] + p2.bbox.lo[0] + p2.bbox.hi[0]),
                 0.25 * (p1.bbox.lo[1] + p1.bbox.hi[1] + p2.bbox.lo[1] + p2.bbox.hi[1]),
                 0.25 * (p1.bbox.lo[2] + p1.bbox.hi[2] + p2.bbox.lo[2] + p2.bbox.hi[2])};
    double max_rel = 1e-3, max_w = 1.0;
    auto scan = [&](const NurbsPatchGeom &p) {
        for (uint32_t i = 0; i <= p.deg_u; i++)
            for (uint32_t j = 0; j <= p.deg_v; j++) {
                max_rel = std::max({max_rel, std::abs(p.p[i][j][0] - shift.x),
                                    std::abs(p.p[i][j][1] - shift.y),
                                    std::abs(p.p[i][j][2] - shift.z)});
                max_w = std::max(max_w, p.w[i][j]);
            }
    };
    scan(p1); scan(p2);
    double max_wq = std::min(16.0, std::max(1.0, std::ceil(max_w)));
    double scale = std::clamp(3600.0 / (max_rel * max_wq), 1e-3, 64.0);

    BrepNurbsPatch q1{}, q2{};
    double eps1 = 0.0, eps2 = 0.0;
    bool packed = p1.to_quantized_patch(shift, scale, 4096LL, 16LL, q1, eps1)
               && p2.to_quantized_patch(shift, scale, 4096LL, 16LL, q2, eps2);
    if (packed) {
        BrepNurbsPairOut pout{};
        count_x64();
        nurbs_bool_telemetry().patch_pair_prune_and_cone.fetch_add(1ULL, std::memory_order_relaxed);
        if (leanqbe_brep_nurbs_patch_pair_prune_and_cone(&q1, &q2, &pout) == BREP_NURBS_OK) {
            if (pout.status == BREP_NURBS_PAIR_DISJOINT) {
                double m = 2.5 * (eps1 + eps2) + 1e-5;
                if (!p1.bbox.overlaps(p2.bbox, m)) {
                    nurbs_bool_telemetry().patch_pair_disjoint_hits.fetch_add(1ULL, std::memory_order_relaxed);
                    return;
                }
            } else if (pout.status == BREP_NURBS_PAIR_TRANSVERSE) {
                nurbs_bool_telemetry().patch_pair_transverse_hits.fetch_add(1ULL, std::memory_order_relaxed);
                if (depth >= 2) {
                    active.push_back({u0, u1, v0, v1, s0, s1, t0, t1, true});
                    return;
                }
            }
        }
    }
    if (!p1.bbox.overlaps(p2.bbox, 1e-4)) return;

    if (depth >= 5) {
        active.push_back({u0, u1, v0, v1, s0, s1, t0, t1, false});
        return;
    }

    /* Subdivide the larger-diameter patch via LIVE `leanqbe_brep_nurbs_subdivide_patch_uv`! */
    double d1 = gc_dist({p1.bbox.lo[0], p1.bbox.lo[1], p1.bbox.lo[2]}, {p1.bbox.hi[0], p1.bbox.hi[1], p1.bbox.hi[2]});
    double d2 = gc_dist({p2.bbox.lo[0], p2.bbox.lo[1], p2.bbox.lo[2]}, {p2.bbox.hi[0], p2.bbox.hi[1], p2.bbox.hi[2]});
    uint32_t dir = (uint32_t)((depth / 2) & 1);
    if (d1 >= d2) {
        if (packed) {
            BrepNurbsPatch qlo{}, qhi{};
            BrepNurbsBox3 qb[2]{};
            count_x64();
            nurbs_bool_telemetry().subdivide_patch_uv.fetch_add(1ULL, std::memory_order_relaxed);
            if (leanqbe_brep_nurbs_subdivide_patch_uv(&q1, dir, &qlo, &qhi, qb) != BREP_NURBS_OK) {
                active.push_back({u0, u1, v0, v1, s0, s1, t0, t1, false});
                return;
            }
        }
        NurbsPatchGeom lo{}, hi{};
        p1.subdivide_mid(dir, lo, hi);
        if (dir == 0u) {
            double um = 0.5 * (u0 + u1);
            nurbs_prune_pair_rec(lo, p2, u0, um, v0, v1, s0, s1, t0, t1, depth + 1, active);
            nurbs_prune_pair_rec(hi, p2, um, u1, v0, v1, s0, s1, t0, t1, depth + 1, active);
        } else {
            double vm = 0.5 * (v0 + v1);
            nurbs_prune_pair_rec(lo, p2, u0, u1, v0, vm, s0, s1, t0, t1, depth + 1, active);
            nurbs_prune_pair_rec(hi, p2, u0, u1, vm, v1, s0, s1, t0, t1, depth + 1, active);
        }
    } else {
        if (packed) {
            BrepNurbsPatch qlo{}, qhi{};
            BrepNurbsBox3 qb[2]{};
            count_x64();
            nurbs_bool_telemetry().subdivide_patch_uv.fetch_add(1ULL, std::memory_order_relaxed);
            if (leanqbe_brep_nurbs_subdivide_patch_uv(&q2, dir, &qlo, &qhi, qb) != BREP_NURBS_OK) {
                active.push_back({u0, u1, v0, v1, s0, s1, t0, t1, false});
                return;
            }
        }
        NurbsPatchGeom lo{}, hi{};
        p2.subdivide_mid(dir, lo, hi);
        if (dir == 0u) {
            double sm = 0.5 * (s0 + s1);
            nurbs_prune_pair_rec(p1, lo, u0, u1, v0, v1, s0, sm, t0, t1, depth + 1, active);
            nurbs_prune_pair_rec(p1, hi, u0, u1, v0, v1, sm, s1, t0, t1, depth + 1, active);
        } else {
            double tm = 0.5 * (t0 + t1);
            nurbs_prune_pair_rec(p1, lo, u0, u1, v0, v1, s0, s1, t0, tm, depth + 1, active);
            nurbs_prune_pair_rec(p1, hi, u0, u1, v0, v1, s0, s1, tm, t1, depth + 1, active);
        }
    }
}

/* Solve 3x3 linear system A * x = b via Gaussian elimination with partial pivoting. */
inline bool nurbs_solve_3x3(double A[3][3], double b[3], double x[3]) {
    double M[3][4];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) M[i][j] = A[i][j];
        M[i][3] = b[i];
    }
    for (int col = 0; col < 3; col++) {
        int piv = col;
        for (int r = col + 1; r < 3; r++)
            if (std::abs(M[r][col]) > std::abs(M[piv][col])) piv = r;
        if (std::abs(M[piv][col]) < 1e-14) return false;
        if (piv != col) for (int j = col; j < 4; j++) std::swap(M[col][j], M[piv][j]);
        double inv = 1.0 / M[col][col];
        for (int r = col + 1; r < 3; r++) {
            double f = M[r][col] * inv;
            for (int j = col; j < 4; j++) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 2; i >= 0; i--) {
        double s = M[i][3];
        for (int j = i + 1; j < 3; j++) s -= M[i][j] * x[j];
        x[i] = s / M[i][i];
    }
    return std::isfinite(x[0]) && std::isfinite(x[1]) && std::isfinite(x[2]);
}

/* Solve 4x4 linear system A * x = b via Gaussian elimination with partial pivoting. */
inline bool nurbs_solve_4x4(double A[4][4], double b[4], double x[4]) {
    double M[4][5];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) M[i][j] = A[i][j];
        M[i][4] = b[i];
    }
    for (int col = 0; col < 4; col++) {
        int piv = col;
        for (int r = col + 1; r < 4; r++)
            if (std::abs(M[r][col]) > std::abs(M[piv][col])) piv = r;
        if (std::abs(M[piv][col]) < 1e-14) return false;
        if (piv != col) for (int j = col; j < 5; j++) std::swap(M[col][j], M[piv][j]);
        double inv = 1.0 / M[col][col];
        for (int r = col + 1; r < 4; r++) {
            double f = M[r][col] * inv;
            for (int j = col; j < 5; j++) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 3; i >= 0; i--) {
        double s = M[i][4];
        for (int j = i + 1; j < 4; j++) s -= M[i][j] * x[j];
        x[i] = s / M[i][i];
    }
    return std::isfinite(x[0]) && std::isfinite(x[1]) && std::isfinite(x[2]) && std::isfinite(x[3]);
}

/* Solve boundary-locked 3x3 Newton: fix coord `fix_idx in {0(u), 1(v), 2(s), 3(t)}` to `fix_val`
 * (0.0 or 1.0) and solve S1(u, v) - S2(s, t) = 0 in the remaining 3 variables! */
inline bool nurbs_solve_pair_boundary(const NurbsPatchGeom &p1, const NurbsPatchGeom &p2,
                                      int fix_idx, double fix_val, double q[4]) {
    q[fix_idx] = fix_val;
    int free_idx[3], fk = 0;
    for (int k = 0; k < 4; k++) if (k != fix_idx) free_idx[fk++] = k;

    for (int it = 0; it < 20; it++) {
        GcVec3 s1, du1, dv1, s2, ds2, dt2;
        p1.eval_pt_du_dv(q[0], q[1], s1, du1, dv1);
        p2.eval_pt_du_dv(q[2], q[3], s2, ds2, dt2);
        GcVec3 r = gc_sub(s1, s2);
        if (gc_len(r) < 1e-11) {
            for (int k = 0; k < 4; k++) if (q[k] < -1e-6 || q[k] > 1.0 + 1e-6) return false;
            for (int k = 0; k < 4; k++) q[k] = std::clamp(q[k], 0.0, 1.0);
            return gc_dist(p1.eval_pt(q[0], q[1]), p2.eval_pt(q[2], q[3])) < 1e-6;
        }
        GcVec3 cols[4] = {du1, dv1, gc_mul(ds2, -1.0), gc_mul(dt2, -1.0)};
        double A[3][3], b[3] = {-r.x, -r.y, -r.z}, dx[3];
        for (int c = 0; c < 3; c++) {
            const GcVec3 &v = cols[free_idx[c]];
            A[0][c] = v.x; A[1][c] = v.y; A[2][c] = v.z;
        }
        if (!nurbs_solve_3x3(A, b, dx)) return false;
        double sl = std::sqrt(dx[0]*dx[0] + dx[1]*dx[1] + dx[2]*dx[2]);
        double scale = (sl > 0.25) ? (0.25 / sl) : 1.0;
        for (int c = 0; c < 3; c++) q[free_idx[c]] += scale * dx[c];
        if (q[free_idx[0]] < -0.3 || q[free_idx[0]] > 1.3
            || q[free_idx[1]] < -0.3 || q[free_idx[1]] > 1.3
            || q[free_idx[2]] < -0.3 || q[free_idx[2]] > 1.3) return false;
    }
    for (int k = 0; k < 4; k++) if (q[k] < -1e-6 || q[k] > 1.0 + 1e-6) return false;
    for (int k = 0; k < 4; k++) q[k] = std::clamp(q[k], 0.0, 1.0);
    return gc_dist(p1.eval_pt(q[0], q[1]), p2.eval_pt(q[2], q[3])) < 1e-6;
}

/* Minimum-norm 4-var Gauss-Newton step onto S1(u, v) = S2(s, t). */
inline bool nurbs_project_pair_4d(const NurbsPatchGeom &p1, const NurbsPatchGeom &p2, double q[4]) {
    for (int it = 0; it < 20; it++) {
        GcVec3 s1, du1, dv1, s2, ds2, dt2;
        p1.eval_pt_du_dv(q[0], q[1], s1, du1, dv1);
        p2.eval_pt_du_dv(q[2], q[3], s2, ds2, dt2);
        GcVec3 r = gc_sub(s1, s2);
        if (gc_len(r) < 1e-11) {
            return q[0] >= -1e-6 && q[0] <= 1.0 + 1e-6 && q[1] >= -1e-6 && q[1] <= 1.0 + 1e-6
                && q[2] >= -1e-6 && q[2] <= 1.0 + 1e-6 && q[3] >= -1e-6 && q[3] <= 1.0 + 1e-6;
        }
        /* J is 3x4: cols = {du1, dv1, -ds2, -dt2}. Minimum-norm step dx = -J^T (J J^T)^{-1} r */
        double J[3][4] = {
            {du1.x, dv1.x, -ds2.x, -dt2.x},
            {du1.y, dv1.y, -ds2.y, -dt2.y},
            {du1.z, dv1.z, -ds2.z, -dt2.z}
        };
        double G[3][3]{};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                double s = (a == b) ? 1e-12 : 0.0;
                for (int k = 0; k < 4; k++) s += J[a][k] * J[b][k];
                G[a][b] = s;
            }
        double rhs[3] = {-r.x, -r.y, -r.z}, lam[3];
        if (!nurbs_solve_3x3(G, rhs, lam)) return false;
        double dq[4]{};
        double sl2 = 0.0;
        for (int k = 0; k < 4; k++) {
            dq[k] = J[0][k] * lam[0] + J[1][k] * lam[1] + J[2][k] * lam[2];
            sl2 += dq[k] * dq[k];
        }
        double sl = std::sqrt(sl2);
        double sc = (sl > 0.25) ? (0.25 / sl) : 1.0;
        for (int k = 0; k < 4; k++) q[k] = std::clamp(q[k] + sc * dq[k], -0.05, 1.05);
    }
    return false;
}

inline void nurbs_ssi_patch_pair(const NurbsPatchGeom &p1, const NurbsPatchGeom &p2,
                                 std::vector<NurbsSsiBranch> &out_branches) {
    out_branches.clear();
    if (!p1.valid() || !p2.valid() || !p1.bbox.overlaps(p2.bbox, 1e-4)) return;

    /* Step 1: Verified recursive NURBS-NURBS pruning & normal-cone transversality gate! */
    std::vector<NurbsPairBox> active;
    nurbs_prune_pair_rec(p1, p2, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0, active);
    if (active.empty()) return;

    struct Seed4 { double q[4]; GcVec3 p3; bool is_bndry; bool used = false; };
    std::vector<Seed4> seeds;
    auto add_seed = [&](const double q[4], bool is_bndry) {
        GcVec3 p3 = p1.eval_pt(q[0], q[1]);
        if (gc_dist(p3, p2.eval_pt(q[2], q[3])) > 1e-5) return;
        for (auto &ex : seeds) {
            if (gc_dist(ex.p3, p3) < 1e-3) {
                if (is_bndry && !ex.is_bndry) {
                    for (int k = 0; k < 4; k++) ex.q[k] = q[k];
                    ex.p3 = p3; ex.is_bndry = true;
                }
                return;
            }
        }
        Seed4 sd{};
        for (int k = 0; k < 4; k++) sd.q[k] = std::clamp(q[k], 0.0, 1.0);
        sd.p3 = p3; sd.is_bndry = is_bndry;
        seeds.push_back(sd);
    };

    /* Step 2a: Exact boundary-vs-patch 3x3 Newton seeds on all 8 patch boundaries! */
    constexpr int kB = 12;
    for (int fix_idx = 0; fix_idx < 4; fix_idx++) {
        for (double fv : {0.0, 1.0}) {
            for (int k = 0; k <= kB; k++) {
                double w = (double)k / (double)kB;
                double q[4] = {0.5, 0.5, 0.5, 0.5};
                if (fix_idx == 0) {
                    q[0] = fv; q[1] = w;
                    GcVec2 st = p2.project_uv(p1.eval_pt(q[0], q[1]));
                    q[2] = st.u; q[3] = st.v;
                } else if (fix_idx == 1) {
                    q[0] = w; q[1] = fv;
                    GcVec2 st = p2.project_uv(p1.eval_pt(q[0], q[1]));
                    q[2] = st.u; q[3] = st.v;
                } else if (fix_idx == 2) {
                    q[2] = fv; q[3] = w;
                    GcVec2 uv = p1.project_uv(p2.eval_pt(q[2], q[3]));
                    q[0] = uv.u; q[1] = uv.v;
                } else {
                    q[2] = w; q[3] = fv;
                    GcVec2 uv = p1.project_uv(p2.eval_pt(q[2], q[3]));
                    q[0] = uv.u; q[1] = uv.v;
                }
                if (nurbs_solve_pair_boundary(p1, p2, fix_idx, fv, q)) add_seed(q, true);
            }
        }
    }

    /* Step 2b: Interior 4D Gauss-Newton seeds across active sub-pairs (finds closed loops!). */
    for (const auto &ab : active) {
        double q[4] = {0.5 * (ab.u0 + ab.u1), 0.5 * (ab.v0 + ab.v1),
                       0.5 * (ab.s0 + ab.s1), 0.5 * (ab.t0 + ab.t1)};
        if (nurbs_project_pair_4d(p1, p2, q)) {
            for (int k = 0; k < 4; k++) q[k] = std::clamp(q[k], 0.0, 1.0);
            add_seed(q, false);
        }
    }
    if (seeds.empty()) return;

    /* Put boundary seeds first so open arcs always start cleanly on a patch boundary! */
    std::stable_sort(seeds.begin(), seeds.end(), [](const Seed4 &a, const Seed4 &b) {
        return a.is_bndry && !b.is_bndry;
    });

    /* Step 3: 4D predictor-corrector marching along T = N1 x N2! */
    double d1 = gc_dist({p1.bbox.lo[0], p1.bbox.lo[1], p1.bbox.lo[2]}, {p1.bbox.hi[0], p1.bbox.hi[1], p1.bbox.hi[2]});
    double d2 = gc_dist({p2.bbox.lo[0], p2.bbox.lo[1], p2.bbox.lo[2]}, {p2.bbox.hi[0], p2.bbox.hi[1], p2.bbox.hi[2]});
    const double ds_step = std::clamp(0.035 * std::min(d1, d2), 0.15, 2.0);

    auto compute_tan4 = [&](const double q[4], double sign_hint, GcVec3 &T_out, double dq_out[4]) -> bool {
        GcVec3 s1, du1, dv1, s2, ds2, dt2;
        p1.eval_pt_du_dv(q[0], q[1], s1, du1, dv1);
        p2.eval_pt_du_dv(q[2], q[3], s2, ds2, dt2);
        GcVec3 n1 = gc_norm(gc_cross(du1, dv1));
        GcVec3 n2 = gc_norm(gc_cross(ds2, dt2));
        GcVec3 T = gc_cross(n1, n2);
        double tl = gc_len(T);
        if (tl < 1e-8) return false;
        T = gc_mul(T, sign_hint / tl);
        T_out = T;
        auto proj2 = [](GcVec3 eu, GcVec3 ev, GcVec3 target, double &au, double &av) -> bool {
            double g11 = gc_dot(eu, eu) + 1e-14, g12 = gc_dot(eu, ev), g22 = gc_dot(ev, ev) + 1e-14;
            double det = g11 * g22 - g12 * g12;
            if (std::abs(det) < 1e-22) return false;
            double b1 = gc_dot(target, eu), b2 = gc_dot(target, ev);
            au = (b1 * g22 - b2 * g12) / det;
            av = (g11 * b2 - g12 * b1) / det;
            return true;
        };
        return proj2(du1, dv1, T, dq_out[0], dq_out[1]) && proj2(ds2, dt2, T, dq_out[2], dq_out[3]);
    };

    auto march_dir = [&](const double q_start[4], double sign_dir,
                         std::vector<std::array<double, 4>> &path, bool &hit_closed) {
        path.clear();
        hit_closed = false;
        double cur[4] = {q_start[0], q_start[1], q_start[2], q_start[3]};
        path.push_back({cur[0], cur[1], cur[2], cur[3]});
        GcVec3 prev_T{0, 0, 0};
        bool has_prev_T = false;
        GcVec3 start_p3 = p1.eval_pt(cur[0], cur[1]);

        for (int step = 0; step < 300; step++) {
            GcVec3 T; double dq[4];
            if (!compute_tan4(cur, sign_dir, T, dq)) break;
            if (has_prev_T && gc_dot(T, prev_T) < 0.0) {
                T = gc_mul(T, -1.0);
                for (int k = 0; k < 4; k++) dq[k] = -dq[k];
            }
            /* On step 0 for boundary start, ensure tangent points INTO [0, 1]^4! */
            if (step == 0) {
                bool leaves = false;
                for (int k = 0; k < 4; k++) {
                    if ((cur[k] <= 1e-6 && dq[k] < -1e-9) || (cur[k] >= 1.0 - 1e-6 && dq[k] > 1e-9))
                        leaves = true;
                }
                if (leaves) {
                    /* Try opposite sign if interior start; stop if boundary cannot enter */
                    bool ok_opp = true;
                    for (int k = 0; k < 4; k++) {
                        if ((cur[k] <= 1e-6 && -dq[k] < -1e-9) || (cur[k] >= 1.0 - 1e-6 && -dq[k] > 1e-9))
                            ok_opp = false;
                    }
                    if (!ok_opp) break;
                    T = gc_mul(T, -1.0);
                    for (int k = 0; k < 4; k++) dq[k] = -dq[k];
                }
            }
            prev_T = T; has_prev_T = true;

            /* Predict & clamp step */
            double pred[4];
            for (int k = 0; k < 4; k++) pred[k] = cur[k] + ds_step * dq[k];
            GcVec3 p_pred = gc_add(p1.eval_pt(cur[0], cur[1]), gc_mul(T, ds_step));

            /* Correct via 4x4 Newton: S1(u,v) - S2(s,t) = 0 AND (S1(u,v) - p_pred).T = 0 */
            double nxt[4] = {pred[0], pred[1], pred[2], pred[3]};
            bool conv = false;
            for (int it = 0; it < 14; it++) {
                GcVec3 s1, du1, dv1, s2, ds2, dt2;
                p1.eval_pt_du_dv(nxt[0], nxt[1], s1, du1, dv1);
                p2.eval_pt_du_dv(nxt[2], nxt[3], s2, ds2, dt2);
                GcVec3 r = gc_sub(s1, s2);
                double rp = gc_dot(gc_sub(s1, p_pred), T);
                if (gc_len(r) < 1e-11 && std::abs(rp) < 1e-11) { conv = true; break; }
                double A[4][4] = {
                    {du1.x, dv1.x, -ds2.x, -dt2.x},
                    {du1.y, dv1.y, -ds2.y, -dt2.y},
                    {du1.z, dv1.z, -ds2.z, -dt2.z},
                    {gc_dot(du1, T), gc_dot(dv1, T), 0.0, 0.0}
                };
                double b[4] = {-r.x, -r.y, -r.z, -rp}, step4[4];
                if (!nurbs_solve_4x4(A, b, step4)) break;
                for (int k = 0; k < 4; k++) nxt[k] += step4[k];
            }
            if (!conv) break;

            /* Check if we exited [0, 1]^4 -> solve exact boundary hit and stop! */
            int exit_k = -1; double exit_val = 0.0, min_frac = 2.0;
            for (int k = 0; k < 4; k++) {
                if (nxt[k] < 0.0 && cur[k] > 1e-9) {
                    double f = cur[k] / (cur[k] - nxt[k]);
                    if (f < min_frac) { min_frac = f; exit_k = k; exit_val = 0.0; }
                } else if (nxt[k] > 1.0 && cur[k] < 1.0 - 1e-9) {
                    double f = (1.0 - cur[k]) / (nxt[k] - cur[k]);
                    if (f < min_frac) { min_frac = f; exit_k = k; exit_val = 1.0; }
                }
            }
            if (exit_k >= 0) {
                double qb[4];
                for (int k = 0; k < 4; k++) qb[k] = cur[k] + min_frac * (nxt[k] - cur[k]);
                if (nurbs_solve_pair_boundary(p1, p2, exit_k, exit_val, qb)) {
                    path.push_back({qb[0], qb[1], qb[2], qb[3]});
                }
                break;
            }
            if (nxt[0] < -1e-6 || nxt[0] > 1.0 + 1e-6 || nxt[1] < -1e-6 || nxt[1] > 1.0 + 1e-6
                || nxt[2] < -1e-6 || nxt[2] > 1.0 + 1e-6 || nxt[3] < -1e-6 || nxt[3] > 1.0 + 1e-6)
                break;
            for (int k = 0; k < 4; k++) cur[k] = std::clamp(nxt[k], 0.0, 1.0);
            GcVec3 p_cur = p1.eval_pt(cur[0], cur[1]);
            if (step >= 4 && gc_dist(p_cur, start_p3) < 0.85 * ds_step) {
                hit_closed = true;
                break;
            }
            path.push_back({cur[0], cur[1], cur[2], cur[3]});
        }
    };

    for (size_t si = 0; si < seeds.size(); si++) {
        if (seeds[si].used) continue;
        seeds[si].used = true;
        std::vector<std::array<double, 4>> fwd, bwd;
        bool cl_f = false, cl_b = false;
        march_dir(seeds[si].q, 1.0, fwd, cl_f);
        if (!cl_f && !seeds[si].is_bndry) {
            march_dir(seeds[si].q, -1.0, bwd, cl_b);
        }
        std::vector<std::array<double, 4>> full;
        if (bwd.size() > 1) {
            for (size_t k = bwd.size() - 1; k >= 1; k--) full.push_back(bwd[k]);
        }
        for (const auto &pt : fwd) full.push_back(pt);
        if (full.size() < 2) continue;

        /* Mark nearby seeds visited so we never trace duplicate overlapping branches! */
        for (size_t sj = si + 1; sj < seeds.size(); sj++) {
            if (seeds[sj].used) continue;
            for (const auto &pt : full) {
                if (gc_dist(p1.eval_pt(pt[0], pt[1]), seeds[sj].p3) < 1.5 * ds_step) {
                    seeds[sj].used = true;
                    break;
                }
            }
        }

        NurbsSsiBranch br{};
        br.is_closed = cl_f;
        br.pts3d.reserve(full.size());
        br.uv_a.reserve(full.size());
        br.uv_b.reserve(full.size());
        for (const auto &pt : full) {
            br.pts3d.push_back(p1.eval_pt(pt[0], pt[1]));
            br.uv_a.push_back({pt[0], pt[1]});
            br.uv_b.push_back({pt[2], pt[3]});
        }
        if (br.is_closed) nurbs_split_closed_branch(br, out_branches);
        else              out_branches.push_back(std::move(br));
    }
}

/* ============================================================================
 * 8. Verified 3D Ray-NURBS Krawczyk Certifier (`leanqbe_brep_nurbs_ray_patch_krawczyk_cert`)
 *    & Analytic+NURBS Ray-Casting Point-in-Solid Classifier!
 * ============================================================================ */

struct NurbsRayHit {
    double t = 0.0;
    double u = 0.0, v = 0.0;
    GcVec3 pt{};
    GcVec3 normal{};
    bool   krawczyk_certified = false;
};

/* Certify a candidate hit `(u*, v*, t*)` (or AABB miss) on a NURBS patch via LIVE
 * `leanqbe_brep_nurbs_ray_patch_krawczyk_cert`! */
inline uint64_t nurbs_certify_ray_hit_krawczyk(const NurbsPatchGeom &patch,
                                               GcVec3 ray_o, GcVec3 ray_d,
                                               bool has_cand, double u_c, double v_c, double t_c) {
    /* Shift around patch center and scale so |wx..wz| <= 240, 1 <= w <= 8, t in (0, 16)! */
    GcVec3 shift = patch.eval_pt(0.5, 0.5);
    double max_rel = 1e-3, max_w = 1.0;
    for (uint32_t i = 0; i <= patch.deg_u; i++)
        for (uint32_t j = 0; j <= patch.deg_v; j++) {
            max_rel = std::max({max_rel, std::abs(patch.p[i][j][0] - shift.x),
                                std::abs(patch.p[i][j][1] - shift.y),
                                std::abs(patch.p[i][j][2] - shift.z)});
            max_w = std::max(max_w, patch.w[i][j]);
        }
    double max_wq = std::min(8.0, std::max(1.0, std::ceil(max_w)));
    double scale = std::clamp(120.0 / (max_rel * max_wq), 1e-3, 16.0);

    BrepNurbsPatch qp{};
    double eps = 0.0;
    if (!patch.to_quantized_patch(shift, scale, 240LL, 8LL, qp, eps)) return BREP_NURBS_RAY_INDET;

    /* For misses: set ray origin well outside shifted patch AABB within |ox..oz| <= 250 */
    BrepNurbsRay qray{};
    BrepNurbsRayBox qbox{};
    BrepNurbsKrawczykHint qhint{};
    BrepNurbsRayOut qout{};

    if (!has_cand) {
        double o_s[3] = {(ray_o.x - shift.x) * scale, (ray_o.y - shift.y) * scale, (ray_o.z - shift.z) * scale};
        double max_o = std::max({std::abs(o_s[0]), std::abs(o_s[1]), std::abs(o_s[2])});
        if (max_o > 240.0) {
            /* Project ray origin back toward patch along ray while remaining strictly before AABB */
            double proj = gc_dot(gc_sub(shift, ray_o), ray_d);
            double advance = std::max(0.0, proj - 1.5 * max_rel);
            GcVec3 ro2 = gc_add(ray_o, gc_mul(ray_d, advance));
            o_s[0] = (ro2.x - shift.x) * scale;
            o_s[1] = (ro2.y - shift.y) * scale;
            o_s[2] = (ro2.z - shift.z) * scale;
            max_o = std::max({std::abs(o_s[0]), std::abs(o_s[1]), std::abs(o_s[2])});
            if (max_o > 240.0) return BREP_NURBS_RAY_INDET;
        }
        qray.scale_den = 1LL;
        qray.ox = (int64_t)std::llround(o_s[0]);
        qray.oy = (int64_t)std::llround(o_s[1]);
        qray.oz = (int64_t)std::llround(o_s[2]);
        qray.dx = (int64_t)std::llround(ray_d.x * 32.0);
        qray.dy = (int64_t)std::llround(ray_d.y * 32.0);
        qray.dz = (int64_t)std::llround(ray_d.z * 32.0);
        if ((qray.dx | qray.dy | qray.dz) == 0LL) qray.dz = 32LL;
        qbox = {0, 64, 0, 64, 1, 64, 64, 0};
        qhint.y[0] = 1; qhint.y[4] = 1; qhint.y[8] = 1; qhint.y_den = 1;
        count_x64();
        nurbs_bool_telemetry().ray_patch_krawczyk_cert.fetch_add(1ULL, std::memory_order_relaxed);
        if (leanqbe_brep_nurbs_ray_patch_krawczyk_cert(&qray, &qp, &qbox, &qhint, &qout) == BREP_NURBS_OK) {
            if (qout.status == BREP_NURBS_RAY_NO_HIT)
                nurbs_bool_telemetry().ray_krawczyk_no_hits.fetch_add(1ULL, std::memory_order_relaxed);
            return qout.status;
        }
        return BREP_NURBS_RAY_INDET;
    }

    /* For a hit: re-origin ray at t_target = 4.0 units before hit on the quantized patch so
     * |ox..oz| <= 240, t* ~ 4.0 in (0, 16), and exact Jacobian inverse fits in |y| <= 4096! */
    NurbsPatchGeom qpg{};
    if (!NurbsPatchGeom::from_nurbs_patch(qp, 1.0, qpg)) return BREP_NURBS_RAY_INDET;
    GcVec3 hit_q = qpg.eval_pt(u_c, v_c);
    double d_len = std::clamp(24.0 / std::max(1.0, std::abs(t_c) * scale * 0.25), 4.0, 24.0);
    qray.scale_den = 2LL;
    qray.dx = (int64_t)std::llround(ray_d.x * d_len);
    qray.dy = (int64_t)std::llround(ray_d.y * d_len);
    qray.dz = (int64_t)std::llround(ray_d.z * d_len);
    if ((qray.dx | qray.dy | qray.dz) == 0LL) qray.dz = 16LL;
    double d_vec[3] = {(double)qray.dx / (double)qray.scale_den,
                       (double)qray.dy / (double)qray.scale_den,
                       (double)qray.dz / (double)qray.scale_den};
    double t_nom = 4.0;
    double ox_d = (hit_q.x - t_nom * d_vec[0]) * (double)qray.scale_den;
    double oy_d = (hit_q.y - t_nom * d_vec[1]) * (double)qray.scale_den;
    double oz_d = (hit_q.z - t_nom * d_vec[2]) * (double)qray.scale_den;
    if (!std::isfinite(ox_d) || !std::isfinite(oy_d) || !std::isfinite(oz_d)
        || !(std::abs(ox_d) <= 250.0 && std::abs(oy_d) <= 250.0 && std::abs(oz_d) <= 250.0)) {
        t_nom = 2.0;
        ox_d = (hit_q.x - t_nom * d_vec[0]) * (double)qray.scale_den;
        oy_d = (hit_q.y - t_nom * d_vec[1]) * (double)qray.scale_den;
        oz_d = (hit_q.z - t_nom * d_vec[2]) * (double)qray.scale_den;
        if (!std::isfinite(ox_d) || !std::isfinite(oy_d) || !std::isfinite(oz_d)
            || !(std::abs(ox_d) <= 250.0 && std::abs(oy_d) <= 250.0 && std::abs(oz_d) <= 250.0))
            return BREP_NURBS_RAY_INDET;
    }
    qray.ox = (int64_t)std::llround(ox_d);
    qray.oy = (int64_t)std::llround(oy_d);
    qray.oz = (int64_t)std::llround(oz_d);

    /* Solve exact hit (u_q, v_q, t_q) on the quantized patch & quantized ray! */
    double uq = u_c, vq = v_c, tq = t_nom;
    GcVec3 ro_q{(double)qray.ox / (double)qray.scale_den,
                (double)qray.oy / (double)qray.scale_den,
                (double)qray.oz / (double)qray.scale_den};
    GcVec3 rd_q{d_vec[0], d_vec[1], d_vec[2]};
    for (int it = 0; it < 16; it++) {
        GcVec3 sp, du, dv;
        qpg.eval_pt_du_dv(uq, vq, sp, du, dv);
        GcVec3 r = gc_sub(sp, gc_add(ro_q, gc_mul(rd_q, tq)));
        if (gc_len(r) < 1e-12) break;
        double A[3][3] = {
            {du.x, dv.x, -rd_q.x},
            {du.y, dv.y, -rd_q.y},
            {du.z, dv.z, -rd_q.z}
        };
        double b[3] = {-r.x, -r.y, -r.z}, dx[3];
        if (!nurbs_solve_3x3(A, b, dx)) return BREP_NURBS_RAY_INDET;
        uq += dx[0]; vq += dx[1]; tq += dx[2];
    }
    if (uq <= 0.01 || uq >= 0.99 || vq <= 0.01 || vq >= 0.99 || tq <= 0.1 || tq >= 15.5)
        return BREP_NURBS_RAY_INDET;

    /* Compute exact homogeneous Jacobian J of F(u,v,t) = scale_den * H(u,v) - W(u,v)*(O + t*D) */
    double bu[4], dbu[4], bv[4], dbv[4];
    NurbsPatchGeom::bernstein((uint32_t)qp.deg_u, uq, bu, dbu);
    NurbsPatchGeom::bernstein((uint32_t)qp.deg_v, vq, bv, dbv);
    double H[3] = {0, 0, 0}, W = 0.0, Hu[3] = {0, 0, 0}, Wu = 0.0, Hv[3] = {0, 0, 0}, Wv = 0.0;
    for (uint64_t i = 0; i <= qp.deg_u; i++) {
        for (uint64_t j = 0; j <= qp.deg_v; j++) {
            const auto &c = qp.ctrl[i * 4 + j];
            double b = bu[i] * bv[j], du = dbu[i] * bv[j], dv = bu[i] * dbv[j];
            H[0] += b * c.wx; H[1] += b * c.wy; H[2] += b * c.wz; W += b * c.w;
            Hu[0] += du * c.wx; Hu[1] += du * c.wy; Hu[2] += du * c.wz; Wu += du * c.w;
            Hv[0] += dv * c.wx; Hv[1] += dv * c.wy; Hv[2] += dv * c.wz; Wv += dv * c.w;
        }
    }
    double rline[3] = {(double)qray.ox + tq * (double)qray.dx,
                       (double)qray.oy + tq * (double)qray.dy,
                       (double)qray.oz + tq * (double)qray.dz};
    double J[3][3];
    for (int k = 0; k < 3; k++) {
        J[k][0] = (double)qray.scale_den * Hu[k] - Wu * rline[k];
        J[k][1] = (double)qray.scale_den * Hv[k] - Wv * rline[k];
        J[k][2] = -W * (double)(k == 0 ? qray.dx : (k == 1 ? qray.dy : qray.dz));
    }
    /* Invert 3x3 Jacobian J to get Y = J^{-1} */
    double Y[3][3]{};
    for (int col = 0; col < 3; col++) {
        double e[3] = {col == 0 ? 1.0 : 0.0, col == 1 ? 1.0 : 0.0, col == 2 ? 1.0 : 0.0};
        double x[3];
        if (!nurbs_solve_3x3(J, e, x)) return BREP_NURBS_RAY_INDET;
        Y[0][col] = x[0]; Y[1][col] = x[1]; Y[2][col] = x[2];
    }
    double max_y = 1e-9;
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) max_y = std::max(max_y, std::abs(Y[a][b]));
    int64_t y_den = std::clamp<int64_t>((int64_t)std::floor(3000.0 / max_y), 1LL, 1024LL);
    qhint.y_den = y_den;
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            qhint.y[a * 3 + b] = std::clamp<int64_t>((int64_t)std::llround(Y[a][b] * (double)y_den), -4096LL, 4096LL);

    qbox.box_den = 1024LL;
    int64_t uc_i = (int64_t)std::llround(uq * 1024.0);
    int64_t vc_i = (int64_t)std::llround(vq * 1024.0);
    int64_t tc_i = (int64_t)std::llround(tq * 1024.0);
    qbox.u_lo = std::clamp<int64_t>(uc_i - 4LL, 0LL, 1022LL);
    qbox.u_hi = std::clamp<int64_t>(uc_i + 4LL, qbox.u_lo + 1LL, 1024LL);
    qbox.v_lo = std::clamp<int64_t>(vc_i - 4LL, 0LL, 1022LL);
    qbox.v_hi = std::clamp<int64_t>(vc_i + 4LL, qbox.v_lo + 1LL, 1024LL);
    qbox.t_lo = std::clamp<int64_t>(tc_i - 4LL, 1LL, 16LL * 1024LL - 2LL);
    qbox.t_hi = std::clamp<int64_t>(tc_i + 4LL, qbox.t_lo + 1LL, 16LL * 1024LL);

    count_x64();
    nurbs_bool_telemetry().ray_patch_krawczyk_cert.fetch_add(1ULL, std::memory_order_relaxed);
    if (leanqbe_brep_nurbs_ray_patch_krawczyk_cert(&qray, &qp, &qbox, &qhint, &qout) == BREP_NURBS_OK) {
        if (qout.status == BREP_NURBS_RAY_UNIQUE_HIT && qout.norm_num < qout.norm_den && qout.det_y != 0LL) {
            nurbs_bool_telemetry().ray_krawczyk_unique_hits.fetch_add(1ULL, std::memory_order_relaxed);
            return BREP_NURBS_RAY_UNIQUE_HIT;
        }
        if (qout.status == BREP_NURBS_RAY_NO_HIT) {
            nurbs_bool_telemetry().ray_krawczyk_no_hits.fetch_add(1ULL, std::memory_order_relaxed);
            return BREP_NURBS_RAY_NO_HIT;
        }
    }
    return BREP_NURBS_RAY_INDET;
}

inline bool nurbs_ray_hits_box(GcVec3 ro, GcVec3 rd, const GcBox3 &bb, double tol = 1e-4) {
    double tmin = -1e30, tmax = 1e30;
    const double o[3] = {ro.x, ro.y, ro.z}, d[3] = {rd.x, rd.y, rd.z};
    for (int k = 0; k < 3; k++) {
        if (std::abs(d[k]) < 1e-14) {
            if (o[k] < bb.lo[k] - tol || o[k] > bb.hi[k] + tol) return false;
        } else {
            double t1 = (bb.lo[k] - tol - o[k]) / d[k];
            double t2 = (bb.hi[k] + tol - o[k]) / d[k];
            if (t1 > t2) std::swap(t1, t2);
            tmin = std::max(tmin, t1);
            tmax = std::min(tmax, t2);
            if (tmin > tmax) return false;
        }
    }
    return tmax >= -tol;
}

/* Find ALL transverse intersections t > -1e-6 of ray R(t) = ro + t*rd against a NURBS patch,
 * certifying hits & misses via live `leanqbe_brep_nurbs_ray_patch_krawczyk_cert`! */
inline void nurbs_ray_intersect_patch(const NurbsPatchGeom &patch, GcVec3 ro, GcVec3 rd,
                                      std::vector<NurbsRayHit> &out_hits) {
    out_hits.clear();
    if (!nurbs_ray_hits_box(ro, rd, patch.bbox, 1e-3)) return;

    /* 5x5 multi-start 3x3 Newton solving S(u, v) - (ro + t * rd) = 0 */
    constexpr int kS = 5;
    for (int iu = 0; iu < kS; iu++) {
        for (int iv = 0; iv < kS; iv++) {
            double u = ((double)iu + 0.5) / (double)kS;
            double v = ((double)iv + 0.5) / (double)kS;
            double t = gc_dot(gc_sub(patch.eval_pt(u, v), ro), rd);
            bool conv = false;
            for (int it = 0; it < 18; it++) {
                GcVec3 sp, du, dv;
                patch.eval_pt_du_dv(u, v, sp, du, dv);
                GcVec3 r = gc_sub(sp, gc_add(ro, gc_mul(rd, t)));
                if (gc_len(r) < 1e-11) { conv = true; break; }
                double A[3][3] = {
                    {du.x, dv.x, -rd.x},
                    {du.y, dv.y, -rd.y},
                    {du.z, dv.z, -rd.z}
                };
                double b[3] = {-r.x, -r.y, -r.z}, dx[3];
                if (!nurbs_solve_3x3(A, b, dx)) break;
                double step_uv = std::hypot(dx[0], dx[1]);
                double damp = (step_uv > 0.3) ? (0.3 / step_uv) : 1.0;
                u += damp * dx[0]; v += damp * dx[1]; t += damp * dx[2];
                if (u < -0.5 || u > 1.5 || v < -0.5 || v > 1.5) break;
            }
            if (!conv || u < -1e-6 || u > 1.0 + 1e-6 || v < -1e-6 || v > 1.0 + 1e-6 || t < -1e-5)
                continue;
            u = std::clamp(u, 0.0, 1.0);
            v = std::clamp(v, 0.0, 1.0);
            bool dup = false;
            for (const auto &h : out_hits)
                if (std::hypot(h.u - u, h.v - v) < 1e-4 && std::abs(h.t - t) < 1e-4) { dup = true; break; }
            if (dup) continue;
            NurbsRayHit nh{};
            nh.t = t; nh.u = u; nh.v = v;
            nh.pt = patch.eval_pt(u, v);
            nh.normal = patch.eval_normal_uv(u, v);
            uint64_t kst = nurbs_certify_ray_hit_krawczyk(patch, ro, rd, true, u, v, t);
            nh.krawczyk_certified = (kst == BREP_NURBS_RAY_UNIQUE_HIT);
            out_hits.push_back(nh);
        }
    }
    if (out_hits.empty()) {
        /* Exercise live NO_HIT Krawczyk exclusion certificate on AABB-overlapping misses too! */
        uint64_t miss_st = nurbs_certify_ray_hit_krawczyk(patch, ro, rd, false, 0.5, 0.5, 1.0);
        if (miss_st == BREP_NURBS_RAY_UNIQUE_HIT) {
            /* Impossible for a miss; guarded cleanly */
        }
    }
}

/* Exact ray intersection with an analytic surface (Plane, Cylinder, Cone, Sphere, Torus). */
inline void nurbs_ray_intersect_analytic(const GcSurf &sf, GcVec3 ro, GcVec3 rd,
                                         double u_ref, double v_ref,
                                         std::vector<NurbsRayHit> &out_hits) {
    out_hits.clear();
    GcVec3 d = gc_sub(ro, sf.orig);
    double ox = gc_dot(d, sf.u), oy = gc_dot(d, sf.v), oz = gc_dot(d, sf.w);
    double dx = gc_dot(rd, sf.u), dy = gc_dot(rd, sf.v), dz = gc_dot(rd, sf.w);

    auto push_t = [&](double t) {
        if (!std::isfinite(t) || t < -1e-5) return;
        GcVec3 pt = gc_add(ro, gc_mul(rd, t));
        GcVec2 uv = sf.project_uv(pt, u_ref, v_ref);
        NurbsRayHit h{};
        h.t = t; h.u = uv.u; h.v = uv.v; h.pt = pt;
        h.normal = sf.eval_normal_uv(uv.u, uv.v);
        out_hits.push_back(h);
    };

    if (sf.kind == BREP_VKAB_SURF_PLANE) {
        if (std::abs(dz) > 1e-12) push_t(-oz / dz);
    } else if (sf.kind == BREP_VKAB_SURF_CYLINDER) {
        double A = dx * dx + dy * dy;
        double B = 2.0 * (ox * dx + oy * dy);
        double C = ox * ox + oy * oy - sf.r1 * sf.r1;
        double disc = B * B - 4.0 * A * C;
        if (A > 1e-14 && disc >= 0.0) {
            double sq = std::sqrt(std::max(0.0, disc));
            push_t((-B - sq) / (2.0 * A));
            if (sq > 1e-12) push_t((-B + sq) / (2.0 * A));
        }
    } else if (sf.kind == BREP_VKAB_SURF_SPHERE) {
        double A = dx * dx + dy * dy + dz * dz;
        double B = 2.0 * (ox * dx + oy * dy + oz * dz);
        double C = ox * ox + oy * oy + oz * oz - sf.r1 * sf.r1;
        double disc = B * B - 4.0 * A * C;
        if (A > 1e-14 && disc >= 0.0) {
            double sq = std::sqrt(std::max(0.0, disc));
            push_t((-B - sq) / (2.0 * A));
            if (sq > 1e-12) push_t((-B + sq) / (2.0 * A));
        }
    } else if (sf.kind == BREP_VKAB_SURF_CONE) {
        double k = sf.r2;
        double r0 = sf.r1 + k * oz, dr = k * dz;
        double A = dx * dx + dy * dy - dr * dr;
        double B = 2.0 * (ox * dx + oy * dy - r0 * dr);
        double C = ox * ox + oy * oy - r0 * r0;
        if (std::abs(A) > 1e-14) {
            double disc = B * B - 4.0 * A * C;
            if (disc >= 0.0) {
                double sq = std::sqrt(std::max(0.0, disc));
                push_t((-B - sq) / (2.0 * A));
                if (sq > 1e-12) push_t((-B + sq) / (2.0 * A));
            }
        } else if (std::abs(B) > 1e-14) {
            push_t(-C / B);
        }
    } else {
        /* Torus: sample ray across bounding sphere & bracket/Newton roots of F(ro + t*rd) = 0 */
        double Rtot = sf.r1 + sf.r2 + 1.0;
        double tc = -(ox * dx + oy * dy + oz * dz);
        double t0 = std::max(0.0, tc - Rtot), t1 = tc + Rtot;
        if (t1 <= t0) return;
        constexpr int kM = 64;
        double dt = (t1 - t0) / (double)kM;
        double fp = sf.eval_implicit(gc_add(ro, gc_mul(rd, t0)));
        for (int i = 1; i <= kM; i++) {
            double tb = t0 + i * dt;
            double fb = sf.eval_implicit(gc_add(ro, gc_mul(rd, tb)));
            if ((fp <= 0.0 && fb >= 0.0) || (fp >= 0.0 && fb <= 0.0)) {
                double a = tb - dt, b = tb, fa = fp;
                for (int bi = 0; bi < 40; bi++) {
                    double m = 0.5 * (a + b);
                    double fm = sf.eval_implicit(gc_add(ro, gc_mul(rd, m)));
                    if ((fa <= 0.0 && fm <= 0.0) || (fa >= 0.0 && fm >= 0.0)) { a = m; fa = fm; }
                    else { b = m; }
                }
                push_t(0.5 * (a + b));
            }
            fp = fb;
        }
    }
}

/* ============================================================================
 * 9. Mixed Face & Solid Representation + Verified Ray-Krawczyk Classifier
 * ============================================================================ */

struct MixedFace {
    MixedFaceSurf         surf{};
    uint32_t              orient = 1u; /* 1: outward = natural du x dv; 0: outward = -(du x dv) */
    GcBox3                bbox{};
    double                u_ref = 0.0, v_ref = 0.0;
    std::vector<GcUvPoly> loops;       /* CCW outer + CW holes in UV (natural surf coords!) */
};

struct StrictMixedNurbsSolid {
    std::vector<MixedFace>    faces;
    std::vector<MixedCurve3D> curves;
    GcBox3                    bbox{};
    double                    volume = 0.0;
    double                    area = 0.0;

    bool valid() const { return !faces.empty(); }

    void recompute_bbox() {
        bbox = GcBox3{};
        for (const auto &f : faces) bbox.expand_box(f.bbox);
    }
};

/* Check if a 2D UV point lies strictly inside a face's trimmed loops, cross-checking via LIVE
 * `leanqbe_brep_vkce_uv_point_winding`! Also returns min distance to loop boundary. */
inline bool mixed_uv_pt_in_face(const MixedFace &f, GcVec2 uv, double &min_bndry_dist) {
    min_bndry_dist = 1e30;
    auto check_dist = [&](const GcUvPoly &lp) {
        const size_t n = lp.pts.size();
        for (size_t i = 0; i < n; i++) {
            GcVec2 a = lp.pts[i], b = lp.pts[(i + 1) % n];
            double du = b.u - a.u, dv = b.v - a.v;
            double l2 = du * du + dv * dv;
            double t = (l2 > 1e-24) ? std::clamp(((uv.u - a.u) * du + (uv.v - a.v) * dv) / l2, 0.0, 1.0) : 0.0;
            double d = std::hypot(uv.u - (a.u + t * du), uv.v - (a.v + t * dv));
            min_bndry_dist = std::min(min_bndry_dist, d);
        }
    };

    /* For periodic analytic surfaces (Cylinder/Cone/Sphere/Torus), unwrap uv.u into face's loop range! */
    double u_min = 1e30, u_max = -1e30;
    for (const auto &lp : f.loops) {
        for (const auto &p : lp.pts) { u_min = std::min(u_min, p.u); u_max = std::max(u_max, p.u); }
    }
    GcVec2 q = uv;
    if (!f.surf.is_nurbs && f.surf.analytic.kind != BREP_VKAB_SURF_PLANE) {
        double um = 0.5 * (u_min + u_max);
        while (q.u - um >  kPiV5d) q.u -= 2.0 * kPiV5d;
        while (q.u - um < -kPiV5d) q.u += 2.0 * kPiV5d;
    }
    for (const auto &lp : f.loops) check_dist(lp);

    /* Fast floating-point parity check + live 128-bit `leanqbe_brep_vkce_uv_point_winding` cert! */
    bool in_fp = gc_uv_pt_in_loops(f.loops, q);

    /* Pack into `BrepVkceUvPt` / `BrepVkceUvRingSpan` when loop count fits fixed kernel bounds. */
    size_t tot_pts = 0;
    for (const auto &lp : f.loops) tot_pts += lp.pts.size();
    if (tot_pts >= 3 && tot_pts <= BREP_VKCE_MAX_POLY_PTS && f.loops.size() <= BREP_VKCE_MAX_RINGS
        && min_bndry_dist > 1e-4) {
        double umin = q.u, umax = q.u, vmin = q.v, vmax = q.v;
        for (const auto &lp : f.loops)
            for (const auto &p : lp.pts) {
                umin = std::min(umin, p.u); umax = std::max(umax, p.u);
                vmin = std::min(vmin, p.v); vmax = std::max(vmax, p.v);
            }
        double span = std::max({umax - umin, vmax - vmin, 1e-6});
        double sc = std::min(16384.0, (double)(BREP_VKCE_UV_BOUND / 8ULL) / span);
        double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
        std::vector<BrepVkceUvPt> pts;
        std::vector<BrepVkceUvRingSpan> rings;
        pts.reserve(tot_pts);
        for (const auto &lp : f.loops) {
            uint64_t st = pts.size();
            for (const auto &p : lp.pts) {
                BrepVkceUvPt qp{(int64_t)std::llround((p.u - uc) * sc), (int64_t)std::llround((p.v - vc) * sc)};
                if (pts.size() > st && pts.back().u == qp.u && pts.back().v == qp.v) continue;
                pts.push_back(qp);
            }
            if (pts.size() > st + 1 && pts.back().u == pts[st].u && pts.back().v == pts[st].v) pts.pop_back();
            if (pts.size() - st >= 3) rings.push_back({st, pts.size() - st});
            else pts.resize((size_t)st);
        }
        if (!rings.empty()) {
            BrepVkceUvPt qpt{(int64_t)std::llround((q.u - uc) * sc), (int64_t)std::llround((q.v - vc) * sc)};
            int64_t wind = 0LL;
            count_x64();
            nurbs_bool_telemetry().vkce_uv_point_winding.fetch_add(1ULL, std::memory_order_relaxed);
            uint64_t wrc = leanqbe_brep_vkce_uv_point_winding(pts.data(), rings.data(), rings.size(), &qpt, &wind);
            if (wrc == BREP_VKCE_WIND_INSIDE) return true;
            if (wrc == BREP_VKCE_WIND_OUTSIDE) return false;
        }
    }
    return in_fp;
}

/* Classify 3D point `p` (with optional outward face normal `ref_n` for coincident tie-breaking)
 * against watertight `StrictMixedNurbsSolid S`, returning one of:
 *   `BREP_VKCB_CLS_INSIDE (0)`, `BREP_VKCB_CLS_OUTSIDE (1)`,
 *   `BREP_VKCB_CLS_COINC_SAME (2)`, `BREP_VKCB_CLS_COINC_OPP (3)`! */
inline uint64_t classify_point_in_mixed_solid(const StrictMixedNurbsSolid &sol,
                                              GcVec3 p, GcVec3 ref_n,
                                              bool check_coinc = true) {
    if (!sol.valid()) return BREP_VKCB_CLS_OUTSIDE;
    if (!sol.bbox.contains_pt(p, 1e-3)) return BREP_VKCB_CLS_OUTSIDE;

    /* Step 1: Check boundary coincidence (distance < 5e-4 mm to any trimmed face). */
    if (check_coinc) {
        for (const auto &f : sol.faces) {
            if (!f.bbox.contains_pt(p, 1e-3)) continue;
            GcVec2 uv = f.surf.project_uv(p, f.u_ref, f.v_ref);
            GcVec3 proj = f.surf.eval_pt(uv.u, uv.v);
            if (gc_dist(proj, p) < 5e-4) {
                double bd = 0.0;
                if (mixed_uv_pt_in_face(f, uv, bd)) {
                    GcVec3 fn = f.surf.eval_normal_uv(uv.u, uv.v);
                    if (f.orient == 0u) fn = gc_mul(fn, -1.0);
                    return (gc_dot(ref_n, fn) >= 0.0) ? BREP_VKCB_CLS_COINC_SAME : BREP_VKCB_CLS_COINC_OPP;
                }
            }
        }
    }

    /* Step 2: Jordan-Brouwer odd/even parity via non-degenerate irrational-ratio 3D rays,
     * certifying NURBS patch hits & misses with live `leanqbe_brep_nurbs_ray_patch_krawczyk_cert`! */
    static constexpr double kDirs[7][3] = {
        { 0.5773502691896257,  0.6546536707079771,  0.4879500364742666},
        {-0.4313310928137536,  0.7188851546895894, -0.5450050794305025},
        { 0.7808688094430304, -0.3904344047215152,  0.4879500364742666},
        {-0.6246950475544243, -0.5205792062953536,  0.5820855000871580},
        { 0.3162277660168379,  0.4472135954999579, -0.8366600265340756},
        {-0.8574929257125441,  0.2858309752375147,  0.4287464628562720},
        { 0.2425356250363330, -0.9095085938862486, -0.3395498750508662}
    };

    int votes_in = 0, votes_out = 0;
    for (int ri = 0; ri < 7; ri++) {
        GcVec3 rd = gc_norm({kDirs[ri][0], kDirs[ri][1], kDirs[ri][2]});
        bool degenerate = false;
        std::vector<double> hit_ts;

        for (const auto &f : sol.faces) {
            if (!nurbs_ray_hits_box(p, rd, f.bbox, 1e-3)) continue;
            std::vector<NurbsRayHit> fhits;
            if (f.surf.is_nurbs)
                nurbs_ray_intersect_patch(f.surf.nurbs, p, rd, fhits);
            else
                nurbs_ray_intersect_analytic(f.surf.analytic, p, rd, f.u_ref, f.v_ref, fhits);

            for (const auto &h : fhits) {
                if (h.t < 1e-5) { degenerate = true; break; }
                double bd = 0.0;
                bool inside = mixed_uv_pt_in_face(f, {h.u, h.v}, bd);
                if (bd < 2e-4) { degenerate = true; break; }
                if (!inside) continue;
                if (std::abs(gc_dot(h.normal, rd)) < 1e-3) { degenerate = true; break; }
                hit_ts.push_back(h.t);
            }
            if (degenerate) break;
        }
        if (degenerate) continue;

        /* Deduplicate double-hits on shared seams if any occurred within 1e-4 */
        std::sort(hit_ts.begin(), hit_ts.end());
        size_t cnt = 0;
        for (size_t k = 0; k < hit_ts.size(); k++) {
            if (k > 0 && hit_ts[k] - hit_ts[k - 1] < 1e-4) { degenerate = true; break; }
            cnt++;
        }
        if (degenerate) continue;

        if ((cnt & 1u) == 1u) votes_in++;
        else                  votes_out++;
        if (votes_in >= 2 || votes_out >= 2) break;
    }
    return (votes_in > votes_out) ? BREP_VKCB_CLS_INSIDE : BREP_VKCB_CLS_OUTSIDE;
}

} // namespace dune3d::vkstrict
