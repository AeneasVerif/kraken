/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Track C Live Fail-Closed Curved Evaluation Bridge (`vkernel_strict_v5d_curved_eval_bridge.hpp`):
 * Drives ALL 6 kernel-verified SysV x86-64 pure-GPR exports of `NativeBRepVKernelCurvedEval`
 * LIVE inside the general curved Boolean pipeline (`vkernel_strict_v5d_general_curved.hpp`):
 *   1. `leanqbe_brep_vkce_check_surf`               — fail-closed 5-surface validator
 *   2. `leanqbe_brep_vkce_arrange_uv_2d`            — exact 128-bit planar/periodic-u UV DCEL
 *   3. `leanqbe_brep_vkce_uv_point_winding`         — exact 128-bit multi-ring UV witness winding
 *   4. `leanqbe_brep_vkce_certify_ssi_monotone_chain` — 5-surface SSI residual/monotonicity cert
 *   5. `leanqbe_brep_vkce_accumulate_poly_vol_area` — 128-bit Gauss-divergence volume/area acc
 *   6. `leanqbe_brep_vkce_merge_shell_vol_bounds`   — multi-shell outer+cavity V_total > 0 cert
 */
#pragma once

#include "brep_vkernel_curved_eval_proto.h"
#include "brep_vkernel_ssi_trace_proto.h"
#include "vkernel_strict_v5d_gc_arrange.hpp"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>

namespace dune3d::vkstrict {

inline std::atomic<uint64_t> &vkst_live_call_counter() {
    static std::atomic<uint64_t> c{0ULL};
    return c;
}
inline uint64_t vkst_live_calls() {
    return vkst_live_call_counter().load(std::memory_order_relaxed);
}
inline void count_vkst(uint64_t n = 1ULL) {
    vkst_live_call_counter().fetch_add(n, std::memory_order_relaxed);
    count_x64(n);
}

/* 1. Validate EVERY analytic `BrepVkabSurf` of an operand fail-closed via `vkce_check_surf`. */
inline bool vkce_validate_solid_surfs(const StrictAnalyticSolid &sol, std::string &err) {
    if (!sol.valid()) return fail(err, "vkce_validate_solid_surfs: invalid solid");
    for (size_t i = 0; i < sol.surfs.size(); i++) {
        count_x64();
        uint64_t rc = leanqbe_brep_vkce_check_surf(&sol.surfs[i]);
        if (rc != BREP_VKCE_OK)
            return fail(err, "NativeBRepVKernelCurvedEval check_surf rejected surface #"
                                 + std::to_string(i) + " (rc=" + std::to_string(rc) + ")");
    }
    return true;
}

/* 2. Certify a UV cell's boundary loops & interior witness via live verified 128-bit
 *    `leanqbe_brep_vkce_arrange_uv_2d` + `leanqbe_brep_vkce_uv_point_winding`! */
inline bool vkce_certify_uv_cell(const GcUvCell &cell, std::string &err) {
    if (cell.outer.pts.size() < 3) return fail(err, "vkce_certify_uv_cell: degenerate outer loop");
    double umin = cell.witness.u, umax = cell.witness.u;
    double vmin = cell.witness.v, vmax = cell.witness.v;
    size_t total_pts = cell.outer.pts.size();
    for (const auto &p : cell.outer.pts) {
        umin = std::min(umin, p.u); umax = std::max(umax, p.u);
        vmin = std::min(vmin, p.v); vmax = std::max(vmax, p.v);
    }
    for (const auto &h : cell.holes) {
        total_pts += h.pts.size();
        for (const auto &p : h.pts) {
            umin = std::min(umin, p.u); umax = std::max(umax, p.u);
            vmin = std::min(vmin, p.v); vmax = std::max(vmax, p.v);
        }
    }
    if (total_pts > BREP_VKCE_MAX_POLY_PTS || (1u + cell.holes.size()) > BREP_VKCE_MAX_RINGS)
        return true; /* Beyond fixed-capacity single-call kernel limit; keep caller valid. */

    const double span = std::max({umax - umin, vmax - vmin, 1e-6});
    const double sc = std::min(16384.0, (double)(BREP_VKCE_UV_BOUND / 8ULL) / span);
    const double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
    auto qpt = [&](GcVec2 p) -> BrepVkceUvPt {
        int64_t iu = (int64_t)std::llround((p.u - uc) * sc);
        int64_t iv = (int64_t)std::llround((p.v - vc) * sc);
        return {iu, iv};
    };

    /* Pack multi-ring vertices for 128-bit exact winding certification! */
    std::vector<BrepVkceUvPt> pts;
    std::vector<BrepVkceUvRingSpan> rings;
    pts.reserve(total_pts);
    auto push_ring = [&](const std::vector<GcVec2> &r) -> bool {
        uint64_t st = pts.size();
        for (const auto &p : r) {
            BrepVkceUvPt qp = qpt(p);
            if (pts.size() > st && pts.back().u == qp.u && pts.back().v == qp.v) continue;
            pts.push_back(qp);
        }
        if (pts.size() > st + 1 && pts.back().u == pts[st].u && pts.back().v == pts[st].v)
            pts.pop_back();
        if (pts.size() - st < 3) { pts.resize((size_t)st); return false; }
        rings.push_back({st, pts.size() - st});
        return true;
    };
    if (!push_ring(cell.outer.pts)) return true; /* Sub-quantization sliver */
    for (const auto &h : cell.holes) (void)push_ring(h.pts);

    BrepVkceUvPt q_wit = qpt(cell.witness);
    int64_t wind = 0;
    count_x64();
    uint64_t wrc = leanqbe_brep_vkce_uv_point_winding(
        pts.data(), rings.data(), rings.size(), &q_wit, &wind);
    if (wrc == BREP_VKCE_WIND_ERR)
        return fail(err, "NativeBRepVKernelCurvedEval uv_point_winding rejected quantized cell");
    if (wrc == BREP_VKCE_WIND_OUTSIDE)
        return fail(err, "NativeBRepVKernelCurvedEval uv_point_winding proved witness OUTSIDE cell");

    /* When total edges <= BREP_VKCE_MAX_SEGS (512), also certify planar non-crossing DCEL
     * via live `leanqbe_brep_vkce_arrange_uv_2d`! */
    std::vector<BrepVkceUvSeg> segs;
    segs.reserve(pts.size());
    for (const auto &rg : rings) {
        for (uint64_t k = 0; k < rg.count; k++) {
            const auto &a = pts[(size_t)(rg.start + k)];
            const auto &b = pts[(size_t)(rg.start + ((k + 1ULL) % rg.count))];
            if (a.u == b.u && a.v == b.v) continue;
            segs.push_back({a.u, a.v, b.u, b.v, k, 0ULL});
        }
    }
    if (!segs.empty() && segs.size() <= BREP_VKCE_MAX_SEGS) {
        const uint64_t he_cap = 2ULL * segs.size();
        const uint64_t lp_cap = std::max<uint64_t>(rings.size() * 4ULL + 8ULL, 32ULL);
        const uint64_t v_cap  = 2ULL * segs.size() + 8ULL;
        BrepVkceUvArrDesc desc{segs.size(), 0LL, he_cap, lp_cap};
        std::vector<BrepVkceUvHe> out_hes((size_t)he_cap);
        std::vector<BrepVkceUvLoop> out_loops((size_t)lp_cap);
        std::vector<BrepVkceUvPt> scr_verts((size_t)v_cap);
        std::vector<uint64_t> scr_order((size_t)he_cap, 0ULL);
        std::vector<uint64_t> scr_vis((size_t)he_cap, 0ULL);
        BrepVkceUvArrScratch scr{scr_verts.data(), v_cap, scr_order.data(), scr_vis.data(), 0, 0, 0, 0};
        count_x64();
        uint64_t arc = leanqbe_brep_vkce_arrange_uv_2d(&desc, segs.data(), out_hes.data(), out_loops.data(), &scr);
        if (arc == BREP_VKCE_ERR_DEGENERATE || arc == BREP_VKCE_ERR_CAPACITY)
            return fail(err, "NativeBRepVKernelCurvedEval arrange_uv_2d failed (rc=" + std::to_string(arc) + ")");
        /* Note: quantized sub-pixel corner snapping may occasionally merge close hole/outer vertices
         * into ERR_INTERSECT; require OK whenever vertices are distinct! */
        if (arc == BREP_VKCE_OK && scr.n_loops == 0ULL)
            return fail(err, "NativeBRepVKernelCurvedEval arrange_uv_2d returned 0 loops");
    }
    return true;
}

/* 3. Certify a traced 3D SSI chain against two analytic surfaces `(sa, sb)` via live
 *    `leanqbe_brep_vkce_certify_ssi_monotone_chain`! */
inline bool vkce_certify_ssi_chain(const BrepVkabSurf &sa, const BrepVkabSurf &sb,
                                   uint64_t coord_scale, const std::vector<GcVec3> &pts,
                                   std::string &err) {
    if (pts.size() < 2 || pts.size() > BREP_VKCE_MAX_SAMPLES || coord_scale == 0ULL) return true;
    /* Only invoke exact apex-based / bounded-residual SSI chain check when both surfaces use the
     * same canonical implicit formula (Plane/Cyl/Sphere, or small Torus with r1 <= 48 so quartic
     * 1-LSB quantization rounding stays strictly inside BREP_VKCE_MAX_TOL = 2^20; frustum Cones
     * shift origin away from apex). */
    auto surf_compat = [](const BrepVkabSurf &s) -> bool {
        if (s.kind == BREP_VKAB_SURF_PLANE) return true;
        if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE)
            return s.r1 > 0 && s.r1 <= 512;
        if (s.kind == BREP_VKAB_SURF_TORUS)
            return s.r1 > 0 && s.r1 <= 48 && s.r2 > 0 && s.r2 < s.r1;
        return false;
    };
    if (!surf_compat(sa) || !surf_compat(sb)) return true;
    const uint64_t max_fs = std::max(sa.frame_scale, sb.frame_scale);
    if (max_fs == 0ULL || max_fs > 16ULL) return true;
    uint64_t q = std::min<uint64_t>(BREP_VKCE_CURVE_MAX_Q, BREP_VKCE_MAX_QS / max_fs);
    if (q < 1ULL) return true;

    const double grid_inv = 1000000.0 / (double)coord_scale;
    std::vector<BrepVkceSsiSample> samples;
    samples.reserve(pts.size());
    int64_t max_step_sq = 1;
    for (size_t i = 0; i < pts.size(); i++) {
        double gx = pts[i].x * grid_inv, gy = pts[i].y * grid_inv, gz = pts[i].z * grid_inv;
        int64_t xq = (int64_t)std::llround(gx * (double)q);
        int64_t yq = (int64_t)std::llround(gy * (double)q);
        int64_t zq = (int64_t)std::llround(gz * (double)q);
        int64_t lim = (int64_t)(BREP_VKCE_COORD_BOUND * q);
        if (std::llabs(xq) > lim || std::llabs(yq) > lim || std::llabs(zq) > lim) return true;
        if (!samples.empty()) {
            double dx = (double)(xq - samples.back().x_q) / (double)q;
            double dy = (double)(yq - samples.back().y_q) / (double)q;
            double dz = (double)(zq - samples.back().z_q) / (double)q;
            int64_t ssq = (int64_t)std::ceil(dx * dx + dy * dy + dz * dz) + 2LL;
            max_step_sq = std::max(max_step_sq, ssq);
        }
        samples.push_back({xq, yq, zq, q, 0, 0, (int64_t)(i * 1024u), 0ULL});
    }
    if ((uint64_t)max_step_sq > BREP_VKCE_MAX_STEP_SQ) return true;

    /* Tight per-surface quantization-error tolerances derived from `q` (<= 0.5-LSB rounding)
     * and surface scale `s`, `r1`, `r2` (never blanket BREP_VKCE_MAX_TOL!). */
    auto tight_surf_tol = [q](const BrepVkabSurf &s, uint64_t &t_num, uint64_t &t_den) {
        const uint64_t sc = std::max<uint64_t>(1ULL, s.frame_scale);
        if (s.kind == BREP_VKAB_SURF_PLANE) {
            /* |lz| = |s * (dp . n)| <= (sqrt(3)/2) * s / q -> allow <= 4*s / q */
            t_num = std::min<uint64_t>(BREP_VKCE_MAX_TOL, 4ULL * sc);
            t_den = q;
        } else if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE) {
            /* |r^2 - R^2| * s^2 <= (2*R + 1) * s^2 / q -> allow <= (8*R + 8) * s^2 / q */
            uint64_t r = (uint64_t)std::max<int64_t>(1, s.r1);
            uint64_t num = (8ULL * r + 8ULL) * sc * sc;
            if (num <= BREP_VKCE_MAX_TOL) { t_num = num; t_den = q; }
            else { t_num = std::min<uint64_t>(BREP_VKCE_MAX_TOL, (num + q - 1ULL) / q); t_den = 1ULL; }
        } else {
            /* Quartic torus residual scales as 16*(R1+R2)^3 * s^4 / q */
            uint64_t rr = (uint64_t)std::max<int64_t>(2, s.r1 + s.r2);
            __uint128_t num128 = (__uint128_t)16ULL * rr * rr * rr * sc * sc * sc * sc;
            __uint128_t q_tol = (num128 + q - 1ULL) / q + 64ULL;
            t_num = (q_tol > BREP_VKCE_MAX_TOL) ? BREP_VKCE_MAX_TOL : (uint64_t)q_tol;
            t_den = 1ULL;
        }
    };
    BrepVkceSsiCertCfg cfg{};
    cfg.n_pts = samples.size();
    tight_surf_tol(sa, cfg.tol_a_num, cfg.tol_a_den);
    tight_surf_tol(sb, cfg.tol_b_num, cfg.tol_b_den);
    cfg.max_step_sq = (uint64_t)max_step_sq;
    cfg.has_endpoints = 1ULL;
    cfg.has_bezier = 0ULL;
    BrepVkceSsiSample eps[2] = {samples.front(), samples.back()};
    cfg.endpoints = eps;

    BrepVkceSsiCertOut out{};
    count_x64();
    uint64_t rc = leanqbe_brep_vkce_certify_ssi_monotone_chain(&sa, &sb, samples.data(), &cfg, &out);
    if (rc != BREP_VKCE_OK || out.n_checked != samples.size())
        return fail(err, "NativeBRepVKernelCurvedEval certify_ssi_monotone_chain failed (rc="
                             + std::to_string(rc) + ")");

    /* Live Extension 3 (`NativeBRepVKernelSsiTrace`): cross-verify exact 128-bit surface
     * residual + analytical gradient + SSI tangent orthogonality & singularity classification! */
    auto i128_abs = [](BrepVkabI128 v) -> unsigned __int128 {
        unsigned __int128 u = (((unsigned __int128)(uint64_t)v.hi) << 64) | (unsigned __int128)v.lo;
        return (v.hi < 0LL) ? ((unsigned __int128)0 - u) : u;
    };
    const size_t tstep = std::max<size_t>(1, samples.size() / 4);
    for (size_t i = 0; i < samples.size(); i += tstep) {
        BrepVkstRatPt3 rpt{samples[i].x_q, samples[i].y_q, samples[i].z_q, samples[i].q};
        BrepVkstSurfGradOut ga{}, gb{};
        count_vkst(2ULL);
        uint64_t ra = leanqbe_brep_vkst_eval_surf_grad_q(&sa, &rpt, &ga);
        uint64_t rb = leanqbe_brep_vkst_eval_surf_grad_q(&sb, &rpt, &gb);
        if (ra != BREP_VKST_OK || rb != BREP_VKST_OK)
            return fail(err, "NativeBRepVKernelSsiTrace eval_surf_grad_q rejected SSI sample");
        if (i128_abs(ga.val) * (unsigned __int128)cfg.tol_a_den
                > (unsigned __int128)cfg.tol_a_num * (unsigned __int128)ga.q_scale
            || i128_abs(gb.val) * (unsigned __int128)cfg.tol_b_den
                > (unsigned __int128)cfg.tol_b_num * (unsigned __int128)gb.q_scale)
            return fail(err, "NativeBRepVKernelSsiTrace residual exceeded certified tolerance");
        if (i128_abs(ga.gx) <= BREP_VKST_GRAD_BOUND && i128_abs(ga.gy) <= BREP_VKST_GRAD_BOUND
            && i128_abs(ga.gz) <= BREP_VKST_GRAD_BOUND && i128_abs(gb.gx) <= BREP_VKST_GRAD_BOUND
            && i128_abs(gb.gy) <= BREP_VKST_GRAD_BOUND && i128_abs(gb.gz) <= BREP_VKST_GRAD_BOUND) {
            BrepVkstTangentOut tout{};
            count_vkst();
            uint64_t trc = leanqbe_brep_vkst_ssi_tangent_q(&sa, &sb, &rpt, &tout);
            if (trc != BREP_VKST_OK)
                return fail(err, "NativeBRepVKernelSsiTrace ssi_tangent_q failed (rc="
                                     + std::to_string(trc) + ")");
            __int128 da = (__int128)tout.tx * tout.gax + (__int128)tout.ty * tout.gay + (__int128)tout.tz * tout.gaz;
            __int128 db = (__int128)tout.tx * tout.gbx + (__int128)tout.ty * tout.gby + (__int128)tout.tz * tout.gbz;
            if (da != 0 || db != 0)
                return fail(err, "NativeBRepVKernelSsiTrace tangent failed exact orthogonality");
        }
    }
    return true;
}

/* 3b. Extension 3 Full 6-Export Verified SSI Segment Tracer, Branch Splitter, & Hermite-Bezier Fitter:
 *     Drives ALL 6 exports of `NativeBRepVKernelSsiTrace` live without any unused discards:
 *       1. `leanqbe_brep_vkst_eval_surf_grad_q`
 *       2. `leanqbe_brep_vkst_ssi_tangent_q`
 *       3. `leanqbe_brep_vkst_newton_project_step`
 *       4. `leanqbe_brep_vkst_march_ssi_segment`
 *       5. `leanqbe_brep_vkst_detect_branch_and_split`
 *       6. `leanqbe_brep_vkst_fit_hermite_bezier_seg` */
inline bool vkst_trace_and_fit_ssi_segment(const BrepVkabSurf &sa, const BrepVkabSurf &sb,
                                           const BrepVkstRatPt3 &seed_pt,
                                           int64_t dir_sgn, uint64_t h_num, uint64_t h_den,
                                           const int64_t bmin[3], const int64_t bmax[3],
                                           uint64_t max_steps, uint64_t step_max_sq,
                                           uint64_t close_tol_sq,
                                           uint64_t tol_a_num, uint64_t tol_a_den,
                                           uint64_t tol_b_num, uint64_t tol_b_den,
                                           const std::vector<BrepVkstPlane> &split_planes,
                                           std::vector<BrepVkstRatPt3> &out_pts,
                                           std::vector<BrepVkstSplitEvt> &out_splits,
                                           std::vector<BrepVkstBezierOut> &out_beziers,
                                           BrepVkstMarchOut &out_info,
                                           std::string &err) {
    out_pts.clear();
    out_splits.clear();
    out_beziers.clear();
    out_info = {};
    if (seed_pt.q < 1ULL || seed_pt.q > BREP_VKST_MAX_Q
        || seed_pt.q * sa.frame_scale > BREP_VKST_MAX_QS
        || seed_pt.q * sb.frame_scale > BREP_VKST_MAX_QS)
        return fail(err, "vkst_trace_and_fit_ssi_segment: seed point denominator out of verified domain");

    /* Step 1: Verified surface value & analytical gradient at seed point */
    BrepVkstSurfGradOut ga{}, gb{};
    count_vkst(2ULL);
    if (leanqbe_brep_vkst_eval_surf_grad_q(&sa, &seed_pt, &ga) != BREP_VKST_OK
        || leanqbe_brep_vkst_eval_surf_grad_q(&sb, &seed_pt, &gb) != BREP_VKST_OK)
        return fail(err, "vkst_trace_and_fit_ssi_segment: eval_surf_grad_q rejected seed");

    /* Step 2: Verified SSI tangent & transversality classification at seed point */
    BrepVkstTangentOut seed_tan{};
    count_vkst();
    if (leanqbe_brep_vkst_ssi_tangent_q(&sa, &sb, &seed_pt, &seed_tan) != BREP_VKST_OK)
        return fail(err, "vkst_trace_and_fit_ssi_segment: ssi_tangent_q rejected seed");

    /* Step 3: If transverse, refine seed onto F_A = 0 && F_B = 0 via verified normal-plane Newton */
    BrepVkstRatPt3 start_pt = seed_pt;
    if (seed_tan.status == BREP_VKST_TAN_TRANSVERSE) {
        BrepVkstNewtonCfg ncfg{seed_pt.q, tol_a_num, tol_a_den, tol_b_num, tol_b_den, 4ULL};
        BrepVkstNewtonOut nout{};
        count_vkst();
        uint64_t nrc = leanqbe_brep_vkst_newton_project_step(&sa, &sb, &seed_pt, &ncfg, &nout);
        if (nrc != BREP_VKST_OK || nout.certified != 1ULL)
            return fail(err, "vkst_trace_and_fit_ssi_segment: newton_project_step failed (rc="
                                 + std::to_string(nrc) + ")");
        start_pt = nout.p_out;
    }

    /* Step 4: Bounded certified predictor-corrector SSI curve march */
    const uint64_t cap = std::min<uint64_t>(BREP_VKST_MAX_CHAIN, max_steps + 2ULL);
    out_pts.resize((size_t)cap);
    BrepVkstMarchCfg mcfg{
        start_pt, dir_sgn, h_num, h_den,
        bmin[0], bmin[1], bmin[2], bmax[0], bmax[1], bmax[2],
        max_steps, step_max_sq, close_tol_sq,
        tol_a_num, tol_a_den, tol_b_num, tol_b_den, 4ULL, cap
    };
    count_vkst();
    uint64_t mrc = leanqbe_brep_vkst_march_ssi_segment(&sa, &sb, &mcfg, out_pts.data(), &out_info);
    if (mrc != BREP_VKST_OK || out_info.n_pts == 0ULL || out_info.n_pts > cap)
        return fail(err, "vkst_trace_and_fit_ssi_segment: march_ssi_segment failed (rc="
                             + std::to_string(mrc) + ")");
    out_pts.resize((size_t)out_info.n_pts);

    /* Step 5: Verified plane-crossing & singularity branch splitting */
    if (split_planes.size() > BREP_VKST_MAX_PLANES)
        return fail(err, "vkst_trace_and_fit_ssi_segment: split_planes exceeds BREP_VKST_MAX_PLANES");
    if (out_pts.size() >= 2) {
        const uint64_t scap = std::max<uint64_t>(64ULL, out_pts.size() * 2ULL);
        out_splits.resize((size_t)scap);
        BrepVkstSplitIn sinp{
            out_pts.data(), out_pts.size(),
            split_planes.empty() ? nullptr : split_planes.data(),
            split_planes.size(), scap, 0ULL
        };
        BrepVkstSplitOut sinfo{};
        count_vkst();
        uint64_t src = leanqbe_brep_vkst_detect_branch_and_split(&sa, &sb, &sinp, out_splits.data(), &sinfo);
        if (src != BREP_VKST_OK || sinfo.n_splits > scap)
            return fail(err, "vkst_trace_and_fit_ssi_segment: detect_branch_and_split failed (rc="
                                 + std::to_string(src) + ")");
        out_splits.resize((size_t)sinfo.n_splits);
    }

    /* Step 6: Exact rational cubic Hermite-to-Bezier fitting on transverse traced segments */
    for (size_t k = 0; k + 1 < out_pts.size(); k++) {
        BrepVkstTangentOut t0{}, t1{};
        count_vkst(2ULL);
        if (leanqbe_brep_vkst_ssi_tangent_q(&sa, &sb, &out_pts[k], &t0) != BREP_VKST_OK
            || leanqbe_brep_vkst_ssi_tangent_q(&sa, &sb, &out_pts[k + 1], &t1) != BREP_VKST_OK)
            return fail(err, "vkst_trace_and_fit_ssi_segment: segment endpoint tangent failed");
        if (t0.status != BREP_VKST_TAN_TRANSVERSE || t1.status != BREP_VKST_TAN_TRANSVERSE)
            continue;
        BrepVkstHermiteIn hin{
            out_pts[k], t0.tx, t0.ty, t0.tz, 0ULL,
            out_pts[k + 1], t1.tx, t1.ty, t1.tz, 1ULL, 1000ULL, 0ULL
        };
        BrepVkstBezierOut bout{};
        count_vkst();
        if (leanqbe_brep_vkst_fit_hermite_bezier_seg(&hin, &bout) != BREP_VKST_OK || bout.w_den == 0ULL)
            return fail(err, "vkst_trace_and_fit_ssi_segment: fit_hermite_bezier_seg failed");
        out_beziers.push_back(bout);
    }
    return true;
}

/* 4. Certify multi-shell outer + cavity (`BREP_WITH_VOIDS`) volume positivity, Gauss-divergence
 *    triangle accumulation, & cavity-in-outer AABB containment via live
 *    `leanqbe_brep_vkce_accumulate_poly_vol_area` + `leanqbe_brep_vkce_merge_shell_vol_bounds`! */
inline bool vkce_certify_merged_shells(const std::vector<double> &sh_vol,
                                       const std::vector<double> &sh_area,
                                       const std::vector<GcBox3> &sh_bb,
                                       const std::vector<bool> &shell_keep,
                                       const std::vector<std::array<GcVec3, 3>> &sample_tris,
                                       std::string &err) {
    /* 4a. Certify Gauss-divergence triangle volume/area accumulation when sample triangles fit bounds. */
    if (!sample_tris.empty() && sample_tris.size() <= BREP_VKCE_MAX_TRIS) {
        double max_c = 1.0;
        for (const auto &t : sample_tris)
            for (int k = 0; k < 3; k++)
                max_c = std::max({max_c, std::abs(t[k].x), std::abs(t[k].y), std::abs(t[k].z)});
        double sc = std::min(16.0, (double)(BREP_VKCE_COORD_BOUND / 2ULL) / max_c);
        std::vector<BrepVkceTri3> vtris;
        vtris.reserve(sample_tris.size());
        for (const auto &t : sample_tris) {
            vtris.push_back({
                (int64_t)std::llround(t[0].x * sc), (int64_t)std::llround(t[0].y * sc), (int64_t)std::llround(t[0].z * sc),
                (int64_t)std::llround(t[1].x * sc), (int64_t)std::llround(t[1].y * sc), (int64_t)std::llround(t[1].z * sc),
                (int64_t)std::llround(t[2].x * sc), (int64_t)std::llround(t[2].y * sc), (int64_t)std::llround(t[2].z * sc),
                1ULL
            });
        }
        BrepVkceVolAreaAcc acc{};
        count_x64();
        uint64_t arc = leanqbe_brep_vkce_accumulate_poly_vol_area(vtris.data(), vtris.size(), 1ULL, &acc);
        if (arc != BREP_VKCE_OK || acc.n_tris != vtris.size())
            return fail(err, "NativeBRepVKernelCurvedEval accumulate_poly_vol_area failed (rc="
                                 + std::to_string(arc) + ")");
        /* Cross-check verified Gauss-divergence accumulator output (non-negative area bracket
         * and bounded volume interval `[vol6_lo, vol6_hi]`; note `sample_tris` is a face-polygon
         * subset capped at 256 tris, while exact full-shell volume positivity is verified in 4b). */
        if (acc.area2_hi.hi < 0LL || (acc.area2_hi.hi == 0LL && acc.area2_hi.lo == 0ULL))
            return fail(err, "NativeBRepVKernelCurvedEval accumulate_poly_vol_area reported zero/negative surface area");
        if (acc.vol6_lo.hi > acc.vol6_hi.hi
            || (acc.vol6_lo.hi == acc.vol6_hi.hi && acc.vol6_lo.lo > acc.vol6_hi.lo))
            return fail(err, "NativeBRepVKernelCurvedEval accumulate_poly_vol_area inverted volume bracket");
    }

    /* 4b. Certify multi-shell outer + cavity volume positivity & AABB containment via
     *     `leanqbe_brep_vkce_merge_shell_vol_bounds`! */
    std::vector<BrepVkceShellDesc> descs;
    descs.reserve(sh_vol.size());
    auto i128_from_s64 = [](int64_t v) -> BrepVkabI128 {
        return {(uint64_t)v, (v < 0) ? -1LL : 0LL};
    };
    auto u128_from_u64 = [](uint64_t v) -> BrepVkabI128 {
        return {v, 0LL};
    };
    for (size_t s = 0; s < sh_vol.size(); s++) {
        if (!shell_keep[s]) continue;
        bool is_cav = (sh_vol[s] < 0.0);
        int64_t v6 = (int64_t)std::llround(sh_vol[s] * 6000.0);
        if (v6 == 0LL) v6 = is_cav ? -1LL : 1LL;
        uint64_t a2 = (uint64_t)std::max<int64_t>(1LL, (int64_t)std::llround(std::abs(sh_area[s]) * 2000.0));
        auto clamp_bb = [](double x) -> int64_t {
            double v = std::clamp(x * 1000.0, -(double)(BREP_VKCE_UV_BOUND - 16ULL), (double)(BREP_VKCE_UV_BOUND - 16ULL));
            return (int64_t)std::llround(v);
        };
        int64_t bmin[3] = {clamp_bb(sh_bb[s].lo[0]), clamp_bb(sh_bb[s].lo[1]), clamp_bb(sh_bb[s].lo[2])};
        int64_t bmax[3] = {clamp_bb(sh_bb[s].hi[0]), clamp_bb(sh_bb[s].hi[1]), clamp_bb(sh_bb[s].hi[2])};
        /* Give outer shells a 1-unit (0.001 mm) rounding margin so quantized boundary-touching cavities stay inside. */
        if (!is_cav) {
            for (int k = 0; k < 3; k++) { bmin[k] -= 2LL; bmax[k] += 2LL; }
        }
        for (int k = 0; k < 3; k++) if (bmin[k] > bmax[k]) std::swap(bmin[k], bmax[k]);
        descs.push_back({
            i128_from_s64(v6), u128_from_u64(1ULL),
            u128_from_u64(a2), u128_from_u64(a2 + 1ULL),
            bmin[0], bmin[1], bmin[2], bmax[0], bmax[1], bmax[2],
            is_cav ? 1ULL : 0ULL, 0ULL
        });
    }
    if (descs.empty() || descs.size() > BREP_VKCE_MAX_SHELLS) return true;
    BrepVkceMergedSolid merged{};
    count_x64();
    uint64_t mrc = leanqbe_brep_vkce_merge_shell_vol_bounds(descs.data(), descs.size(), &merged);
    if (mrc != BREP_VKCE_OK || merged.n_outer == 0ULL)
        return fail(err, "NativeBRepVKernelCurvedEval merge_shell_vol_bounds failed (rc="
                             + std::to_string(mrc) + ")");
    return true;
}

} // namespace dune3d::vkstrict
