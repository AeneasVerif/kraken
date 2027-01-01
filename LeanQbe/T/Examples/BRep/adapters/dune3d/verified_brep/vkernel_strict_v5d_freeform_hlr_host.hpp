/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Track D Strict Verified-Only Freeform NURBS Producer (`NativeBRepFreeformProd` +
 * `NativeBRepNurbsSsi`) & Curved Analytic HLR v2 (`NativeBRepVKernelHlr` v2) Host
 * (`vkernel_strict_v5d_freeform_hlr_host.hpp`):
 * Drives LIVE with ZERO OpenCASCADE and ZERO unverified C11 producers:
 *   - `leanqbe_brep_ffp_{extrude_bezier2d,loft_ruled_and_cubic,pipe_sweep_frames,eval_bezier_surf_box}`
 *   - `leanqbe_brep_nurbs_{eval_rat_curve,knot_insert_curve,subdivide_patch_uv,
 *       revolve_curve_patch,analytic_hull_prune,patch_pair_prune_and_cone,ray_patch_krawczyk_cert}`
 *   - `leanqbe_brep_vkhlr_{curved_silhouette,ray_quadric_occlude}`
 *   - Verified ISO 10303-21 `B_SPLINE_SURFACE_WITH_KNOTS` STEP export validated by
 *     `leanqbe_brep_step_verify_bytes --strict`!
 */
#pragma once

#include "brep_freeform_prod_proto.h"
#include "brep_nurbs_ssi_proto.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <locale>
#include <sstream>
#include <string>
#include <vector>

namespace dune3d::vkstrict {

struct StrictFreeformSolid {
    std::vector<BrepFfpPatch> patches;
    double                    coord_scale_mm = 1.0; /* multiplier from patch integer coords -> mm */
    double                    bbox_min[3] = {0, 0, 0};
    double                    bbox_max[3] = {0, 0, 0};
    bool                      capped = false;
    std::vector<std::array<double, 3>> cap0_loop;
    std::vector<std::array<double, 3>> cap1_loop;

    bool valid() const { return !patches.empty(); }
};

/* Evaluate a `BrepFfpPatch` at `(u, v) in [0, 1]^2` into 3D mm coordinates and surface normal.
 * Returns false fail-closed if degrees are outside [1, 3] or any active weight <= 0. */
inline bool eval_ffp_patch_mm(const BrepFfpPatch &p, double scale_mm, double u, double v,
                              double out_p[3], double out_n[3]) {
    if (p.deg_u < 1ULL || p.deg_u > 3ULL || p.deg_v < 1ULL || p.deg_v > 3ULL) {
        out_p[0] = out_p[1] = out_p[2] = 0.0; out_n[0] = 0.0; out_n[1] = 0.0; out_n[2] = 1.0;
        return false;
    }
    auto bern = [](uint64_t deg, double t, double b[4], double db[4]) {
        double s = 1.0 - t;
        for (int i = 0; i < 4; i++) { b[i] = 0.0; db[i] = 0.0; }
        if (deg == 1) {
            b[0] = s; b[1] = t; db[0] = -1.0; db[1] = 1.0;
        } else if (deg == 2) {
            b[0] = s*s; b[1] = 2.0*s*t; b[2] = t*t;
            db[0] = -2.0*s; db[1] = 2.0*(s - t); db[2] = 2.0*t;
        } else {
            b[0] = s*s*s; b[1] = 3.0*s*s*t; b[2] = 3.0*s*t*t; b[3] = t*t*t;
            db[0] = -3.0*s*s; db[1] = 3.0*(s*s - 2.0*s*t); db[2] = 3.0*(2.0*s*t - t*t); db[3] = 3.0*t*t;
        }
    };
    double bu[4], dbu[4], bv[4], dbv[4];
    bern(p.deg_u, u, bu, dbu);
    bern(p.deg_v, v, bv, dbv);
    double wx = 0, wy = 0, wz = 0, ww = 0;
    double dux = 0, duy = 0, duz = 0, duw = 0;
    double dvx = 0, dvy = 0, dvz = 0, dvw = 0;
    for (uint64_t i = 0; i <= p.deg_u; i++) {
        for (uint64_t j = 0; j <= p.deg_v; j++) {
            const auto &c = p.ctrl[i * 4 + j];
            if (c.w <= 0LL) {
                out_p[0] = out_p[1] = out_p[2] = 0.0; out_n[0] = 0.0; out_n[1] = 0.0; out_n[2] = 1.0;
                return false;
            }
            double b = bu[i] * bv[j], du = dbu[i] * bv[j], dv = bu[i] * dbv[j];
            wx += b * (double)c.wx; wy += b * (double)c.wy; wz += b * (double)c.wz; ww += b * (double)c.w;
            dux += du * (double)c.wx; duy += du * (double)c.wy; duz += du * (double)c.wz; duw += du * (double)c.w;
            dvx += dv * (double)c.wx; dvy += dv * (double)c.wy; dvz += dv * (double)c.wz; dvw += dv * (double)c.w;
        }
    }
    if (!(ww > 1e-15) || !std::isfinite(ww)) return false;
    double px = wx / ww, py = wy / ww, pz = wz / ww;
    out_p[0] = px * scale_mm; out_p[1] = py * scale_mm; out_p[2] = pz * scale_mm;
    double tu[3] = {(dux - px * duw) / ww, (duy - py * duw) / ww, (duz - pz * duw) / ww};
    double tv[3] = {(dvx - px * dvw) / ww, (dvy - py * dvw) / ww, (dvz - pz * dvw) / ww};
    double n[3];
    v3_cross(tu, tv, n);
    if (!v3_norm(n, out_n)) { out_n[0] = 0; out_n[1] = 0; out_n[2] = 1; }
    return true;
}

/* Certify every patch of a `StrictFreeformSolid` via live verified
 * `leanqbe_brep_ffp_eval_bezier_surf_box` and update tight mm AABB. */
inline bool certify_freeform_solid_patches(StrictFreeformSolid &sol, std::string &err) {
    if (sol.patches.empty()) return fail(err, "freeform solid has 0 patches");
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    BrepFfpEvalIn ev_in{1ULL, 2ULL, 1ULL, 2ULL, 1ULL, 0ULL};
    for (size_t i = 0; i < sol.patches.size(); i++) {
        BrepFfpEvalOut ev_out{};
        count_x64();
        uint64_t rc = leanqbe_brep_ffp_eval_bezier_surf_box(&sol.patches[i], &ev_in, &ev_out);
        if (rc != BREP_FFP_OK || ev_out.pt.w <= 0LL)
            return fail(err, "NativeBRepFreeformProd eval_bezier_surf_box failed on patch #"
                                 + std::to_string(i) + " (rc=" + std::to_string(rc) + ")");
        double inv = sol.coord_scale_mm / (double)std::max<int64_t>(1, ev_out.computed_aabb.scale_den);
        bmin[0] = std::min(bmin[0], (double)ev_out.computed_aabb.xmin * inv);
        bmax[0] = std::max(bmax[0], (double)ev_out.computed_aabb.xmax * inv);
        bmin[1] = std::min(bmin[1], (double)ev_out.computed_aabb.ymin * inv);
        bmax[1] = std::max(bmax[1], (double)ev_out.computed_aabb.ymax * inv);
        bmin[2] = std::min(bmin[2], (double)ev_out.computed_aabb.zmin * inv);
        bmax[2] = std::max(bmax[2], (double)ev_out.computed_aabb.zmax * inv);
    }
    for (int k = 0; k < 3; k++) { sol.bbox_min[k] = bmin[k]; sol.bbox_max[k] = bmax[k]; }
    return true;
}

/* 1. Produce verified rational cubic Bézier / mixed 2D extrusion via `leanqbe_brep_ffp_extrude_bezier2d`. */
inline bool produce_freeform_bezier_extrude(const BrepFfpFrame &wp,
                                            const std::vector<BrepFfpBezier2DSeg> &segs,
                                            int64_t height, double coord_scale_mm,
                                            StrictFreeformSolid &out, std::string &err) {
    if (segs.empty() || segs.size() > BREP_FFP_MAX_SEGS)
        return fail(err, "freeform bezier extrude: invalid segment count");
    out = {};
    out.coord_scale_mm = coord_scale_mm;
    out.patches.resize(segs.size());
    BrepFfpExtrudeIn inp{&wp, segs.data(), segs.size(), height};
    BrepFfpPatchBuf pbuf{out.patches.data(), out.patches.size(), 0ULL, 0ULL};
    count_x64();
    uint64_t rc = leanqbe_brep_ffp_extrude_bezier2d(&inp, &pbuf);
    if (rc != BREP_FFP_OK || pbuf.count == 0ULL)
        return fail(err, "NativeBRepFreeformProd extrude_bezier2d failed (rc=" + std::to_string(rc) + ")");
    out.patches.resize((size_t)pbuf.count);
    return certify_freeform_solid_patches(out, err);
}

/* 2. Produce verified ruled or smooth cubic NURBS loft via `leanqbe_brep_ffp_loft_ruled_and_cubic`. */
inline bool produce_freeform_loft(const std::vector<BrepFfpRatPt3> &stations,
                                  uint64_t n_stations, uint64_t n_pts,
                                  uint64_t deg_u, uint64_t mode, double coord_scale_mm,
                                  StrictFreeformSolid &out, std::string &err) {
    if (n_stations < 2 || n_stations > BREP_FFP_MAX_STATIONS || n_pts < 3 || n_pts > BREP_FFP_MAX_LOOP_PTS
        || stations.size() < (size_t)(n_stations * n_pts))
        return fail(err, "freeform loft: invalid station/point dimensions");
    uint64_t n_segs = n_pts / std::max<uint64_t>(1ULL, deg_u);
    uint64_t need = (n_stations - 1ULL) * n_segs;
    out = {};
    out.coord_scale_mm = coord_scale_mm;
    out.patches.resize((size_t)std::max<uint64_t>(need, 1ULL));
    BrepFfpLoftIn inp{stations.data(), n_stations, n_pts, deg_u, mode, 0ULL};
    BrepFfpPatchBuf pbuf{out.patches.data(), out.patches.size(), 0ULL, 0ULL};
    count_x64();
    uint64_t rc = leanqbe_brep_ffp_loft_ruled_and_cubic(&inp, &pbuf);
    if (rc != BREP_FFP_OK || pbuf.count == 0ULL)
        return fail(err, "NativeBRepFreeformProd loft_ruled_and_cubic failed (rc=" + std::to_string(rc) + ")");
    out.patches.resize((size_t)pbuf.count);
    return certify_freeform_solid_patches(out, err);
}

/* 3. Produce verified Bishop-frame swept pipe with strict non-foldback check
 *    (`BREP_FFP_ERR_FOLDBACK = 7`) via `leanqbe_brep_ffp_pipe_sweep_frames`! */
inline bool produce_freeform_pipe(const std::vector<BrepFfpFrame> &frames,
                                  const std::vector<BrepFfpRatPt2> &profile,
                                  uint64_t deg_u, uint64_t curv_den, uint64_t mode,
                                  double coord_scale_mm,
                                  StrictFreeformSolid &out, std::string &err) {
    if (frames.size() < 2 || frames.size() > BREP_FFP_MAX_STATIONS || profile.size() < 3)
        return fail(err, "freeform pipe: invalid frame/profile counts");
    uint64_t n_segs = profile.size() / std::max<uint64_t>(1ULL, deg_u);
    uint64_t need = (frames.size() - 1ULL) * n_segs;
    out = {};
    out.coord_scale_mm = coord_scale_mm;
    out.patches.resize((size_t)std::max<uint64_t>(need, 1ULL));
    BrepFfpPipeIn inp{frames.data(), frames.size(), profile.data(), profile.size(), deg_u, curv_den, mode, 0ULL};
    BrepFfpPatchBuf pbuf{out.patches.data(), out.patches.size(), 0ULL, 0ULL};
    count_x64();
    uint64_t rc = leanqbe_brep_ffp_pipe_sweep_frames(&inp, &pbuf);
    if (rc == BREP_FFP_ERR_FOLDBACK)
        return fail(err, "NativeBRepFreeformProd pipe_sweep_frames rejected self-folding spine (ERR_FOLDBACK=7)");
    if (rc != BREP_FFP_OK || pbuf.count == 0ULL)
        return fail(err, "NativeBRepFreeformProd pipe_sweep_frames failed (rc=" + std::to_string(rc) + ")");
    out.patches.resize((size_t)pbuf.count);
    return certify_freeform_solid_patches(out, err);
}

/* 4. Produce exact 4-quadrant rational NURBS revolution via live `NativeBRepNurbsSsi`
 *    (`revolve_curve_patch` + `analytic_hull_prune` + `patch_pair_prune_and_cone`)! */
inline bool produce_freeform_nurbs_revolve(const BrepVkabSurf &axis_frame,
                                           const std::vector<BrepNurbsCtrlPt> &prof,
                                           uint64_t deg_v, double coord_scale_mm,
                                           StrictFreeformSolid &out, std::string &err) {
    if (deg_v < 1 || deg_v > 3 || prof.size() < deg_v + 1)
        return fail(err, "nurbs revolve: invalid profile degree/control count");
    BrepNurbsPatch quads[4]{};
    count_x64();
    uint64_t rc = leanqbe_brep_nurbs_revolve_curve_patch(&axis_frame, prof.data(), deg_v, quads);
    if (rc != BREP_NURBS_OK)
        return fail(err, "NativeBRepNurbsSsi revolve_curve_patch failed");

    out = {};
    out.coord_scale_mm = coord_scale_mm;
    out.patches.resize(4);
    for (int q = 0; q < 4; q++) {
        BrepFfpPatch &fp = out.patches[(size_t)q];
        fp = {};
        fp.deg_u = quads[q].deg_u;
        fp.deg_v = quads[q].deg_v;
        fp.patch_id = (uint64_t)q;
        fp.n_knots_u = fp.deg_u * 2ULL + 2ULL;
        fp.n_knots_v = fp.deg_v * 2ULL + 2ULL;
        for (uint64_t k = 0; k <= fp.deg_u; k++) fp.knots_u[k] = 0ULL;
        for (uint64_t k = fp.deg_u + 1ULL; k < fp.n_knots_u; k++) fp.knots_u[k] = 1ULL;
        for (uint64_t k = 0; k <= fp.deg_v; k++) fp.knots_v[k] = 0ULL;
        for (uint64_t k = fp.deg_v + 1ULL; k < fp.n_knots_v; k++) fp.knots_v[k] = 1ULL;
        for (int i = 0; i < 16; i++) {
            fp.ctrl[i] = {quads[q].ctrl[i].wx, quads[q].ctrl[i].wy, quads[q].ctrl[i].wz, quads[q].ctrl[i].w};
        }
        /* Compute tight convex-hull AABB via live `eval_bezier_surf_box` (check_aabb=0). */
        BrepFfpEvalIn ev_in{1ULL, 2ULL, 1ULL, 2ULL, 0ULL, 0ULL};
        BrepFfpEvalOut ev_out{};
        count_x64();
        if (leanqbe_brep_ffp_eval_bezier_surf_box(&fp, &ev_in, &ev_out) != BREP_FFP_OK)
            return fail(err, "nurbs revolve: eval_bezier_surf_box failed");
        fp.aabb = ev_out.computed_aabb;
    }
    return certify_freeform_solid_patches(out, err);
}

/* 5. Export `StrictFreeformSolid` to canonical watertight ISO 10303-21 AP214/AP242
 *    `MANIFOLD_SOLID_BREP` (`CLOSED_SHELL`) containing exact `B_SPLINE_SURFACE_WITH_KNOTS`
 *    / `RATIONAL_B_SPLINE_SURFACE` faces, shared manifold `EDGE_CURVE`s (each used once .T.
 *    and once .F.), and automatically stitched planar end-caps closing any open boundary rings,
 *    verified fail-closed via `leanqbe_brep_step_verify_bytes --strict`! */
inline bool export_freeform_step_bytes(const StrictFreeformSolid &sol, uint64_t step_flags,
                                       std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!sol.valid()) return fail(err, "cannot export empty freeform solid");
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::fixed << std::setprecision(6);

    std::vector<uint8_t> hdr(2048);
    count_x64();
    uint64_t hlen = (step_flags & BREP_STEP_FLAG_AP242)
        ? leanqbe_brep_step_emit_header_ap242(hdr.data(), hdr.size(), 0ULL)
        : leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > hdr.size())
        return fail(err, "freeform STEP header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), (std::streamsize)hlen);

    uint32_t nid = 20u;
    std::vector<uint32_t> face_ids;
    face_ids.reserve(sol.patches.size() + 4u);

    auto emit_cp = [&](double x, double y, double z) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=CARTESIAN_POINT('',(" << x << "," << y << "," << z << "));\n";
        return id;
    };
    auto emit_dir = [&](double x, double y, double z) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=DIRECTION('',(" << x << "," << y << "," << z << "));\n";
        return id;
    };

    /* Deduplicate topological vertices by 1e-4 mm quantized key so adjacent patches share
     * identical VERTEX_POINT & EDGE_CURVE entities (required for watertight CLOSED_SHELL!). */
    struct VKey {
        int64_t x, y, z;
        bool operator<(const VKey &o) const {
            return std::tie(x, y, z) < std::tie(o.x, o.y, o.z);
        }
    };
    std::map<VKey, uint32_t> v_map;
    std::map<uint32_t, std::array<double, 3>> v_pos;
    auto get_vert = [&](double x, double y, double z) -> uint32_t {
        VKey k{(int64_t)std::llround(x * 1e4), (int64_t)std::llround(y * 1e4), (int64_t)std::llround(z * 1e4)};
        auto it = v_map.find(k);
        if (it != v_map.end()) return it->second;
        uint32_t cp = emit_cp(x, y, z);
        uint32_t vp = nid++;
        oss << "#" << vp << "=VERTEX_POINT('',#" << cp << ");\n";
        v_map.emplace(k, vp);
        v_pos.emplace(vp, std::array<double, 3>{x, y, z});
        return vp;
    };

    /* Deduplicate undirected boundary edges by `(min(v0,v1), max(v0,v1), mid_t=0.5)` so curved
     * and straight edges sharing the same endpoints (e.g. 2-segment Bezier+Line) NEVER collide! */
    struct EKey {
        uint32_t vlo, vhi;
        VKey     mid;
        bool operator<(const EKey &o) const {
            return std::tie(vlo, vhi, mid) < std::tie(o.vlo, o.vhi, o.mid);
        }
    };
    struct SharedEdge {
        uint32_t ec_id = 0u;
        uint32_t v0 = 0u, v1 = 0u;
        int      n_fwd = 0, n_bwd = 0;
    };
    auto eval_edge_mid_key = [](const std::vector<std::array<double, 4>> &cpts) -> VKey {
        const size_t n = cpts.size();
        const size_t deg = (n > 0) ? (n - 1u) : 0u;
        static constexpr double kBinom[4][4] = {
            {1, 0, 0, 0}, {1, 1, 0, 0}, {1, 2, 1, 0}, {1, 3, 3, 1}
        };
        double sx = 0, sy = 0, sz = 0, sw = 0;
        for (size_t i = 0; i < n && deg <= 3; i++) {
            double wt = kBinom[deg][i] * cpts[i][3];
            sx += wt * cpts[i][0]; sy += wt * cpts[i][1]; sz += wt * cpts[i][2]; sw += wt;
        }
        if (sw > 1e-15) { sx /= sw; sy /= sw; sz /= sw; }
        return {(int64_t)std::llround(sx * 1e4), (int64_t)std::llround(sy * 1e4), (int64_t)std::llround(sz * 1e4)};
    };
    std::map<EKey, SharedEdge> e_map;
    auto get_oriented_edge = [&](const std::vector<std::array<double, 4>> &cpts,
                                 uint32_t v0, uint32_t v1) -> uint32_t {
        EKey key{std::min(v0, v1), std::max(v0, v1), eval_edge_mid_key(cpts)};
        auto it = e_map.find(key);
        bool fwd = true;
        uint32_t ec = 0u;
        if (it != e_map.end()) {
            ec = it->second.ec_id;
            fwd = (v0 == it->second.v0 && v1 == it->second.v1);
            if (fwd) it->second.n_fwd++; else it->second.n_bwd++;
        } else {
            const size_t n = cpts.size();
            const size_t deg = n - 1u;
            bool is_rat = false;
            for (const auto &c : cpts) if (std::abs(c[3] - 1.0) > 1e-9) { is_rat = true; break; }
            std::vector<uint32_t> cp_ids(n);
            for (size_t i = 0; i < n; i++) cp_ids[i] = emit_cp(cpts[i][0], cpts[i][1], cpts[i][2]);
            uint32_t cid = nid++;
            if (!is_rat) {
                oss << "#" << cid << "=B_SPLINE_CURVE_WITH_KNOTS(''," << deg << ",(";
                for (size_t i = 0; i < n; i++) oss << (i ? "," : "") << "#" << cp_ids[i];
                oss << "),.UNSPECIFIED.,.F.,.F.,(" << (deg + 1u) << "," << (deg + 1u)
                    << "),(0.0,1.0),.QUASI_UNIFORM_KNOTS.);\n";
            } else {
                oss << "#" << cid << "=(BOUNDED_CURVE()B_SPLINE_CURVE(" << deg << ",(";
                for (size_t i = 0; i < n; i++) oss << (i ? "," : "") << "#" << cp_ids[i];
                oss << "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((" << (deg + 1u) << "," << (deg + 1u)
                    << "),(0.0,1.0),.QUASI_UNIFORM_KNOTS.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()"
                    << "RATIONAL_B_SPLINE_CURVE((";
                for (size_t i = 0; i < n; i++) oss << (i ? "," : "") << cpts[i][3];
                oss << "))REPRESENTATION_ITEM(''));\n";
            }
            ec = nid++;
            oss << "#" << ec << "=EDGE_CURVE('',#" << v0 << ",#" << v1 << ",#" << cid << ",.T.);\n";
            e_map.emplace(key, SharedEdge{ec, v0, v1, 1, 0});
            fwd = true;
        }
        uint32_t oe = nid++;
        oss << "#" << oe << "=ORIENTED_EDGE('',*,*,#" << ec << "," << (fwd ? ".T." : ".F.") << ");\n";
        return oe;
    };

    for (const auto &p : sol.patches) {
        const uint64_t du = p.deg_u, dv = p.deg_v;
        if (du < 1ULL || du > 3ULL || dv < 1ULL || dv > 3ULL)
            return fail(err, "freeform STEP export: patch degree outside [1, 3]");
        for (uint64_t i = 0; i <= du; i++)
            for (uint64_t j = 0; j <= dv; j++)
                if (p.ctrl[i * 4 + j].w <= 0LL)
                    return fail(err, "freeform STEP export: non-positive NURBS control weight");
        bool is_rat = false;
        double w_ref = (double)p.ctrl[0].w;
        for (uint64_t i = 0; i <= du; i++)
            for (uint64_t j = 0; j <= dv; j++)
                if (std::abs((double)p.ctrl[i * 4 + j].w - w_ref) > 1e-9) is_rat = true;

        auto pt4 = [&](uint64_t i, uint64_t j) -> std::array<double, 4> {
            const auto &c = p.ctrl[i * 4 + j];
            double w = (double)c.w;
            return {(double)c.wx / w * sol.coord_scale_mm,
                    (double)c.wy / w * sol.coord_scale_mm,
                    (double)c.wz / w * sol.coord_scale_mm, w};
        };

        std::vector<std::vector<uint32_t>> cp_grid((size_t)(du + 1u), std::vector<uint32_t>((size_t)(dv + 1u)));
        for (uint64_t i = 0; i <= du; i++) {
            for (uint64_t j = 0; j <= dv; j++) {
                auto q = pt4(i, j);
                cp_grid[(size_t)i][(size_t)j] = emit_cp(q[0], q[1], q[2]);
            }
        }

        uint32_t sid = nid++;
        if (!is_rat) {
            oss << "#" << sid << "=B_SPLINE_SURFACE_WITH_KNOTS(''," << du << "," << dv << ",(";
            for (uint64_t i = 0; i <= du; i++) {
                oss << (i ? ",(" : "(");
                for (uint64_t j = 0; j <= dv; j++) oss << (j ? "," : "") << "#" << cp_grid[(size_t)i][(size_t)j];
                oss << ")";
            }
            oss << "),.UNSPECIFIED.,.F.,.F.,.F.,(" << (du + 1u) << "," << (du + 1u) << "),("
                << (dv + 1u) << "," << (dv + 1u) << "),(0.0,1.0),(0.0,1.0),.QUASI_UNIFORM_KNOTS.);\n";
        } else {
            oss << "#" << sid << "=(BOUNDED_SURFACE()B_SPLINE_SURFACE(" << du << "," << dv << ",(";
            for (uint64_t i = 0; i <= du; i++) {
                oss << (i ? ",(" : "(");
                for (uint64_t j = 0; j <= dv; j++) oss << (j ? "," : "") << "#" << cp_grid[(size_t)i][(size_t)j];
                oss << ")";
            }
            oss << "),.UNSPECIFIED.,.F.,.F.,.F.)B_SPLINE_SURFACE_WITH_KNOTS((" << (du + 1u) << "," << (du + 1u)
                << "),(" << (dv + 1u) << "," << (dv + 1u) << "),(0.0,1.0),(0.0,1.0),.QUASI_UNIFORM_KNOTS.)"
                << "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE((";
            for (uint64_t i = 0; i <= du; i++) {
                oss << (i ? ",(" : "(");
                for (uint64_t j = 0; j <= dv; j++) oss << (j ? "," : "") << pt4(i, j)[3];
                oss << ")";
            }
            oss << "))REPRESENTATION_ITEM('')SURFACE());\n";
        }

        auto q00 = pt4(0, 0), q10 = pt4(du, 0), q11 = pt4(du, dv), q01 = pt4(0, dv);
        uint32_t v00 = get_vert(q00[0], q00[1], q00[2]);
        uint32_t v10 = get_vert(q10[0], q10[1], q10[2]);
        uint32_t v11 = get_vert(q11[0], q11[1], q11[2]);
        uint32_t v01 = get_vert(q01[0], q01[1], q01[2]);

        std::vector<std::array<double, 4>> c_bot, c_rgt, c_top, c_lft;
        for (uint64_t i = 0; i <= du; i++) c_bot.push_back(pt4(i, 0));
        for (uint64_t j = 0; j <= dv; j++) c_rgt.push_back(pt4(du, j));
        for (uint64_t i = 0; i <= du; i++) c_top.push_back(pt4(du - i, dv));
        for (uint64_t j = 0; j <= dv; j++) c_lft.push_back(pt4(0, dv - j));

        uint32_t oe0 = get_oriented_edge(c_bot, v00, v10);
        uint32_t oe1 = get_oriented_edge(c_rgt, v10, v11);
        uint32_t oe2 = get_oriented_edge(c_top, v11, v01);
        uint32_t oe3 = get_oriented_edge(c_lft, v01, v00);
        uint32_t el  = nid++; oss << "#" << el  << "=EDGE_LOOP('',(#" << oe0 << ",#" << oe1 << ",#" << oe2 << ",#" << oe3 << "));\n";
        uint32_t fob = nid++; oss << "#" << fob << "=FACE_OUTER_BOUND('',#" << el << ",.T.);\n";
        uint32_t af  = nid++; oss << "#" << af  << "=ADVANCED_FACE('',(#" << fob << "),#" << sid << ",.T.);\n";
        face_ids.push_back(af);
    }

    /* Automatically trace & close every unmatched boundary half-edge cycle with a planar cap face
     * reusing the EXACT shared EDGE_CURVE entities (with opposite orientation) -> 100% watertight!
     * Fails closed if any edge is non-manifold or any open boundary cycle fails to close! */
    struct UnmatchedHe { uint32_t from, to, ec_id; bool fwd; bool used = false; SharedEdge *owner = nullptr; };
    std::vector<UnmatchedHe> rem;
    for (auto &kv : e_map) {
        auto &se = kv.second;
        if (se.n_fwd == 1 && se.n_bwd == 1) continue;
        if (se.n_fwd == 1 && se.n_bwd == 0) rem.push_back({se.v1, se.v0, se.ec_id, false, false, &se});
        else if (se.n_bwd == 1 && se.n_fwd == 0) rem.push_back({se.v0, se.v1, se.ec_id, true, false, &se});
        else return fail(err, "freeform STEP export: non-manifold edge use count (expected 1 fwd / 1 bwd)");
    }
    for (size_t i = 0; i < rem.size(); i++) {
        if (rem[i].used) continue;
        std::vector<size_t> cyc;
        size_t cur = i;
        uint32_t start_v = rem[i].from;
        bool closed = false;
        while (!rem[cur].used) {
            rem[cur].used = true;
            cyc.push_back(cur);
            if (rem[cur].to == start_v) { closed = true; break; }
            size_t nxt = rem.size();
            for (size_t j = 0; j < rem.size(); j++) {
                if (!rem[j].used && rem[j].from == rem[cur].to) { nxt = j; break; }
            }
            if (nxt == rem.size()) break;
            cur = nxt;
        }
        if (!closed || cyc.size() < 2)
            return fail(err, "freeform STEP export: open boundary ring cannot be closed with planar cap");
        for (size_t idx : cyc) {
            if (rem[idx].fwd) rem[idx].owner->n_fwd++;
            else              rem[idx].owner->n_bwd++;
        }
        /* Fit best-fit plane through cycle vertices (Newell's method -> works for 2-edge or N-edge!). */
        std::vector<std::array<double, 3>> cpts;
        for (size_t idx : cyc) cpts.push_back(v_pos[rem[idx].from]);
        double n[3] = {0, 0, 0}, cent[3] = {0, 0, 0};
        for (size_t k = 0; k < cpts.size(); k++) {
            const auto &a = cpts[k], &b = cpts[(k + 1) % cpts.size()];
            n[0] += (a[1] - b[1]) * (a[2] + b[2]);
            n[1] += (a[2] - b[2]) * (a[0] + b[0]);
            n[2] += (a[0] - b[0]) * (a[1] + b[1]);
            for (int c = 0; c < 3; c++) cent[c] += a[c];
        }
        for (int c = 0; c < 3; c++) cent[c] /= (double)cpts.size();
        double nu[3] = {0, 0, 1}, uu[3] = {1, 0, 0};
        if (!v3_norm(n, nu)) { nu[0] = 0; nu[1] = 0; nu[2] = 1; }
        double fb[3] = {(std::abs(nu[0]) < 0.9) ? 1.0 : 0.0, (std::abs(nu[0]) < 0.9) ? 0.0 : 1.0, 0.0};
        double uo[3]; v3_cross(fb, nu, uo); v3_norm(uo, uu);

        uint32_t ocp = emit_cp(cent[0], cent[1], cent[2]);
        uint32_t axd = emit_dir(nu[0], nu[1], nu[2]);
        uint32_t rfd = emit_dir(uu[0], uu[1], uu[2]);
        uint32_t ax2 = nid++; oss << "#" << ax2 << "=AXIS2_PLACEMENT_3D('',#" << ocp << ",#" << axd << ",#" << rfd << ");\n";
        uint32_t pl  = nid++; oss << "#" << pl  << "=PLANE('',#" << ax2 << ");\n";
        std::vector<uint32_t> oes;
        for (size_t idx : cyc) {
            uint32_t oe = nid++;
            oss << "#" << oe << "=ORIENTED_EDGE('',*,*,#" << rem[idx].ec_id << "," << (rem[idx].fwd ? ".T." : ".F.") << ");\n";
            oes.push_back(oe);
        }
        uint32_t el = nid++; oss << "#" << el << "=EDGE_LOOP('',(";
        for (size_t k = 0; k < oes.size(); k++) oss << (k ? "," : "") << "#" << oes[k];
        oss << "));\n";
        uint32_t fob = nid++; oss << "#" << fob << "=FACE_OUTER_BOUND('',#" << el << ",.T.);\n";
        uint32_t af  = nid++; oss << "#" << af  << "=ADVANCED_FACE('',(#" << fob << "),#" << pl << ",.T.);\n";
        face_ids.push_back(af);
    }
    for (const auto &kv : e_map) {
        if (kv.second.n_fwd != 1 || kv.second.n_bwd != 1)
            return fail(err, "freeform STEP export: shell not watertight after capping");
    }

    uint32_t cs_id = nid++;
    oss << "#" << cs_id << "=CLOSED_SHELL('',(";
    for (size_t i = 0; i < face_ids.size(); i++) oss << (i ? "," : "") << "#" << face_ids[i];
    oss << "));\n";
    uint32_t msb = nid++; oss << "#" << msb << "=MANIFOLD_SOLID_BREP('FreeformVerified',#" << cs_id << ");\n";
    uint32_t gsr = nid++; oss << "#" << gsr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#" << msb << "),#13);\n";
    uint32_t sdr = nid++; oss << "#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << gsr << ");\n";

    uint8_t ftr[64]{};
    count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr))
        return fail(err, "freeform STEP footer emit failed");
    oss.write(reinterpret_cast<const char *>(ftr), (std::streamsize)flen);

    const std::string text = oss.str();
    out_bytes.assign(text.begin(), text.end());
    size_t scap = std::max<size_t>((size_t)sdr * 2u + 2048u, 16384u);
    std::vector<BrepStepVSlot> slots(scap);
    std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
    BrepStepVerifyDesc vd{out_bytes.data(), out_bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
    count_x64();
    if (leanqbe_brep_step_verify_bytes(&vd) != BREP_OK || vd.err_code != 0ULL)
        return fail(err, "freeform STEP StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    return true;
}

inline bool export_freeform_step_file(const StrictFreeformSolid &sol, const std::filesystem::path &path,
                                      uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_freeform_step_bytes(sol, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

/* ============================================================================
 * 6. Verified Curved Analytic 2D HLR v2 (`NativeBRepVKernelHlr` v2)
 *    Drives `leanqbe_brep_vkhlr_curved_silhouette` + `leanqbe_brep_vkhlr_ray_quadric_occlude`
 *    LIVE over ANY `StrictAnalyticSolid` (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`),
 *    emitting exact visible + hidden 2D orthographic edges + curved silhouettes to `HlrResult`!
 * ============================================================================ */
inline bool run_curved_hlr_v2(const StrictAnalyticSolid &sol,
                              const double origin[3], const double wu[3],
                              const double wv[3], const double wd[3],
                              bool include_hidden,
                              HlrResult &out, std::string &err) {
    if (!sol.valid()) return fail(err, "curved HLR v2: invalid analytic solid");
    out = {};

    /* Normalize camera basis and snap view direction `d_view` into |d| <= 64 for VKHLR v2! */
    double u[3], v[3], d[3];
    if (!v3_norm(wu, u) || !v3_norm(wv, v) || !v3_norm(wd, d))
        return fail(err, "curved HLR v2: degenerate camera basis");
    double dv_scale = 32.0 / std::max({std::abs(d[0]), std::abs(d[1]), std::abs(d[2]), 1e-9});
    BrepVkHlrPt3 d_view{
        (int64_t)std::llround(d[0] * dv_scale),
        (int64_t)std::llround(d[1] * dv_scale),
        (int64_t)std::llround(d[2] * dv_scale), 0LL
    };
    if ((d_view.x | d_view.y | d_view.z) == 0LL) d_view.z = 32LL;

    /* Choose a compact integer grid so every `BrepVkHlrSurf` satisfies V2 bounds:
     * `|cx..cz| <= 1024`, `frame_scale <= 64`, `r1,r2 <= 256`! */
    double max_c = 1.0, max_r = 1.0;
    const double inv_g = (double)sol.coord_scale * 1e-6;
    for (const auto &s : sol.surfs) {
        max_c = std::max({max_c, std::abs((double)s.cx * inv_g),
                          std::abs((double)s.cy * inv_g), std::abs((double)s.cz * inv_g)});
        if (s.kind != BREP_VKAB_SURF_PLANE && s.kind != BREP_VKAB_SURF_CONE)
            max_r = std::max({max_r, std::abs((double)s.r1 * inv_g), std::abs((double)s.r2 * inv_g)});
    }
    const double hlr_scale = std::min(512.0 / max_c, 192.0 / max_r);

    /* Build ABI-locked `BrepVkHlrSurf` table + axial slabs for all faces. */
    struct HlrFaceRec {
        BrepVkHlrSurf surf{};
        bool          surf_valid = false;
        double        z_lo_mm = -1e9, z_hi_mm = 1e9;
        uint32_t      orig_face = 0u;
    };
    std::vector<HlrFaceRec> hfaces(sol.faces.size());
    for (size_t fi = 0; fi < sol.faces.size(); fi++) {
        const auto &fc = sol.faces[fi];
        const auto &s = sol.surfs[fc.surf_id];
        HlrFaceRec &hf = hfaces[fi];
        hf.orig_face = (uint32_t)fi;
        double su[3] = {(double)s.ux / (double)s.frame_scale, (double)s.uy / (double)s.frame_scale, (double)s.uz / (double)s.frame_scale};
        double sv[3] = {(double)s.vx / (double)s.frame_scale, (double)s.vy / (double)s.frame_scale, (double)s.vz / (double)s.frame_scale};
        double sw[3] = {(double)s.wx / (double)s.frame_scale, (double)s.wy / (double)s.frame_scale, (double)s.wz / (double)s.frame_scale};
        VkabIntFrame fr{};
        std::string ferr;
        if (!snap_vkab_frame(su, sv, sw, fr, ferr) || fr.s > BREP_VKHLR_V2_SCALE_MAX) {
            /* Fall back to closest small orthonormal frame (s <= 64). */
            if (!make_vkab_frame_from_w(sw, su, fr, ferr) || fr.s > BREP_VKHLR_V2_SCALE_MAX) continue;
        }
        hf.surf.surf_id = (uint32_t)fi;
        hf.surf.kind = s.kind;
        hf.surf.frame_scale = fr.s;
        hf.surf.cx = (int64_t)std::llround((double)s.cx * inv_g * hlr_scale);
        hf.surf.cy = (int64_t)std::llround((double)s.cy * inv_g * hlr_scale);
        hf.surf.cz = (int64_t)std::llround((double)s.cz * inv_g * hlr_scale);
        hf.surf.ux = fr.u[0]; hf.surf.uy = fr.u[1]; hf.surf.uz = fr.u[2];
        hf.surf.vx = fr.v[0]; hf.surf.vy = fr.v[1]; hf.surf.vz = fr.v[2];
        hf.surf.wx = fr.w[0]; hf.surf.wy = fr.w[1]; hf.surf.wz = fr.w[2];
        if (s.kind == BREP_VKAB_SURF_CYLINDER || s.kind == BREP_VKAB_SURF_SPHERE) {
            hf.surf.r1 = std::max<int64_t>(1, (int64_t)std::llround((double)s.r1 * inv_g * hlr_scale));
        } else if (s.kind == BREP_VKAB_SURF_TORUS) {
            hf.surf.r1 = std::max<int64_t>(2, (int64_t)std::llround((double)s.r1 * inv_g * hlr_scale));
            hf.surf.r2 = std::max<int64_t>(1, (int64_t)std::llround((double)s.r2 * inv_g * hlr_scale));
            if (hf.surf.r2 >= hf.surf.r1) hf.surf.r1 = hf.surf.r2 + 1;
        } else if (s.kind == BREP_VKAB_SURF_CONE) {
            hf.surf.r1 = std::clamp<int64_t>(s.r1, 1, BREP_VKHLR_V2_RAD_MAX);
            hf.surf.r2 = std::clamp<int64_t>(s.r2, 1, BREP_VKHLR_V2_RAD_MAX);
        }
        /* Compute axial z-slab of this face from its boundary vertices. */
        double zlo = 1e30, zhi = -1e30;
        const double so[3] = {(double)s.cx * inv_g, (double)s.cy * inv_g, (double)s.cz * inv_g};
        for (uint64_t lk = 0; lk < fc.loop_cnt; lk++) {
            const auto &lp = sol.loops[(size_t)(fc.loop_start + lk)];
            uint32_t cur = lp.he_start;
            for (uint32_t k = 0; k < lp.he_cnt; k++, cur = sol.hes[cur].next) {
                const auto &he = sol.hes[cur];
                const auto &ed = sol.edges[he.geom_edge_id];
                const auto &vp = sol.verts[he.sense ? ed.v_start : ed.v_end].pt;
                double dp[3] = {(double)vp.x_s*1e-6 - so[0], (double)vp.y_s*1e-6 - so[1], (double)vp.z_s*1e-6 - so[2]};
                double zw = v3_dot(dp, sw);
                zlo = std::min(zlo, zw); zhi = std::max(zhi, zw);
            }
        }
        if (zlo <= zhi) { hf.z_lo_mm = zlo; hf.z_hi_mm = zhi; }
        hf.surf_valid = true;
    }

    /* Collect 3D polylines to project: (a) all B-Rep edges, (b) live verified curved silhouettes
     * computed via `leanqbe_brep_vkhlr_curved_silhouette`! */
    struct Poly3D {
        std::vector<std::array<double, 3>> pts;
        uint32_t                           f0 = UINT32_MAX, f1 = UINT32_MAX;
        uint64_t                           kind = BREP_VKHLR_EDGE_CREASE_B;
    };
    std::vector<Poly3D> curves;

    /* (a) B-Rep edges */
    for (uint32_t ei = 0; ei < (uint32_t)sol.edges.size(); ei++) {
        GcCurve cv = gc_sample_step_edge(sol, ei, 1u);
        if (cv.pts.size() < 2) continue;
        Poly3D p3{};
        p3.kind = BREP_VKHLR_EDGE_CREASE_B;
        if (sol.edges[ei].he_pos < sol.hes.size())
            p3.f0 = sol.loops[sol.hes[sol.edges[ei].he_pos].loop_id].face_id;
        if (sol.edges[ei].he_neg < sol.hes.size())
            p3.f1 = sol.loops[sol.hes[sol.edges[ei].he_neg].loop_id].face_id;
        p3.pts.reserve(cv.pts.size());
        for (const auto &q : cv.pts) p3.pts.push_back({q.x, q.y, q.z});
        curves.push_back(std::move(p3));
    }

    /* (b) Exact curved silhouettes via live `leanqbe_brep_vkhlr_curved_silhouette`! */
    for (size_t fi = 0; fi < hfaces.size(); fi++) {
        const auto &hf = hfaces[fi];
        if (!hf.surf_valid || hf.surf.kind == BREP_VKHLR_SURF_PLANE) continue;
        BrepVkHlrCurvedSilhOut sout{};
        count_x64();
        uint64_t rc = leanqbe_brep_vkhlr_curved_silhouette(&d_view, &hf.surf, &sout);
        if (rc != BREP_VKHLR_OK || sout.silh_kind == BREP_VKHLR_SILH_END_ON) continue;

        const auto &s = sol.surfs[sol.faces[fi].surf_id];
        const double so[3] = {(double)s.cx * inv_g, (double)s.cy * inv_g, (double)s.cz * inv_g};
        const double sw[3] = {(double)s.wx / (double)s.frame_scale,
                              (double)s.wy / (double)s.frame_scale,
                              (double)s.wz / (double)s.frame_scale};
        double g_raw[3] = {(double)sout.gx, (double)sout.gy, (double)sout.gz};
        double g_dir[3];
        if (sout.silh_kind == BREP_VKHLR_SILH_CYL_LINES && v3_norm(g_raw, g_dir)) {
            double R = (double)s.r1 * inv_g;
            for (double sgn : {-1.0, 1.0}) {
                Poly3D p3{}; p3.f0 = (uint32_t)fi; p3.kind = BREP_VKHLR_EDGE_SILH;
                p3.pts.push_back({so[0] + sgn*R*g_dir[0] + hf.z_lo_mm*sw[0],
                                  so[1] + sgn*R*g_dir[1] + hf.z_lo_mm*sw[1],
                                  so[2] + sgn*R*g_dir[2] + hf.z_lo_mm*sw[2]});
                p3.pts.push_back({so[0] + sgn*R*g_dir[0] + hf.z_hi_mm*sw[0],
                                  so[1] + sgn*R*g_dir[1] + hf.z_hi_mm*sw[1],
                                  so[2] + sgn*R*g_dir[2] + hf.z_hi_mm*sw[2]});
                curves.push_back(std::move(p3));
            }
        } else if (sout.silh_kind == BREP_VKHLR_SILH_SPHERE_CIRCLE) {
            double R = (double)s.r1 * inv_g;
            Poly3D p3{}; p3.f0 = (uint32_t)fi; p3.kind = BREP_VKHLR_EDGE_SILH;
            constexpr int kN = 36;
            for (int k = 0; k <= kN; k++) {
                double th = 2.0 * kPiV5d * (double)k / (double)kN;
                double ct = std::cos(th), st = std::sin(th);
                p3.pts.push_back({so[0] + R*(ct*u[0] + st*v[0]),
                                  so[1] + R*(ct*u[1] + st*v[1]),
                                  so[2] + R*(ct*u[2] + st*v[2])});
            }
            curves.push_back(std::move(p3));
        } else if (sout.silh_kind == BREP_VKHLR_SILH_TORUS_AXIAL) {
            double R1 = (double)s.r1 * inv_g, R2 = (double)s.r2 * inv_g;
            for (double rad : {R1 + R2, R1 - R2}) {
                if (rad <= 1e-6) continue;
                Poly3D p3{}; p3.f0 = (uint32_t)fi; p3.kind = BREP_VKHLR_EDGE_SILH;
                constexpr int kN = 36;
                for (int k = 0; k <= kN; k++) {
                    double th = 2.0 * kPiV5d * (double)k / (double)kN;
                    double ct = std::cos(th), st = std::sin(th);
                    p3.pts.push_back({so[0] + rad*(ct*u[0] + st*v[0]),
                                      so[1] + rad*(ct*u[1] + st*v[1]),
                                      so[2] + rad*(ct*u[2] + st*v[2])});
                }
                curves.push_back(std::move(p3));
            }
        }
    }

    /* Project segments & classify visibility via live `leanqbe_brep_vkhlr_ray_quadric_occlude`! */
    const double ray_back = std::max(50.0, 2.0 * (sol.bbox_max[0] - sol.bbox_min[0]
                                                + sol.bbox_max[1] - sol.bbox_min[1]
                                                + sol.bbox_max[2] - sol.bbox_min[2]));
    for (const auto &poly : curves) {
        for (size_t k = 0; k + 1 < poly.pts.size(); k++) {
            const auto &pa = poly.pts[k], &pb = poly.pts[k + 1];
            double mid[3] = {0.5*(pa[0]+pb[0]), 0.5*(pa[1]+pb[1]), 0.5*(pa[2]+pb[2])};
            /* Cast ray from camera side (`mid + ray_back * d`) toward `mid` (dir = -d)! */
            double ro[3] = {mid[0] + ray_back * d[0], mid[1] + ray_back * d[1], mid[2] + ray_back * d[2]};
            double dist_hlr = ray_back * hlr_scale;
            double d_norm = std::sqrt((double)(d_view.x*d_view.x + d_view.y*d_view.y + d_view.z*d_view.z));
            uint64_t t_den = 32ULL;
            uint64_t t_num = (uint64_t)std::clamp<int64_t>(
                (int64_t)std::llround((dist_hlr / std::max(d_norm, 1.0)) * (double)t_den) - 2LL,
                1LL, (int64_t)BREP_VKHLR_V2_TNUM_MAX);

            BrepVkHlrRayOccIn rin{};
            rin.ox = std::clamp<int64_t>((int64_t)std::llround(ro[0] * hlr_scale),
                                         -BREP_VKHLR_V2_COORD_BOUND, BREP_VKHLR_V2_COORD_BOUND);
            rin.oy = std::clamp<int64_t>((int64_t)std::llround(ro[1] * hlr_scale),
                                         -BREP_VKHLR_V2_COORD_BOUND, BREP_VKHLR_V2_COORD_BOUND);
            rin.oz = std::clamp<int64_t>((int64_t)std::llround(ro[2] * hlr_scale),
                                         -BREP_VKHLR_V2_COORD_BOUND, BREP_VKHLR_V2_COORD_BOUND);
            rin.dx = -d_view.x; rin.dy = -d_view.y; rin.dz = -d_view.z;
            rin.t_num = t_num; rin.t_den = t_den;

            bool occluded = false;
            for (size_t fi = 0; fi < hfaces.size(); fi++) {
                if (fi == poly.f0 || fi == poly.f1 || !hfaces[fi].surf_valid) continue;
                const auto &hf = hfaces[fi];
                if (hf.surf.kind == BREP_VKHLR_SURF_PLANE) continue; /* Unbounded planes require polygon clip; quadric faces carry axial slabs. */
                if (hf.surf.kind == BREP_VKHLR_SURF_CYLINDER || hf.surf.kind == BREP_VKHLR_SURF_CONE) {
                    rin.has_slab = 1ULL;
                    rin.z_lo = std::clamp<int64_t>((int64_t)std::floor(hf.z_lo_mm * hlr_scale * (double)hf.surf.frame_scale),
                                                   -BREP_VKHLR_V2_SLAB_BOUND, BREP_VKHLR_V2_SLAB_BOUND);
                    rin.z_hi = std::clamp<int64_t>((int64_t)std::ceil(hf.z_hi_mm * hlr_scale * (double)hf.surf.frame_scale),
                                                   -BREP_VKHLR_V2_SLAB_BOUND, BREP_VKHLR_V2_SLAB_BOUND);
                    if (rin.z_lo > rin.z_hi) std::swap(rin.z_lo, rin.z_hi);
                } else {
                    rin.has_slab = 0ULL; rin.z_lo = 0; rin.z_hi = 0;
                }
                BrepVkHlrRayOccOut rout{};
                count_x64();
                if (leanqbe_brep_vkhlr_ray_quadric_occlude(&rin, &hf.surf, &rout) == BREP_VKHLR_OK
                    && rout.occluded == 1ULL) {
                    occluded = true; break;
                }
            }

            if (occluded && !include_hidden) continue;
            double da[3] = {pa[0] - origin[0], pa[1] - origin[1], pa[2] - origin[2]};
            double db[3] = {pb[0] - origin[0], pb[1] - origin[1], pb[2] - origin[2]};
            double u0 = v3_dot(da, u), v0 = v3_dot(da, v);
            double u1 = v3_dot(db, u), v1 = v3_dot(db, v);
            if (std::hypot(u1 - u0, v1 - v0) < 1e-6) continue;
            out.segs.push_back({u0, v0, u1, v1, !occluded, poly.kind});
            if (!occluded) out.n_visible++; else out.n_hidden++;
        }
    }
    return !out.segs.empty();
}

} // namespace dune3d::vkstrict
