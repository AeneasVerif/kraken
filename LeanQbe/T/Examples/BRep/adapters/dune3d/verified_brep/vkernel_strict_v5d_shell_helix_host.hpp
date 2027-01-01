/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Extension 1 Strict Verified-Only Thin-Wall Shelling, 3D/2D Offsetting, Face Draft
 * (`NativeBRepShellOffset`, 6 verified x86-64 exports) & Helical/Twist Sweep
 * (`NativeBRepHelixSweep`, 5 verified x86-64 exports) Host Orchestration
 * (`vkernel_strict_v5d_shell_helix_host.hpp`):
 *
 * Drives ALL 11 live verified pure-GPR entry points (ZERO OpenCASCADE, ZERO unverified C11):
 *   - `leanqbe_brep_shoff_offset_analytic_surf`
 *   - `leanqbe_brep_shoff_offset_csg_solid`
 *   - `leanqbe_brep_shoff_offset_2d_wire_miter`
 *   - `leanqbe_brep_shoff_shell_box_wall_cavities`
 *   - `leanqbe_brep_shoff_draft_plane_face`
 *   - `leanqbe_brep_shoff_draft_cyl_to_cone`
 *   - `leanqbe_brep_hxs_check_helix_params`
 *   - `leanqbe_brep_hxs_gen_helix_quarter_arc`
 *   - `leanqbe_brep_hxs_sweep_thread_patch`
 *   - `leanqbe_brep_hxs_twist_extrude_patch`
 *   - `leanqbe_brep_hxs_eval_helix_aabb_and_seams`
 *
 * Exports watertight analytic solids via verified `StepExportV3` + `StepVerify --strict`
 * and watertight multi-solid NURBS assemblies (with automatic coplanar outer+hole planar
 * capping) verified by `StepVerify --strict`.
 */
#pragma once

#include "brep_shell_offset_proto.h"
#include "brep_helix_sweep_proto.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <iomanip>
#include <locale>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace dune3d::vkstrict {

/* ============================================================================
 * 1. Live `NativeBRepShellOffset` Host Primitives (All 6 Verified Exports)
 * ============================================================================ */

/* Export 1: Verified constant-distance offset across all 5 analytic surface kinds. */
inline bool shoff_offset_analytic_surf(const BrepVkabSurf &in_s,
                                       int64_t t_num, uint64_t t_den,
                                       BrepVkabSurf &out_s, std::string &err) {
    if (uabs_i64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL)
        return fail(err, "shoff_offset_analytic_surf: offset fraction out of bounds");
    out_s = {};
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_offset_analytic_surf(&in_s, t_num, t_den, &out_s);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset offset_analytic_surf rejected surface/offset (rc="
                             + std::to_string(rc) + ")");
    return true;
}

/* Export 2: Verified CSG DAG & finite axial slab offsetting. */
inline bool shoff_offset_csg_solid(const std::vector<BrepVkabSurf> &in_surfs,
                                   const std::vector<BrepVkabCsgNode> &in_nodes,
                                   int64_t t_num, uint64_t t_den,
                                   std::vector<BrepVkabSurf> &out_surfs,
                                   std::vector<BrepVkabCsgNode> &out_nodes,
                                   BrepVkabSolidDesc &out_desc,
                                   std::string &err) {
    if (in_surfs.empty() || in_nodes.empty() || in_surfs.size() > 16384u || in_nodes.size() > 256u)
        return fail(err, "shoff_offset_csg_solid: invalid CSG surface/node count");
    if (uabs_i64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL)
        return fail(err, "shoff_offset_csg_solid: offset fraction out of bounds");

    BrepVkabSolidDesc in_desc{};
    in_desc.surfs   = const_cast<BrepVkabSurf *>(in_surfs.data());
    in_desc.n_surfs = in_surfs.size();
    in_desc.nodes   = const_cast<BrepVkabCsgNode *>(in_nodes.data());
    in_desc.n_nodes = in_nodes.size();

    out_surfs.assign(in_surfs.size(), BrepVkabSurf{});
    out_nodes.assign(in_nodes.size(), BrepVkabCsgNode{});
    out_desc = {};
    BrepShoffCsgOut bundle{
        out_surfs.data(), out_surfs.size(),
        out_nodes.data(), out_nodes.size(),
        &out_desc, 0ULL
    };
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_offset_csg_solid(&in_desc, t_num, t_den, &bundle);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset offset_csg_solid failed (rc=" + std::to_string(rc) + ")");
    if (out_desc.n_surfs != in_surfs.size() || out_desc.n_nodes != in_nodes.size())
        return fail(err, "shoff_offset_csg_solid: unexpected output counts");
    return true;
}

/* Export 3: Exact 2D CCW wire miter offset with 128-bit positive-area certificate. */
struct ShoffWireOffsetResult {
    std::vector<BrepShoffWireOutPt> pts;
    uint64_t common_den = 1ULL;
    uint64_t area2_lo = 0ULL;
    int64_t  area2_hi = 0LL;

    double vertex_x_mm(size_t i, double unit_mm) const {
        return ((double)pts[i].x_num / (double)pts[i].den) * unit_mm;
    }
    double vertex_y_mm(size_t i, double unit_mm) const {
        return ((double)pts[i].y_num / (double)pts[i].den) * unit_mm;
    }
};

inline bool shoff_offset_2d_wire_miter(const std::vector<BrepShoffWireSeg2D> &segs,
                                       int64_t t_num, uint64_t t_den,
                                       ShoffWireOffsetResult &out, std::string &err) {
    if (segs.size() < 3u || segs.size() > BREP_SHOFF_MAX_WIRE_SEGS)
        return fail(err, "shoff_offset_2d_wire_miter: segment count must be in [3, 256]");
    if (uabs_i64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL)
        return fail(err, "shoff_offset_2d_wire_miter: offset fraction out of bounds");

    out = {};
    out.pts.assign(segs.size(), BrepShoffWireOutPt{});
    BrepShoffWireOut wout{};
    wout.pts = out.pts.data();
    wout.pts_cap = out.pts.size();
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_offset_2d_wire_miter(segs.data(), segs.size(), t_num, t_den, &wout);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset offset_2d_wire_miter rejected contour (rc="
                             + std::to_string(rc) + ")");
    if (wout.n_pts != segs.size() || wout.common_den == 0ULL
        || (wout.area2_hi < 0LL || (wout.area2_hi == 0LL && wout.area2_lo == 0ULL)))
        return fail(err, "shoff_offset_2d_wire_miter: invalid area/denominator certificate");
    out.common_den = wout.common_den;
    out.area2_lo = wout.area2_lo;
    out.area2_hi = wout.area2_hi;
    return true;
}

/* Convert verified 2D miter offset vertices into a closed CCW `AnalyticLoop2D` polygon. */
inline bool shoff_wire_result_to_analytic_loop(const ShoffWireOffsetResult &res,
                                               double unit_mm, bool is_hole,
                                               AnalyticLoop2D &out_lp, std::string &err) {
    if (res.pts.size() < 3u || !std::isfinite(unit_mm) || !(unit_mm > 0.0))
        return fail(err, "shoff_wire_result_to_analytic_loop: invalid input");
    out_lp = {};
    out_lp.is_circle = false;
    out_lp.is_hole = is_hole;
    const size_t n = res.pts.size();
    out_lp.segs.reserve(n);
    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1u) % n;
        if (res.pts[i].den == 0ULL || res.pts[j].den == 0ULL)
            return fail(err, "shoff_wire_result_to_analytic_loop: zero denominator");
        double x0 = res.vertex_x_mm(i, unit_mm), y0 = res.vertex_y_mm(i, unit_mm);
        double x1 = res.vertex_x_mm(j, unit_mm), y1 = res.vertex_y_mm(j, unit_mm);
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(x1) || !std::isfinite(y1))
            return fail(err, "shoff_wire_result_to_analytic_loop: non-finite vertex");
        out_lp.segs.push_back({false, x0, y0, x1, y1, 0.0, 0.0, 0.0, true});
    }
    if (is_hole) {
        std::reverse(out_lp.segs.begin(), out_lp.segs.end());
        for (auto &s : out_lp.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); }
    }
    return true;
}

/* Export 4: Verified constant-thickness thin-wall box shelling with optional stepped lip. */
inline bool shoff_shell_box_wall_cavities(const BrepShoffBoxShellIn &inp,
                                          BrepShoffBoxShellOut &out, std::string &err) {
    out = {};
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_shell_box_wall_cavities(&inp, &out);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset shell_box_wall_cavities failed (rc="
                             + std::to_string(rc) + ")");
    if (out.vol_shell == 0ULL || out.min_wall_clr == 0ULL)
        return fail(err, "shoff_shell_box_wall_cavities: degenerate volume or clearance");
    return true;
}

/* Export 5: Verified parting-plane planar face drafting (`Plane -> oblique Plane`). */
inline bool shoff_draft_plane_face(const BrepVkabSurf &in_plane,
                                   const BrepShoffDraftSpec &dr,
                                   BrepVkabSurf &out_plane, std::string &err) {
    out_plane = {};
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_draft_plane_face(&in_plane, &dr, &out_plane);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset draft_plane_face rejected plane/draft (rc="
                             + std::to_string(rc) + ")");
    return true;
}

/* Export 6: Verified cylindrical boss/hole drafting (`Cylinder -> Cone`). */
inline bool shoff_draft_cyl_to_cone(const BrepVkabSurf &in_cyl,
                                    const BrepShoffDraftSpec &dr,
                                    int64_t h_bot, int64_t h_top,
                                    BrepShoffDraftConeOut &out_cone, std::string &err) {
    if (uabs_i64(h_bot) > 16384ULL || uabs_i64(h_top) > 16384ULL || h_bot >= h_top)
        return fail(err, "shoff_draft_cyl_to_cone: invalid axial frustum bounds");
    out_cone = {};
    count_x64();
    uint64_t rc = leanqbe_brep_shoff_draft_cyl_to_cone(&in_cyl, &dr, h_bot, h_top, &out_cone);
    if (rc != BREP_SHOFF_OK)
        return fail(err, "NativeBRepShellOffset draft_cyl_to_cone rejected cylinder/draft (rc="
                             + std::to_string(rc) + ")");
    if (out_cone.r_bot_num <= 0LL || out_cone.r_top_num <= 0LL || out_cone.r_den == 0ULL)
        return fail(err, "shoff_draft_cyl_to_cone: degenerate frustum radii");
    return true;
}

/* ============================================================================
 * 2. Analytic B-Rep Solid Builders Driven Directly by Live `shoff` Outputs
 * ============================================================================ */

/* Build a watertight `StrictAnalyticSolid` for a concentric stepped rounded-corner (or sharp)
 * thin-wall open-top tray (`is_lid=false`) OR inverted mating lid (`is_lid=true`) directly
 * from live `BrepShoffBoxShellOut` + verified corner radius offsets! */
inline bool build_stepped_rounded_enclosure_half(double x0, double y0, double x1, double y1,
                                                 double z0, double z1,
                                                 double wall_t, double lip_h, double lip_w,
                                                 double r_out, bool is_lid,
                                                 StrictAnalyticSolid &out, std::string &err) {
    if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(x1) || !std::isfinite(y1)
        || !std::isfinite(z0) || !std::isfinite(z1) || !std::isfinite(wall_t)
        || !std::isfinite(lip_h) || !std::isfinite(lip_w) || !std::isfinite(r_out))
        return fail(err, "build_stepped_rounded_enclosure_half: non-finite parameters");
    if (!(x1 > x0 + 2.0 * wall_t + 1e-4) || !(y1 > y0 + 2.0 * wall_t + 1e-4)
        || !(z1 > z0 + wall_t + lip_h + 1e-4) || !(wall_t > 1e-4)
        || !(lip_h > 1e-4) || !(lip_w > 1e-4) || !(lip_w < wall_t - 1e-4))
        return fail(err, "build_stepped_rounded_enclosure_half: invalid wall/lip proportions");

    const bool has_r = (r_out > 1e-5);
    if (has_r && (!(x1 - x0 > 2.0 * r_out + 1e-4) || !(y1 - y0 > 2.0 * r_out + 1e-4)))
        return fail(err, "build_stepped_rounded_enclosure_half: corner radius exceeds half-span");
    const double w_lip = wall_t - lip_w;
    const double r_lip = has_r ? (r_out - w_lip) : 0.0;
    const double r_in  = has_r ? (r_out - wall_t) : 0.0;
    if (has_r && !(r_in > 1e-4))
        return fail(err, "build_stepped_rounded_enclosure_half: inner corner radius collapsed");

    /* Pick exact integer grid divisor for `BrepVkabSurf`. */
    std::vector<double> vals = {x0, y0, x1, y1, z0, z1, wall_t, lip_h, lip_w, r_out, r_lip, r_in,
                                x0 + w_lip, x1 - w_lip, y0 + w_lip, y1 - w_lip,
                                x0 + wall_t, x1 - wall_t, y0 + wall_t, y1 - wall_t,
                                z0 + wall_t, z1 - wall_t, z0 + lip_h, z1 - lip_h};
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;

    /* Helper: emit a concentric rounded-rect ring at `z_mm` with inset `ins` and radius `rad`. */
    struct RingInfo {
        std::vector<uint32_t> verts; /* N vertices in CCW order */
        std::vector<uint32_t> edges; /* N horizontal edges i -> (i+1)%N */
        std::vector<bool>     is_arc;
        std::vector<std::array<double, 2>> arc_c;
        std::vector<double>   arc_r;
        double                x0, y0, x1, y1, r;
    };

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    auto make_ring = [&](double ins, double rad, double z_mm) -> RingInfo {
        RingInfo ri{};
        ri.x0 = x0 + ins; ri.x1 = x1 - ins; ri.y0 = y0 + ins; ri.y1 = y1 - ins; ri.r = rad;
        std::vector<std::array<double, 2>> pts;
        if (!has_r) {
            pts = {{ri.x0, ri.y0}, {ri.x1, ri.y0}, {ri.x1, ri.y1}, {ri.x0, ri.y1}};
            ri.is_arc.assign(4, false);
            ri.arc_c.assign(4, {0.0, 0.0});
            ri.arc_r.assign(4, 0.0);
        } else {
            pts = {
                {ri.x0 + rad, ri.y0},       {ri.x1 - rad, ri.y0},
                {ri.x1,       ri.y0 + rad}, {ri.x1,       ri.y1 - rad},
                {ri.x1 - rad, ri.y1},       {ri.x0 + rad, ri.y1},
                {ri.x0,       ri.y1 - rad}, {ri.x0,       ri.y0 + rad}
            };
            ri.is_arc = {false, true, false, true, false, true, false, true};
            ri.arc_c  = {
                {0, 0}, {ri.x1 - rad, ri.y0 + rad},
                {0, 0}, {ri.x1 - rad, ri.y1 - rad},
                {0, 0}, {ri.x0 + rad, ri.y1 - rad},
                {0, 0}, {ri.x0 + rad, ri.y0 + rad}
            };
            ri.arc_r  = {0, rad, 0, rad, 0, rad, 0, rad};
        }
        const size_t n = pts.size();
        ri.verts.resize(n);
        for (size_t i = 0; i < n; i++) {
            double p[3] = {pts[i][0], pts[i][1], z_mm};
            ri.verts[i] = vb.add_vert_d(p);
        }
        ri.edges.resize(n);
        for (size_t i = 0; i < n; i++) {
            size_t j = (i + 1u) % n;
            if (!ri.is_arc[i]) {
                ri.edges[i] = vb.add_edge_line(ri.verts[i], ri.verts[j]);
            } else {
                double rx = (pts[i][0] - ri.arc_c[i][0]) / rad;
                double ry = (pts[i][1] - ri.arc_c[i][1]) / rad;
                BrepVkabStepFrame cfr{
                    {s6_round(ri.arc_c[i][0]), s6_round(ri.arc_c[i][1]), s6_round(z_mm)},
                    {0, 0, 1000000},
                    {s6_round(rx), s6_round(ry), 0}
                };
                ri.edges[i] = vb.add_edge_circle(ri.verts[i], ri.verts[j], cfr, u6_round(rad));
            }
        }
        return ri;
    };

    auto snap_g = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };

    /* Emit a horizontal planar face at `z_mm` (normal `+Z` if `up`, else `-Z`) with outer
     * ring `outer` and optional inner hole ring `hole` (nullptr for solid cap). */
    auto add_horiz_face = [&](double z_mm, bool up, const RingInfo &outer, const RingInfo *hole) {
        VkabIntFrame fr{};
        if (up) {
            fr.u[0] = 1; fr.u[1] = 0; fr.u[2] = 0;
            fr.v[0] = 0; fr.v[1] = 1; fr.v[2] = 0;
            fr.w[0] = 0; fr.w[1] = 0; fr.w[2] = 1;
        } else {
            fr.u[0] = 1; fr.u[1] = 0; fr.u[2] = 0;
            fr.v[0] = 0; fr.v[1] = -1; fr.v[2] = 0;
            fr.w[0] = 0; fr.w[1] = 0; fr.w[2] = -1;
        }
        fr.s = 1ULL;
        uint32_t sid = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, snap_g(x0), snap_g(y0), snap_g(z_mm));
        const size_t n = outer.edges.size();
        std::vector<std::vector<int>> lps;
        std::vector<int> l_out(n);
        if (up) {
            for (size_t i = 0; i < n; i++) l_out[i] = (int)(outer.edges[i] + 1u);
        } else {
            for (size_t i = 0; i < n; i++) l_out[i] = -(int)(outer.edges[n - 1u - i] + 1u);
        }
        lps.push_back(std::move(l_out));
        if (hole) {
            std::vector<int> l_in(n);
            if (up) {
                for (size_t i = 0; i < n; i++) l_in[i] = -(int)(hole->edges[n - 1u - i] + 1u);
            } else {
                for (size_t i = 0; i < n; i++) l_in[i] = (int)(hole->edges[i] + 1u);
            }
            lps.push_back(std::move(l_in));
        }
        vb.add_face_loops(sid, 1u, 0ULL, 0ULL, lps);
    };

    /* Connect two vertically aligned congruent rings `bot` (lower z) and `top` (higher z)
     * with vertical planar/cylindrical wall faces. If `outward == true`, normals point outward;
     * if `outward == false`, normals point inward (cavity wall). */
    auto add_wall_band = [&](const RingInfo &bot, const RingInfo &top, double z_bot, bool outward) {
        const size_t n = bot.verts.size();
        std::vector<uint32_t> v_edges(n);
        for (size_t i = 0; i < n; i++) v_edges[i] = vb.add_edge_line(bot.verts[i], top.verts[i]);

        for (size_t i = 0; i < n; i++) {
            size_t j = (i + 1u) % n;
            uint32_t sid = 0u;
            uint32_t orient = outward ? 1u : 0u;
            if (!bot.is_arc[i]) {
                /* Outward plane normal for CCW horizontal edge (p0 -> p1) is (dy, -dx, 0). */
                double p0[3] = {vb.sol.verts[bot.verts[i]].pt.x_s * 1e-6,
                                vb.sol.verts[bot.verts[i]].pt.y_s * 1e-6, z_bot};
                double p1[3] = {vb.sol.verts[bot.verts[j]].pt.x_s * 1e-6,
                                vb.sol.verts[bot.verts[j]].pt.y_s * 1e-6, z_bot};
                double dx = p1[0] - p0[0], dy = p1[1] - p0[1];
                double len = std::hypot(dx, dy);
                int64_t nx = (int64_t)std::llround((dy / len));
                int64_t ny = (int64_t)std::llround((-dx / len));
                int64_t tx = (int64_t)std::llround((dx / len));
                int64_t ty = (int64_t)std::llround((dy / len));
                VkabIntFrame fr{};
                fr.u[0] = tx; fr.u[1] = ty; fr.u[2] = 0;
                fr.v[0] = 0;  fr.v[1] = 0;  fr.v[2] = 1;
                fr.w[0] = nx; fr.w[1] = ny; fr.w[2] = 0;
                fr.s = 1ULL;
                sid = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, snap_g(p0[0]), snap_g(p0[1]), snap_g(z_bot));
            } else {
                VkabIntFrame fr{};
                fr.u[0] = 1; fr.v[1] = 1; fr.w[2] = 1; fr.s = 1ULL;
                sid = vb.add_surf(BREP_VKAB_SURF_CYLINDER, fr,
                                  snap_g(bot.arc_c[i][0]), snap_g(bot.arc_c[i][1]), snap_g(z_bot),
                                  snap_g(bot.arc_r[i]), 0LL);
            }
            /* Outward loop on cylinder/plane with U=CCW, V=+Z, W=outward is:
             * bot[i] (+), v_edges[j] (+), top[i] (-), v_edges[i] (-).
             * Inward loop (orient=0) reverses the loop! */
            std::vector<int> lp;
            if (outward) {
                lp = { (int)(bot.edges[i] + 1u), (int)(v_edges[j] + 1u),
                      -(int)(top.edges[i] + 1u), -(int)(v_edges[i] + 1u) };
            } else {
                lp = { (int)(v_edges[i] + 1u), (int)(top.edges[i] + 1u),
                      -(int)(v_edges[j] + 1u), -(int)(bot.edges[i] + 1u) };
            }
            vb.add_face_loops(sid, orient, 0ULL, 0ULL, {lp});
        }
    };

    auto rect_area = [](double w, double d, double r) {
        return w * d - (4.0 - kPiV5d) * r * r;
    };
    const double dx = x1 - x0, dy = y1 - y0, dz = z1 - z0;
    const double a_out = rect_area(dx, dy, r_out);
    const double a_lip = rect_area(dx - 2.0 * w_lip, dy - 2.0 * w_lip, r_lip);
    const double a_in  = rect_area(dx - 2.0 * wall_t, dy - 2.0 * wall_t, r_in);

    if (!is_lid) {
        /* Bottom open-top tray with inner stepped lip recess at z in [z_lip, z1]. */
        const double z_floor = z0 + wall_t;
        const double z_lip   = z1 - lip_h;
        RingInfo r_out_bot = make_ring(0.0,    r_out, z0);
        RingInfo r_out_top = make_ring(0.0,    r_out, z1);
        RingInfo r_lip_top = make_ring(w_lip,  r_lip, z1);
        RingInfo r_lip_led = make_ring(w_lip,  r_lip, z_lip);
        RingInfo r_in_led  = make_ring(wall_t, r_in,  z_lip);
        RingInfo r_in_flr  = make_ring(wall_t, r_in,  z_floor);

        add_horiz_face(z0,      false, r_out_bot, nullptr);
        add_wall_band (r_out_bot, r_out_top, z0,      true);
        add_horiz_face(z1,      true,  r_out_top, &r_lip_top);
        add_wall_band (r_lip_led, r_lip_top, z_lip,   false);
        add_horiz_face(z_lip,   true,  r_lip_led, &r_in_led);
        add_wall_band (r_in_flr,  r_in_led,  z_floor, false);
        add_horiz_face(z_floor, true,  r_in_flr,  nullptr);

        vb.sol.exact_volume = a_out * dz - a_in * (z_lip - z_floor) - a_lip * lip_h;
    } else {
        /* Inverted mating top half with projecting outer tongue at z in [z0, z_step]. */
        const double z_step = z0 + lip_h;
        const double z_ceil = z1 - wall_t;
        RingInfo r_out_top = make_ring(0.0,    r_out, z1);
        RingInfo r_out_stp = make_ring(0.0,    r_out, z_step);
        RingInfo r_lip_stp = make_ring(w_lip,  r_lip, z_step);
        RingInfo r_lip_bot = make_ring(w_lip,  r_lip, z0);
        RingInfo r_in_bot  = make_ring(wall_t, r_in,  z0);
        RingInfo r_in_ceil = make_ring(wall_t, r_in,  z_ceil);

        add_horiz_face(z1,     true,  r_out_top, nullptr);
        add_wall_band (r_out_stp, r_out_top, z_step, true);
        add_horiz_face(z_step, false, r_out_stp, &r_lip_stp);
        add_wall_band (r_lip_bot, r_lip_stp, z0,     true);
        add_horiz_face(z0,     false, r_lip_bot, &r_in_bot);
        add_wall_band (r_in_bot,  r_in_ceil, z0,     false);
        add_horiz_face(z_ceil, false, r_in_ceil, nullptr);

        vb.sol.exact_volume = a_out * (z1 - z_step) + a_lip * lip_h - a_in * (z_ceil - z0);
    }

    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    if (!vb.finalize(out, err)) return false;
    out.update_bbox();
    return true;
}

struct EnclosureBossSpec { double cx = 0, cy = 0, r_outer = 4, r_bore = 2, z_top = 20, z_bore_bot = 5; };
struct EnclosureHoleSpec { double cx = 0, cy = 0, r_bore = 2; };

struct EnclRectRing { uint32_t v[4]; uint32_t e[4]; };

inline EnclRectRing encl_make_rect(VkabShellBuilder &vb, double rx0, double ry0, double rx1, double ry1, double z) {
    EnclRectRing r{};
    double pts[4][3] = {{rx0, ry0, z}, {rx1, ry0, z}, {rx1, ry1, z}, {rx0, ry1, z}};
    for (int i = 0; i < 4; i++) r.v[i] = vb.add_vert_d(pts[i]);
    for (int i = 0; i < 4; i++) r.e[i] = vb.add_edge_line(r.v[i], r.v[(i + 1) % 4]);
    return r;
}

inline std::vector<int> encl_rect_ccw(const EnclRectRing &r) {
    return {(int)(r.e[0]+1), (int)(r.e[1]+1), (int)(r.e[2]+1), (int)(r.e[3]+1)};
}
inline std::vector<int> encl_rect_cw(const EnclRectRing &r) {
    return {-(int)(r.e[3]+1), -(int)(r.e[2]+1), -(int)(r.e[1]+1), -(int)(r.e[0]+1)};
}

inline void encl_add_rect_walls(VkabShellBuilder &vb, uint64_t gd,
                                const EnclRectRing &bot, const EnclRectRing &top, double zb, bool outward) {
    auto sg = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };
    uint32_t ev[4];
    for (int i = 0; i < 4; i++) ev[i] = vb.add_edge_line(bot.v[i], top.v[i]);
    static constexpr int64_t kTx[4] = {1, 0, -1, 0}, kTy[4] = {0, 1, 0, -1};
    static constexpr int64_t kNx[4] = {0, 1, 0, -1}, kNy[4] = {-1, 0, 1, 0};
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) % 4;
        VkabIntFrame fr{{kTx[i], kTy[i], 0}, {0, 0, 1}, {kNx[i], kNy[i], 0}, 1ULL};
        double px = vb.sol.verts[bot.v[i]].pt.x_s * 1e-6, py = vb.sol.verts[bot.v[i]].pt.y_s * 1e-6;
        uint32_t sid = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, sg(px), sg(py), sg(zb));
        std::vector<int> lp = outward
            ? std::vector<int>{ (int)(bot.e[i]+1), (int)(ev[j]+1), -(int)(top.e[i]+1), -(int)(ev[i]+1)}
            : std::vector<int>{ (int)(ev[i]+1), (int)(top.e[i]+1), -(int)(ev[j]+1), -(int)(bot.e[i]+1)};
        vb.add_face_loops(sid, outward ? 1u : 0u, 0ULL, 0ULL, {lp});
    }
}

inline void encl_add_plane(VkabShellBuilder &vb, uint64_t gd, double x0, double y0, double z,
                           bool up, const std::vector<std::vector<int>> &lps) {
    auto sg = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };
    VkabIntFrame fr = up ? VkabIntFrame{{1,0,0}, {0,1,0}, {0,0,1}, 1ULL}
                         : VkabIntFrame{{1,0,0}, {0,-1,0}, {0,0,-1}, 1ULL};
    uint32_t sid = vb.add_surf(BREP_VKAB_SURF_PLANE, fr, sg(x0), sg(y0), sg(z));
    vb.add_face_loops(sid, 1u, 0ULL, 0ULL, lps);
}

struct EnclCylLoops { std::vector<int> bot_ccw, bot_cw, top_ccw, top_cw; };

inline EnclCylLoops encl_add_cyl_band(VkabShellBuilder &vb, uint64_t gd,
                                      double cx, double cy, double r, double zb, double zt, bool outward) {
    auto sg = [&](double v) -> int64_t { return (int64_t)std::llround(v * (double)gd); };
    double pb0[3] = {cx + r, cy, zb}, pb1[3] = {cx - r, cy, zb};
    double pt0[3] = {cx + r, cy, zt}, pt1[3] = {cx - r, cy, zt};
    uint32_t vb0 = vb.add_vert_d(pb0), vb1 = vb.add_vert_d(pb1);
    uint32_t vt0 = vb.add_vert_d(pt0), vt1 = vb.add_vert_d(pt1);
    BrepVkabStepFrame fb{{s6_round(cx), s6_round(cy), s6_round(zb)}, {0,0,1000000}, {1000000,0,0}};
    BrepVkabStepFrame ft{{s6_round(cx), s6_round(cy), s6_round(zt)}, {0,0,1000000}, {1000000,0,0}};
    uint64_t rs = u6_round(r);
    uint32_t eb0 = vb.add_edge_circle(vb0, vb1, fb, rs), eb1 = vb.add_edge_circle(vb1, vb0, fb, rs);
    uint32_t et0 = vb.add_edge_circle(vt0, vt1, ft, rs), et1 = vb.add_edge_circle(vt1, vt0, ft, rs);
    uint32_t ev0 = vb.add_edge_line(vb0, vt0), ev1 = vb.add_edge_line(vb1, vt1);
    VkabIntFrame cfr{{1,0,0}, {0,1,0}, {0,0,1}, 1ULL};
    uint32_t sid = vb.add_surf(BREP_VKAB_SURF_CYLINDER, cfr, sg(cx), sg(cy), sg(zb), sg(r), 0LL);
    if (outward) {
        vb.add_face_loops(sid, 1u, 0ULL, 0ULL, {{(int)(eb0+1), (int)(ev1+1), -(int)(et0+1), -(int)(ev0+1)}});
        vb.add_face_loops(sid, 1u, 0ULL, 0ULL, {{(int)(eb1+1), (int)(ev0+1), -(int)(et1+1), -(int)(ev1+1)}});
    } else {
        vb.add_face_loops(sid, 0u, 0ULL, 0ULL, {{-(int)(eb0+1), (int)(ev0+1), (int)(et0+1), -(int)(ev1+1)}});
        vb.add_face_loops(sid, 0u, 0ULL, 0ULL, {{-(int)(eb1+1), (int)(ev1+1), (int)(et1+1), -(int)(ev0+1)}});
    }
    return {
        {(int)(eb0+1), (int)(eb1+1)}, {-(int)(eb1+1), -(int)(eb0+1)},
        {(int)(et0+1), (int)(et1+1)}, {-(int)(et1+1), -(int)(et0+1)}
    };
}

/* Build a watertight open-top stepped-lip enclosure tray WITH `N` internal screw bosses
 * directly from verified `BrepShoffBoxShellOut` and `shoff_offset_analytic_surf` radii! */
inline bool build_enclosure_tray_with_bosses(const BrepShoffBoxShellIn &bi,
                                             const BrepShoffBoxShellOut &bo,
                                             double unit_mm,
                                             const std::vector<EnclosureBossSpec> &bosses,
                                             StrictAnalyticSolid &out, std::string &err) {
    if (!(unit_mm > 0.0) || !std::isfinite(unit_mm) || bi.open_mask != 32ULL
        || bi.lip_h <= 0LL || bi.lip_w <= 0LL)
        return fail(err, "build_enclosure_tray_with_bosses: requires open-top stepped-lip box shell");

    const double x0 = (double)bi.xmin * unit_mm, x1 = (double)bi.xmax * unit_mm;
    const double y0 = (double)bi.ymin * unit_mm, y1 = (double)bi.ymax * unit_mm;
    const double z0 = (double)bi.zmin * unit_mm, z1 = (double)bi.zmax * unit_mm;
    const double ix0 = (double)bo.in_xmin * unit_mm, ix1 = (double)bo.in_xmax * unit_mm;
    const double iy0 = (double)bo.in_ymin * unit_mm, iy1 = (double)bo.in_ymax * unit_mm;
    const double z_flr = (double)bo.in_zmin * unit_mm;
    const double lx0 = (double)bo.lip_xmin * unit_mm, lx1 = (double)bo.lip_xmax * unit_mm;
    const double ly0 = (double)bo.lip_ymin * unit_mm, ly1 = (double)bo.lip_ymax * unit_mm;
    const double z_lip = (double)bo.lip_zmin * unit_mm;

    std::vector<double> vals = {x0, x1, y0, y1, z0, z1, ix0, ix1, iy0, iy1, z_flr, lx0, lx1, ly0, ly1, z_lip};
    for (const auto &b : bosses) {
        if (!std::isfinite(b.cx) || !std::isfinite(b.cy) || !(b.r_outer > b.r_bore + 1e-4)
            || !(b.r_bore > 1e-4) || !(b.z_top > z_flr + 1e-4) || !(b.z_bore_bot > z_flr + 1e-4)
            || !(b.z_top > b.z_bore_bot + 1e-4)
            || b.cx - b.r_outer <= ix0 + 1e-4 || b.cx + b.r_outer >= ix1 - 1e-4
            || b.cy - b.r_outer <= iy0 + 1e-4 || b.cy + b.r_outer >= iy1 - 1e-4)
            return fail(err, "build_enclosure_tray_with_bosses: boss out of cavity bounds");
        vals.insert(vals.end(), {b.cx, b.cy, b.r_outer, b.r_bore, b.z_top, b.z_bore_bot});
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    auto r_ob = encl_make_rect(vb, x0, y0, x1, y1, z0),     r_ot = encl_make_rect(vb, x0, y0, x1, y1, z1);
    auto r_lt = encl_make_rect(vb, lx0, ly0, lx1, ly1, z1), r_ll = encl_make_rect(vb, lx0, ly0, lx1, ly1, z_lip);
    auto r_il = encl_make_rect(vb, ix0, iy0, ix1, iy1, z_lip), r_if = encl_make_rect(vb, ix0, iy0, ix1, iy1, z_flr);

    encl_add_plane(vb, gd, x0, y0, z0, false, {encl_rect_cw(r_ob)});
    encl_add_rect_walls(vb, gd, r_ob, r_ot, z0, true);
    encl_add_plane(vb, gd, x0, y0, z1, true, {encl_rect_ccw(r_ot), encl_rect_cw(r_lt)});
    encl_add_rect_walls(vb, gd, r_ll, r_lt, z_lip, false);
    encl_add_plane(vb, gd, x0, y0, z_lip, true, {encl_rect_ccw(r_ll), encl_rect_cw(r_il)});
    encl_add_rect_walls(vb, gd, r_if, r_il, z_flr, false);

    std::vector<std::vector<int>> floor_loops = {encl_rect_ccw(r_if)};
    double boss_vol_net = 0.0;
    for (const auto &b : bosses) {
        auto bo_c = encl_add_cyl_band(vb, gd, b.cx, b.cy, b.r_outer, z_flr, b.z_top, true);
        auto bi_c = encl_add_cyl_band(vb, gd, b.cx, b.cy, b.r_bore, b.z_bore_bot, b.z_top, false);
        floor_loops.push_back(bo_c.bot_cw);
        encl_add_plane(vb, gd, x0, y0, b.z_top, true, {bo_c.top_ccw, bi_c.top_cw});
        encl_add_plane(vb, gd, x0, y0, b.z_bore_bot, true, {bi_c.bot_ccw});
        boss_vol_net += kPiV5d * (b.r_outer * b.r_outer * (b.z_top - z_flr)
                                - b.r_bore  * b.r_bore  * (b.z_top - b.z_bore_bot));
    }
    encl_add_plane(vb, gd, x0, y0, z_flr, true, floor_loops);

    vb.sol.exact_volume = (double)bo.vol_shell * unit_mm * unit_mm * unit_mm + boss_vol_net;
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    if (!vb.finalize(out, err)) return false;
    out.update_bbox();
    return true;
}

/* Build a watertight mating enclosure lid with an underside miter-offset interlocking tongue
 * (exact outer/inner bounds from live `shoff_offset_2d_wire_miter`) and `N` mounting holes! */
inline bool build_enclosure_lid_with_holes(double x0, double y0, double x1, double y1,
                                           double z_tongue_bot, double z_plate_bot, double z_plate_top,
                                           const ShoffWireOffsetResult &tongue_outer,
                                           const ShoffWireOffsetResult &tongue_inner,
                                           double unit_mm,
                                           const std::vector<EnclosureHoleSpec> &holes,
                                           StrictAnalyticSolid &out, std::string &err) {
    if (tongue_outer.pts.size() != 4u || tongue_inner.pts.size() != 4u
        || !(z_plate_bot > z_tongue_bot + 1e-4) || !(z_plate_top > z_plate_bot + 1e-4))
        return fail(err, "build_enclosure_lid_with_holes: requires 4-vertex rectangular tongue wires");

    double tx0 = tongue_outer.vertex_x_mm(0, unit_mm), ty0 = tongue_outer.vertex_y_mm(0, unit_mm);
    double tx1 = tongue_outer.vertex_x_mm(2, unit_mm), ty1 = tongue_outer.vertex_y_mm(2, unit_mm);
    double ix0 = tongue_inner.vertex_x_mm(0, unit_mm), iy0 = tongue_inner.vertex_y_mm(0, unit_mm);
    double ix1 = tongue_inner.vertex_x_mm(2, unit_mm), iy1 = tongue_inner.vertex_y_mm(2, unit_mm);
    if (!(x0 < tx0 && tx0 < ix0 && ix0 < ix1 && ix1 < tx1 && tx1 < x1)
        || !(y0 < ty0 && ty0 < iy0 && iy0 < iy1 && iy1 < ty1 && ty1 < y1))
        return fail(err, "build_enclosure_lid_with_holes: tongue nesting order invalid");

    std::vector<double> vals = {x0, x1, y0, y1, tx0, tx1, ty0, ty1, ix0, ix1, iy0, iy1,
                                z_tongue_bot, z_plate_bot, z_plate_top};
    for (const auto &h : holes) {
        if (!(h.r_bore > 1e-4) || h.cx - h.r_bore <= ix0 + 1e-4 || h.cx + h.r_bore >= ix1 - 1e-4
            || h.cy - h.r_bore <= iy0 + 1e-4 || h.cy + h.r_bore >= iy1 - 1e-4)
            return fail(err, "build_enclosure_lid_with_holes: mounting hole out of inner ceiling bounds");
        vals.insert(vals.end(), {h.cx, h.cy, h.r_bore});
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(vals, gd, cs, err)) return false;

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);
    auto r_ot = encl_make_rect(vb, x0,  y0,  x1,  y1,  z_plate_top);
    auto r_ob = encl_make_rect(vb, x0,  y0,  x1,  y1,  z_plate_bot);
    auto r_tt = encl_make_rect(vb, tx0, ty0, tx1, ty1, z_plate_bot);
    auto r_tb = encl_make_rect(vb, tx0, ty0, tx1, ty1, z_tongue_bot);
    auto r_ib = encl_make_rect(vb, ix0, iy0, ix1, iy1, z_tongue_bot);
    auto r_it = encl_make_rect(vb, ix0, iy0, ix1, iy1, z_plate_bot);

    encl_add_rect_walls(vb, gd, r_ob, r_ot, z_plate_bot, true);
    encl_add_plane(vb, gd, x0, y0, z_plate_bot, false, {encl_rect_cw(r_ob), encl_rect_ccw(r_tt)});
    encl_add_rect_walls(vb, gd, r_tb, r_tt, z_tongue_bot, true);
    encl_add_plane(vb, gd, x0, y0, z_tongue_bot, false, {encl_rect_cw(r_tb), encl_rect_ccw(r_ib)});
    encl_add_rect_walls(vb, gd, r_ib, r_it, z_tongue_bot, false);

    std::vector<std::vector<int>> top_loops = {encl_rect_ccw(r_ot)};
    std::vector<std::vector<int>> ceil_loops = {encl_rect_cw(r_it)};
    double holes_vol = 0.0;
    for (const auto &h : holes) {
        auto hc = encl_add_cyl_band(vb, gd, h.cx, h.cy, h.r_bore, z_plate_bot, z_plate_top, false);
        top_loops.push_back(hc.top_cw);
        ceil_loops.push_back(hc.bot_ccw);
        holes_vol += kPiV5d * h.r_bore * h.r_bore * (z_plate_top - z_plate_bot);
    }
    encl_add_plane(vb, gd, x0, y0, z_plate_top, true,  top_loops);
    encl_add_plane(vb, gd, x0, y0, z_plate_bot, false, ceil_loops);

    vb.sol.exact_volume = (x1 - x0) * (y1 - y0) * (z_plate_top - z_plate_bot)
                        + ((tx1 - tx0) * (ty1 - ty0) - (ix1 - ix0) * (iy1 - iy0)) * (z_plate_bot - z_tongue_bot)
                        - holes_vol;
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    if (!vb.finalize(out, err)) return false;
    out.update_bbox();
    return true;
}

/* Build a watertight drafted rectangular frustum (`z in [z_bot, z_top]`) whose 4 oblique
 * side wall surfaces are produced VERBATIM by live `leanqbe_brep_shoff_draft_plane_face`! */
inline bool produce_drafted_box_frustum(int64_t x_half_g, int64_t y_half_g,
                                        int64_t z_bot_g, int64_t z_top_g,
                                        int64_t d_num, int64_t d_den,
                                        uint64_t grid_den,
                                        StrictAnalyticSolid &out,
                                        std::array<BrepVkabSurf, 4> *out_drafted_planes,
                                        std::string &err) {
    if (x_half_g <= 0 || y_half_g <= 0 || z_top_g <= z_bot_g || d_den <= 0 || grid_den == 0ULL
        || (1000000ULL % grid_den) != 0ULL)
        return fail(err, "produce_drafted_box_frustum: invalid parameters");

    /* Construct the 4 vertical side planes on the integer grid and draft each live! */
    BrepShoffDraftSpec dr{};
    dr.part_x = 0; dr.part_y = 0; dr.part_z = z_bot_g;
    dr.pull_x = 0; dr.pull_y = 0; dr.pull_z = 1; dr.pull_s = 1ULL;
    dr.d_num = d_num; dr.d_den = d_den;

    /* Order: -Y (south), +X (east), +Y (north), -X (west) — CCW around +Z! */
    BrepVkabSurf in_walls[4]{};
    auto set_pl = [](BrepVkabSurf &s, uint32_t id, int64_t cx, int64_t cy, int64_t cz,
                     int64_t ux, int64_t uy, int64_t uz,
                     int64_t vx, int64_t vy, int64_t vz,
                     int64_t wx, int64_t wy, int64_t wz) {
        s = {};
        s.surf_id = id; s.kind = BREP_VKAB_SURF_PLANE; s.frame_scale = 1ULL;
        s.cx = cx; s.cy = cy; s.cz = cz;
        s.ux = ux; s.uy = uy; s.uz = uz;
        s.vx = vx; s.vy = vy; s.vz = vz;
        s.wx = wx; s.wy = wy; s.wz = wz;
    };
    set_pl(in_walls[0], 0u,  0,        -y_half_g, z_bot_g,  1, 0, 0,  0, 0, 1,  0, -1, 0);
    set_pl(in_walls[1], 1u,  x_half_g,  0,        z_bot_g,  0, 1, 0,  0, 0, 1,  1,  0, 0);
    set_pl(in_walls[2], 2u,  0,         y_half_g, z_bot_g, -1, 0, 0,  0, 0, 1,  0,  1, 0);
    set_pl(in_walls[3], 3u, -x_half_g,  0,        z_bot_g,  0,-1, 0,  0, 0, 1, -1,  0, 0);

    BrepVkabSurf drafted[4]{};
    for (int i = 0; i < 4; i++) {
        if (!shoff_draft_plane_face(in_walls[i], dr, drafted[i], err)) return false;
        if (out_drafted_planes) (*out_drafted_planes)[(size_t)i] = drafted[i];
    }

    const double inv_g = 1.0 / (double)grid_den;
    const double dz_mm = (double)(z_top_g - z_bot_g) * inv_g;
    const double inset_mm = dz_mm * ((double)d_num / (double)d_den);
    const double xb = (double)x_half_g * inv_g, yb = (double)y_half_g * inv_g;
    const double xt = xb - inset_mm, yt = yb - inset_mm;
    const double zb = (double)z_bot_g * inv_g, zt = (double)z_top_g * inv_g;
    if (!(xt > 1e-3) || !(yt > 1e-3))
        return fail(err, "produce_drafted_box_frustum: top face pinched/inverted by draft");

    const uint64_t cs = 1000000ULL / grid_den;
    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    double bpts[4][3] = {{-xb,-yb,zb}, { xb,-yb,zb}, { xb, yb,zb}, {-xb, yb,zb}};
    double tpts[4][3] = {{-xt,-yt,zt}, { xt,-yt,zt}, { xt, yt,zt}, {-xt, yt,zt}};
    uint32_t vb_id[4], vt_id[4];
    for (int i = 0; i < 4; i++) {
        vb_id[i] = vb.add_vert_d(bpts[i]);
        vt_id[i] = vb.add_vert_d(tpts[i]);
    }
    uint32_t eb[4], et[4], ev[4];
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) % 4;
        eb[i] = vb.add_edge_line(vb_id[i], vb_id[j]);
        et[i] = vb.add_edge_line(vt_id[i], vt_id[j]);
        ev[i] = vb.add_edge_line(vb_id[i], vt_id[i]);
    }

    /* Bottom plane (-Z) & Top plane (+Z) */
    VkabIntFrame fr_bot{{1,0,0}, {0,-1,0}, {0,0,-1}, 1ULL};
    VkabIntFrame fr_top{{1,0,0}, {0, 1,0}, {0,0, 1}, 1ULL};
    uint32_t s_bot = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_bot, 0, 0, z_bot_g);
    uint32_t s_top = vb.add_surf(BREP_VKAB_SURF_PLANE, fr_top, 0, 0, z_top_g);
    vb.add_face_loops(s_bot, 1u, 0ULL, 0ULL, {{-(int)(eb[3]+1), -(int)(eb[2]+1), -(int)(eb[1]+1), -(int)(eb[0]+1)}});
    vb.add_face_loops(s_top, 1u, 0ULL, 0ULL, {{ (int)(et[0]+1),  (int)(et[1]+1),  (int)(et[2]+1),  (int)(et[3]+1)}});

    /* 4 Oblique drafted side walls using EXACT verified `drafted[i]` surfaces! */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) % 4;
        BrepVkabSurf sd = drafted[i];
        sd.surf_id = (uint32_t)vb.sol.surfs.size();
        vb.sol.surfs.push_back(sd);
        vb.add_face_loops(sd.surf_id, 1u, 0ULL, 0ULL,
                          {{(int)(eb[i]+1), (int)(ev[j]+1), -(int)(et[i]+1), -(int)(ev[i]+1)}});
    }

    /* Exact pyramidal frustum volume: H/3 * (A_bot + A_top + sqrt(A_bot * A_top))
     * Wait: for rectangular frustum (2*xb)*(2*yb) to (2*xt)*(2*yt) with linear sides:
     * integral_0^H (2*xb - 2*k*z)(2*yb - 2*k*z) dz = (H/3)*(4*xb*yb + 4*xt*yt + 2*(xb*yt + xt*yb))! */
    const double a0 = 4.0 * xb * yb, a1 = 4.0 * xt * yt, am = 2.0 * (xb * yt + xt * yb);
    vb.sol.exact_volume = (dz_mm / 3.0) * (a0 + a1 + am);
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    if (!vb.finalize(out, err)) return false;
    out.update_bbox();
    return true;
}

/* Build a watertight drafted conical boss (`StrictAnalyticSolid`) directly from live
 * `leanqbe_brep_shoff_draft_cyl_to_cone`! */
inline bool produce_drafted_cyl_boss_cone(const BrepVkabSurf &in_cyl,
                                          const BrepShoffDraftSpec &dr,
                                          int64_t h_bot_g, int64_t h_top_g,
                                          uint64_t grid_den,
                                          StrictAnalyticSolid &out,
                                          BrepShoffDraftConeOut &out_cert,
                                          std::string &err) {
    if (grid_den == 0ULL || (1000000ULL % grid_den) != 0ULL)
        return fail(err, "produce_drafted_cyl_boss_cone: invalid grid_den");
    if (!shoff_draft_cyl_to_cone(in_cyl, dr, h_bot_g, h_top_g, out_cert, err)) return false;

    const double inv_g = 1.0 / (double)grid_den;
    const double r_bot_mm = ((double)out_cert.r_bot_num / (double)out_cert.r_den) * inv_g;
    const double r_top_mm = ((double)out_cert.r_top_num / (double)out_cert.r_den) * inv_g;
    const double z_bot_mm = (double)h_bot_g * inv_g;
    const double z_top_mm = (double)h_top_g * inv_g;

    const double inv_ps = 1.0 / (double)dr.pull_s;
    double ad[3] = {(double)dr.pull_x * inv_ps, (double)dr.pull_y * inv_ps, (double)dr.pull_z * inv_ps};
    double c_part[3] = {(double)out_cert.c_part_x * inv_g,
                        (double)out_cert.c_part_y * inv_g,
                        (double)out_cert.c_part_z * inv_g};
    double hint_u[3] = {(std::abs(ad[0]) < 0.9) ? 1.0 : 0.0, (std::abs(ad[0]) < 0.9) ? 0.0 : 1.0, 0.0};
    VkabIntFrame fr{};
    if (!make_vkab_frame_from_w(ad, hint_u, fr, err)) return false;
    double rd[3], td[3], wd[3];
    fr.unit_d(rd, td, wd);

    AnalyticLoop2D prof{};
    prof.is_circle = false; prof.is_hole = false;
    prof.segs = {
        {false, 0.0,      z_bot_mm, r_bot_mm, z_bot_mm, 0, 0, 0, true},
        {false, r_bot_mm, z_bot_mm, r_top_mm, z_top_mm, 0, 0, 0, true},
        {false, r_top_mm, z_top_mm, 0.0,      z_top_mm, 0, 0, 0, true},
        {false, 0.0,      z_top_mm, 0.0,      z_bot_mm, 0, 0, 0, true},
    };
    return produce_analytic_revolve(prof, c_part, rd, td, wd, 360.0, true, out, err);
}

/* ============================================================================
 * 3. Live `NativeBRepHelixSweep` Host Primitives (All 5 Verified Exports)
 * ============================================================================ */

inline BrepHxsFrame make_hxs_unit_frame(int64_t ox = 0, int64_t oy = 0, int64_t oz = 0) {
    return BrepHxsFrame{ox, oy, oz, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1};
}

/* Export 1: Validate helical sweep parameters & return exact clearance certificate. */
inline bool hxs_check_helix_params(const BrepHxsSpec &spec, BrepHxsCert &out_cert, std::string &err) {
    out_cert = {};
    count_x64();
    uint64_t rc = leanqbe_brep_hxs_check_helix_params(&spec, &out_cert);
    if (rc != BREP_HXS_OK)
        return fail(err, "NativeBRepHelixSweep check_helix_params rejected spec (rc="
                             + std::to_string(rc) + ")");
    return true;
}

/* Export 2: Generate all `n_quarters` exact degree-3 rational Bezier helical quarter-arcs. */
inline bool hxs_gen_helix_rail(const BrepHxsSpec &spec,
                               std::vector<BrepHxsQuarterArc> &out_arcs, std::string &err) {
    BrepHxsCert cert{};
    if (!hxs_check_helix_params(spec, cert, err)) return false;
    out_arcs.assign((size_t)spec.n_quarters, BrepHxsQuarterArc{});
    for (uint64_t q = 0ULL; q < (uint64_t)spec.n_quarters; q++) {
        count_x64();
        uint64_t rc = leanqbe_brep_hxs_gen_helix_quarter_arc(&spec, q, &out_arcs[(size_t)q]);
        if (rc != BREP_HXS_OK)
            return fail(err, "NativeBRepHelixSweep gen_helix_quarter_arc failed at q="
                                 + std::to_string(q) + " (rc=" + std::to_string(rc) + ")");
    }
    return true;
}

/* Convert a verified 4x3 degree-(3,2) `BrepHxsThreadPatch` into a `BrepFfpPatch`
 * (optionally flipping `v` orientation so `dS/du x dS/dv` points strictly outward!). */
inline bool hxs_thread_patch_to_ffp(const BrepHxsThreadPatch &hp, uint64_t patch_id,
                                    bool flip_v, BrepFfpPatch &out_fp, std::string &err) {
    out_fp = {};
    out_fp.deg_u = 3ULL;
    out_fp.deg_v = 2ULL;
    out_fp.patch_id = patch_id;
    out_fp.n_knots_u = 8ULL;
    out_fp.n_knots_v = 6ULL;
    for (uint64_t k = 0; k < 4; k++) { out_fp.knots_u[k] = 0ULL; out_fp.knots_u[k + 4] = 1ULL; }
    for (uint64_t k = 0; k < 3; k++) { out_fp.knots_v[k] = 0ULL; out_fp.knots_v[k + 3] = 1ULL; }
    for (uint64_t i = 0; i < 4; i++) {
        for (uint64_t j = 0; j < 3; j++) {
            uint64_t src_j = flip_v ? (2ULL - j) : j;
            const auto &c = hp.pts[i * 3u + src_j];
            if (c.w <= 0LL) return fail(err, "hxs_thread_patch_to_ffp: non-positive control weight");
            out_fp.ctrl[i * 4u + j] = {c.wx, c.wy, c.wz, c.w};
        }
    }
    out_fp.aabb = {hp.aabb.xmin, hp.aabb.xmax, hp.aabb.ymin, hp.aabb.ymax,
                   hp.aabb.zmin, hp.aabb.zmax, hp.aabb.scale_den, 0LL};
    return true;
}

/* Convert a verified 3x2 degree-(2,1) `BrepHxsTwistPatch` into a `BrepFfpPatch`. */
inline bool hxs_twist_patch_to_ffp(const BrepHxsTwistPatch &tp, uint64_t patch_id,
                                   bool flip_v, BrepFfpPatch &out_fp, std::string &err) {
    out_fp = {};
    out_fp.deg_u = 2ULL;
    out_fp.deg_v = 1ULL;
    out_fp.patch_id = patch_id;
    out_fp.n_knots_u = 6ULL;
    out_fp.n_knots_v = 4ULL;
    for (uint64_t k = 0; k < 3; k++) { out_fp.knots_u[k] = 0ULL; out_fp.knots_u[k + 3] = 1ULL; }
    for (uint64_t k = 0; k < 2; k++) { out_fp.knots_v[k] = 0ULL; out_fp.knots_v[k + 2] = 1ULL; }
    for (uint64_t k = 0; k < 3; k++) {
        for (uint64_t j = 0; j < 2; j++) {
            uint64_t src_j = flip_v ? (1ULL - j) : j;
            const auto &c = tp.pts[k * 2u + src_j];
            if (c.w <= 0LL) return fail(err, "hxs_twist_patch_to_ffp: non-positive control weight");
            out_fp.ctrl[k * 4u + j] = {c.wx, c.wy, c.wz, c.w};
        }
    }
    out_fp.aabb = {tp.aabb.xmin, tp.aabb.xmax, tp.aabb.ymin, tp.aabb.ymax,
                   tp.aabb.zmin, tp.aabb.zmax, tp.aabb.scale_den, 0LL};
    return true;
}

/* Exports 1 + 2 + 3 + 5: Sweep a closed multi-segment `(r, z)` profile along a verified helix,
 * certifying EVERY ribbon via live `leanqbe_brep_hxs_eval_helix_aabb_and_seams` and producing
 * a watertight `StrictFreeformSolid`! */
inline bool produce_helical_swept_solid(const BrepHxsSpec &spec,
                                        const std::vector<BrepHxsProfile> &closed_profile,
                                        double coord_scale_mm,
                                        StrictFreeformSolid &out_sol,
                                        std::vector<BrepHxsAssemblyCert> &out_certs,
                                        std::string &err) {
    if (closed_profile.size() < 2u || !std::isfinite(coord_scale_mm) || !(coord_scale_mm > 0.0))
        return fail(err, "produce_helical_swept_solid: invalid profile or scale");

    BrepHxsCert hcert{};
    if (!hxs_check_helix_params(spec, hcert, err)) return false;

    /* Also generate & verify the helical quarter-arc centerline rail via Export 2! */
    std::vector<BrepHxsQuarterArc> rail;
    if (!hxs_gen_helix_rail(spec, rail, err)) return false;
    if (rail.size() != (size_t)spec.n_quarters)
        return fail(err, "produce_helical_swept_solid: rail count mismatch");

    out_sol = {};
    out_sol.coord_scale_mm = coord_scale_mm;
    out_certs.clear();
    out_certs.reserve(closed_profile.size());
    out_sol.patches.reserve(closed_profile.size() * (size_t)spec.n_quarters);

    /* Right-handed helix (+1) with CCW (r,z) profile has dS/du x dS/dv pointing outward;
     * Left-handed helix (-1) flips u direction -> flip_v = (handedness < 0)! */
    const bool flip_v = (spec.handedness < 0LL);
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    uint64_t pid = 0ULL;

    for (size_t s = 0; s < closed_profile.size(); s++) {
        std::vector<BrepHxsThreadPatch> ribbon((size_t)spec.n_quarters);
        for (uint64_t q = 0ULL; q < (uint64_t)spec.n_quarters; q++) {
            count_x64();
            uint64_t rc = leanqbe_brep_hxs_sweep_thread_patch(&spec, q, &closed_profile[s], &ribbon[(size_t)q]);
            if (rc != BREP_HXS_OK)
                return fail(err, "NativeBRepHelixSweep sweep_thread_patch failed at seg="
                                     + std::to_string(s) + " q=" + std::to_string(q)
                                     + " (rc=" + std::to_string(rc) + ")");
        }
        BrepHxsAssemblyCert ac{};
        count_x64();
        uint64_t arc = leanqbe_brep_hxs_eval_helix_aabb_and_seams(ribbon.data(), ribbon.size(), &ac);
        if (arc != BREP_HXS_OK || ac.n_patches != (uint64_t)spec.n_quarters
            || ac.n_seams_ok != (uint64_t)spec.n_quarters - 1ULL)
            return fail(err, "NativeBRepHelixSweep eval_helix_aabb_and_seams failed at seg="
                                 + std::to_string(s) + " (rc=" + std::to_string(arc) + ")");
        out_certs.push_back(ac);

        double inv = coord_scale_mm / (double)std::max<int64_t>(1, ac.global_aabb.scale_den);
        bmin[0] = std::min(bmin[0], (double)ac.global_aabb.xmin * inv);
        bmax[0] = std::max(bmax[0], (double)ac.global_aabb.xmax * inv);
        bmin[1] = std::min(bmin[1], (double)ac.global_aabb.ymin * inv);
        bmax[1] = std::max(bmax[1], (double)ac.global_aabb.ymax * inv);
        bmin[2] = std::min(bmin[2], (double)ac.global_aabb.zmin * inv);
        bmax[2] = std::max(bmax[2], (double)ac.global_aabb.zmax * inv);

        for (size_t q = 0; q < ribbon.size(); q++) {
            BrepFfpPatch fp{};
            if (!hxs_thread_patch_to_ffp(ribbon[q], pid++, flip_v, fp, err)) return false;
            out_sol.patches.push_back(fp);
        }
    }
    for (int k = 0; k < 3; k++) { out_sol.bbox_min[k] = bmin[k]; out_sol.bbox_max[k] = bmax[k]; }
    return true;
}

/* Convenience builder: Verified helical coil compression spring using 4 smooth G1 rational
 * quadratic circular-arc cross-section segments (`BREP_HXS_PROF_QUAD_ARC`, weights 4,3,4)! */
inline bool produce_helical_coil_spring(const BrepHxsFrame &frame,
                                        int64_t coil_radius, int64_t wire_radius,
                                        int64_t pitch, int64_t n_quarters, int64_t handedness,
                                        double coord_scale_mm,
                                        StrictFreeformSolid &out_sol,
                                        std::vector<BrepHxsAssemblyCert> &out_certs,
                                        std::string &err) {
    if (wire_radius <= 0LL || wire_radius > (int64_t)BREP_HXS_COORD_BOUND
        || coil_radius <= wire_radius || coil_radius > (int64_t)BREP_HXS_COORD_BOUND
        || 2LL * wire_radius >= pitch)
        return fail(err, "produce_helical_coil_spring: wire radius collapses coil or overlaps pitch");

    BrepHxsSpec spec{};
    spec.frame = frame;
    spec.radius = coil_radius;
    spec.pitch = pitch;
    spec.n_quarters = n_quarters;
    spec.handedness = handedness;
    spec.profile_r_min = wire_radius;
    spec.profile_r_max = wire_radius;
    spec.profile_z_height = 2LL * wire_radius;

    const int64_t R = coil_radius, a = wire_radius;
    /* 4 G1-smooth 90-degree rational quadratic arcs (weights 4, 3, 4; all in {1,2,3,4,6}),
     * CCW in (r, z): M0(R+a,a) -> M1(R,2a) -> M2(R-a,a) -> M3(R,0) -> M0(R+a,a)! */
    std::vector<BrepHxsProfile> prof(4);
    prof[0] = {BREP_HXS_PROF_QUAD_ARC, 4*(R+a), 4*a,     4,  3*(R+a), 3*(2*a), 3,  4*R,     4*(2*a), 4};
    prof[1] = {BREP_HXS_PROF_QUAD_ARC, 4*R,     4*(2*a), 4,  3*(R-a), 3*(2*a), 3,  4*(R-a), 4*a,     4};
    prof[2] = {BREP_HXS_PROF_QUAD_ARC, 4*(R-a), 4*a,     4,  3*(R-a), 0,       3,  4*R,     0,       4};
    prof[3] = {BREP_HXS_PROF_QUAD_ARC, 4*R,     0,       4,  3*(R+a), 0,       3,  4*(R+a), 4*a,     4};

    return produce_helical_swept_solid(spec, prof, coord_scale_mm, out_sol, out_certs, err);
}

/* Convenience builder: Verified ISO metric helical V-thread ridge solid (4 linear flanks
 * forming a closed trapezoidal tooth profile with strict pitch clearance). */
inline bool produce_helical_vthread_solid(const BrepHxsFrame &frame,
                                          int64_t r_inner, int64_t r_outer,
                                          int64_t pitch, int64_t n_quarters, int64_t handedness,
                                          int64_t z_crest_lo, int64_t z_crest_hi, int64_t z_root_hi,
                                          bool is_internal_nut_thread,
                                          double coord_scale_mm,
                                          StrictFreeformSolid &out_sol,
                                          std::vector<BrepHxsAssemblyCert> &out_certs,
                                          std::string &err) {
    if (r_inner <= 0LL || r_outer <= r_inner || z_crest_lo <= 0LL
        || z_crest_hi <= z_crest_lo || z_root_hi <= z_crest_hi || z_root_hi >= pitch)
        return fail(err, "produce_helical_vthread_solid: invalid thread tooth dimensions");

    BrepHxsSpec spec{};
    spec.frame = frame;
    spec.radius = r_outer;
    spec.pitch = pitch;
    spec.n_quarters = n_quarters;
    spec.handedness = handedness;
    spec.profile_r_min = r_outer - r_inner;
    spec.profile_r_max = 0LL;
    spec.profile_z_height = z_root_hi;

    /* Closed CCW trapezoid in (r, z) plane split on the long base edge at `z_mid` so EVERY
     * segment's axial span is strictly < 0.75 * pitch, guaranteeing strict AABB turn-to-turn
     * separation (`z_max_48[q] < z_min_48[q+4]`) in `leanqbe_brep_hxs_eval_helix_aabb_and_seams`!
     * External bolt thread: base at r_inner [0..z_root_hi], crest at r_outer [z_crest_lo..z_crest_hi].
     * Internal nut thread:  base at r_outer [0..z_root_hi], crest at r_inner [z_crest_lo..z_crest_hi]. */
    const int64_t z_mid = z_root_hi / 2LL;
    std::vector<BrepHxsProfile> prof(5);
    if (!is_internal_nut_thread) {
        prof[0] = {BREP_HXS_PROF_LINEAR, r_inner, 0,          1, 0, 0, 1, r_outer, z_crest_lo, 1};
        prof[1] = {BREP_HXS_PROF_LINEAR, r_outer, z_crest_lo, 1, 0, 0, 1, r_outer, z_crest_hi, 1};
        prof[2] = {BREP_HXS_PROF_LINEAR, r_outer, z_crest_hi, 1, 0, 0, 1, r_inner, z_root_hi,  1};
        prof[3] = {BREP_HXS_PROF_LINEAR, r_inner, z_root_hi,  1, 0, 0, 1, r_inner, z_mid,      1};
        prof[4] = {BREP_HXS_PROF_LINEAR, r_inner, z_mid,      1, 0, 0, 1, r_inner, 0,          1};
    } else {
        prof[0] = {BREP_HXS_PROF_LINEAR, r_outer, 0,          1, 0, 0, 1, r_outer, z_mid,      1};
        prof[1] = {BREP_HXS_PROF_LINEAR, r_outer, z_mid,      1, 0, 0, 1, r_outer, z_root_hi,  1};
        prof[2] = {BREP_HXS_PROF_LINEAR, r_outer, z_root_hi,  1, 0, 0, 1, r_inner, z_crest_hi, 1};
        prof[3] = {BREP_HXS_PROF_LINEAR, r_inner, z_crest_hi, 1, 0, 0, 1, r_inner, z_crest_lo, 1};
        prof[4] = {BREP_HXS_PROF_LINEAR, r_inner, z_crest_lo, 1, 0, 0, 1, r_outer, 0,          1};
    }
    return produce_helical_swept_solid(spec, prof, coord_scale_mm, out_sol, out_certs, err);
}

/* Export 4: Twist-extrude an outer CCW 2D profile loop (and optional inner CW bore loop)
 * into a watertight `StrictFreeformSolid` via live `leanqbe_brep_hxs_twist_extrude_patch`!
 * Note: For `BrepHxsTwistPatch`, `u` runs along `+Z` (height) and `v` runs along segment `p0 -> p1`:
 *   - For a CCW outer loop, `dS/du` is `+Z` and `dS/dv` is tangent CCW (`+theta`),
 *     so `dS/du x dS/dv = +Z x +theta = -r` (INWARD!). Setting `flip_v = true` flips the
 *     surface normal to `dS/du x (-dS/dv) = +r` (OUTWARD)!
 *   - For a CW inner bore loop, `dS/dv` is `-theta`, so `dS/du x (-theta) = +r` (pointing
 *     into material = INWARD to solid!). Setting `flip_v = true` flips the normal to `-r`
 *     (into the bore = OUTWARD from solid)!
 * Thus `flip_v = true` produces strictly OUTWARD normals for BOTH outer CCW & inner CW loops! */
inline bool produce_twist_extruded_solid(const BrepHxsTwistSpec &outer_spec,
                                         const std::vector<BrepHxsSeg2> &outer_ccw_segs,
                                         const BrepHxsTwistSpec *inner_spec,
                                         const std::vector<BrepHxsSeg2> *inner_cw_segs,
                                         double coord_scale_mm,
                                         StrictFreeformSolid &out_sol,
                                         std::string &err) {
    if (outer_ccw_segs.size() < 3u || !std::isfinite(coord_scale_mm) || !(coord_scale_mm > 0.0))
        return fail(err, "produce_twist_extruded_solid: invalid outer profile or scale");

    out_sol = {};
    out_sol.coord_scale_mm = coord_scale_mm;
    const size_t total_segs = outer_ccw_segs.size() + (inner_cw_segs ? inner_cw_segs->size() : 0u);
    out_sol.patches.reserve(total_segs);

    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    uint64_t pid = 0ULL;

    auto append_loop = [&](const BrepHxsTwistSpec &sp, const std::vector<BrepHxsSeg2> &segs) -> bool {
        for (size_t i = 0; i < segs.size(); i++) {
            BrepHxsTwistPatch tp{};
            count_x64();
            uint64_t rc = leanqbe_brep_hxs_twist_extrude_patch(&sp, &segs[i], &tp);
            if (rc != BREP_HXS_OK)
                return fail(err, "NativeBRepHelixSweep twist_extrude_patch failed at seg="
                                     + std::to_string(i) + " (rc=" + std::to_string(rc) + ")");
            double inv = coord_scale_mm / (double)std::max<int64_t>(1, tp.aabb.scale_den);
            bmin[0] = std::min(bmin[0], (double)tp.aabb.xmin * inv);
            bmax[0] = std::max(bmax[0], (double)tp.aabb.xmax * inv);
            bmin[1] = std::min(bmin[1], (double)tp.aabb.ymin * inv);
            bmax[1] = std::max(bmax[1], (double)tp.aabb.ymax * inv);
            bmin[2] = std::min(bmin[2], (double)tp.aabb.zmin * inv);
            bmax[2] = std::max(bmax[2], (double)tp.aabb.zmax * inv);
            BrepFfpPatch fp{};
            if (!hxs_twist_patch_to_ffp(tp, pid++, true, fp, err)) return false;
            out_sol.patches.push_back(fp);
        }
        return true;
    };

    if (!append_loop(outer_spec, outer_ccw_segs)) return false;
    if (inner_cw_segs && !inner_cw_segs->empty()) {
        const BrepHxsTwistSpec &isp = inner_spec ? *inner_spec : outer_spec;
        if (!append_loop(isp, *inner_cw_segs)) return false;
    }
    for (int k = 0; k < 3; k++) { out_sol.bbox_min[k] = bmin[k]; out_sol.bbox_max[k] = bmax[k]; }
    return true;
}

/* Generate an integer-grid 2D involute-approximated gear tooth profile loop (`4 * n_teeth`
 * or `6 * n_teeth` segments; CCW if `ccw == true`, CW if `ccw == false` for internal ring teeth). */
inline std::vector<BrepHxsSeg2> build_helical_gear_profile_2d(int n_teeth,
                                                              double r_root_g, double r_pitch_g, double r_tip_g,
                                                              double phase_rad, bool is_internal_cw,
                                                              double tooth_thick_frac = 0.44) {
    if (n_teeth < 1) return {};
    /* 6 vertices per tooth: root_start -> flank_lo -> tip_lo -> tip_hi -> flank_hi -> root_end */
    std::vector<std::array<int64_t, 2>> pts;
    pts.reserve((size_t)(n_teeth * 6));
    const double dp = 2.0 * kPiV5d / (double)n_teeth;
    const double half_pitch_tooth = 0.5 * tooth_thick_frac * dp;
    const double half_tip = 0.56 * half_pitch_tooth;
    const double half_root = 1.24 * half_pitch_tooth;

    auto push_polar = [&](double r, double ang) {
        int64_t x = (int64_t)std::llround(r * std::cos(ang));
        int64_t y = (int64_t)std::llround(r * std::sin(ang));
        if (!pts.empty() && pts.back()[0] == x && pts.back()[1] == y) return;
        pts.push_back({x, y});
    };

    for (int k = 0; k < n_teeth; k++) {
        double c = phase_rad + (double)k * dp;
        if (!is_internal_cw) {
            /* External gear (CCW): tooth protrudes outward r_root -> r_pitch -> r_tip */
            push_polar(r_root_g,  c - half_root);
            push_polar(r_pitch_g, c - half_pitch_tooth);
            push_polar(r_tip_g,   c - half_tip);
            push_polar(r_tip_g,   c + half_tip);
            push_polar(r_pitch_g, c + half_pitch_tooth);
            push_polar(r_root_g,  c + half_root);
        } else {
            /* Internal ring gear teeth (outer r_root_g > r_pitch_g > inner r_tip_g):
             * tooth protrudes INWARD from r_root_g to r_tip_g! */
            push_polar(r_root_g,  c - half_root);
            push_polar(r_pitch_g, c - half_pitch_tooth);
            push_polar(r_tip_g,   c - half_tip);
            push_polar(r_tip_g,   c + half_tip);
            push_polar(r_pitch_g, c + half_pitch_tooth);
            push_polar(r_root_g,  c + half_root);
        }
    }
    if (pts.size() > 1 && pts.front() == pts.back()) pts.pop_back();
    if (is_internal_cw) std::reverse(pts.begin(), pts.end());

    std::vector<BrepHxsSeg2> segs;
    segs.reserve(pts.size());
    const size_t n = pts.size();
    for (size_t i = 0; i < n; i++) {
        size_t j = (i + 1u) % n;
        segs.push_back({pts[i][0], pts[i][1], pts[j][0], pts[j][1]});
    }
    return segs;
}

/* Regular polygon loop in integer grid (CCW when `ccw == true`, CW when `ccw == false`). */
inline std::vector<BrepHxsSeg2> build_regular_polygon_2d(int n_sides, double radius_g,
                                                         double phase_rad, bool ccw) {
    if (n_sides < 3) return {};
    std::vector<std::array<int64_t, 2>> pts((size_t)n_sides);
    for (int i = 0; i < n_sides; i++) {
        double a = phase_rad + (ccw ? 1.0 : -1.0) * (2.0 * kPiV5d * (double)i / (double)n_sides);
        pts[(size_t)i] = {(int64_t)std::llround(radius_g * std::cos(a)),
                          (int64_t)std::llround(radius_g * std::sin(a))};
    }
    std::vector<BrepHxsSeg2> segs((size_t)n_sides);
    for (int i = 0; i < n_sides; i++) {
        int j = (i + 1) % n_sides;
        segs[(size_t)i] = {pts[(size_t)i][0], pts[(size_t)i][1], pts[(size_t)j][0], pts[(size_t)j][1]};
    }
    return segs;
}

/* ============================================================================
 * 4. Multi-Solid Watertight NURBS Assembly STEP Exporter (w/ Holed Planar Caps)
 *    Gated Fail-Closed by Verified `leanqbe_brep_step_verify_bytes --strict`!
 * ============================================================================ */

struct NamedFreeformSolid {
    std::string         name;
    StrictFreeformSolid solid;
};

/* Export 1..N `StrictFreeformSolid`s into a single canonical ISO 10303-21 AP214/AP242
 * multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION` with:
 *   - Per-solid vertex/edge deduplication (zero cross-solid aliasing),
 *   - Exact `B_SPLINE_SURFACE_WITH_KNOTS` / `RATIONAL_B_SPLINE_SURFACE` faces,
 *   - Automatic coplanar outer+hole planar capping (`FACE_OUTER_BOUND` + `FACE_BOUND`),
 *   - Fail-closed `leanqbe_brep_step_verify_bytes --strict` certification! */
inline bool export_freeform_assembly_step_bytes(const std::vector<NamedFreeformSolid> &solids,
                                                uint64_t step_flags,
                                                std::vector<uint8_t> &out_bytes,
                                                std::string &err) {
    if (solids.empty()) return fail(err, "freeform assembly STEP export: empty solid list");

    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::fixed << std::setprecision(6);

    std::vector<uint8_t> hdr(2048);
    count_x64();
    uint64_t hlen = (step_flags & BREP_STEP_FLAG_AP242)
        ? leanqbe_brep_step_emit_header_ap242(hdr.data(), hdr.size(), 0ULL)
        : leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > hdr.size())
        return fail(err, "freeform assembly STEP header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), (std::streamsize)hlen);

    uint32_t nid = 20u;
    std::vector<uint32_t> msb_ids;
    msb_ids.reserve(solids.size());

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

    struct VKey {
        int64_t x, y, z;
        bool operator<(const VKey &o) const { return std::tie(x, y, z) < std::tie(o.x, o.y, o.z); }
    };
    struct EKey {
        uint32_t vlo, vhi;
        VKey     mid;
        bool operator<(const EKey &o) const { return std::tie(vlo, vhi, mid) < std::tie(o.vlo, o.vhi, o.mid); }
    };
    struct SharedEdge {
        uint32_t               ec_id = 0u;
        uint32_t               v0 = 0u, v1 = 0u;
        std::array<double, 3>  mid_pt = {0, 0, 0};
        int                    n_fwd = 0, n_bwd = 0;
    };

    auto eval_edge_mid = [](const std::vector<std::array<double, 4>> &cpts) -> std::array<double, 3> {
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
        return {sx, sy, sz};
    };

    for (size_t si = 0; si < solids.size(); si++) {
        const auto &sol = solids[si].solid;
        if (!sol.valid() || !std::isfinite(sol.coord_scale_mm) || !(sol.coord_scale_mm > 0.0))
            return fail(err, "freeform assembly STEP export: empty or invalid solid #" + std::to_string(si));

        std::map<VKey, uint32_t> v_map;
        std::map<uint32_t, std::array<double, 3>> v_pos;
        std::map<EKey, SharedEdge> e_map;
        std::vector<uint32_t> face_ids;
        face_ids.reserve(sol.patches.size() + 8u);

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

        auto get_oriented_edge = [&](const std::vector<std::array<double, 4>> &cpts,
                                     uint32_t v0, uint32_t v1) -> uint32_t {
            auto mp = eval_edge_mid(cpts);
            VKey mk{(int64_t)std::llround(mp[0] * 1e4), (int64_t)std::llround(mp[1] * 1e4), (int64_t)std::llround(mp[2] * 1e4)};
            EKey key{std::min(v0, v1), std::max(v0, v1), mk};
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
                double w_ref = cpts[0][3];
                for (const auto &c : cpts) if (std::abs(c[3] - w_ref) > 1e-9) { is_rat = true; break; }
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
                e_map.emplace(key, SharedEdge{ec, v0, v1, mp, 1, 0});
                fwd = true;
            }
            uint32_t oe = nid++;
            oss << "#" << oe << "=ORIENTED_EDGE('',*,*,#" << ec << "," << (fwd ? ".T." : ".F.") << ");\n";
            return oe;
        };

        for (const auto &p : sol.patches) {
            const uint64_t du = p.deg_u, dv = p.deg_v;
            if (du < 1ULL || du > 3ULL || dv < 1ULL || dv > 3ULL)
                return fail(err, "freeform assembly STEP: patch degree outside [1, 3]");
            for (uint64_t i = 0; i <= du; i++)
                for (uint64_t j = 0; j <= dv; j++)
                    if (p.ctrl[i * 4 + j].w <= 0LL)
                        return fail(err, "freeform assembly STEP: non-positive control weight");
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

        /* Trace unmatched open boundary half-edge cycles & group coplanar cycles so planar
         * end-caps with inner bore holes emit canonical (FACE_OUTER_BOUND, FACE_BOUND) faces! */
        struct UnmatchedHe {
            uint32_t from, to, ec_id;
            std::array<double, 3> mid_pt;
            bool fwd;
            bool used = false;
            SharedEdge *owner = nullptr;
        };
        std::vector<UnmatchedHe> rem;
        for (auto &kv : e_map) {
            auto &se = kv.second;
            if (se.n_fwd == 1 && se.n_bwd == 1) continue;
            if (se.n_fwd == 1 && se.n_bwd == 0)
                rem.push_back({se.v1, se.v0, se.ec_id, se.mid_pt, false, false, &se});
            else if (se.n_bwd == 1 && se.n_fwd == 0)
                rem.push_back({se.v0, se.v1, se.ec_id, se.mid_pt, true, false, &se});
            else
                return fail(err, "freeform assembly STEP: non-manifold edge use count in solid #" + std::to_string(si));
        }

        struct CapCycle {
            std::vector<size_t>                he_idxs;
            std::vector<std::array<double, 3>> poly;
            std::array<double, 3>              newell_n = {0, 0, 0};
            std::array<double, 3>              unit_n = {0, 0, 1};
            std::array<double, 3>              cent = {0, 0, 0};
            double                             area2 = 0.0;
            bool                               grouped = false;
        };
        std::vector<CapCycle> cycles;
        for (size_t i = 0; i < rem.size(); i++) {
            if (rem[i].used) continue;
            CapCycle cc{};
            size_t cur = i;
            uint32_t start_v = rem[i].from;
            bool closed = false;
            while (!rem[cur].used) {
                rem[cur].used = true;
                cc.he_idxs.push_back(cur);
                if (rem[cur].to == start_v) { closed = true; break; }
                size_t nxt = rem.size();
                for (size_t j = 0; j < rem.size(); j++) {
                    if (!rem[j].used && rem[j].from == rem[cur].to) { nxt = j; break; }
                }
                if (nxt == rem.size()) break;
                cur = nxt;
            }
            if (!closed || cc.he_idxs.size() < 2u)
                return fail(err, "freeform assembly STEP: open boundary cycle cannot close in solid #" + std::to_string(si));
            for (size_t idx : cc.he_idxs) {
                if (rem[idx].fwd) rem[idx].owner->n_fwd++;
                else              rem[idx].owner->n_bwd++;
            }
            /* Sample vertex + edge midpoint for robust Newell normal & area even on 2-arc circles! */
            cc.poly.reserve(cc.he_idxs.size() * 2u);
            for (size_t idx : cc.he_idxs) {
                cc.poly.push_back(v_pos[rem[idx].from]);
                cc.poly.push_back(rem[idx].mid_pt);
            }
            double n[3] = {0, 0, 0}, cent[3] = {0, 0, 0};
            for (size_t k = 0; k < cc.poly.size(); k++) {
                const auto &a = cc.poly[k], &b = cc.poly[(k + 1u) % cc.poly.size()];
                n[0] += (a[1] - b[1]) * (a[2] + b[2]);
                n[1] += (a[2] - b[2]) * (a[0] + b[0]);
                n[2] += (a[0] - b[0]) * (a[1] + b[1]);
                for (int c = 0; c < 3; c++) cent[c] += a[c];
            }
            for (int c = 0; c < 3; c++) cent[c] /= (double)cc.poly.size();
            double area2 = std::sqrt(n[0]*n[0] + n[1]*n[1] + n[2]*n[2]);
            double nu[3] = {0, 0, 1};
            if (!v3_norm(n, nu)) return fail(err, "freeform assembly STEP: degenerate zero-area cap cycle");
            cc.newell_n = {n[0], n[1], n[2]};
            cc.unit_n = {nu[0], nu[1], nu[2]};
            cc.cent = {cent[0], cent[1], cent[2]};
            cc.area2 = area2;
            cycles.push_back(std::move(cc));
        }

        /* Exact 2D ray-casting point-in-polygon containment test in cap plane `(uu, vv)`. */
        auto cycle_contains_pt = [](const CapCycle &outer, const std::array<double, 3> &pt) -> bool {
            double nu[3] = {outer.unit_n[0], outer.unit_n[1], outer.unit_n[2]};
            double fb[3] = {(std::abs(nu[0]) < 0.9) ? 1.0 : 0.0, (std::abs(nu[0]) < 0.9) ? 0.0 : 1.0, 0.0};
            double uo[3], uu[3], vv[3];
            v3_cross(fb, nu, uo);
            if (!v3_norm(uo, uu)) return false;
            v3_cross(nu, uu, vv);
            auto proj = [&](const std::array<double, 3> &q) -> std::array<double, 2> {
                double d[3] = {q[0] - outer.cent[0], q[1] - outer.cent[1], q[2] - outer.cent[2]};
                return {v3_dot(d, uu), v3_dot(d, vv)};
            };
            auto p2 = proj(pt);
            bool inside = false;
            const size_t n = outer.poly.size();
            for (size_t a = 0, b = n - 1u; a < n; b = a++) {
                auto pa = proj(outer.poly[a]), pb = proj(outer.poly[b]);
                if (((pa[1] > p2[1]) != (pb[1] > p2[1]))
                    && (p2[0] < (pb[0] - pa[0]) * (p2[1] - pa[1]) / (pb[1] - pa[1]) + pa[0]))
                    inside = !inside;
            }
            return inside;
        };

        /* Sort cycles by descending area so outer boundaries are always visited before inner holes! */
        std::vector<size_t> order(cycles.size());
        for (size_t i = 0; i < cycles.size(); i++) order[i] = i;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return cycles[a].area2 > cycles[b].area2;
        });

        /* Group coplanar cycles: largest-area cycle is FACE_OUTER_BOUND; any opposite-normal
         * coplanar cycle strictly inside it is an inner FACE_BOUND hole! */
        for (size_t oi = 0; oi < order.size(); oi++) {
            size_t i = order[oi];
            if (cycles[i].grouped) continue;
            std::vector<size_t> grp = {i};
            cycles[i].grouped = true;
            for (size_t oj = oi + 1u; oj < order.size(); oj++) {
                size_t j = order[oj];
                if (cycles[j].grouped) continue;
                double sgn_dot = v3_dot(cycles[i].unit_n.data(), cycles[j].unit_n.data());
                if (sgn_dot > -0.999) continue; /* Must have opposite Newell orientation! */
                double dc[3] = {cycles[j].cent[0] - cycles[i].cent[0],
                                cycles[j].cent[1] - cycles[i].cent[1],
                                cycles[j].cent[2] - cycles[i].cent[2]};
                if (std::abs(v3_dot(dc, cycles[i].unit_n.data())) > 1e-2) continue;
                if (cycles[j].poly.empty() || !cycle_contains_pt(cycles[i], cycles[j].poly[0])) continue;
                cycles[j].grouped = true;
                grp.push_back(j);
            }
            size_t outer_idx = i;

            const auto &oc = cycles[outer_idx];
            double nu[3] = {oc.unit_n[0], oc.unit_n[1], oc.unit_n[2]};
            double fb[3] = {(std::abs(nu[0]) < 0.9) ? 1.0 : 0.0, (std::abs(nu[0]) < 0.9) ? 0.0 : 1.0, 0.0};
            double uo[3], uu[3];
            v3_cross(fb, nu, uo);
            v3_norm(uo, uu);

            uint32_t ocp = emit_cp(oc.cent[0], oc.cent[1], oc.cent[2]);
            uint32_t axd = emit_dir(nu[0], nu[1], nu[2]);
            uint32_t rfd = emit_dir(uu[0], uu[1], uu[2]);
            uint32_t ax2 = nid++; oss << "#" << ax2 << "=AXIS2_PLACEMENT_3D('',#" << ocp << ",#" << axd << ",#" << rfd << ");\n";
            uint32_t pl  = nid++; oss << "#" << pl  << "=PLANE('',#" << ax2 << ");\n";

            std::vector<uint32_t> bound_ids;
            auto emit_bound = [&](size_t cidx, bool is_outer) {
                std::vector<uint32_t> oes;
                oes.reserve(cycles[cidx].he_idxs.size());
                for (size_t hidx : cycles[cidx].he_idxs) {
                    uint32_t oe = nid++;
                    oss << "#" << oe << "=ORIENTED_EDGE('',*,*,#" << rem[hidx].ec_id << ","
                        << (rem[hidx].fwd ? ".T." : ".F.") << ");\n";
                    oes.push_back(oe);
                }
                uint32_t el = nid++; oss << "#" << el << "=EDGE_LOOP('',(";
                for (size_t k = 0; k < oes.size(); k++) oss << (k ? "," : "") << "#" << oes[k];
                oss << "));\n";
                uint32_t fb_id = nid++;
                oss << "#" << fb_id << (is_outer ? "=FACE_OUTER_BOUND('',#" : "=FACE_BOUND('',#") << el << ",.T.);\n";
                bound_ids.push_back(fb_id);
            };
            emit_bound(outer_idx, true);
            for (size_t idx : grp) if (idx != outer_idx) emit_bound(idx, false);

            uint32_t af = nid++; oss << "#" << af << "=ADVANCED_FACE('',(";
            for (size_t k = 0; k < bound_ids.size(); k++) oss << (k ? "," : "") << "#" << bound_ids[k];
            oss << "),#" << pl << ",.T.);\n";
            face_ids.push_back(af);
        }

        for (const auto &kv : e_map) {
            if (kv.second.n_fwd != 1 || kv.second.n_bwd != 1)
                return fail(err, "freeform assembly STEP: solid #" + std::to_string(si) + " not watertight");
        }

        uint32_t cs_id = nid++;
        oss << "#" << cs_id << "=CLOSED_SHELL('',(";
        for (size_t i = 0; i < face_ids.size(); i++) oss << (i ? "," : "") << "#" << face_ids[i];
        oss << "));\n";
        std::string sname = solids[si].name.empty() ? ("Solid_" + std::to_string(si)) : solids[si].name;
        uint32_t msb = nid++;
        oss << "#" << msb << "=MANIFOLD_SOLID_BREP('" << sname << "',#" << cs_id << ");\n";
        msb_ids.push_back(msb);
    }

    uint32_t gsr = nid++;
    oss << "#" << gsr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17";
    for (uint32_t id : msb_ids) oss << ",#" << id;
    oss << "),#13);\n";
    uint32_t sdr = nid++;
    oss << "#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << gsr << ");\n";

    uint8_t ftr[64]{};
    count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr))
        return fail(err, "freeform assembly STEP footer emit failed");
    oss.write(reinterpret_cast<const char *>(ftr), (std::streamsize)flen);

    const std::string text = oss.str();
    out_bytes.assign(text.begin(), text.end());
    size_t scap = std::max<size_t>((size_t)sdr * 2u + 4096u, 32768u);
    for (int a = 0; a < 5; a++, scap *= 2u) {
        std::vector<BrepStepVSlot> slots(scap);
        std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{out_bytes.data(), out_bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64();
        uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc != BREP_ERR_CAPACITY)
            return fail(err, "freeform assembly StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    }
    return fail(err, "freeform assembly StepVerify slot capacity exhausted");
}

inline bool export_freeform_assembly_step_file(const std::vector<NamedFreeformSolid> &solids,
                                               const std::filesystem::path &path,
                                               uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_freeform_assembly_step_bytes(solids, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

/* Helper: build a watertight NURBS hex prism (optionally with a circular cylindrical bore
 * or coaxial cylindrical shank!) using exact rational degree-(2,1) quarter-circle cylinders
 * from `leanqbe_brep_nurbs_revolve_curve_patch` + planar hex side panels! */
inline bool build_nurbs_cyl_shell_patches(double cx_mm, double cy_mm, double z0_mm, double z1_mm,
                                          double radius_mm, bool inward_bore,
                                          double coord_scale_mm,
                                          std::vector<BrepFfpPatch> &dst_patches,
                                          std::string &err) {
    if (!std::isfinite(cx_mm) || !std::isfinite(cy_mm) || !std::isfinite(z0_mm)
        || !std::isfinite(z1_mm) || !std::isfinite(radius_mm) || !std::isfinite(coord_scale_mm)
        || !(z1_mm > z0_mm + 1e-5) || !(radius_mm > 1e-5) || !(coord_scale_mm > 0.0))
        return fail(err, "build_nurbs_cyl_shell_patches: invalid cylinder dimensions");

    const double inv_s = 1.0 / coord_scale_mm;
    int64_t cx = (int64_t)std::llround(cx_mm * inv_s);
    int64_t cy = (int64_t)std::llround(cy_mm * inv_s);
    int64_t z0 = (int64_t)std::llround(z0_mm * inv_s);
    int64_t z1 = (int64_t)std::llround(z1_mm * inv_s);
    int64_t r  = (int64_t)std::llround(radius_mm * inv_s);

    BrepVkabSurf axis_fr{};
    axis_fr.kind = BREP_VKAB_SURF_CYLINDER;
    axis_fr.frame_scale = 1ULL;
    axis_fr.cx = cx; axis_fr.cy = cy; axis_fr.cz = 0;
    axis_fr.ux = 1; axis_fr.vy = 1; axis_fr.wz = 1;
    axis_fr.r1 = r;

    /* For `revolve_curve_patch`, `u` sweeps CCW around +Z (quarter circles) and `v` runs along `prof`:
     *   - If `prof` goes `z0 -> z1` (+Z), `dS/du x dS/dv = (+theta) x (+Z) = +r` (OUTWARD!).
     *   - If `prof` goes `z1 -> z0` (-Z), `dS/du x dS/dv = (+theta) x (-Z) = -r` (INWARD bore!). */
    BrepNurbsCtrlPt prof[2] = {
        {r, inward_bore ? z1 : z0, 0, 1},
        {r, inward_bore ? z0 : z1, 0, 1}
    };
    BrepNurbsPatch quads[4]{};
    count_x64();
    if (leanqbe_brep_nurbs_revolve_curve_patch(&axis_fr, prof, 1ULL, quads) != BREP_NURBS_OK)
        return fail(err, "build_nurbs_cyl_shell_patches: revolve_curve_patch failed");

    for (int q = 0; q < 4; q++) {
        BrepFfpPatch fp{};
        fp.deg_u = quads[q].deg_u;
        fp.deg_v = quads[q].deg_v;
        fp.patch_id = (uint64_t)dst_patches.size();
        fp.n_knots_u = fp.deg_u * 2ULL + 2ULL;
        fp.n_knots_v = fp.deg_v * 2ULL + 2ULL;
        for (uint64_t k = 0; k <= fp.deg_u; k++) fp.knots_u[k] = 0ULL;
        for (uint64_t k = fp.deg_u + 1ULL; k < fp.n_knots_u; k++) fp.knots_u[k] = 1ULL;
        for (uint64_t k = 0; k <= fp.deg_v; k++) fp.knots_v[k] = 0ULL;
        for (uint64_t k = fp.deg_v + 1ULL; k < fp.n_knots_v; k++) fp.knots_v[k] = 1ULL;
        for (int i = 0; i < 16; i++) {
            fp.ctrl[i] = {quads[q].ctrl[i].wx, quads[q].ctrl[i].wy, quads[q].ctrl[i].wz, quads[q].ctrl[i].w};
        }
        dst_patches.push_back(fp);
    }
    return true;
}

} // namespace dune3d::vkstrict
