/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Track B V2 Strict Verified-Only Curved Fillet, Countersink, & Dihedral Chamfer Host
 * (`vkernel_strict_v5d_fillet_host.hpp`):
 * Drives ALL 5 newly verified `NativeBRepVKernelFillet` v2 exports LIVE:
 *   13. `leanqbe_brep_vkfillet_chamfer_dihedral_plane`
 *   14. `leanqbe_brep_vkfillet_chamfer_cyl_countersink`
 *   15. `leanqbe_brep_vkfillet_blend_dihedral_cyl`
 *   16. `leanqbe_brep_vkfillet_blend_plane_cyl_torus`
 *   17. `leanqbe_brep_vkfillet_blend_corner_sphere_general`
 * Emits first-class watertight `StrictAnalyticSolid`s so downstream Booleans, linear/polar
 * arrays, mirrors, chamfers, STEP v3 exports, and curved HLR v2 compose seamlessly!
 */
#pragma once

#include "brep_vkernel_fillet_proto.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>

namespace dune3d::vkstrict {

/* Snap a unit normal vector into a valid integer normal `n` with `||n||^2 = norm_q * s^2`
 * (`|n| <= 128`, `1 <= s <= 128`, `1 <= norm_q <= 16`) for `VKernelFillet` v2 dihedral ops! */
inline bool snap_fillet_v2_normal(const double n_in[3], int64_t n_out[3],
                                  int64_t &s_out, int64_t &nq_out, std::string &err) {
    double nu[3];
    if (!v3_norm(n_in, nu)) return fail(err, "degenerate face normal for VKernelFillet v2");

    /* Try exact small integer normals (cardinal, 45-deg, 3-4-5, etc.) first. */
    double best_err = 1e30;
    bool found = false;
    static constexpr int64_t kQList[] = {1, 2, 3, 5, 6, 10, 13, 14};
    for (int64_t q : kQList) {
        double sq = std::sqrt((double)q);
        for (int64_t s = 1; s <= 32; s++) {
            double sc = sq * (double)s;
            if (sc > 128.0) break;
            int64_t ix = (int64_t)std::llround(nu[0] * sc);
            int64_t iy = (int64_t)std::llround(nu[1] * sc);
            int64_t iz = (int64_t)std::llround(nu[2] * sc);
            if (std::max({uabs_i64(ix), uabs_i64(iy), uabs_i64(iz)}) > 128ULL) continue;
            if (ix * ix + iy * iy + iz * iz != q * s * s) continue;
            double ang = std::acos(std::clamp((nu[0]*ix + nu[1]*iy + nu[2]*iz) / sc, -1.0, 1.0));
            if (ang < best_err - 1e-12) {
                best_err = ang; n_out[0] = ix; n_out[1] = iy; n_out[2] = iz; s_out = s; nq_out = q; found = true;
                if (best_err < 1e-7) return true;
            }
        }
    }
    if (found && best_err <= 2e-2) return true;
    return fail(err, "face normal cannot be quantized within VKernelFillet v2 exact integer norm bound");
}

/* Convert a `StrictFilletShell` (produced by V1 `produce_rounded_box` / `produce_filleted_box`)
 * into a first-class watertight `StrictAnalyticSolid` so downstream Booleans, arrays, mirrors,
 * chamfers, and curved HLR v2 work directly on filleted boxes! */
inline bool promote_fillet_shell_to_analytic(const StrictFilletShell &fsh,
                                             StrictAnalyticSolid &out, std::string &err) {
    if (!fsh.valid()) return fail(err, "promote_fillet_shell_to_analytic: invalid fillet shell");
    const double inv = 1.0 / (double)fsh.scale_den;
    std::vector<double> anchors;
    for (const auto &v : fsh.verts) {
        anchors.push_back((double)v.x * inv);
        anchors.push_back((double)v.y * inv);
        anchors.push_back((double)v.z * inv);
    }
    for (const auto &s : fsh.surfs) {
        anchors.push_back((double)s.ox * inv);
        anchors.push_back((double)s.oy * inv);
        anchors.push_back((double)s.oz * inv);
        if (s.kind == BREP_VKFILLET_SURF_CYLINDER || s.kind == BREP_VKFILLET_SURF_SPHERE)
            anchors.push_back((double)s.r_maj * inv);
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(anchors, gd, cs, err)) return false;

    VkabShellBuilder vb(cs);
    vb.begin_solid();
    vb.begin_shell(0u);

    std::vector<uint32_t> vmap(fsh.verts.size());
    for (size_t i = 0; i < fsh.verts.size(); i++) {
        double vp[3] = {(double)fsh.verts[i].x * inv,
                        (double)fsh.verts[i].y * inv,
                        (double)fsh.verts[i].z * inv};
        vmap[i] = vb.add_vert_d(vp);
    }

    std::vector<uint32_t> smap(fsh.surfs.size());
    for (size_t i = 0; i < fsh.surfs.size(); i++) {
        const auto &s = fsh.surfs[i];
        double w_d[3] = {(double)s.ax, (double)s.ay, (double)s.az};
        if (s.kind == BREP_VKFILLET_SURF_SPHERE) { w_d[0] = 0; w_d[1] = 0; w_d[2] = 1; }
        double hint_u[3] = {(std::abs(w_d[0]) < 0.9 * std::max({std::abs(w_d[0]), std::abs(w_d[1]), std::abs(w_d[2]), 1.0})) ? 1.0 : 0.0,
                            (std::abs(w_d[0]) < 0.9 * std::max({std::abs(w_d[0]), std::abs(w_d[1]), std::abs(w_d[2]), 1.0})) ? 0.0 : 1.0,
                            0.0};
        VkabIntFrame fr{};
        if (!make_vkab_frame_from_w(w_d, hint_u, fr, err)) return false;
        int64_t cx = (int64_t)std::llround((double)s.ox * inv * (double)gd);
        int64_t cy = (int64_t)std::llround((double)s.oy * inv * (double)gd);
        int64_t cz = (int64_t)std::llround((double)s.oz * inv * (double)gd);
        int64_t r1 = (int64_t)std::llround((double)s.r_maj * inv * (double)gd);
        uint32_t kind = (s.kind == BREP_VKFILLET_SURF_CYLINDER) ? BREP_VKAB_SURF_CYLINDER
                      : (s.kind == BREP_VKFILLET_SURF_SPHERE)   ? BREP_VKAB_SURF_SPHERE
                                                                : BREP_VKAB_SURF_PLANE;
        smap[i] = vb.add_surf(kind, fr, cx, cy, cz, (kind == BREP_VKAB_SURF_PLANE) ? 0LL : r1, 0LL);
    }

    std::vector<int> he_se(fsh.hes.size(), 0);
    for (size_t h = 0; h < fsh.hes.size(); h++) {
        size_t tw = (size_t)fsh.hes[h].twin;
        if (h < tw) {
            const auto &he = fsh.hes[h];
            uint32_t vs = vmap[(size_t)he.v0], ve = vmap[(size_t)he.v1];
            uint32_t eid = 0u;
            if (he.flags == BREP_VKFILLET_HE_ARC) {
                const auto &s0 = fsh.surfs[(size_t)fsh.faces[(size_t)he.face].surf_id];
                const auto &s1 = fsh.surfs[(size_t)fsh.faces[(size_t)fsh.hes[tw].face].surf_id];
                double p0[3] = {(double)fsh.verts[(size_t)he.v0].x * inv,
                                (double)fsh.verts[(size_t)he.v0].y * inv,
                                (double)fsh.verts[(size_t)he.v0].z * inv};
                double p1[3] = {(double)fsh.verts[(size_t)he.v1].x * inv,
                                (double)fsh.verts[(size_t)he.v1].y * inv,
                                (double)fsh.verts[(size_t)he.v1].z * inv};
                double ctr[3], R = 0.0;
                if (s0.kind == BREP_VKFILLET_SURF_SPHERE) {
                    ctr[0] = (double)s0.ox * inv; ctr[1] = (double)s0.oy * inv; ctr[2] = (double)s0.oz * inv;
                    R = (double)s0.r_maj * inv;
                } else if (s1.kind == BREP_VKFILLET_SURF_SPHERE) {
                    ctr[0] = (double)s1.ox * inv; ctr[1] = (double)s1.oy * inv; ctr[2] = (double)s1.oz * inv;
                    R = (double)s1.r_maj * inv;
                } else {
                    const auto &csf = (s0.kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
                    double co[3] = {(double)csf.ox * inv, (double)csf.oy * inv, (double)csf.oz * inv};
                    double ca_r[3] = {(double)csf.ax, (double)csf.ay, (double)csf.az}, ca[3];
                    v3_norm(ca_r, ca);
                    double d0[3] = {p0[0] - co[0], p0[1] - co[1], p0[2] - co[2]};
                    double proj = v3_dot(d0, ca);
                    for (int k = 0; k < 3; k++) ctr[k] = co[k] + proj * ca[k];
                    R = (double)csf.r_maj * inv;
                }
                double r0[3] = {p0[0] - ctr[0], p0[1] - ctr[1], p0[2] - ctr[2]};
                double r1v[3] = {p1[0] - ctr[0], p1[1] - ctr[1], p1[2] - ctr[2]};
                double rx[3] = {1, 0, 0}, ax[3] = {0, 0, 1};
                v3_norm(r0, rx);
                v3_cross(r0, r1v, ax);
                v3_norm(ax, ax);
                BrepVkabStepFrame cfr{
                    {s6_round(ctr[0]), s6_round(ctr[1]), s6_round(ctr[2])},
                    {s6_round(ax[0]),  s6_round(ax[1]),  s6_round(ax[2])},
                    {s6_round(rx[0]),  s6_round(rx[1]),  s6_round(rx[2])}
                };
                eid = vb.add_edge_circle(vs, ve, cfr, u6_round(R));
            } else {
                eid = vb.add_edge_line(vs, ve);
            }
            he_se[h] = (int)(eid + 1u);
            he_se[tw] = -(int)(eid + 1u);
        }
    }

    for (uint64_t fi = 0; fi < fsh.cnt.n_faces; fi++) {
        const auto &fc = fsh.faces[(size_t)fi];
        std::vector<int> se;
        se.reserve((size_t)fc.n_hes);
        uint64_t cur = fc.first_he;
        for (uint64_t k = 0; k < fc.n_hes; k++, cur = fsh.hes[(size_t)cur].next)
            se.push_back(he_se[(size_t)cur]);
        vb.add_face_loops(smap[(size_t)fc.surf_id], 1u, 0ULL, 0ULL, {se});
    }

    vb.sol.exact_volume = fillet_shell_exact_volume(fsh);
    vb.sol.prim_kind = AnalyticPrimKind::COMPOSITE;
    if (!vb.finalize(out, err)) return false;
    out.update_bbox();
    return true;
}

/* ============================================================================
 * 1. Verified Circular-Hole & Outer-Boss Conical Countersink Chamfer
 *    Drives `leanqbe_brep_vkfillet_chamfer_cyl_countersink` LIVE + exact revolved
 *    conical cutter + verified `analytic_boolean_op(DIFF)`!
 * ============================================================================ */
inline bool apply_analytic_countersink_chamfer(const StrictAnalyticSolid &in_sol,
                                               uint32_t edge_id,
                                               double d_ax_mm, double d_rad_mm,
                                               StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid() || edge_id >= in_sol.edges.size())
        return fail(err, "countersink chamfer: invalid solid or edge_id");
    if (!std::isfinite(d_ax_mm) || !std::isfinite(d_rad_mm) || d_ax_mm <= 1e-6 || d_rad_mm <= 1e-6)
        return fail(err, "countersink chamfer: non-positive chamfer distances");

    const BrepVkabStepEdge &ed = in_sol.edges[edge_id];
    if (ed.curve_kind != BREP_VKAB_CURVE_CIRCLE)
        return fail(err, "countersink chamfer requires a circular edge");
    if (ed.he_pos >= in_sol.hes.size() || ed.he_neg >= in_sol.hes.size())
        return fail(err, "countersink chamfer edge missing adjacent half-edges");

    const BrepVkabFace &fa = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_pos].loop_id].face_id];
    const BrepVkabFace &fb = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_neg].loop_id].face_id];
    const BrepVkabSurf &sa = in_sol.surfs[fa.surf_id];
    const BrepVkabSurf &sb = in_sol.surfs[fb.surf_id];

    const BrepVkabFace *f_pl = nullptr, *f_cyl = nullptr;
    const BrepVkabSurf *s_pl = nullptr, *s_cyl = nullptr;
    if (sa.kind == BREP_VKAB_SURF_PLANE && sb.kind == BREP_VKAB_SURF_CYLINDER) {
        f_pl = &fa; s_pl = &sa; f_cyl = &fb; s_cyl = &sb;
    } else if (sb.kind == BREP_VKAB_SURF_PLANE && sa.kind == BREP_VKAB_SURF_CYLINDER) {
        f_pl = &fb; s_pl = &sb; f_cyl = &fa; s_cyl = &sa;
    } else {
        return fail(err, "countersink chamfer requires a Plane-Cylinder circular edge");
    }

    const double inv_g = (double)in_sol.coord_scale * 1e-6;
    const double inv_cs = 1.0 / (double)s_cyl->frame_scale;
    const double inv_ps = 1.0 / (double)s_pl->frame_scale;
    double cu[3] = {(double)s_cyl->ux * inv_cs, (double)s_cyl->uy * inv_cs, (double)s_cyl->uz * inv_cs};
    double cv[3] = {(double)s_cyl->vx * inv_cs, (double)s_cyl->vy * inv_cs, (double)s_cyl->vz * inv_cs};
    double cw[3] = {(double)s_cyl->wx * inv_cs, (double)s_cyl->wy * inv_cs, (double)s_cyl->wz * inv_cs};
    double pw[3] = {(double)s_pl->wx * inv_ps, (double)s_pl->wy * inv_ps, (double)s_pl->wz * inv_ps};
    if (f_pl->orient == 0u) { pw[0] = -pw[0]; pw[1] = -pw[1]; pw[2] = -pw[2]; }

    double dot_pw = v3_dot(pw, cw);
    if (std::abs(std::abs(dot_pw) - 1.0) > 1e-4)
        return fail(err, "countersink chamfer requires plane normal parallel to cylinder axis");
    int64_t cyl_out = (f_cyl->orient != 0u) ? 1LL : -1LL; /* +1 outer boss, -1 inner hole */

    const double c_cyl[3] = {(double)s_cyl->cx * inv_g, (double)s_cyl->cy * inv_g, (double)s_cyl->cz * inv_g};
    const double c_pl[3]  = {(double)s_pl->cx * inv_g,  (double)s_pl->cy * inv_g,  (double)s_pl->cz * inv_g};
    const double r_cyl_mm = (double)s_cyl->r1 * inv_g;

    /* Quantize onto an integer grid compatible with `BrepVkFilletFrame` (s <= 128) & coords <= 16384! */
    uint64_t gd = 1ULL, cs_q = 1000000ULL;
    if (!choose_vkab_grid_den({c_cyl[0], c_cyl[1], c_cyl[2], c_pl[0], c_pl[1], c_pl[2], r_cyl_mm, d_ax_mm, d_rad_mm},
                              gd, cs_q, err)) return false;
    (void)cs_q;
    VkabIntFrame fr_v{};
    if (!snap_vkab_frame(cu, cv, cw, fr_v, err)) return false;
    if (fr_v.s > 128ULL) return fail(err, "countersink cylinder frame scale exceeds 128");
    int64_t p_sgn = (dot_pw > 0.0) ? 1LL : -1LL;

    BrepVkFilletFrame fr{fr_v.s, fr_v.u[0], fr_v.u[1], fr_v.u[2],
                         fr_v.v[0], fr_v.v[1], fr_v.v[2], fr_v.w[0], fr_v.w[1], fr_v.w[2]};
    BrepVkFilletCountersinkIn cin{};
    cin.ccx = (int64_t)std::llround(c_cyl[0] * (double)gd);
    cin.ccy = (int64_t)std::llround(c_cyl[1] * (double)gd);
    cin.ccz = (int64_t)std::llround(c_cyl[2] * (double)gd);
    cin.r_cyl = (int64_t)std::llround(r_cyl_mm * (double)gd);
    cin.cyl_out = cyl_out;
    cin.cpx = (int64_t)std::llround(c_pl[0] * (double)gd);
    cin.cpy = (int64_t)std::llround(c_pl[1] * (double)gd);
    cin.cpz = (int64_t)std::llround(c_pl[2] * (double)gd);
    cin.wpx = p_sgn * fr.wx; cin.wpy = p_sgn * fr.wy; cin.wpz = p_sgn * fr.wz;
    cin.d_ax = std::max<int64_t>(1, (int64_t)std::llround(d_ax_mm * (double)gd));
    cin.d_rad = std::max<int64_t>(1, (int64_t)std::llround(d_rad_mm * (double)gd));
    cin.surf_id = (uint64_t)in_sol.surfs.size();

    BrepVkFilletCountersinkOut cout{};
    count_x64();
    uint64_t rc = leanqbe_brep_vkfillet_chamfer_cyl_countersink(&fr, &cin, &cout);
    if (rc != BREP_VKFILLET_OK || cout.cert_ok != 1ULL)
        return fail(err, "VKernelFillet v2 chamfer_cyl_countersink rejected geometry (rc="
                             + std::to_string(rc) + ")");

    /* Build exact revolved conical removal cutter strictly from verified `cout`! */
    const double inv_gd = 1.0 / (double)gd;
    const double o0[3] = {
        (double)cout.o0_x_num / (double)cout.o0_den * inv_gd,
        (double)cout.o0_y_num / (double)cout.o0_den * inv_gd,
        (double)cout.o0_z_num / (double)cout.o0_den * inv_gd
    };
    const double r_pl_mm = (double)cout.r_plane * inv_gd;
    const double r_cy_mm = (double)cout.r_cyl * inv_gd;
    const double dax_q = (double)cin.d_ax * inv_gd;
    /* Axis direction `ad` points OUTWARD along the plane normal `pw` (into air above the plane!). */
    double ad[3] = {pw[0], pw[1], pw[2]};
    double rd[3], td[3];
    if (dot_pw > 0.0) {
        for (int k = 0; k < 3; k++) { rd[k] = cu[k]; td[k] = cv[k]; }
    } else {
        for (int k = 0; k < 3; k++) { rd[k] = cu[k]; td[k] = -cv[k]; }
    }

    /* Slight clean 0.25*d_ax overshoot on the air side so the cutter cleanly trims the top plane
     * with ZERO coplanar grazing artifacts! */
    const double z_air = 0.25 * dax_q;
    const double z_cut = -dax_q;
    const double dr_over = z_air * (d_rad_mm / d_ax_mm);

    AnalyticLoop2D prof{};
    prof.is_circle = false; prof.is_hole = false;
    if (cyl_out < 0) {
        /* Inner hole countersink (`r_plane = r_cyl + d_rad > r_cyl`):
         * Revolved frustum from `r = 0` to `r_plane + dr_over` at `z = z_air`, sloping down to
         * `(r_cyl, z_cut)`, then inward to `(0, z_cut)` (axis segment on r=0!). */
        double r_top = r_pl_mm + dr_over;
        prof.segs = {
            {false, 0.0,     z_cut, r_cy_mm, z_cut, 0, 0, 0, true},
            {false, r_cy_mm, z_cut, r_top,   z_air, 0, 0, 0, true},
            {false, r_top,   z_air, 0.0,     z_air, 0, 0, 0, true},
            {false, 0.0,     z_air, 0.0,     z_cut, 0, 0, 0, true},
        };
    } else {
        /* Outer cylindrical boss chamfer (`r_plane = r_cyl - d_rad < r_cyl`):
         * Revolved triangular annular ring outside the bevel from `(r_plane - dr_over, z_air)`
         * to `(r_cyl + d_rad, z_air)` -> `(r_cyl + d_rad, z_cut)` -> `(r_cyl, z_cut)` -> back! */
        double r_in_top = std::max(0.05 * r_pl_mm, r_pl_mm - dr_over);
        double r_outer = r_cy_mm + std::max(d_rad_mm, 0.5);
        prof.segs = {
            {false, r_in_top, z_air, r_cy_mm, z_cut, 0, 0, 0, true},
            {false, r_cy_mm,  z_cut, r_outer, z_cut, 0, 0, 0, true},
            {false, r_outer,  z_cut, r_outer, z_air, 0, 0, 0, true},
            {false, r_outer,  z_air, r_in_top, z_air, 0, 0, 0, true},
        };
    }
    if (analytic_loop_area(prof) < 0.0) {
        std::reverse(prof.segs.begin(), prof.segs.end());
        for (auto &s : prof.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); }
    }

    StrictAnalyticSolid cutter;
    if (!produce_analytic_revolve(prof, o0, rd, td, ad, 360.0, true, cutter, err)) return false;
    return analytic_boolean_op(in_sol, cutter, BREP_VKAB_OP_DIFF, out_sol, err);
}

/* ============================================================================
 * 2. Verified Circular-Edge Toroidal Fillet (`Plane ∩ Cylinder -> Torus`)
 *    Drives `leanqbe_brep_vkfillet_blend_plane_cyl_torus` LIVE + exact revolved
 *    quarter-torus fillet ring + verified `analytic_boolean_op` (DIFF for convex
 *    exterior round, UNION for concave weld fillet)!
 * ============================================================================ */
inline bool apply_analytic_torus_fillet(const StrictAnalyticSolid &in_sol,
                                        uint32_t edge_id,
                                        double radius_mm, int64_t convex_sign,
                                        StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid() || edge_id >= in_sol.edges.size() || !std::isfinite(radius_mm) || radius_mm <= 1e-6)
        return fail(err, "torus fillet: invalid solid, edge_id, or radius");
    if (convex_sign != 1LL && convex_sign != -1LL)
        return fail(err, "torus fillet: convex_sign must be +1 or -1");

    const BrepVkabStepEdge &ed = in_sol.edges[edge_id];
    if (ed.curve_kind != BREP_VKAB_CURVE_CIRCLE)
        return fail(err, "torus fillet requires a circular Plane-Cylinder edge");
    if (ed.he_pos >= in_sol.hes.size() || ed.he_neg >= in_sol.hes.size())
        return fail(err, "torus fillet edge missing adjacent faces");

    const BrepVkabFace &fa = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_pos].loop_id].face_id];
    const BrepVkabFace &fb = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_neg].loop_id].face_id];
    const BrepVkabSurf &sa = in_sol.surfs[fa.surf_id];
    const BrepVkabSurf &sb = in_sol.surfs[fb.surf_id];

    const BrepVkabFace *f_pl = nullptr, *f_cyl = nullptr;
    const BrepVkabSurf *s_pl = nullptr, *s_cyl = nullptr;
    if (sa.kind == BREP_VKAB_SURF_PLANE && sb.kind == BREP_VKAB_SURF_CYLINDER) {
        f_pl = &fa; s_pl = &sa; f_cyl = &fb; s_cyl = &sb;
    } else if (sb.kind == BREP_VKAB_SURF_PLANE && sa.kind == BREP_VKAB_SURF_CYLINDER) {
        f_pl = &fb; s_pl = &sb; f_cyl = &fa; s_cyl = &sa;
    } else {
        return fail(err, "torus fillet requires a Plane-Cylinder circular edge");
    }

    const double inv_g = (double)in_sol.coord_scale * 1e-6;
    const double inv_cs = 1.0 / (double)s_cyl->frame_scale;
    const double inv_ps = 1.0 / (double)s_pl->frame_scale;
    double cu[3] = {(double)s_cyl->ux * inv_cs, (double)s_cyl->uy * inv_cs, (double)s_cyl->uz * inv_cs};
    double cv[3] = {(double)s_cyl->vx * inv_cs, (double)s_cyl->vy * inv_cs, (double)s_cyl->vz * inv_cs};
    double cw[3] = {(double)s_cyl->wx * inv_cs, (double)s_cyl->wy * inv_cs, (double)s_cyl->wz * inv_cs};
    double pw[3] = {(double)s_pl->wx * inv_ps, (double)s_pl->wy * inv_ps, (double)s_pl->wz * inv_ps};
    if (f_pl->orient == 0u) { pw[0] = -pw[0]; pw[1] = -pw[1]; pw[2] = -pw[2]; }

    double dot_pw = v3_dot(pw, cw);
    if (std::abs(std::abs(dot_pw) - 1.0) > 1e-4)
        return fail(err, "torus fillet requires plane normal parallel to cylinder axis");
    int64_t cyl_out = (f_cyl->orient != 0u) ? 1LL : -1LL;

    const double c_cyl[3] = {(double)s_cyl->cx * inv_g, (double)s_cyl->cy * inv_g, (double)s_cyl->cz * inv_g};
    const double c_pl[3]  = {(double)s_pl->cx * inv_g,  (double)s_pl->cy * inv_g,  (double)s_pl->cz * inv_g};
    const double r_cyl_mm = (double)s_cyl->r1 * inv_g;

    uint64_t gd = 1ULL, cs_q = 1000000ULL;
    if (!choose_vkab_grid_den({c_cyl[0], c_cyl[1], c_cyl[2], c_pl[0], c_pl[1], c_pl[2], r_cyl_mm, radius_mm},
                              gd, cs_q, err)) return false;
    (void)cs_q;
    VkabIntFrame fr_v{};
    if (!snap_vkab_frame(cu, cv, cw, fr_v, err)) return false;
    if (fr_v.s > 128ULL) return fail(err, "torus fillet cylinder frame scale exceeds 128");
    int64_t p_sgn = (dot_pw > 0.0) ? 1LL : -1LL;

    BrepVkFilletFrame fr{fr_v.s, fr_v.u[0], fr_v.u[1], fr_v.u[2],
                         fr_v.v[0], fr_v.v[1], fr_v.v[2], fr_v.w[0], fr_v.w[1], fr_v.w[2]};
    BrepVkFilletPlaneCylTorusIn tin{};
    tin.ccx = (int64_t)std::llround(c_cyl[0] * (double)gd);
    tin.ccy = (int64_t)std::llround(c_cyl[1] * (double)gd);
    tin.ccz = (int64_t)std::llround(c_cyl[2] * (double)gd);
    tin.r_cyl = (int64_t)std::llround(r_cyl_mm * (double)gd);
    tin.cyl_out = cyl_out;
    tin.cpx = (int64_t)std::llround(c_pl[0] * (double)gd);
    tin.cpy = (int64_t)std::llround(c_pl[1] * (double)gd);
    tin.cpz = (int64_t)std::llround(c_pl[2] * (double)gd);
    tin.wpx = p_sgn * fr.wx; tin.wpy = p_sgn * fr.wy; tin.wpz = p_sgn * fr.wz;
    tin.radius = std::max<int64_t>(1, (int64_t)std::llround(radius_mm * (double)gd));
    tin.convex = convex_sign;

    BrepVkFilletPlaneCylTorusOut tout{};
    count_x64();
    uint64_t rc = leanqbe_brep_vkfillet_blend_plane_cyl_torus(&fr, &tin, &tout);
    if (rc != BREP_VKFILLET_OK || tout.non_spindle != 1ULL || tout.cert_ok != 1ULL)
        return fail(err, "VKernelFillet v2 blend_plane_cyl_torus rejected geometry (rc="
                             + std::to_string(rc) + ")");

    /* Build exact revolved toroidal fillet ring strictly from verified `tout`! */
    const double inv_gd = 1.0 / (double)gd;
    const double o0[3] = {
        (double)tout.o0_x_num / (double)tout.ctor_den * inv_gd,
        (double)tout.o0_y_num / (double)tout.ctor_den * inv_gd,
        (double)tout.o0_z_num / (double)tout.ctor_den * inv_gd
    };
    const double r_maj = (double)tout.r_maj * inv_gd;
    const double r_min = (double)tout.r_min * inv_gd;
    const double r_c   = (double)tout.r_cyl * inv_gd;
    double ad[3] = {pw[0], pw[1], pw[2]};
    double rd[3], td[3];
    if (dot_pw > 0.0) {
        for (int k = 0; k < 3; k++) { rd[k] = cu[k]; td[k] = cv[k]; }
    } else {
        for (int k = 0; k < 3; k++) { rd[k] = cu[k]; td[k] = -cv[k]; }
    }

    /* Meridian cross-section in (r, z) with z=0 on the plane and +z pointing into air (`pw`).
     * Convex (+1): remove material around the edge -> cutter is the curved corner wedge
     *              between the quarter-circle of radius `r_min` centered at `(r_maj, -r_min)`
     *              and the corner `(r_c, 0)` (extended slightly into air so clean DIFF!).
     * Concave (-1): add weld fillet collar -> solid is the curved corner fillet between
     *               the quarter-circle centered at `(r_maj, +r_min)` and the corner `(r_c, 0)`! */
    AnalyticLoop2D prof{};
    prof.is_circle = false; prof.is_hole = false;
    if (convex_sign > 0) {
        if (cyl_out > 0) {
            /* Outer boss convex round (`r_maj = r_c - r_min`): arc from `(r_maj, 0)` to `(r_c, -r_min)` */
            double r_ext = r_c + 0.5 * r_min, z_ext = 0.25 * r_min;
            prof.segs = {
                {true,  r_maj, 0.0,    r_c,   -r_min, r_maj, -r_min, r_min, false},
                {false, r_c,   -r_min, r_ext, -r_min, 0, 0, 0, true},
                {false, r_ext, -r_min, r_ext,  z_ext, 0, 0, 0, true},
                {false, r_ext,  z_ext, r_maj,  z_ext, 0, 0, 0, true},
                {false, r_maj,  z_ext, r_maj,  0.0,   0, 0, 0, true},
            };
        } else {
            /* Inner hole convex rim round (`r_maj = r_c + r_min`): arc from `(r_c, -r_min)` to `(r_maj, 0)` */
            double r_in = std::max(0.0, r_c - 0.5 * r_min), z_ext = 0.25 * r_min;
            prof.segs = {
                {true,  r_c,  -r_min, r_maj, 0.0,    r_maj, -r_min, r_min, false},
                {false, r_maj, 0.0,   r_maj, z_ext,  0, 0, 0, true},
                {false, r_maj, z_ext, r_in,  z_ext,  0, 0, 0, true},
                {false, r_in,  z_ext, r_in,  -r_min, 0, 0, 0, true},
                {false, r_in,  -r_min, r_c,  -r_min, 0, 0, 0, true},
            };
        }
    } else {
        /* Concave weld fillet (`+z` above plane): center `(r_maj, +r_min)`! */
        if (cyl_out > 0) {
            /* Boss rising from plane (`r_maj = r_c + r_min`): weld collar in `r in [r_c, r_maj], z in [0, r_min]` */
            prof.segs = {
                {false, r_c,   0.0,   r_maj, 0.0,   0, 0, 0, true},
                {true,  r_maj, 0.0,   r_c,   r_min, r_maj, r_min, r_min, false},
                {false, r_c,   r_min, r_c,   0.0,   0, 0, 0, true},
            };
        } else {
            /* Hole bottom concave fillet (`r_maj = r_c - r_min`): weld collar in `r in [r_maj, r_c], z in [0, r_min]` */
            prof.segs = {
                {false, r_maj, 0.0,   r_c,   0.0,   0, 0, 0, true},
                {false, r_c,   0.0,   r_c,   r_min, 0, 0, 0, true},
                {true,  r_c,   r_min, r_maj, 0.0,   r_maj, r_min, r_min, false},
            };
        }
    }
    if (analytic_loop_area(prof) < 0.0) {
        std::reverse(prof.segs.begin(), prof.segs.end());
        for (auto &s : prof.segs) {
            std::swap(s.x0, s.x1); std::swap(s.y0, s.y1);
            if (s.is_arc) s.ccw = !s.ccw;
        }
    }

    StrictAnalyticSolid tool;
    if (!produce_analytic_revolve(prof, o0, rd, td, ad, 360.0, true, tool, err)) return false;
    return analytic_boolean_op(in_sol, tool,
                               (convex_sign > 0) ? BREP_VKAB_OP_DIFF : BREP_VKAB_OP_UNION,
                               out_sol, err);
}

/* ============================================================================
 * 3. Verified General Dihedral Planar Chamfer & Cylindrical Rolling-Ball Fillet
 *    Drives `leanqbe_brep_vkfillet_chamfer_dihedral_plane` &
 *    `leanqbe_brep_vkfillet_blend_dihedral_cyl` LIVE on ANY linear Plane-Plane edge
 *    of a `StrictAnalyticSolid`!
 * ============================================================================ */
inline bool apply_analytic_dihedral_op(const StrictAnalyticSolid &in_sol,
                                       uint32_t edge_id, bool is_fillet,
                                       double d1_mm, double d2_mm,
                                       StrictAnalyticSolid &out_sol, std::string &err) {
    if (!in_sol.valid() || edge_id >= in_sol.edges.size())
        return fail(err, "dihedral op: invalid solid or edge_id");
    if (!std::isfinite(d1_mm) || !std::isfinite(d2_mm) || d1_mm <= 1e-6 || d2_mm <= 1e-6)
        return fail(err, "dihedral op: non-positive radius/distance");

    const BrepVkabStepEdge &ed = in_sol.edges[edge_id];
    if (ed.curve_kind != BREP_VKAB_CURVE_LINE)
        return fail(err, "dihedral plane-plane op requires a straight line edge");
    if (ed.he_pos >= in_sol.hes.size() || ed.he_neg >= in_sol.hes.size())
        return fail(err, "dihedral op edge missing adjacent half-edges");

    const BrepVkabFace &f1 = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_pos].loop_id].face_id];
    const BrepVkabFace &f2 = in_sol.faces[in_sol.loops[in_sol.hes[ed.he_neg].loop_id].face_id];
    const BrepVkabSurf &s1 = in_sol.surfs[f1.surf_id];
    const BrepVkabSurf &s2 = in_sol.surfs[f2.surf_id];
    if (s1.kind != BREP_VKAB_SURF_PLANE || s2.kind != BREP_VKAB_SURF_PLANE)
        return fail(err, "dihedral plane-plane op requires two planar adjacent faces");

    double n1[3] = {(double)s1.wx / (double)s1.frame_scale,
                    (double)s1.wy / (double)s1.frame_scale,
                    (double)s1.wz / (double)s1.frame_scale};
    double n2[3] = {(double)s2.wx / (double)s2.frame_scale,
                    (double)s2.wy / (double)s2.frame_scale,
                    (double)s2.wz / (double)s2.frame_scale};
    if (f1.orient == 0u) { n1[0] = -n1[0]; n1[1] = -n1[1]; n1[2] = -n1[2]; }
    if (f2.orient == 0u) { n2[0] = -n2[0]; n2[1] = -n2[1]; n2[2] = -n2[2]; }

    const double p0[3] = {(double)in_sol.verts[ed.v_start].pt.x_s * 1e-6,
                          (double)in_sol.verts[ed.v_start].pt.y_s * 1e-6,
                          (double)in_sol.verts[ed.v_start].pt.z_s * 1e-6};
    const double p1[3] = {(double)in_sol.verts[ed.v_end].pt.x_s * 1e-6,
                          (double)in_sol.verts[ed.v_end].pt.y_s * 1e-6,
                          (double)in_sol.verts[ed.v_end].pt.z_s * 1e-6};
    double edir[3] = {p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]};
    double elen = std::sqrt(v3_dot(edir, edir));
    if (elen < 1e-6) return fail(err, "dihedral op: zero-length edge");
    double ax[3] = {edir[0] / elen, edir[1] / elen, edir[2] / elen};

    /* Certify normals & geometry via live `VKernelFillet` v2! */
    int64_t in1[3], in2[3], is1 = 1, is2 = 1, nq1 = 1, nq2 = 1;
    if (!snap_fillet_v2_normal(n1, in1, is1, nq1, err)
        || !snap_fillet_v2_normal(n2, in2, is2, nq2, err)) return false;
    if (nq1 != nq2)
        return fail(err, "dihedral op: face normals have distinct norm_q");

    uint64_t gd = 1ULL, cs_q = 1000000ULL;
    if (!choose_vkab_grid_den({p0[0], p0[1], p0[2], p1[0], p1[1], p1[2], d1_mm, d2_mm}, gd, cs_q, err))
        return false;
    (void)cs_q;
    const double inv_gd = 1.0 / (double)gd;

    /* Determine convex (+1) vs concave (-1) dihedral edge by checking cross(n1, n2) vs edge direction! */
    double cr12[3]; v3_cross(n1, n2, cr12);
    double cr_len = std::sqrt(v3_dot(cr12, cr12));
    if (cr_len < 1e-6) return fail(err, "dihedral op: coplanar faces");
    /* Tangent into f1 from edge is t1 = cross(n1, e_he_pos); if dot(t1, n2) < 0 then edge is convex! */
    double t1[3]; v3_cross(n1, ax, t1);
    int64_t convex = (v3_dot(t1, n2) < 0.0) ? 1LL : -1LL;

    /* Orthonormal 2D cross-section frame `(eu, ev, ew=ax)` perpendicular to edge line! */
    double bis_r[3] = {n1[0] + n2[0], n1[1] + n2[1], n1[2] + n2[2]};
    double eu[3], ev[3];
    if (!v3_norm(bis_r, eu)) return fail(err, "dihedral op: anti-parallel normals");
    double dot_ea = v3_dot(eu, ax);
    for (int k = 0; k < 3; k++) eu[k] -= dot_ea * ax[k];
    v3_norm(eu, eu);
    v3_cross(ax, eu, ev);

    double q1[3], q2[3], c0[3];
    if (!is_fillet) {
        BrepVkFilletDihedralChamferIn inp{};
        inp.p0x = (int64_t)std::llround(p0[0] * (double)gd);
        inp.p0y = (int64_t)std::llround(p0[1] * (double)gd);
        inp.p0z = (int64_t)std::llround(p0[2] * (double)gd);
        inp.n1x = in1[0]; inp.n1y = in1[1]; inp.n1z = in1[2]; inp.s1 = is1;
        inp.n2x = in2[0]; inp.n2y = in2[1]; inp.n2z = in2[2]; inp.s2 = is2;
        inp.norm_q = nq1;
        inp.d1_num = std::max<int64_t>(1, (int64_t)std::llround(d1_mm * (double)gd));
        inp.d2_num = std::max<int64_t>(1, (int64_t)std::llround(d2_mm * (double)gd));
        inp.den = 1LL;
        inp.convex = convex;
        BrepVkFilletDihedralChamferOut out{};
        count_x64();
        uint64_t rc = leanqbe_brep_vkfillet_chamfer_dihedral_plane(&inp, &out);
        if (rc != BREP_VKFILLET_OK || out.cert_ok != 1ULL)
            return fail(err, "VKernelFillet v2 chamfer_dihedral_plane failed (rc=" + std::to_string(rc) + ")");
        q1[0] = (double)out.q1x / (double)out.q_den * inv_gd;
        q1[1] = (double)out.q1y / (double)out.q_den * inv_gd;
        q1[2] = (double)out.q1z / (double)out.q_den * inv_gd;
        q2[0] = (double)out.q2x / (double)out.q_den * inv_gd;
        q2[1] = (double)out.q2y / (double)out.q_den * inv_gd;
        q2[2] = (double)out.q2z / (double)out.q_den * inv_gd;
        /* Extrude triangular chamfer prism cleanly past both edge endpoints! */
        double ext_o[3] = {p0[0] + convex * 0.25 * d1_mm * eu[0],
                           p0[1] + convex * 0.25 * d1_mm * eu[1],
                           p0[2] + convex * 0.25 * d1_mm * eu[2]};
        auto to_uv = [&](const double p[3]) -> std::pair<double, double> {
            double d[3] = {p[0] - p0[0], p[1] - p0[1], p[2] - p0[2]};
            return {v3_dot(d, eu), v3_dot(d, ev)};
        };
        auto u1 = to_uv(q1), u2 = to_uv(q2), uo = to_uv(ext_o);
        AnalyticLoop2D tri{};
        tri.is_circle = false; tri.is_hole = false;
        tri.segs = {
            {false, u1.first, u1.second, u2.first, u2.second, 0, 0, 0, true},
            {false, u2.first, u2.second, uo.first, uo.second, 0, 0, 0, true},
            {false, uo.first, uo.second, u1.first, u1.second, 0, 0, 0, true},
        };
        if (analytic_loop_area(tri) < 0.0) {
            std::reverse(tri.segs.begin(), tri.segs.end());
            for (auto &s : tri.segs) { std::swap(s.x0, s.x1); std::swap(s.y0, s.y1); }
        }
        double pad = std::min(0.25 * elen, 0.5 * std::min(d1_mm, d2_mm));
        StrictAnalyticSolid tool;
        if (!produce_analytic_extrude({tri}, p0, eu, ev, ax, -pad, elen + pad, tool, err)) return false;
        return analytic_boolean_op(in_sol, tool,
                                   (convex > 0) ? BREP_VKAB_OP_DIFF : BREP_VKAB_OP_UNION,
                                   out_sol, err);
    } else {
        BrepVkFilletDihedralCylIn inp{};
        inp.p0x = (int64_t)std::llround(p0[0] * (double)gd);
        inp.p0y = (int64_t)std::llround(p0[1] * (double)gd);
        inp.p0z = (int64_t)std::llround(p0[2] * (double)gd);
        inp.n1x = in1[0]; inp.n1y = in1[1]; inp.n1z = in1[2]; inp.s1 = is1;
        inp.n2x = in2[0]; inp.n2y = in2[1]; inp.n2z = in2[2]; inp.s2 = is2;
        inp.norm_q = nq1;
        inp.radius = std::max<int64_t>(1, (int64_t)std::llround(d1_mm * (double)gd));
        inp.convex = convex;
        BrepVkFilletDihedralCylOut out{};
        count_x64();
        uint64_t rc = leanqbe_brep_vkfillet_blend_dihedral_cyl(&inp, &out);
        if (rc != BREP_VKFILLET_OK || out.cert_ok != 1ULL)
            return fail(err, "VKernelFillet v2 blend_dihedral_cyl failed (rc=" + std::to_string(rc) + ")");
        c0[0] = (double)out.c0x / (double)out.denom * inv_gd;
        c0[1] = (double)out.c0y / (double)out.denom * inv_gd;
        c0[2] = (double)out.c0z / (double)out.denom * inv_gd;
        q1[0] = (double)out.l1x / (double)out.l1_denom * inv_gd;
        q1[1] = (double)out.l1y / (double)out.l1_denom * inv_gd;
        q1[2] = (double)out.l1z / (double)out.l1_denom * inv_gd;
        q2[0] = (double)out.l2x / (double)out.l2_denom * inv_gd;
        q2[1] = (double)out.l2y / (double)out.l2_denom * inv_gd;
        q2[2] = (double)out.l2z / (double)out.l2_denom * inv_gd;
        double r_q = (double)inp.radius * inv_gd;

        auto to_uv = [&](const double p[3]) -> std::pair<double, double> {
            double d[3] = {p[0] - p0[0], p[1] - p0[1], p[2] - p0[2]};
            return {v3_dot(d, eu), v3_dot(d, ev)};
        };
        auto u1 = to_uv(q1), u2 = to_uv(q2), uc = to_uv(c0);
        double ext_o[3] = {p0[0] + convex * 0.25 * r_q * eu[0],
                           p0[1] + convex * 0.25 * r_q * eu[1],
                           p0[2] + convex * 0.25 * r_q * eu[2]};
        auto uo = to_uv(ext_o);
        /* Choose short-arc direction from u1 -> u2 centered at uc. */
        double a1 = std::atan2(u1.second - uc.second, u1.first - uc.first);
        double a2 = std::atan2(u2.second - uc.second, u2.first - uc.first);
        double da = a2 - a1;
        while (da <= -kPiV5d) da += 2.0 * kPiV5d;
        while (da >   kPiV5d) da -= 2.0 * kPiV5d;
        bool arc_ccw = (da > 0.0);

        AnalyticLoop2D wedge{};
        wedge.is_circle = false; wedge.is_hole = false;
        wedge.segs = {
            {true,  u1.first, u1.second, u2.first, u2.second, uc.first, uc.second, r_q, arc_ccw},
            {false, u2.first, u2.second, uo.first, uo.second, 0, 0, 0, true},
            {false, uo.first, uo.second, u1.first, u1.second, 0, 0, 0, true},
        };
        if (analytic_loop_area(wedge) < 0.0) {
            std::reverse(wedge.segs.begin(), wedge.segs.end());
            for (auto &s : wedge.segs) {
                std::swap(s.x0, s.x1); std::swap(s.y0, s.y1);
                if (s.is_arc) s.ccw = !s.ccw;
            }
        }
        double pad = std::min(0.25 * elen, 0.5 * r_q);
        StrictAnalyticSolid tool;
        if (!produce_analytic_extrude({wedge}, p0, eu, ev, ax, -pad, elen + pad, tool, err)) return false;
        return analytic_boolean_op(in_sol, tool,
                                   (convex > 0) ? BREP_VKAB_OP_DIFF : BREP_VKAB_OP_UNION,
                                   out_sol, err);
    }
}

/* ============================================================================
 * 4. Verified 3-Plane Spherical Corner Blend Certifier
 *    Drives `leanqbe_brep_vkfillet_blend_corner_sphere_general` LIVE!
 * ============================================================================ */
inline bool certify_corner_sphere_v2(const double p0[3], const double n1[3], const double n2[3],
                                     const double n3[3], double radius_mm, int64_t convex,
                                     double out_center[3], std::string &err) {
    int64_t in1[3], in2[3], in3[3], s1 = 1, s2 = 1, s3 = 1, q1 = 1, q2 = 1, q3 = 1;
    if (!snap_fillet_v2_normal(n1, in1, s1, q1, err)
        || !snap_fillet_v2_normal(n2, in2, s2, q2, err)
        || !snap_fillet_v2_normal(n3, in3, s3, q3, err)) return false;
    if (q1 != q2 || q1 != q3) return fail(err, "corner sphere: distinct norm_q across 3 planes");
    uint64_t gd = 1ULL, cs_q = 1000000ULL;
    if (!choose_vkab_grid_den({p0[0], p0[1], p0[2], radius_mm}, gd, cs_q, err)) return false;
    (void)cs_q;
    BrepVkFilletCornerSphereIn inp{};
    inp.p0x = (int64_t)std::llround(p0[0] * (double)gd);
    inp.p0y = (int64_t)std::llround(p0[1] * (double)gd);
    inp.p0z = (int64_t)std::llround(p0[2] * (double)gd);
    inp.n1x = in1[0]; inp.n1y = in1[1]; inp.n1z = in1[2]; inp.s1 = s1;
    inp.n2x = in2[0]; inp.n2y = in2[1]; inp.n2z = in2[2]; inp.s2 = s2;
    inp.n3x = in3[0]; inp.n3y = in3[1]; inp.n3z = in3[2]; inp.s3 = s3;
    inp.norm_q = q1;
    inp.radius = std::max<int64_t>(1, (int64_t)std::llround(radius_mm * (double)gd));
    inp.convex = convex;
    BrepVkFilletCornerSphereOut out{};
    count_x64();
    uint64_t rc = leanqbe_brep_vkfillet_blend_corner_sphere_general(&inp, &out);
    if (rc != BREP_VKFILLET_OK || out.cert_ok != 1ULL)
        return fail(err, "VKernelFillet v2 blend_corner_sphere_general failed (rc=" + std::to_string(rc) + ")");
    const double inv = 1.0 / ((double)out.denom * (double)gd);
    out_center[0] = (double)out.cx * inv;
    out_center[1] = (double)out.cy * inv;
    out_center[2] = (double)out.cz * inv;
    return true;
}

} // namespace dune3d::vkstrict
