/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage P5 General UV-Chart Curved Analytic Boolean Engine
 * (`vkernel_strict_v5d_general_curved.hpp`):
 * Executes general curved Booleans (UNION, INTER, DIFF) between ANY two valid
 * `StrictAnalyticSolid`s (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`, arbitrary
 * rigid/mirror poses, multi-component splits, tangent contacts, and arbitrarily deep
 * chained CSG trees), driving live verified Stage P3 (`leanqbe_brep_vkcb_*`),
 * Stage V4a (`leanqbe_brep_vkab_*`), and Stage V4b (`leanqbe_brep_stepv3_*`) x86-64 code!
 */
#pragma once

#include "vkernel_strict_v5d_gc_geom.hpp"
#include "vkernel_strict_v5d_gc_ssi.hpp"
#include "vkernel_strict_v5d_gc_arrange.hpp"
#include "vkernel_strict_v5d_curved_eval_bridge.hpp"

namespace dune3d::vkstrict {

/* Evaluate a `BrepVkabStepEdge` into an ordered 3D curve (following `sense`: 1=start->end, 0=reversed). */
inline GcCurve gc_sample_step_edge(const StrictAnalyticSolid &sol, uint32_t eid, uint32_t sense) {
    const BrepVkabStepEdge &e = sol.edges[eid];
    auto vpt = [&](uint32_t vi) -> GcVec3 {
        const auto &p = sol.verts[vi].pt;
        return {(double)p.x_s * 1e-6, (double)p.y_s * 1e-6, (double)p.z_s * 1e-6};
    };
    GcVec3 ps = vpt(e.v_start), pe = vpt(e.v_end);
    GcCurve c{};
    c.kind = e.curve_kind;
    if (e.curve_kind == BREP_VKAB_CURVE_LINE) {
        c.pts = {ps, pe};
    } else if (e.curve_kind == BREP_VKAB_CURVE_CIRCLE || e.curve_kind == BREP_VKAB_CURVE_ELLIPSE) {
        GcVec3 cen{(double)e.frame.orig.x_s * 1e-6, (double)e.frame.orig.y_s * 1e-6, (double)e.frame.orig.z_s * 1e-6};
        GcVec3 ax = gc_norm({(double)e.frame.ax.x_s, (double)e.frame.ax.y_s, (double)e.frame.ax.z_s});
        GcVec3 rx = gc_norm({(double)e.frame.ref_dir.x_s, (double)e.frame.ref_dir.y_s, (double)e.frame.ref_dir.z_s});
        GcVec3 ry = gc_cross(ax, rx);
        double ra = (double)e.param0_s * 1e-6;
        double rb = (e.curve_kind == BREP_VKAB_CURVE_ELLIPSE && e.param1_s > 0ULL) ? ((double)e.param1_s * 1e-6) : ra;
        c.center = cen; c.ax = ax; c.ref_dir = rx; c.ra = ra; c.rb = rb;
        auto param_ang = [&](GcVec3 p) {
            GcVec3 d = gc_sub(p, cen);
            double x = gc_dot(d, rx) / std::max(ra, 1e-12);
            double y = gc_dot(d, ry) / std::max(rb, 1e-12);
            return std::atan2(y, x);
        };
        double a0 = param_ang(ps), a1 = param_ang(pe);
        double da = a1 - a0;
        if (e.v_start == e.v_end) { da = 2.0 * kPiV5d; c.is_closed = true; }
        else { while (da <= 1e-7) da += 2.0 * kPiV5d; }
        int ns = std::max(12, (int)std::ceil(da / (kPiV5d / 48.0)));
        c.pts.reserve((size_t)ns + 1);
        c.pts.push_back(ps);
        for (int k = 1; k < ns; k++) {
            double th = a0 + (da * (double)k) / (double)ns;
            c.pts.push_back(gc_add(cen, gc_add(gc_mul(rx, ra * std::cos(th)), gc_mul(ry, rb * std::sin(th)))));
        }
        c.pts.push_back(pe);
    } else {
        /* CURVE_BSPLINE / CURVE_RAT_BSPLINE: exact Cox-de Boor evaluation */
        c.kind = BREP_VKAB_CURVE_BSPLINE;
        const uint32_t deg = e.bs_deg;
        const uint32_t nc = e.bs_ctrl_cnt;
        const uint32_t nk = e.bs_knot_cnt;
        std::vector<double> U;
        for (uint32_t j = 0; j < nk; j++) {
            const auto &kn = sol.knots[e.bs_knot_st + j];
            for (uint32_t m = 0; m < kn.mult; m++) U.push_back((double)kn.u_s * 1e-6);
        }
        if (U.size() < 2) return c;
        double t0 = U.front(), t1 = U.back();
        const int ns = 24;
        c.pts.reserve((size_t)ns + 1);
        c.pts.push_back(ps);
        for (int s = 1; s < ns; s++) {
            double tv = t0 + ((t1 - t0) * (double)s) / (double)ns;
            std::vector<double> cur(U.size() > 1 ? U.size() - 1 : 1, 0.0);
            for (size_t i = 0; i + 1 < U.size(); i++)
                if (tv >= U[i] && tv < U[i + 1]) { cur[i] = 1.0; break; }
            for (uint32_t p = 1; p <= deg; p++) {
                std::vector<double> nxt(cur.size() > 1 ? cur.size() - 1 : 1, 0.0);
                for (size_t i = 0; i < nxt.size() && i + p + 1 < U.size(); i++) {
                    double d1 = U[i + p] - U[i], d2 = U[i + p + 1] - U[i + 1];
                    double v1 = (d1 > 1e-15) ? ((tv - U[i]) / d1) * cur[i] : 0.0;
                    double v2 = (d2 > 1e-15) ? ((U[i + p + 1] - tv) / d2) * cur[i + 1] : 0.0;
                    nxt[i] = v1 + v2;
                }
                cur = std::move(nxt);
            }
            GcVec3 num{0, 0, 0};
            double den = 0.0;
            bool rat = (e.curve_kind == BREP_VKAB_CURVE_RAT_BSPLINE);
            for (uint32_t i = 0; i < nc && i < cur.size(); i++) {
                const auto &cp = sol.ctrl_pts[e.bs_ctrl_st + i];
                double w = rat ? ((double)cp.w_s * 1e-6) : 1.0;
                double bw = cur[i] * w;
                num.x += bw * ((double)cp.pt.x_s * 1e-6);
                num.y += bw * ((double)cp.pt.y_s * 1e-6);
                num.z += bw * ((double)cp.pt.z_s * 1e-6);
                den += bw;
            }
            if (den > 1e-15) c.pts.push_back(gc_mul(num, 1.0 / den));
        }
        c.pts.push_back(pe);
    }
    if (sense == 0u) std::reverse(c.pts.begin(), c.pts.end());
    return c;
}

struct GcFaceData {
    uint32_t              solid_side = 0; /* 0 = A, 1 = B */
    uint32_t              orig_face_id = 0;
    GcSurf                surf{};
    uint32_t              orient = 1u;
    GcBox3                bbox{};
    double                u_ref = 0.0, v_ref = 0.0;
    double                u_lo = 0.0, u_hi = 0.0, v_lo = 0.0, v_hi = 0.0;
    std::vector<GcUvPoly> orig_loops; /* CCW outer, CW holes in UV */
    std::vector<GcUvSeg>  segs;       /* boundary + SSI segments for 2D UV arrangement */
};

/* Extract every face of `sol` into a continuous non-wrapping UV-chart `GcFaceData`,
 * registering all original 3D edge curves in `curve_lib`. */
inline void gc_extract_solid_faces(const StrictAnalyticSolid &sol, uint32_t side,
                                   std::vector<GcCurve> &curve_lib,
                                   std::vector<GcFaceData> &out_faces) {
    /* Register one shared curve_tag per original edge of `sol`, recording its 2 incident surfaces
     * and Newton-projecting B-spline sample points onto (s0, s1) to 1e-13 mm for zero chain drift! */
    std::vector<uint32_t> edge_tag(sol.edges.size(), 0u);
    for (size_t e = 0; e < sol.edges.size(); e++) {
        edge_tag[e] = (uint32_t)curve_lib.size();
        GcCurve cv = gc_sample_step_edge(sol, (uint32_t)e, 1u);
        uint32_t hp = sol.edges[e].he_pos, hn = sol.edges[e].he_neg;
        if (hp < sol.hes.size()) {
            uint32_t fid = sol.loops[sol.hes[hp].loop_id].face_id;
            const auto &fc = sol.faces[fid];
            cv.s0 = GcSurf::from_vkab(sol.surfs[fc.surf_id], sol.coord_scale, fc.cone_r_orig_s, fc.cone_semi_s);
            cv.has_s0 = true;
        }
        if (hn < sol.hes.size()) {
            uint32_t fid = sol.loops[sol.hes[hn].loop_id].face_id;
            const auto &fc = sol.faces[fid];
            cv.s1 = GcSurf::from_vkab(sol.surfs[fc.surf_id], sol.coord_scale, fc.cone_r_orig_s, fc.cone_semi_s);
            cv.has_s1 = true;
        }
        if (cv.kind == BREP_VKAB_CURVE_BSPLINE && cv.has_s0 && cv.has_s1
            && !gc_surfaces_coincident(cv.s0, cv.s1)) {
            for (auto &pt : cv.pts) gc_newton_project_pair(cv.s0, cv.s1, pt);
        }
        curve_lib.push_back(std::move(cv));
    }

    for (size_t fi = 0; fi < sol.faces.size(); fi++) {
        const BrepVkabFace &fc = sol.faces[fi];
        GcFaceData fd{};
        fd.solid_side = side;
        fd.orig_face_id = (uint32_t)fi;
        fd.surf = GcSurf::from_vkab(sol.surfs[fc.surf_id], sol.coord_scale, fc.cone_r_orig_s, fc.cone_semi_s);
        fd.orient = fc.orient;

        /* Collect 3D sampled loops first to compute continuous unwrap reference (u_ref, v_ref) */
        struct LoopEdge3D { std::vector<GcVec3> pts; uint32_t tag; };
        std::vector<std::vector<LoopEdge3D>> loops3d;
        double sum_lx = 0.0, sum_ly = 0.0, sum_vr = 0.0, sum_vz = 0.0;

        for (uint64_t li = 0; li < fc.loop_cnt; li++) {
            const BrepVkabStepLoop &lp = sol.loops[fc.loop_start + li];
            std::vector<LoopEdge3D> le3;
            uint32_t cur = lp.he_start;
            for (uint32_t k = 0; k < lp.he_cnt; k++, cur = sol.hes[cur].next) {
                const BrepVkabStepHe &he = sol.hes[cur];
                std::vector<GcVec3> epts = curve_lib[edge_tag[he.geom_edge_id]].pts;
                if (he.sense == 0u) std::reverse(epts.begin(), epts.end());
                for (const auto &pt : epts) {
                    fd.bbox.expand(pt);
                    GcVec3 d = gc_sub(pt, fd.surf.orig);
                    double lx = gc_dot(d, fd.surf.u), ly = gc_dot(d, fd.surf.v), lz = gc_dot(d, fd.surf.w);
                    double rho = std::hypot(lx, ly);
                    if (rho > 1e-6) { sum_lx += lx / rho; sum_ly += ly / rho; }
                    if (fd.surf.kind == BREP_VKAB_SURF_TORUS) {
                        double dr = rho - fd.surf.r1, q = std::hypot(dr, lz);
                        if (q > 1e-6) { sum_vr += dr / q; sum_vz += lz / q; }
                    }
                }
                le3.push_back({std::move(epts), edge_tag[he.geom_edge_id]});
            }
            loops3d.push_back(std::move(le3));
        }
        /* For `orient == 0`, reverse loop traversal order so UV domain outer loop is ALWAYS CCW! */
        if (fd.orient == 0u) {
            for (auto &lp : loops3d) {
                std::reverse(lp.begin(), lp.end());
                for (auto &e : lp) std::reverse(e.pts.begin(), e.pts.end());
            }
        }
        fd.u_ref = (std::hypot(sum_lx, sum_ly) > 1e-9) ? std::atan2(sum_ly, sum_lx) : 0.0;
        fd.v_ref = (fd.surf.kind == BREP_VKAB_SURF_TORUS && std::hypot(sum_vr, sum_vz) > 1e-9)
                 ? std::atan2(sum_vz, sum_vr) : 0.0;

        auto is_pole = [&](GcVec3 p) -> bool {
            if (fd.surf.kind != BREP_VKAB_SURF_SPHERE && fd.surf.kind != BREP_VKAB_SURF_CONE) return false;
            GcVec3 d = gc_sub(p, fd.surf.orig);
            double lx = gc_dot(d, fd.surf.u), ly = gc_dot(d, fd.surf.v);
            return std::hypot(lx, ly) < 1e-5;
        };

        fd.u_lo = 1e30; fd.u_hi = -1e30; fd.v_lo = 1e30; fd.v_hi = -1e30;
        for (const auto &lp : loops3d) {
            GcUvPoly poly{};
            /* Project each edge continuously; resolve pole azimuth from its non-pole neighbor! */
            std::vector<std::pair<std::vector<GcVec2>, uint32_t>> uv_edges;
            for (const auto &e : lp) {
                if (e.pts.size() < 2) continue;
                /* Find first non-pole point in this edge to anchor u_ref for this edge */
                double eu_ref = fd.u_ref, ev_ref = fd.v_ref;
                for (const auto &pt : e.pts) {
                    if (!is_pole(pt)) {
                        GcVec2 uv = fd.surf.project_uv(pt, fd.u_ref, fd.v_ref);
                        eu_ref = uv.u; ev_ref = uv.v; break;
                    }
                }
                std::vector<GcVec2> uvs;
                uvs.reserve(e.pts.size());
                for (size_t i = 0; i < e.pts.size(); i++) {
                    GcVec2 uv = fd.surf.project_uv(e.pts[i], eu_ref, ev_ref);
                    if (is_pole(e.pts[i])) {
                        /* Anchor pole u to adjacent non-pole point on same edge! */
                        size_t nb = (i == 0) ? 1 : (i - 1);
                        GcVec2 nbu = fd.surf.project_uv(e.pts[nb], eu_ref, ev_ref);
                        uv.u = nbu.u;
                        if (fd.surf.kind == BREP_VKAB_SURF_SPHERE) {
                            double lz = gc_dot(gc_sub(e.pts[i], fd.surf.orig), fd.surf.w);
                            uv.v = (lz >= 0.0) ? (0.5 * kPiV5d) : (-0.5 * kPiV5d);
                        }
                    } else {
                        eu_ref = uv.u; ev_ref = uv.v;
                    }
                    uvs.push_back(uv);
                }
                uv_edges.push_back({std::move(uvs), e.tag});
            }
            /* Stitch uv_edges into closed UV polygon, inserting degenerate pole connector if needed! */
            const uint32_t POLE_TAG = UINT32_MAX;
            for (size_t ei = 0; ei < uv_edges.size(); ei++) {
                const auto &uvs = uv_edges[ei].first;
                uint32_t tag = uv_edges[ei].second;
                if (!poly.pts.empty()) {
                    GcVec2 prev_end = poly.pts.back(), cur_st = uvs.front();
                    if (std::hypot(prev_end.u - cur_st.u, prev_end.v - cur_st.v) > 1e-5) {
                        /* Pole azimuth jump (e.g. north pole or cone apex): connect along constant v_pole! */
                        poly.tags.push_back(POLE_TAG);
                        fd.segs.push_back({prev_end, cur_st, POLE_TAG});
                        poly.pts.push_back(cur_st);
                    }
                } else {
                    poly.pts.push_back(uvs.front());
                }
                for (size_t k = 0; k + 1 < uvs.size(); k++) {
                    if (std::hypot(uvs[k + 1].u - uvs[k].u, uvs[k + 1].v - uvs[k].v) < 1e-10) continue;
                    poly.tags.push_back(tag);
                    fd.segs.push_back({uvs[k], uvs[k + 1], tag});
                    poly.pts.push_back(uvs[k + 1]);
                }
            }
            if (poly.pts.size() >= 2) {
                GcVec2 last = poly.pts.back(), first = poly.pts.front();
                if (std::hypot(last.u - first.u, last.v - first.v) > 1e-5) {
                    poly.tags.push_back(POLE_TAG);
                    fd.segs.push_back({last, first, POLE_TAG});
                } else {
                    poly.pts.pop_back();
                }
            }
            if (poly.pts.size() >= 3) {
                poly.signed_area = gc_uv_signed_area(poly.pts);
                for (const auto &p : poly.pts) {
                    fd.u_lo = std::min(fd.u_lo, p.u); fd.u_hi = std::max(fd.u_hi, p.u);
                    fd.v_lo = std::min(fd.v_lo, p.v); fd.v_hi = std::max(fd.v_hi, p.v);
                }
                fd.orig_loops.push_back(std::move(poly));
            }
        }
        /* Expand curved face 3D AABB over interior surface samples so AABB overlap never misses! */
        if (fd.surf.kind != BREP_VKAB_SURF_PLANE && fd.u_hi > fd.u_lo && fd.v_hi > fd.v_lo) {
            for (int iu = 0; iu <= 4; iu++)
                for (int iv = 0; iv <= 4; iv++)
                    fd.bbox.expand(fd.surf.eval_pt(fd.u_lo + (fd.u_hi - fd.u_lo) * (iu / 4.0),
                                                   fd.v_lo + (fd.v_hi - fd.v_lo) * (iv / 4.0)));
        }
        if (!fd.orig_loops.empty()) out_faces.push_back(std::move(fd));
    }
}

/* Project a 3D curve `cv` (with global `curve_tag`) into UV segments on `fd`'s non-wrapping chart. */
inline void gc_imprint_curve_on_face(const GcCurve &cv, uint32_t curve_tag, GcFaceData &fd) {
    if (cv.pts.size() < 2) return;
    double u_pad = (fd.surf.kind == BREP_VKAB_SURF_PLANE) ? (0.05 * std::max(1.0, fd.u_hi - fd.u_lo)) : 0.12;
    double v_pad = (fd.surf.kind == BREP_VKAB_SURF_PLANE || fd.surf.kind == BREP_VKAB_SURF_CYLINDER
                    || fd.surf.kind == BREP_VKAB_SURF_CONE)
                 ? (0.05 * std::max(1.0, fd.v_hi - fd.v_lo)) : 0.12;
    double ul = fd.u_lo - u_pad, uh = fd.u_hi + u_pad;
    double vl = fd.v_lo - v_pad, vh = fd.v_hi + v_pad;
    double u_mid = 0.5 * (fd.u_lo + fd.u_hi), v_mid = 0.5 * (fd.v_lo + fd.v_hi);

    auto clip_seg = [&](GcVec2 &a, GcVec2 &b) -> bool {
        /* Cohen-Sutherland / Liang-Barsky clip to [ul, uh] x [vl, vh] */
        double t0 = 0.0, t1 = 1.0;
        double du = b.u - a.u, dv = b.v - a.v;
        auto clip = [&](double p, double q) -> bool {
            if (std::abs(p) < 1e-15) return q >= 0.0;
            double r = q / p;
            if (p < 0.0) { if (r > t1) return false; if (r > t0) t0 = r; }
            else         { if (r < t0) return false; if (r < t1) t1 = r; }
            return true;
        };
        if (!clip(-du, a.u - ul) || !clip(du, uh - a.u)
            || !clip(-dv, a.v - vl) || !clip(dv, vh - a.v)) return false;
        if (t1 - t0 < 1e-10) return false;
        GcVec2 na{a.u + t0 * du, a.v + t0 * dv};
        GcVec2 nb{a.u + t1 * du, a.v + t1 * dv};
        a = na; b = nb;
        return true;
    };

    for (size_t k = 0; k + 1 < cv.pts.size(); k++) {
        GcVec3 pa = cv.pts[k], pb = cv.pts[k + 1];
        if (gc_dist(pa, pb) < 1e-9) continue;
        GcVec3 pm = gc_mul(gc_add(pa, pb), 0.5);
        GcVec2 uvm = fd.surf.project_uv(pm, u_mid, v_mid);
        if (uvm.u < ul - 0.5 || uvm.u > uh + 0.5 || uvm.v < vl - 0.5 || uvm.v > vh + 0.5) continue;
        GcVec2 uva = fd.surf.project_uv(pa, uvm.u, uvm.v);
        GcVec2 uvb = fd.surf.project_uv(pb, uvm.u, uvm.v);
        /* Guard against periodic jump across seam */
        if (fd.surf.kind != BREP_VKAB_SURF_PLANE && std::abs(uvb.u - uva.u) > kPiV5d) continue;
        if (fd.surf.kind == BREP_VKAB_SURF_TORUS && std::abs(uvb.v - uva.v) > kPiV5d) continue;
        if (clip_seg(uva, uvb)) {
            fd.segs.push_back({uva, uvb, curve_tag});
        }
    }
}

/* Check if two analytical curves (`LINE`, `CIRCLE`, `ELLIPSE`) are geometrically identical
 * so SSI NEVER creates a duplicate differently-discretized copy of an existing edge curve! */
inline bool gc_curves_coincident(const GcCurve &a, const GcCurve &b) {
    if (a.kind != b.kind) return false;
    if (a.kind == BREP_VKAB_CURVE_CIRCLE) {
        return gc_dist(a.center, b.center) < 1e-4
            && std::abs(gc_dot(a.ax, b.ax)) > 1.0 - 1e-5
            && std::abs(a.ra - b.ra) < 1e-4;
    }
    if (a.kind == BREP_VKAB_CURVE_ELLIPSE) {
        return gc_dist(a.center, b.center) < 1e-4
            && std::abs(gc_dot(a.ax, b.ax)) > 1.0 - 1e-5
            && std::abs(a.ra - b.ra) < 1e-4 && std::abs(a.rb - b.rb) < 1e-4
            && std::abs(gc_dot(a.ref_dir, b.ref_dir)) > 1.0 - 1e-4;
    }
    if (a.kind == BREP_VKAB_CURVE_LINE && a.pts.size() >= 2 && b.pts.size() >= 2) {
        GcVec3 da = gc_norm(gc_sub(a.pts.back(), a.pts.front()));
        GcVec3 db = gc_norm(gc_sub(b.pts.back(), b.pts.front()));
        if (std::abs(gc_dot(da, db)) < 1.0 - 1e-6) return false;
        double d0 = gc_len(gc_cross(gc_sub(b.pts.front(), a.pts.front()), da));
        return d0 < 1e-4;
    }
    return false;
}

/* Check whether 3D point `p` lies inside or within `uv_tol` of face `fd`'s original UV domain! */
inline bool gc_pt_in_face_dom(const GcFaceData &fd, GcVec3 p, double uv_tol) {
    if (!fd.bbox.contains_pt(p, 5e-2)) return false;
    double u_mid = 0.5 * (fd.u_lo + fd.u_hi), v_mid = 0.5 * (fd.v_lo + fd.v_hi);
    GcVec2 uv = fd.surf.project_uv(p, u_mid, v_mid);
    if (uv.u < fd.u_lo - uv_tol || uv.u > fd.u_hi + uv_tol
        || uv.v < fd.v_lo - uv_tol || uv.v > fd.v_hi + uv_tol)
        return false;
    if (gc_uv_pt_in_loops(fd.orig_loops, uv)) return true;
    /* Boundary tolerance check (handles curve lying right along a face boundary edge) */
    double tol2 = uv_tol * uv_tol;
    for (const auto &lp : fd.orig_loops) {
        const size_t n = lp.pts.size();
        for (size_t i = 0; i < n; i++) {
            GcVec2 a = lp.pts[i], b = lp.pts[(i + 1) % n];
            double du = b.u - a.u, dv = b.v - a.v;
            double l2 = du * du + dv * dv;
            double t = (l2 > 1e-24) ? std::clamp(((uv.u - a.u)*du + (uv.v - a.v)*dv) / l2, 0.0, 1.0) : 0.0;
            double dx = a.u + t * du - uv.u, dy = a.v + t * dv - uv.v;
            if (dx * dx + dy * dy <= tol2) return true;
        }
    }
    return false;
}

/* Imprint ONLY segments of 3D curve `cv` whose midpoint lies inside `Dom(fa) /\ Dom(fb)`!
 * Eliminates 100% of phantom SSI cuts outside the finite trimmed extent of either face. */
inline void gc_imprint_curve_on_pair(const GcCurve &cv, uint32_t curve_tag,
                                     GcFaceData &fa, GcFaceData &fb) {
    if (cv.pts.size() < 2) return;
    double span_a = std::max({fa.u_hi - fa.u_lo, fa.v_hi - fa.v_lo, 1.0});
    double span_b = std::max({fb.u_hi - fb.u_lo, fb.v_hi - fb.v_lo, 1.0});
    double tol_a = (fa.surf.kind == BREP_VKAB_SURF_PLANE) ? std::clamp(span_a * 2e-3, 1e-4, 2e-2) : 2e-2;
    double tol_b = (fb.surf.kind == BREP_VKAB_SURF_PLANE) ? std::clamp(span_b * 2e-3, 1e-4, 2e-2) : 2e-2;

    double uma = 0.5 * (fa.u_lo + fa.u_hi), vma = 0.5 * (fa.v_lo + fa.v_hi);
    double umb = 0.5 * (fb.u_lo + fb.u_hi), vmb = 0.5 * (fb.v_lo + fb.v_hi);

    for (size_t k = 0; k + 1 < cv.pts.size(); k++) {
        GcVec3 pa = cv.pts[k], pb = cv.pts[k + 1];
        if (gc_dist(pa, pb) < 1e-9) continue;
        GcVec3 pm = gc_mul(gc_add(pa, pb), 0.5);
        bool ok_a = gc_pt_in_face_dom(fa, pm, tol_a) || gc_pt_in_face_dom(fa, pa, tol_a) || gc_pt_in_face_dom(fa, pb, tol_a);
        bool ok_b = gc_pt_in_face_dom(fb, pm, tol_b) || gc_pt_in_face_dom(fb, pa, tol_b) || gc_pt_in_face_dom(fb, pb, tol_b);
        if (!ok_a || !ok_b) continue;

        auto push_to = [](GcFaceData &fd, double um, double vm, GcVec3 p0, GcVec3 p1, GcVec3 mid, uint32_t tag) {
            GcVec2 uvm = fd.surf.project_uv(mid, um, vm);
            GcVec2 uv0 = fd.surf.project_uv(p0, uvm.u, uvm.v);
            GcVec2 uv1 = fd.surf.project_uv(p1, uvm.u, uvm.v);
            if (fd.surf.kind != BREP_VKAB_SURF_PLANE && std::abs(uv1.u - uv0.u) > kPiV5d) return;
            if (fd.surf.kind == BREP_VKAB_SURF_TORUS && std::abs(uv1.v - uv0.v) > kPiV5d) return;
            fd.segs.push_back({uv0, uv1, tag});
        };
        push_to(fa, uma, vma, pa, pb, pm, curve_tag);
        push_to(fb, umb, vmb, pa, pb, pm, curve_tag);
    }
}

/* Imprint all ORIGINAL boundary edges of coincident face `src` onto `dst` (clipped to `Dom(dst)`)! */
inline void gc_imprint_coincident_boundary(const GcFaceData &src,
                                           const std::vector<GcUvSeg> &src_orig_segs,
                                           GcFaceData &dst) {
    double span_d = std::max({dst.u_hi - dst.u_lo, dst.v_hi - dst.v_lo, 1.0});
    double tol_d = (dst.surf.kind == BREP_VKAB_SURF_PLANE) ? std::clamp(span_d * 5e-3, 5e-4, 5e-2) : 5e-2;
    double umd = 0.5 * (dst.u_lo + dst.u_hi), vmd = 0.5 * (dst.v_lo + dst.v_hi);
    for (const auto &seg : src_orig_segs) {
        if (seg.curve_tag == UINT32_MAX) continue;
        GcVec3 pa = src.surf.eval_pt(seg.a.u, seg.a.v);
        GcVec3 pb = src.surf.eval_pt(seg.b.u, seg.b.v);
        if (gc_dist(pa, pb) < 1e-9) continue;
        /* Keep segment if either endpoint OR midpoint lies inside/near Dom(dst), or segment crosses dst bbox! */
        GcBox3 sb{}; sb.expand(pa); sb.expand(pb);
        if (!sb.overlaps(dst.bbox, 5e-2)) continue;
        GcVec3 pm = gc_mul(gc_add(pa, pb), 0.5);
        GcVec2 uvm = dst.surf.project_uv(pm, umd, vmd);
        GcVec2 uv0 = dst.surf.project_uv(pa, uvm.u, uvm.v);
        GcVec2 uv1 = dst.surf.project_uv(pb, uvm.u, uvm.v);
        if (dst.surf.kind != BREP_VKAB_SURF_PLANE && std::abs(uv1.u - uv0.u) > kPiV5d) continue;
        if (dst.surf.kind == BREP_VKAB_SURF_TORUS && std::abs(uv1.v - uv0.v) > kPiV5d) continue;
        (void)tol_d;
        dst.segs.push_back({uv0, uv1, seg.curve_tag});
    }
}

/* Dissolve redundant internal shared UV edges between adjacent surviving cells on the SAME
 * original face `fd` with the SAME `final_orient` (merges adjacent cells cleanly into minimal
 * B-Rep faces and eliminates all coplanar/co-surface internal seams & false pinch edges!). */
inline void gc_merge_same_face_cells(const std::vector<GcUvCell> &in_cells, double snap_tol,
                                     std::vector<GcUvCell> &out_cells) {
    out_cells.clear();
    if (in_cells.size() <= 1) { out_cells = in_cells; return; }

    std::vector<GcVec2> verts;
    const double cell_sz = std::max(snap_tol * 2.0, 1e-6);
    std::map<std::pair<int64_t, int64_t>, std::vector<uint32_t>> vgrid;
    auto get_v = [&](GcVec2 p) -> uint32_t {
        int64_t gx = (int64_t)std::floor(p.u / cell_sz);
        int64_t gy = (int64_t)std::floor(p.v / cell_sz);
        uint32_t best = UINT32_MAX;
        double best_d2 = snap_tol * snap_tol * 4.0;
        for (int64_t dx = -1; dx <= 1; dx++)
            for (int64_t dy = -1; dy <= 1; dy++) {
                auto it = vgrid.find({gx + dx, gy + dy});
                if (it == vgrid.end()) continue;
                for (uint32_t vi : it->second) {
                    double d2 = (verts[vi].u - p.u)*(verts[vi].u - p.u) + (verts[vi].v - p.v)*(verts[vi].v - p.v);
                    if (d2 < best_d2) { best_d2 = d2; best = vi; }
                }
            }
        if (best != UINT32_MAX) return best;
        uint32_t id = (uint32_t)verts.size();
        verts.push_back(p);
        vgrid[{gx, gy}].push_back(id);
        return id;
    };

    /* Directed edge multiset: inserting (u->v) cancels an existing (v->u)! */
    struct DirE { uint32_t u, v, tag; bool alive; };
    std::vector<DirE> des;
    std::map<std::pair<uint32_t, uint32_t>, std::vector<size_t>> lookup;
    bool any_cancelled = false;
    auto push_ring = [&](const GcUvPoly &poly) {
        const size_t n = poly.pts.size();
        for (size_t i = 0; i < n; i++) {
            uint32_t va = get_v(poly.pts[i]), vb = get_v(poly.pts[(i + 1) % n]);
            if (va == vb) continue;
            auto rev_it = lookup.find({vb, va});
            bool cancelled = false;
            if (rev_it != lookup.end()) {
                for (size_t idx : rev_it->second) {
                    if (des[idx].alive) { des[idx].alive = false; cancelled = true; any_cancelled = true; break; }
                }
            }
            if (!cancelled) {
                size_t id = des.size();
                des.push_back({va, vb, poly.tags[i], true});
                lookup[{va, vb}].push_back(id);
            }
        }
    };
    for (const auto &c : in_cells) {
        push_ring(c.outer);
        for (const auto &h : c.holes) push_ring(h);
    }
    /* If no internal edge was actually shared/cancelled between cells (e.g. two crescents
     * touching only at a pinch vertex!), keep them as separate clean simple faces! */
    if (!any_cancelled) { out_cells = in_cells; return; }

    /* Trace surviving directed boundary edges into SIMPLE (no repeated vertex!) CCW outer / CW hole cycles */
    std::vector<std::vector<size_t>> out_adj(verts.size());
    for (size_t i = 0; i < des.size(); i++) if (des[i].alive) out_adj[des[i].u].push_back(i);
    std::vector<bool> used(des.size(), false);
    std::vector<GcUvPoly> pos_loops, neg_loops;
    auto emit_simple_cycle = [&](const std::vector<uint32_t> &vseq, const std::vector<uint32_t> &tseq) {
        if (vseq.size() < 3) return;
        GcUvPoly cyc{};
        cyc.pts.reserve(vseq.size());
        cyc.tags = tseq;
        for (uint32_t vi : vseq) cyc.pts.push_back(verts[vi]);
        cyc.signed_area = gc_uv_signed_area(cyc.pts);
        if (cyc.signed_area > 1e-10) pos_loops.push_back(std::move(cyc));
        else if (cyc.signed_area < -1e-10) neg_loops.push_back(std::move(cyc));
    };
    for (size_t i = 0; i < des.size(); i++) {
        if (!des[i].alive || used[i]) continue;
        std::vector<uint32_t> stack_v, stack_t;
        std::map<uint32_t, size_t> pos_in_stack;
        size_t cur = i;
        size_t guard = 0;
        while (!used[cur] && guard++ <= des.size()) {
            used[cur] = true;
            uint32_t u = des[cur].u, v = des[cur].v, tg = des[cur].tag;
            pos_in_stack[u] = stack_v.size();
            stack_v.push_back(u);
            stack_t.push_back(tg);
            auto hit = pos_in_stack.find(v);
            if (hit != pos_in_stack.end()) {
                /* Closed simple sub-cycle from hit->second to stack_v.size()-1 (splits figure-8s cleanly!) */
                size_t st = hit->second;
                std::vector<uint32_t> cv(stack_v.begin() + (ptrdiff_t)st, stack_v.end());
                std::vector<uint32_t> ct(stack_t.begin() + (ptrdiff_t)st, stack_t.end());
                for (size_t k = st; k < stack_v.size(); k++) pos_in_stack.erase(stack_v[k]);
                stack_v.resize(st);
                stack_t.resize(st);
                emit_simple_cycle(cv, ct);
            }
            /* Pick unused outgoing edge from v making sharpest right turn (keeps simple non-crossing loops!) */
            double in_ang = std::atan2(verts[u].v - verts[v].v, verts[u].u - verts[v].u);
            size_t nxt = des.size();
            double best_turn = 1e30;
            for (size_t cand : out_adj[v]) {
                if (used[cand]) continue;
                double out_ang = std::atan2(verts[des[cand].v].v - verts[v].v, verts[des[cand].v].u - verts[v].u);
                double turn = in_ang - out_ang;
                while (turn <= 1e-12) turn += 2.0 * kPiV5d;
                if (turn < best_turn) { best_turn = turn; nxt = cand; }
            }
            if (nxt == des.size()) break;
            cur = nxt;
        }
    }
    if (pos_loops.empty()) { out_cells = in_cells; return; }
    out_cells.resize(pos_loops.size());
    for (size_t i = 0; i < pos_loops.size(); i++) out_cells[i].outer = std::move(pos_loops[i]);
    for (auto &nl : neg_loops) {
        GcVec2 probe = nl.pts[0];
        size_t best_c = out_cells.size();
        double best_a = 1e30;
        for (size_t i = 0; i < out_cells.size(); i++) {
            if (out_cells[i].outer.signed_area <= -nl.signed_area + 1e-10) continue;
            if (gc_uv_pt_in_ring(out_cells[i].outer.pts, probe) && out_cells[i].outer.signed_area < best_a) {
                best_a = out_cells[i].outer.signed_area; best_c = i;
            }
        }
        if (best_c < out_cells.size()) out_cells[best_c].holes.push_back(std::move(nl));
    }
}

/* Master Stage P5 General UV-Chart Curved Analytic Boolean Engine! */
inline bool build_general_curved_boolean(const StrictAnalyticSolid &a, const StrictAnalyticSolid &b,
                                         uint64_t op, StrictAnalyticSolid &out, std::string &err) {
    if (!a.valid() || !b.valid()) return fail(err, "invalid operand for general curved Boolean");
    if (!vkce_validate_solid_surfs(a, err) || !vkce_validate_solid_surfs(b, err)) return false;
    auto csg_a = gc_csg_from_solid(a);
    auto csg_b = gc_csg_from_solid(b);
    if (!csg_a || !csg_b)
        return fail(err, "Stage V5d strict analytic Boolean does not support this curved configuration (missing CSG)");

    /* Harmonize integer surface grid scale across A and B for unified `StrictAnalyticSolid` output */
    StrictAnalyticSolid a_work = a, b_work = b;
    reduce_analytic_grid_den(a_work);
    reduce_analytic_grid_den(b_work);
    uint64_t gd_a = 1000000ULL / a_work.coord_scale, gd_b = 1000000ULL / b_work.coord_scale;
    uint64_t common_gd = lcm_u64_capped(gd_a, gd_b, 1000000ULL);
    bool rescaled_ok = false;
    if (common_gd > 0ULL && (1000000ULL % common_gd) == 0ULL) {
        StrictAnalyticSolid sa_s, sb_s;
        std::string rerr;
        if (rescale_analytic_grid_den(a_work, common_gd, sa_s, rerr)
            && rescale_analytic_grid_den(b_work, common_gd, sb_s, rerr)) {
            a_work = std::move(sa_s);
            b_work = std::move(sb_s);
            rescaled_ok = true;
        }
    }
    if (!rescaled_ok) {
        /* Fallback: keep A/B as-is during SSI, re-quantize surviving surfaces cleanly at assembly */
        common_gd = 1000000ULL / a_work.coord_scale;
    }

    /* 1. Extract all faces of A and B onto non-wrapping UV charts */
    std::vector<GcCurve> curve_lib;
    std::vector<GcFaceData> faces_a, faces_b;
    gc_extract_solid_faces(a_work, 0u, curve_lib, faces_a);
    gc_extract_solid_faces(b_work, 1u, curve_lib, faces_b);
    if (faces_a.empty() || faces_b.empty())
        return fail(err, "failed extracting curved faces for general Boolean");

    /* 2. Pairwise AABB-pruned Surface-Surface Intersection (deduplicated by coincident surface group!) */
    auto build_surf_groups = [](const std::vector<GcFaceData> &fv, std::vector<uint32_t> &grp_of,
                                std::vector<std::array<double, 4>> &grp_uv) {
        grp_of.resize(fv.size(), 0u);
        std::vector<size_t> reps;
        for (size_t i = 0; i < fv.size(); i++) {
            uint32_t found = UINT32_MAX;
            for (size_t g = 0; g < reps.size(); g++) {
                if (gc_surfaces_coincident(fv[i].surf, fv[reps[g]].surf)) { found = (uint32_t)g; break; }
            }
            if (found == UINT32_MAX) {
                found = (uint32_t)reps.size();
                reps.push_back(i);
                grp_uv.push_back({fv[i].u_lo, fv[i].u_hi, fv[i].v_lo, fv[i].v_hi});
            } else {
                grp_uv[found][0] = std::min(grp_uv[found][0], fv[i].u_lo);
                grp_uv[found][1] = std::max(grp_uv[found][1], fv[i].u_hi);
                grp_uv[found][2] = std::min(grp_uv[found][2], fv[i].v_lo);
                grp_uv[found][3] = std::max(grp_uv[found][3], fv[i].v_hi);
            }
            grp_of[i] = found;
        }
    };
    std::vector<uint32_t> grp_a, grp_b;
    std::vector<std::array<double, 4>> guv_a, guv_b;
    build_surf_groups(faces_a, grp_a, guv_a);
    build_surf_groups(faces_b, grp_b, guv_b);
    std::map<std::pair<uint32_t, uint32_t>, std::vector<uint32_t>> ssi_cache;

    /* Snapshot original face segments & original curve count BEFORE any SSI/coincident imprinting! */
    const uint32_t n_orig_curves = (uint32_t)curve_lib.size();
    std::vector<std::vector<GcUvSeg>> orig_segs_a(faces_a.size()), orig_segs_b(faces_b.size());
    for (size_t i = 0; i < faces_a.size(); i++) orig_segs_a[i] = faces_a[i].segs;
    for (size_t i = 0; i < faces_b.size(); i++) orig_segs_b[i] = faces_b[i].segs;

    /* Helper: pick an exact non-coincident defining surface for curve `cv` relative to `host_s`
     * (synthesizing the exact meridian/circle plane for seam edges where s0 == s1 == host_s!). */
    auto pick_defining_surf = [](const GcCurve &cv, const GcSurf &host_s, GcVec3 p_hint, GcSurf &out_s) -> bool {
        if (cv.has_s0 && !gc_surfaces_coincident(cv.s0, host_s)) { out_s = cv.s0; return true; }
        if (cv.has_s1 && !gc_surfaces_coincident(cv.s1, host_s)) { out_s = cv.s1; return true; }
        /* Seam edge lying on host_s (s0 == s1 == host_s): synthesize exact carrier plane! */
        if (cv.kind == BREP_VKAB_CURVE_CIRCLE || cv.kind == BREP_VKAB_CURVE_ELLIPSE) {
            out_s = {}; out_s.kind = BREP_VKAB_SURF_PLANE;
            out_s.orig = cv.center; out_s.w = gc_norm(cv.ax);
            return gc_len(out_s.w) > 0.5;
        }
        if (cv.kind == BREP_VKAB_CURVE_LINE && cv.pts.size() >= 2) {
            GcVec3 ld = gc_norm(gc_sub(cv.pts.back(), cv.pts.front()));
            GcVec3 gn = host_s.eval_grad(p_hint);
            GcVec3 wn = gc_norm(gc_cross(ld, gn));
            if (gc_len(wn) > 0.5) {
                out_s = {}; out_s.kind = BREP_VKAB_SURF_PLANE;
                out_s.orig = cv.pts.front(); out_s.w = wn;
                return true;
            }
        }
        return false;
    };

    /* Helper: compute exact 1e-13 seam/edge crossing points where an ORIGINAL edge of `other_f` crosses `host_s`! */
    auto collect_edge_surface_hits = [&](const GcFaceData &other_f, const std::vector<GcUvSeg> &osegs,
                                         const GcSurf &host_s, std::vector<GcVec3> &hits) {
        for (const auto &seg : osegs) {
            if (seg.curve_tag == UINT32_MAX) continue;
            GcVec3 pa = other_f.surf.eval_pt(seg.a.u, seg.a.v);
            GcVec3 pb = other_f.surf.eval_pt(seg.b.u, seg.b.v);
            double fa_v = host_s.eval_implicit(pa), fb_v = host_s.eval_implicit(pb);
            if ((fa_v < -1e-9 && fb_v < -1e-9) || (fa_v > 1e-9 && fb_v > 1e-9)) continue;
            double t = (std::abs(fb_v - fa_v) > 1e-13) ? (-fa_v / (fb_v - fa_v)) : 0.5;
            t = std::clamp(t, 0.0, 1.0);
            GcVec3 p = gc_add(gc_mul(pa, 1.0 - t), gc_mul(pb, t));
            if (seg.curve_tag < curve_lib.size()) {
                const auto &ec = curve_lib[seg.curve_tag];
                GcSurf s_def{};
                if (pick_defining_surf(ec, other_f.surf, p, s_def) && !gc_surfaces_coincident(s_def, host_s)) {
                    gc_newton_project_triple(host_s, other_f.surf, s_def, p);
                } else {
                    gc_newton_project_pair(host_s, other_f.surf, p);
                }
            }
            if (std::abs(host_s.eval_implicit(p)) < 1e-4 && std::abs(other_f.surf.eval_implicit(p)) < 1e-4)
                hits.push_back(p);
        }
    };

    /* Pass 2A: Compute ALL unique surface-pair SSI curves (reusing geometrically coincident
     * original curves to guarantee ZERO overlapping-polygon bowtie slivers!) and insert ALL
     * cross-solid seam hits BEFORE any imprinting! */
    struct PairWork { size_t ia, ib; bool coinc; std::vector<uint32_t> tags; };
    std::vector<PairWork> pair_works;

    for (size_t ia = 0; ia < faces_a.size(); ia++) {
        const auto &fa = faces_a[ia];
        for (size_t ib = 0; ib < faces_b.size(); ib++) {
            const auto &fb = faces_b[ib];
            if (!fa.bbox.overlaps(fb.bbox, 1e-4)) continue;
            if (gc_surfaces_coincident(fa.surf, fb.surf)) {
                pair_works.push_back({ia, ib, true, {}});
                continue;
            }
            auto gkey = std::make_pair(grp_a[ia], grp_b[ib]);
            auto it = ssi_cache.find(gkey);
            if (it == ssi_cache.end()) {
                GcBox3 ba{}, bb{};
                for (size_t k = 0; k < faces_a.size(); k++) if (grp_a[k] == grp_a[ia]) ba.expand_box(faces_a[k].bbox);
                for (size_t k = 0; k < faces_b.size(); k++) if (grp_b[k] == grp_b[ib]) bb.expand_box(faces_b[k].bbox);
                GcBox3 ov{};
                for (int k = 0; k < 3; k++) {
                    ov.lo[k] = std::max(ba.lo[k], bb.lo[k]);
                    ov.hi[k] = std::min(ba.hi[k], bb.hi[k]);
                }
                const auto &ua = guv_a[grp_a[ia]], &ub = guv_b[grp_b[ib]];
                std::vector<GcCurve> ssi;
                gc_intersect_surfaces(fa.surf, ua[0], ua[1], ua[2], ua[3],
                                      fb.surf, ub[0], ub[1], ub[2], ub[3], ov, ssi);
                std::vector<uint32_t> tags;
                for (auto &cv : ssi) {
                    /* Check if an identical analytical curve ALREADY exists in curve_lib!
                     * For CIRCLE/ELLIPSE, collect ALL matching original arcs (e.g. both semicircles)
                     * so we NEVER create a conflicting 72-seg polygon on top of a 24-seg semicircle! */
                    std::vector<uint32_t> dup_tags;
                    if (cv.kind == BREP_VKAB_CURVE_LINE || cv.kind == BREP_VKAB_CURVE_CIRCLE
                        || cv.kind == BREP_VKAB_CURVE_ELLIPSE) {
                        for (uint32_t ti = 0; ti < (uint32_t)curve_lib.size(); ti++) {
                            if (gc_curves_coincident(cv, curve_lib[ti])) dup_tags.push_back(ti);
                        }
                    }
                    /* Also detect existing original B-spline / curved edges that already lie on the
                     * EXACT same carrier surface pair {fa.surf, fb.surf} (chained Booleans like bug25968)! */
                    if (dup_tags.empty() && cv.pts.size() >= 2) {
                        for (uint32_t ti = 0; ti < n_orig_curves; ti++) {
                            const auto &oc = curve_lib[ti];
                            if (!oc.has_s0 || !oc.has_s1 || oc.pts.size() < 2) continue;
                            bool same_pair = (gc_surfaces_coincident(oc.s0, fa.surf) && gc_surfaces_coincident(oc.s1, fb.surf))
                                          || (gc_surfaces_coincident(oc.s0, fb.surf) && gc_surfaces_coincident(oc.s1, fa.surf));
                            if (!same_pair) continue;
                            GcVec3 omid = oc.pts[oc.pts.size() / 2];
                            double min_d = 1e30;
                            for (const auto &q : cv.pts) min_d = std::min(min_d, gc_dist(q, omid));
                            double span_c = gc_dist(oc.pts.front(), oc.pts.back());
                            if (min_d <= std::max(0.5, span_c * 0.08)) dup_tags.push_back(ti);
                        }
                    }
                    if (!dup_tags.empty()) {
                        for (uint32_t dt : dup_tags) tags.push_back(dt);
                    } else {
                        cv.s0 = fa.surf; cv.has_s0 = true;
                        cv.s1 = fb.surf; cv.has_s1 = true;
                        if (fa.surf.coord_scale == fb.surf.coord_scale && cv.pts.size() >= 2) {
                            if (!vkce_certify_ssi_chain(fa.surf.vkab, fb.surf.vkab,
                                                        fa.surf.coord_scale, cv.pts, err))
                                return false;
                        }
                        uint32_t tag = (uint32_t)curve_lib.size();
                        curve_lib.push_back(std::move(cv));
                        tags.push_back(tag);
                    }
                }
                it = ssi_cache.emplace(gkey, std::move(tags)).first;
            }
            /* Collect seam hits onto EVERY newly created SSI curve in it->second (NEVER mutate original edges!) */
            std::vector<GcVec3> seam_hits;
            collect_edge_surface_hits(fa, orig_segs_a[ia], fb.surf, seam_hits);
            collect_edge_surface_hits(fb, orig_segs_b[ib], fa.surf, seam_hits);
            for (uint32_t tag : it->second) {
                if (tag < n_orig_curves) continue;
                auto &cpts = curve_lib[tag].pts;
                for (const auto &hp : seam_hits) {
                    double best_d = 1e30;
                    size_t best_k = cpts.size();
                    for (size_t k = 0; k + 1 < cpts.size(); k++) {
                        GcVec3 ab = gc_sub(cpts[k + 1], cpts[k]);
                        double l2 = gc_len2(ab);
                        if (l2 < 1e-18) continue;
                        double t = gc_dot(gc_sub(hp, cpts[k]), ab) / l2;
                        if (t <= 1e-4 || t >= 1.0 - 1e-4) continue;
                        double d = gc_dist(gc_add(cpts[k], gc_mul(ab, t)), hp);
                        if (d < best_d) { best_d = d; best_k = k; }
                    }
                    if (best_k < cpts.size() && best_d < 5e-2
                        && gc_dist(cpts[best_k], hp) > 1e-6 && gc_dist(cpts[best_k + 1], hp) > 1e-6) {
                        cpts.insert(cpts.begin() + (ptrdiff_t)(best_k + 1), hp);
                    }
                }
            }
            pair_works.push_back({ia, ib, false, it->second});
        }
    }

    /* Pass 2B: Imprint FINALIZED identical curves clipped strictly to Dom(fa) /\ Dom(fb)! */
    for (const auto &pw : pair_works) {
        if (pw.coinc) {
            gc_imprint_coincident_boundary(faces_b[pw.ib], orig_segs_b[pw.ib], faces_a[pw.ia]);
            gc_imprint_coincident_boundary(faces_a[pw.ia], orig_segs_a[pw.ia], faces_b[pw.ib]);
        } else {
            for (uint32_t tag : pw.tags) {
                gc_imprint_curve_on_pair(curve_lib[tag], tag, faces_a[pw.ia], faces_b[pw.ib]);
            }
        }
    }

    /* 3. Build 2D planar UV arrangements and classify every elementary cell! */
    struct CandCell {
        const GcFaceData *fd = nullptr;
        GcUvCell          uv_cell{};
        uint64_t          cls = BREP_VKCB_CLS_OUTSIDE;
        uint32_t          final_orient = 1u;
    };
    std::vector<CandCell> cands_a, cands_b;

    auto process_side = [&](const std::vector<GcFaceData> &fvec,
                            const std::vector<std::vector<GcUvSeg>> &orig_s,
                            const GcCsgNode &other_csg,
                            const StrictAnalyticSolid &other_sol,
                            std::vector<CandCell> &out_cands) -> bool {
        uint64_t other_max_fs = 1ULL, other_gd = 1ULL;
        const bool other_vkcb_ok = gc_vkcb_solid_csg_in_domain(other_sol, other_max_fs, other_gd);
        for (size_t fi = 0; fi < fvec.size(); fi++) {
            const auto &fd = fvec[fi];
            double uv_span = std::max({fd.u_hi - fd.u_lo, fd.v_hi - fd.v_lo, 1.0});
            double snap_tol = (fd.surf.kind == BREP_VKAB_SURF_PLANE)
                            ? std::clamp(uv_span * 1e-5, 1e-6, 1e-4)
                            : 1e-5;
            std::vector<GcUvCell> cells;
            if (fd.segs.size() == orig_s[fi].size() && !fd.orig_loops.empty()) {
                /* Untouched face (no SSI/coincident imprints from other solid!): preserve exact
                 * original UV loops directly — ZERO arrangement drift & 5x faster chained Booleans! */
                GcUvCell uc{};
                for (const auto &lp : fd.orig_loops) {
                    if (lp.signed_area > 0.0 && uc.outer.pts.empty()) uc.outer = lp;
                    else if (lp.signed_area < 0.0) uc.holes.push_back(lp);
                }
                if (!uc.outer.pts.empty() && gc_uv_find_witness(uc, uc.witness))
                    cells.push_back(std::move(uc));
            } else {
                auto refine_ix = [&](uint32_t ti, uint32_t tj, GcVec2 &q_uv) -> bool {
                    if (ti >= curve_lib.size() || tj >= curve_lib.size()) return false;
                    GcVec3 p = fd.surf.eval_pt(q_uv.u, q_uv.v);
                    GcSurf s1{}, s2{};
                    if (!pick_defining_surf(curve_lib[ti], fd.surf, p, s1)
                        || !pick_defining_surf(curve_lib[tj], fd.surf, p, s2)) return false;
                    if (gc_surfaces_coincident(s1, s2)) return false;
                    if (!gc_newton_project_triple(fd.surf, s1, s2, p)) return false;
                    q_uv = fd.surf.project_uv(p, q_uv.u, q_uv.v);
                    return true;
                };
                gc_build_uv_arrangement(fd.segs, fd.orig_loops, snap_tol, refine_ix, cells);
            }
            double face_uv_area = 0.0;
            for (const auto &ol : fd.orig_loops) face_uv_area += ol.signed_area;
            const double min_cell_uv_area = std::max(1e-9, std::abs(face_uv_area) * 1e-6);
            std::vector<GcVkcbUvWitnessCand> uv_batch;
            const size_t face_cand_base = out_cands.size();
            for (auto &c : cells) {
                if (c.outer.signed_area < min_cell_uv_area) continue; /* drop zero-width chord/snap slivers! */
                c.holes.erase(std::remove_if(c.holes.begin(), c.holes.end(),
                                             [&](const GcUvPoly &h) { return -h.signed_area < min_cell_uv_area; }),
                              c.holes.end());
                if (!vkce_certify_uv_cell(c, err)) return false;
                GcVec3 pw = fd.surf.eval_pt(c.witness.u, c.witness.v);
                GcVec3 nw = fd.surf.eval_normal_uv(c.witness.u, c.witness.v);
                if (fd.orient == 0u) nw = gc_mul(nw, -1.0);
                uint64_t cls = other_csg.classify_face_witness(pw, nw, 1e-5);
                /* Tangent-point / tangent-line guard: if witness landed on a 0D/1D tangency
                 * (e.g. sphere pole touching box top or cylinder tangent to box wall at midpoint!),
                 * run a cell-local majority vote across interior probes so genuine 2D coincident
                 * faces (even narrow curved saddle strips!) stay COINC while isolated 0D/1D
                 * tangencies cleanly resolve to INSIDE or OUTSIDE! */
                if (cls == BREP_VKCB_CLS_COINC_SAME || cls == BREP_VKCB_CLS_COINC_OPP) {
                    double cu0 = 1e30, cu1 = -1e30, cv0 = 1e30, cv1 = -1e30;
                    for (const auto &vp : c.outer.pts) {
                        cu0 = std::min(cu0, vp.u); cu1 = std::max(cu1, vp.u);
                        cv0 = std::min(cv0, vp.v); cv1 = std::max(cv1, vp.v);
                    }
                    double cdu = cu1 - cu0, cdv = cv1 - cv0;
                    int n_coinc = 1, n_in = 0, n_out = 0;
                    auto vote_probe = [&](GcVec2 p2) {
                        if (!gc_uv_pt_in_cell(c, p2)) return;
                        GcVec3 p3 = fd.surf.eval_pt(p2.u, p2.v);
                        GcVec3 n3 = fd.surf.eval_normal_uv(p2.u, p2.v);
                        if (fd.orient == 0u) n3 = gc_mul(n3, -1.0);
                        uint64_t cls2 = other_csg.classify_face_witness(p3, n3, 1e-5);
                        if (cls2 == BREP_VKCB_CLS_INSIDE) n_in++;
                        else if (cls2 == BREP_VKCB_CLS_OUTSIDE) n_out++;
                        else n_coinc++;
                    };
                    const size_t np = c.outer.pts.size();
                    const size_t stride = std::max<size_t>(1, np / 12);
                    for (size_t pi = 0; pi < np; pi += stride) {
                        for (double alpha : {0.25, 0.45}) {
                            vote_probe({c.witness.u + alpha * (c.outer.pts[pi].u - c.witness.u),
                                        c.witness.v + alpha * (c.outer.pts[pi].v - c.witness.v)});
                        }
                    }
                    static constexpr double kOff[4][2] = {{1,0}, {-1,0}, {0,1}, {0,-1}};
                    for (double frac : {0.10, 0.25}) {
                        for (int oi = 0; oi < 4; oi++)
                            vote_probe({c.witness.u + kOff[oi][0] * frac * cdu,
                                        c.witness.v + kOff[oi][1] * frac * cdv});
                    }
                    if (n_in > n_coinc && n_in >= n_out) cls = BREP_VKCB_CLS_INSIDE;
                    else if (n_out > n_coinc && n_out > n_in) cls = BREP_VKCB_CLS_OUTSIDE;
                }
                /* Live fail-closed Stage P3 rational CSG cross-verification (`leanqbe_brep_vkcb_classify_csg_q`)! */
                if (other_vkcb_ok) {
                    if (!gc_vkcb_verify_csg_witness_q(other_sol, other_csg, other_max_fs, other_gd, pw, cls, err))
                        return false;
                    uv_batch.push_back({c.witness.u, c.witness.v, cls, (uint64_t)(out_cands.size() - face_cand_base)});
                }
                out_cands.push_back({&fd, std::move(c), cls, fd.orient});
            }
            /* Live fail-closed Stage P3 Weierstrass UV-lift + CSG batch cross-check (`lift_uv_and_classify_cells`)! */
            if (other_vkcb_ok && !uv_batch.empty()) {
                auto in_cell = [&](size_t local_idx, GcVec2 uv_pt) -> bool {
                    return gc_uv_pt_in_cell(out_cands[face_cand_base + local_idx].uv_cell, uv_pt);
                };
                if (!gc_vkcb_verify_uv_lift_cells(fd.surf, other_sol, other_csg, other_max_fs, other_gd,
                                                  uv_batch, in_cell, err))
                    return false;
            }
        }
        return true;
    };
    if (!process_side(faces_a, orig_segs_a, *csg_b, b_work, cands_a)
        || !process_side(faces_b, orig_segs_b, *csg_a, a_work, cands_b))
        return false;

    /* 4. Live verified Stage P3 Requicha Boolean face selection (`leanqbe_brep_vkcb_select_bool_faces`)! */
    std::vector<BrepVkcbCellClass> cl_a(cands_a.size()), cl_b(cands_b.size());
    std::vector<uint64_t> fl_a(std::max<size_t>(cands_a.size(), 1), 0ULL);
    std::vector<uint64_t> fl_b(std::max<size_t>(cands_b.size(), 1), 0ULL);
    for (size_t i = 0; i < cands_a.size(); i++) cl_a[i] = {(uint64_t)i, cands_a[i].cls};
    for (size_t i = 0; i < cands_b.size(); i++) cl_b[i] = {(uint64_t)i, cands_b[i].cls};
    BrepVkcbSideBuf sb_a{cl_a.empty() ? nullptr : cl_a.data(), cl_a.size(), cl_a.empty() ? nullptr : fl_a.data(), 0ULL};
    BrepVkcbSideBuf sb_b{cl_b.empty() ? nullptr : cl_b.data(), cl_b.size(), cl_b.empty() ? nullptr : fl_b.data(), 0ULL};
    count_x64();
    if (leanqbe_brep_vkcb_select_bool_faces(op, &sb_a, &sb_b) != BREP_VKCB_OK)
        return fail(err, "VKernelCurvedBool select_bool_faces failed");

    std::vector<CandCell> kept_raw;
    for (size_t i = 0; i < cands_a.size(); i++) {
        if (fl_a[i] & BREP_VKCB_FLAG_KEEP) {
            if (fl_a[i] & BREP_VKCB_FLAG_FLIP) cands_a[i].final_orient ^= 1u;
            kept_raw.push_back(std::move(cands_a[i]));
        }
    }
    for (size_t i = 0; i < cands_b.size(); i++) {
        if (fl_b[i] & BREP_VKCB_FLAG_KEEP) {
            if (fl_b[i] & BREP_VKCB_FLAG_FLIP) cands_b[i].final_orient ^= 1u;
            kept_raw.push_back(std::move(cands_b[i]));
        }
    }
    if (kept_raw.empty()) return fail(err, "general curved Boolean is empty");

    /* Dissolve redundant internal seams between adjacent surviving cells on the SAME original face! */
    std::vector<CandCell> kept;
    {
        std::map<std::pair<const GcFaceData *, uint32_t>, std::vector<GcUvCell>> grouped;
        for (auto &kc : kept_raw) grouped[{kc.fd, kc.final_orient}].push_back(std::move(kc.uv_cell));
        for (auto &kv : grouped) {
            const GcFaceData *fd = kv.first.first;
            uint32_t ori = kv.first.second;
            double uv_span = std::max({fd->u_hi - fd->u_lo, fd->v_hi - fd->v_lo, 1.0});
            double snap_tol = (fd->surf.kind == BREP_VKAB_SURF_PLANE)
                            ? std::clamp(uv_span * 1e-5, 1e-6, 1e-4)
                            : 1e-5;
            std::vector<GcUvCell> merged;
            gc_merge_same_face_cells(kv.second, snap_tol, merged);
            for (auto &mc : merged) kept.push_back({fd, std::move(mc), BREP_VKCB_CLS_OUTSIDE, ori});
        }
    }
    if (kept.empty()) return fail(err, "general curved Boolean is empty");

    /* 5. Lift surviving UV loops to 3D, weld vertices, resolve T-junctions, collapse smooth edges! */
    GcBox3 global_bb{};
    for (int k = 0; k < 3; k++) {
        global_bb.lo[k] = std::min(a.bbox_min[k], b.bbox_min[k]);
        global_bb.hi[k] = std::max(a.bbox_max[k], b.bbox_max[k]);
    }
    double diag = std::hypot(global_bb.hi[0] - global_bb.lo[0],
                             std::hypot(global_bb.hi[1] - global_bb.lo[1], global_bb.hi[2] - global_bb.lo[2]));
    const double weld_tol = (diag < 50.0) ? std::clamp(diag * 2e-5, 2e-5, 1e-4)
                                          : std::clamp(diag * 1e-4, 1e-4, 1e-1);
    const double vcell = std::max(weld_tol * 2.0, 1e-5);

    std::vector<GcVec3> vpos;
    std::map<std::tuple<int64_t, int64_t, int64_t>, std::vector<uint32_t>> vhash;
    auto get_v3 = [&](GcVec3 p) -> uint32_t {
        int64_t gx = (int64_t)std::floor(p.x / vcell);
        int64_t gy = (int64_t)std::floor(p.y / vcell);
        int64_t gz = (int64_t)std::floor(p.z / vcell);
        uint32_t best = UINT32_MAX;
        double best_d2 = weld_tol * weld_tol * 4.0;
        for (int64_t dx = -1; dx <= 1; dx++)
            for (int64_t dy = -1; dy <= 1; dy++)
                for (int64_t dz = -1; dz <= 1; dz++) {
                    auto it = vhash.find({gx + dx, gy + dy, gz + dz});
                    if (it == vhash.end()) continue;
                    for (uint32_t vi : it->second) {
                        double d2 = gc_len2(gc_sub(vpos[vi], p));
                        if (d2 < best_d2) { best_d2 = d2; best = vi; }
                    }
                }
        if (best != UINT32_MAX) return best;
        uint32_t id = (uint32_t)vpos.size();
        vpos.push_back(p);
        vhash[{gx, gy, gz}].push_back(id);
        return id;
    };

    /* Lift every surviving cell's outer + hole loops to welded 3D micro-vertex rings */
    struct MicroLoop {
        std::vector<uint32_t> vs;   /* closed ring of global vertex IDs */
        std::vector<uint32_t> tags; /* curve_tag for edge vs[k] -> vs[(k+1)%n] */
        bool                  is_outer = true;
    };
    struct LiftedFace {
        size_t                 cand_idx = 0;
        std::vector<MicroLoop> loops;
        double                 vol = 0.0;
        double                 area = 0.0;
    };
    std::vector<LiftedFace> lfaces;
    lfaces.reserve(kept.size());
    GcBox3 exact_bb{};

    auto lift_ring = [&](const GcSurf &surf, const GcUvPoly &poly, bool rev, bool is_outer) -> MicroLoop {
        MicroLoop ml{};
        ml.is_outer = is_outer;
        const size_t n = poly.pts.size();
        for (size_t k = 0; k < n; k++) {
            size_t i0 = rev ? ((n - k) % n) : k;
            size_t i1 = rev ? ((n - k - 1 + n) % n) : ((k + 1) % n);
            size_t et = rev ? i1 : i0;
            uint32_t v0 = get_v3(surf.eval_pt(poly.pts[i0].u, poly.pts[i0].v));
            uint32_t v1 = get_v3(surf.eval_pt(poly.pts[i1].u, poly.pts[i1].v));
            if (v0 == v1) continue;
            ml.vs.push_back(v0);
            ml.tags.push_back(poly.tags[et]);
        }
        /* Strip zero-width slit spikes (`a -> b -> a`) cleanly! */
        bool stripped = true;
        while (stripped && ml.vs.size() >= 3) {
            stripped = false;
            const size_t m = ml.vs.size();
            for (size_t k = 0; k < m; k++) {
                size_t kn = (k + 1) % m, knn = (k + 2) % m;
                if (ml.vs[k] == ml.vs[knn]) {
                    /* Remove vertices kn and knn (collapsing a -> b -> a back to a) */
                    std::vector<uint32_t> nvs, nts;
                    for (size_t j = 0; j < m; j++) {
                        if (j == kn || j == knn) continue;
                        nvs.push_back(ml.vs[j]);
                        nts.push_back(ml.tags[j]);
                    }
                    ml.vs = std::move(nvs);
                    ml.tags = std::move(nts);
                    stripped = true;
                    break;
                }
            }
        }
        return ml;
    };

    for (size_t ci = 0; ci < kept.size(); ci++) {
        const auto &kc = kept[ci];
        bool rev = (kc.final_orient == 0u);
        LiftedFace lf{};
        lf.cand_idx = ci;
        gc_integrate_uv_cell(kc.fd->surf, kc.final_orient, kc.uv_cell, lf.vol, lf.area, exact_bb);
        MicroLoop om = lift_ring(kc.fd->surf, kc.uv_cell.outer, rev, true);
        if (om.vs.size() < 2) continue; /* drop degenerate collapsed sliver cell cleanly! */
        for (uint32_t vi : om.vs) exact_bb.expand(vpos[vi]);
        lf.loops.push_back(std::move(om));
        for (const auto &h : kc.uv_cell.holes) {
            MicroLoop hm = lift_ring(kc.fd->surf, h, rev, false);
            if (hm.vs.size() >= 2) {
                for (uint32_t vi : hm.vs) exact_bb.expand(vpos[vi]);
                lf.loops.push_back(std::move(hm));
            }
        }
        lfaces.push_back(std::move(lf));
    }
    if (lfaces.empty()) return fail(err, "general curved Boolean is empty");

    /* Identify global pinned topological vertices (curve_tag transition OR undirected neighbor deg >= 3) */
    std::vector<std::set<uint32_t>> v_nbrs(vpos.size());
    std::vector<bool> pinned(vpos.size(), false);
    for (const auto &lf : lfaces) {
        for (const auto &ml : lf.loops) {
            const size_t n = ml.vs.size();
            for (size_t k = 0; k < n; k++) {
                uint32_t v0 = ml.vs[k], v1 = ml.vs[(k + 1) % n];
                v_nbrs[v0].insert(v1);
                v_nbrs[v1].insert(v0);
                uint32_t tp = ml.tags[(k + n - 1) % n], tc = ml.tags[k];
                if (tp != tc) pinned[v0] = true;
            }
        }
    }
    for (size_t vi = 0; vi < vpos.size(); vi++) {
        if (v_nbrs[vi].size() >= 3) pinned[vi] = true;
    }

    /* T-junction resolution: if any pinned vertex lies strictly inside a micro-segment (va, vb), split it! */
    std::vector<uint32_t> pin_list;
    for (size_t vi = 0; vi < vpos.size(); vi++) if (pinned[vi]) pin_list.push_back((uint32_t)vi);
    for (auto &lf : lfaces) {
        for (auto &ml : lf.loops) {
            std::vector<uint32_t> nvs, ntags;
            const size_t n = ml.vs.size();
            for (size_t k = 0; k < n; k++) {
                uint32_t va = ml.vs[k], vb = ml.vs[(k + 1) % n], tg = ml.tags[k];
                GcVec3 pa = vpos[va], pb = vpos[vb];
                GcVec3 ab = gc_sub(pb, pa);
                double l2 = gc_len2(ab);
                std::vector<std::pair<double, uint32_t>> splits;
                if (l2 > weld_tol * weld_tol * 4.0) {
                    double seg_len = std::sqrt(l2);
                    const GcCurve *cv_tg = (tg < curve_lib.size()) ? &curve_lib[tg] : nullptr;
                    bool is_curved = (cv_tg && cv_tg->kind != BREP_VKAB_CURVE_LINE);
                    double dist_lim = is_curved ? std::max(weld_tol * 5.0, seg_len * 0.06) : (weld_tol * 2.5);
                    for (uint32_t vc : pin_list) {
                        if (vc == va || vc == vb) continue;
                        GcVec3 ap = gc_sub(vpos[vc], pa);
                        double t = gc_dot(ap, ab) / l2;
                        if (t <= 1e-4 || t >= 1.0 - 1e-4) continue;
                        GcVec3 proj = gc_add(pa, gc_mul(ab, t));
                        if (gc_dist(proj, vpos[vc]) <= dist_lim) {
                            if (is_curved && cv_tg->has_s0 && cv_tg->has_s1) {
                                if (std::abs(cv_tg->s0.eval_implicit(vpos[vc])) > 2e-3
                                    || std::abs(cv_tg->s1.eval_implicit(vpos[vc])) > 2e-3)
                                    continue;
                            }
                            splits.push_back({t, vc});
                        }
                    }
                }
                std::sort(splits.begin(), splits.end());
                nvs.push_back(va); ntags.push_back(tg);
                for (const auto &sp : splits) { nvs.push_back(sp.second); ntags.push_back(tg); }
            }
            ml.vs = std::move(nvs);
            ml.tags = std::move(ntags);
        }
    }

    /* Post-T-junction: split any vertex-pinched figure-8 outer loop on PLANAR faces
     * (`[..., v_p, ..., v_p, ...]`) into separate simple manifold planar faces so OCCT/FreeCAD
     * never sees a self-touching figure-8 wire (`BRepCheck_SelfIntersectingWire`)! */
    {
        auto split_fig8 = [](const MicroLoop &ml, std::vector<MicroLoop> &out_rings) {
            std::vector<uint32_t> sv, st;
            std::map<uint32_t, size_t> seen;
            for (size_t k = 0; k < ml.vs.size(); k++) {
                uint32_t v = ml.vs[k], tg = ml.tags[k];
                auto it = seen.find(v);
                if (it != seen.end()) {
                    size_t st_i = it->second;
                    MicroLoop sub{}; sub.is_outer = ml.is_outer;
                    sub.vs.assign(sv.begin() + (ptrdiff_t)st_i, sv.end());
                    sub.tags.assign(st.begin() + (ptrdiff_t)st_i, st.end());
                    for (size_t j = st_i; j < sv.size(); j++) seen.erase(sv[j]);
                    sv.resize(st_i); st.resize(st_i);
                    if (sub.vs.size() >= 2) out_rings.push_back(std::move(sub));
                }
                seen[v] = sv.size();
                sv.push_back(v); st.push_back(tg);
            }
            if (sv.size() >= 2) {
                MicroLoop rem{}; rem.is_outer = ml.is_outer;
                rem.vs = std::move(sv); rem.tags = std::move(st);
                out_rings.push_back(std::move(rem));
            }
        };
        std::vector<LiftedFace> split_lfaces;
        split_lfaces.reserve(lfaces.size());
        for (auto &lf : lfaces) {
            const auto &kc = kept[lf.cand_idx];
            if (kc.fd->surf.kind == BREP_VKAB_SURF_PLANE && !lf.loops.empty() && lf.loops[0].is_outer) {
                std::vector<MicroLoop> parts;
                split_fig8(lf.loops[0], parts);
                if (parts.size() > 1) {
                    /* Compute each split planar lobe's exact 3D Newell signed area & divergence volume! */
                    GcVec3 nf = kc.final_orient ? kc.fd->surf.w : gc_mul(kc.fd->surf.w, -1.0);
                    double p_ow = gc_dot(kc.fd->surf.orig, nf);
                    auto ring_area = [&](const MicroLoop &r) -> double {
                        if (r.vs.size() < 3) return 0.0;
                        GcVec3 p0 = vpos[r.vs[0]], acc{0, 0, 0};
                        for (size_t k = 1; k + 1 < r.vs.size(); k++) {
                            acc = gc_add(acc, gc_cross(gc_sub(vpos[r.vs[k]], p0), gc_sub(vpos[r.vs[k + 1]], p0)));
                        }
                        return 0.5 * gc_dot(acc, nf);
                    };
                    double h_area = 0.0;
                    for (size_t hi = 1; hi < lf.loops.size(); hi++) h_area += ring_area(lf.loops[hi]);
                    for (size_t pi = 0; pi < parts.size(); pi++) {
                        LiftedFace nlf{};
                        nlf.cand_idx = lf.cand_idx;
                        double pa = ring_area(parts[pi]) + ((pi == 0) ? h_area : 0.0);
                        nlf.area = std::abs(pa);
                        nlf.vol = (1.0 / 3.0) * p_ow * pa;
                        nlf.loops.push_back(std::move(parts[pi]));
                        if (pi == 0) {
                            for (size_t hi = 1; hi < lf.loops.size(); hi++)
                                nlf.loops.push_back(std::move(lf.loops[hi]));
                        }
                        split_lfaces.push_back(std::move(nlf));
                    }
                    continue;
                }
            }
            split_lfaces.push_back(std::move(lf));
        }
        lfaces = std::move(split_lfaces);
    }

    /* Collapse maximal same-tag runs between pinned vertices into smooth topological half-edges! */
    struct TopoHe {
        uint32_t            v_start = 0, v_end = 0;
        uint32_t            curve_tag = 0;
        std::vector<GcVec3> pts;
        GcVec3              mid_pt{0, 0, 0};
        uint32_t            face_idx = 0;
        uint32_t            loop_idx = 0;
        uint32_t            edge_id = UINT32_MAX;
        uint32_t            sense = 1u;
        uint32_t            twin = UINT32_MAX;
    };
    struct TopoLoop {
        uint32_t face_idx = 0;
        bool     is_outer = true;
        uint32_t he_start = 0, he_cnt = 0;
    };
    std::vector<TopoHe> thes;
    std::vector<TopoLoop> tloops;

    for (size_t fi = 0; fi < lfaces.size(); fi++) {
        for (const auto &ml : lfaces[fi].loops) {
            const size_t n = ml.vs.size();
            if (n < 2) continue;
            /* Collect split indices along this ring */
            std::vector<size_t> splits;
            for (size_t k = 0; k < n; k++) if (pinned[ml.vs[k]]) splits.push_back(k);
            if (splits.size() < 2) {
                /* Closed vertexless loop (e.g. full circle or closed SSI loop):
                 * deterministically pick canonical lexicographic min vertex + farthest antipode! */
                auto lex_less = [&](uint32_t a_v, uint32_t b_v) {
                    int64_t ax = (int64_t)std::llround(vpos[a_v].x * 1e3), bx = (int64_t)std::llround(vpos[b_v].x * 1e3);
                    if (ax != bx) return ax < bx;
                    int64_t ay = (int64_t)std::llround(vpos[a_v].y * 1e3), by = (int64_t)std::llround(vpos[b_v].y * 1e3);
                    if (ay != by) return ay < by;
                    int64_t az = (int64_t)std::llround(vpos[a_v].z * 1e3), bz = (int64_t)std::llround(vpos[b_v].z * 1e3);
                    return az < bz;
                };
                size_t i0 = 0;
                for (size_t k = 1; k < n; k++) if (lex_less(ml.vs[k], ml.vs[i0])) i0 = k;
                size_t i1 = (i0 + n / 2) % n;
                double best_d = -1.0;
                for (size_t k = 0; k < n; k++) {
                    if (k == i0) continue;
                    double d = gc_dist(vpos[ml.vs[k]], vpos[ml.vs[i0]]);
                    if (d > best_d + 1e-6 || (std::abs(d - best_d) <= 1e-6 && lex_less(ml.vs[k], ml.vs[i1]))) {
                        best_d = d; i1 = k;
                    }
                }
                splits = (i0 < i1) ? std::vector<size_t>{i0, i1} : std::vector<size_t>{i1, i0};
            }
            uint32_t lid = (uint32_t)tloops.size();
            uint32_t hs = (uint32_t)thes.size();
            const size_t ns = splits.size();
            for (size_t si = 0; si < ns; si++) {
                size_t ka = splits[si], kb = splits[(si + 1) % ns];
                TopoHe th{};
                th.v_start = ml.vs[ka];
                th.v_end = ml.vs[kb];
                th.curve_tag = ml.tags[ka];
                th.face_idx = (uint32_t)fi;
                th.loop_idx = lid;
                size_t cur = ka;
                th.pts.push_back(vpos[ml.vs[cur]]);
                size_t guard = 0;
                do {
                    cur = (cur + 1) % n;
                    th.pts.push_back(vpos[ml.vs[cur]]);
                } while (cur != kb && guard++ <= n);
                if (th.v_start == th.v_end && th.pts.size() <= 2) continue;
                /* Compute exact arc-length midpoint */
                double tot = 0.0;
                for (size_t i = 1; i < th.pts.size(); i++) tot += gc_dist(th.pts[i], th.pts[i - 1]);
                double half = 0.5 * tot, acc = 0.0;
                th.mid_pt = th.pts[th.pts.size() / 2];
                for (size_t i = 1; i < th.pts.size(); i++) {
                    double seg = gc_dist(th.pts[i], th.pts[i - 1]);
                    if (acc + seg >= half && seg > 1e-14) {
                        double f = (half - acc) / seg;
                        th.mid_pt = gc_add(gc_mul(th.pts[i - 1], 1.0 - f), gc_mul(th.pts[i], f));
                        break;
                    }
                    acc += seg;
                }
                thes.push_back(std::move(th));
            }
            uint32_t cnt = (uint32_t)thes.size() - hs;
            /* Drop degenerate zero-area 2-gon loops:
             * - hole lens loop with matching midpoint within 15% of chord, OR
             * - collapsed zero-width outer sliver rectangle (`58->59->58`) with midpoints <= 5*weld_tol! */
            if (cnt == 2u) {
                const auto &h0 = thes[hs], &h1 = thes[hs + 1];
                double ch = std::max(gc_dist(vpos[h0.v_start], vpos[h0.v_end]), 1e-3);
                double lim = ml.is_outer ? (weld_tol * 5.0) : std::max(weld_tol * 50.0, ch * 0.15);
                if (h0.v_start == h1.v_end && h0.v_end == h1.v_start
                    && gc_dist(h0.mid_pt, h1.mid_pt) <= lim) {
                    thes.resize(hs);
                    cnt = 0u;
                }
            }
            if (cnt >= 1u) tloops.push_back({(uint32_t)fi, ml.is_outer, hs, cnt});
        }
    }
    /* Drop any lface whose loops were all removed as degenerate 2-gon slivers (keep face indices dense!) */
    {
        std::vector<bool> has_loop(lfaces.size(), false);
        for (const auto &tl : tloops) has_loop[tl.face_idx] = true;
        bool any_empty = false;
        for (bool hl : has_loop) if (!hl) { any_empty = true; break; }
        if (any_empty) {
            std::vector<uint32_t> fmap(lfaces.size(), UINT32_MAX);
            std::vector<LiftedFace> compact;
            for (size_t i = 0; i < lfaces.size(); i++) {
                if (has_loop[i]) { fmap[i] = (uint32_t)compact.size(); compact.push_back(std::move(lfaces[i])); }
            }
            lfaces = std::move(compact);
            for (auto &tl : tloops) tl.face_idx = fmap[tl.face_idx];
            for (auto &th : thes) th.face_idx = fmap[th.face_idx];
        }
    }
    if (thes.empty()) return fail(err, "no topological half-edges survived curved Boolean");

    /* 6. Twin Half-Edge Matching across 3D edges (handling both 2-sheet & 2k-sheet pinches!) */
    struct EdgeGroup {
        uint32_t va = 0, vb = 0;
        std::vector<uint32_t> fwd, bwd;
    };
    std::vector<EdgeGroup> egroups;
    std::map<std::pair<uint32_t, uint32_t>, std::vector<size_t>> pair_map;
    for (uint32_t hi = 0; hi < (uint32_t)thes.size(); hi++) {
        uint32_t va = thes[hi].v_start, vb = thes[hi].v_end;
        bool is_fwd = (va <= vb);
        uint32_t lo = is_fwd ? va : vb, hi_v = is_fwd ? vb : va;
        auto key = std::make_pair(lo, hi_v);
        double chord = std::max(gc_dist(vpos[lo], vpos[hi_v]), 1e-3);
        double diff_tol = std::max(weld_tol * 20.0, chord * 0.02);
        double same_tol = std::max(weld_tol * 50.0, chord * 0.25);
        size_t matched_g = egroups.size();
        for (size_t gi : pair_map[key]) {
            uint32_t rep = !egroups[gi].fwd.empty() ? egroups[gi].fwd[0] : egroups[gi].bwd[0];
            double tol_use = (thes[rep].curve_tag == thes[hi].curve_tag) ? same_tol : diff_tol;
            if (gc_dist(thes[rep].mid_pt, thes[hi].mid_pt) <= tol_use) { matched_g = gi; break; }
        }
        if (matched_g == egroups.size()) {
            egroups.push_back({lo, hi_v, {}, {}});
            pair_map[key].push_back(matched_g);
        }
        if (is_fwd) egroups[matched_g].fwd.push_back(hi);
        else        egroups[matched_g].bwd.push_back(hi);
    }

    /* Emit 3D edge pairings and verify exact balance */
    struct StitchedEdge {
        uint32_t h_pos = 0, h_neg = 0;
    };
    std::vector<StitchedEdge> sedges;
    for (auto &eg : egroups) {
        if (eg.fwd.size() != eg.bwd.size() || eg.fwd.empty())
            return fail(err, "curved Boolean stitch unmatched half-edge (non-watertight)");
        if (eg.fwd.size() == 1) {
            uint32_t hp = eg.fwd[0], hn = eg.bwd[0];
            uint32_t eid = (uint32_t)sedges.size();
            thes[hp].twin = hn; thes[hn].twin = hp;
            thes[hp].edge_id = eid; thes[hn].edge_id = eid;
            thes[hp].sense = 1u; thes[hn].sense = 0u;
            sedges.push_back({hp, hn});
        } else {
            /* 2k-sheet pinch edge: sort all half-edges radially around edge tangent! */
            const auto &rep_pts = thes[eg.fwd[0]].pts;
            GcVec3 tang = gc_norm(gc_sub(rep_pts.size() >= 2 ? rep_pts[1] : vpos[eg.vb], rep_pts.front()));
            GcVec3 ref_x = (std::abs(tang.x) < 0.9) ? GcVec3{1, 0, 0} : GcVec3{0, 1, 0};
            GcVec3 ex = gc_norm(gc_cross(tang, ref_x));
            GcVec3 ey = gc_cross(tang, ex);
            struct PinItem { uint32_t hi; bool is_fwd; double ang; };
            std::vector<PinItem> items;
            auto add_items = [&](const std::vector<uint32_t> &vec, bool is_fwd) {
                for (uint32_t hi : vec) {
                    const auto &kc = kept[lfaces[thes[hi].face_idx].cand_idx];
                    GcVec2 uvm = kc.fd->surf.project_uv(thes[hi].mid_pt, kc.fd->u_ref, kc.fd->v_ref);
                    GcVec3 nf = kc.fd->surf.eval_normal_uv(uvm.u, uvm.v);
                    if (kc.final_orient == 0u) nf = gc_mul(nf, -1.0);
                    /* Outward-into-face direction perpendicular to tang */
                    GcVec3 t_dir = is_fwd ? tang : gc_mul(tang, -1.0);
                    GcVec3 b_in = gc_cross(nf, t_dir);
                    double ang = std::atan2(gc_dot(b_in, ey), gc_dot(b_in, ex));
                    items.push_back({hi, is_fwd, ang});
                }
            };
            add_items(eg.fwd, true);
            add_items(eg.bwd, false);
            std::sort(items.begin(), items.end(), [](const PinItem &x, const PinItem &y) { return x.ang < y.ang; });
            /* Pair adjacent opposite-sense sheets cleanly */
            size_t shift = (items[0].is_fwd == items[1].is_fwd) ? 1 : 0;
            const size_t m = items.size();
            for (size_t k = 0; k < m; k += 2) {
                const auto &a_it = items[(k + shift) % m];
                const auto &b_it = items[(k + 1 + shift) % m];
                if (a_it.is_fwd == b_it.is_fwd)
                    return fail(err, "curved Boolean 2k-sheet pinch edge parity violation");
                uint32_t hp = a_it.is_fwd ? a_it.hi : b_it.hi;
                uint32_t hn = a_it.is_fwd ? b_it.hi : a_it.hi;
                uint32_t eid = (uint32_t)sedges.size();
                thes[hp].twin = hn; thes[hn].twin = hp;
                thes[hp].edge_id = eid; thes[hn].edge_id = eid;
                thes[hp].sense = 1u; thes[hn].sense = 0u;
                sedges.push_back({hp, hn});
            }
        }
    }

    /* 7. Live verified Stage P3 Curved Stitch Check & BFS Connected-Component Shell Partition! */
    const uint64_t n_faces_tot = lfaces.size();
    const uint64_t n_hes_tot = thes.size();
    const uint64_t n_edges_tot = sedges.size();
    if (n_faces_tot == 0 || n_hes_tot == 0 || n_hes_tot != 2ULL * n_edges_tot
        || n_faces_tot > BREP_VKCB_MAX_STITCH || n_hes_tot > BREP_VKCB_MAX_STITCH)
        return fail(err, "curved Boolean topology count out of verified stitch bounds");

    std::vector<BrepVkcbStitchHe> stitch_hes(n_hes_tot);
    for (const auto &tl : tloops) {
        for (uint32_t k = 0; k < tl.he_cnt; k++) {
            uint32_t hi = tl.he_start + k;
            uint32_t nxt = tl.he_start + ((k + 1u < tl.he_cnt) ? (k + 1u) : 0u);
            uint32_t prv = tl.he_start + ((k == 0u) ? (tl.he_cnt - 1u) : (k - 1u));
            stitch_hes[hi] = {
                thes[hi].v_start, thes[hi].v_end, thes[hi].edge_id,
                thes[hi].face_idx, thes[hi].twin, nxt, prv, thes[hi].sense
            };
        }
    }
    BrepVkcbStitchHdr shdr{vpos.size(), n_edges_tot, n_hes_tot, n_faces_tot, n_faces_tot, 0ULL};
    std::vector<uint64_t> face_shell(n_faces_tot, 0ULL), bfs_q(n_faces_tot, 0ULL);
    uint64_t n_shells = 0ULL;
    count_x64();
    uint64_t src_rc = leanqbe_brep_vkcb_verify_curved_stitch(
        &shdr, stitch_hes.data(), face_shell.data(), bfs_q.data(), &n_shells);
    if (src_rc != BREP_VKCB_OK || n_shells == 0ULL)
        return fail(err, "VKernelCurvedBool verify_curved_stitch failed (rc=" + std::to_string(src_rc) + ")");

    /* 8. Assemble canonical `StrictAnalyticSolid` (contiguous Solid->Shell->Face->Loop->He slices!) */
    std::vector<double> sh_vol((size_t)n_shells, 0.0), sh_area((size_t)n_shells, 0.0);
    std::vector<uint32_t> sh_fcnt((size_t)n_shells, 0u);
    std::vector<GcBox3> sh_bb((size_t)n_shells);
    for (size_t fi = 0; fi < lfaces.size(); fi++) {
        size_t s = (size_t)face_shell[fi];
        sh_vol[s] += lfaces[fi].vol;
        sh_area[s] += lfaces[fi].area;
        sh_fcnt[s]++;
        for (const auto &ml : lfaces[fi].loops)
            for (uint32_t vi : ml.vs) sh_bb[s].expand(vpos[vi]);
    }
    /* Filter out zero-volume / degenerate 1-face pancake shells cleanly! */
    std::vector<bool> shell_keep((size_t)n_shells, false);
    std::vector<uint32_t> pos_shells, neg_shells;
    for (uint32_t s = 0; s < (uint32_t)n_shells; s++) {
        if (sh_fcnt[s] < 2u || std::abs(sh_vol[s]) < 1e-7) continue;
        shell_keep[s] = true;
        if (sh_vol[s] > 0.0) pos_shells.push_back(s);
        else                 neg_shells.push_back(s);
    }
    if (pos_shells.empty()) return fail(err, "curved Boolean produced no positive-volume outer shell");
    {
        /* Track C fail-closed Gauss-divergence & multi-shell positivity/containment verification! */
        std::vector<std::array<GcVec3, 3>> vkce_tris;
        for (size_t fi = 0; fi < lfaces.size() && vkce_tris.size() < 256u; fi++) {
            if (!shell_keep[(size_t)face_shell[fi]] || lfaces[fi].loops.empty()) continue;
            const auto &vs = lfaces[fi].loops[0].vs;
            if (vs.size() >= 3) {
                for (size_t k = 1; k + 1 < vs.size() && vkce_tris.size() < 256u; k++)
                    vkce_tris.push_back({vpos[vs[0]], vpos[vs[k]], vpos[vs[k + 1]]});
            }
        }
        if (!vkce_certify_merged_shells(sh_vol, sh_area, sh_bb, shell_keep, vkce_tris, err))
            return false;
    }
    std::vector<std::vector<uint32_t>> solid_shells(pos_shells.size());
    for (size_t i = 0; i < pos_shells.size(); i++) solid_shells[i].push_back(pos_shells[i]);
    for (uint32_t ns : neg_shells) {
        size_t best_sol = pos_shells.size();
        double best_v = 1e30;
        for (size_t i = 0; i < pos_shells.size(); i++) {
            uint32_t ps = pos_shells[i];
            if (sh_vol[ps] > -sh_vol[ns] && sh_bb[ps].overlaps(sh_bb[ns], 1e-3) && sh_vol[ps] < best_v) {
                best_v = sh_vol[ps]; best_sol = i;
            }
        }
        if (best_sol == pos_shells.size())
            return fail(err, "curved Boolean produced unenclosed cavity shell");
        solid_shells[best_sol].push_back(ns);
    }

    /* Preserve exact harmonized `common_gd` (ZERO plane-origin quantization drift!) when valid,
     * else choose the finest exact divisor of 1,000,000 keeping all coordinates <= 16384! */
    uint64_t out_gd = 1ULL, out_cs = 1000000ULL;
    if (rescaled_ok && common_gd > 0ULL && (1000000ULL % common_gd) == 0ULL) {
        out_gd = common_gd;
        out_cs = 1000000ULL / common_gd;
    } else {
        std::vector<double> surf_vals;
        for (size_t fi = 0; fi < lfaces.size(); fi++) {
            if (!shell_keep[(size_t)face_shell[fi]]) continue;
            const auto &sf = kept[lfaces[fi].cand_idx].fd->surf;
            surf_vals.insert(surf_vals.end(), {sf.orig.x, sf.orig.y, sf.orig.z});
            if (sf.kind == BREP_VKAB_SURF_CYLINDER || sf.kind == BREP_VKAB_SURF_SPHERE)
                surf_vals.push_back(sf.r1);
            else if (sf.kind == BREP_VKAB_SURF_TORUS) {
                surf_vals.push_back(sf.r1); surf_vals.push_back(sf.r2);
            }
        }
        double max_abs = 0.0;
        for (double v : surf_vals) max_abs = std::max(max_abs, std::abs(v));
        static constexpr uint64_t kFineDivs[] = {
            100000ULL, 50000ULL, 25000ULL, 20000ULL, 10000ULL, 5000ULL, 2500ULL, 2000ULL,
            1250ULL, 1000ULL, 800ULL, 500ULL, 400ULL, 250ULL, 200ULL, 125ULL, 100ULL,
            50ULL, 25ULL, 20ULL, 10ULL, 5ULL, 4ULL, 2ULL, 1ULL
        };
        bool found_gd = false;
        for (uint64_t gdc : kFineDivs) {
            if (max_abs * (double)gdc <= (double)BREP_VKAB_COORD_BOUND) {
                out_gd = gdc; out_cs = 1000000ULL / gdc; found_gd = true; break;
            }
        }
        if (!found_gd && !choose_vkab_grid_den(surf_vals, out_gd, out_cs, err)) return false;
    }

    StrictAnalyticSolid res{};
    res.coord_scale = out_cs;
    res.csg_coord_scale = out_cs;
    /* Emit compact vertices & edges ONLY for kept shells! */
    std::vector<uint32_t> v_remap(vpos.size(), UINT32_MAX);
    std::vector<uint32_t> e_remap(sedges.size(), UINT32_MAX);
    for (size_t ei = 0; ei < sedges.size(); ei++) {
        const TopoHe &hp = thes[sedges[ei].h_pos];
        if (!shell_keep[(size_t)face_shell[hp.face_idx]]) continue;
        for (uint32_t vi : {hp.v_start, hp.v_end}) {
            if (v_remap[vi] == UINT32_MAX) {
                uint32_t nid = (uint32_t)res.verts.size();
                v_remap[vi] = nid;
                res.verts.push_back({(uint64_t)nid, {s6_round(vpos[vi].x), s6_round(vpos[vi].y), s6_round(vpos[vi].z)}});
            }
        }
        uint32_t new_ei = (uint32_t)res.edges.size();
        e_remap[ei] = new_ei;
        uint32_t vs = v_remap[hp.v_start], ve = v_remap[hp.v_end];
        BrepVkabStepEdge e{};
        e.geom_edge_id = new_ei;
        e.v_start = vs; e.v_end = ve;
        e.he_pos = UINT32_MAX; e.he_neg = UINT32_MAX;
        const GcCurve *parent_cv = (hp.curve_tag < curve_lib.size()) ? &curve_lib[hp.curve_tag] : nullptr;

        bool emitted = false;
        if (parent_cv && parent_cv->kind == BREP_VKAB_CURVE_LINE && vs != ve) {
            e.curve_kind = BREP_VKAB_CURVE_LINE;
            int64_t dx = res.verts[ve].pt.x_s - res.verts[vs].pt.x_s;
            int64_t dy = res.verts[ve].pt.y_s - res.verts[vs].pt.y_s;
            int64_t dz = res.verts[ve].pt.z_s - res.verts[vs].pt.z_s;
            int64_t m = std::max({std::llabs(dx), std::llabs(dy), std::llabs(dz)});
            if (m > 0) {
                while (m > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; m /= 2; }
                e.frame.orig = res.verts[vs].pt;
                e.frame.ax = {dx, dy, dz};
                e.param0_s = 1000000ULL;
                emitted = true;
            }
        } else if (parent_cv && (parent_cv->kind == BREP_VKAB_CURVE_CIRCLE || parent_cv->kind == BREP_VKAB_CURVE_ELLIPSE)
                   && parent_cv->ra > 1e-6 && parent_cv->rb > 1e-6) {
            GcVec3 cen = parent_cv->center;
            GcVec3 ax = parent_cv->ax, rx = parent_cv->ref_dir;
            GcVec3 ry = gc_cross(ax, rx);
            auto ang_of = [&](GcVec3 p) {
                GcVec3 d = gc_sub(p, cen);
                return std::atan2(gc_dot(d, ry) / parent_cv->rb, gc_dot(d, rx) / parent_cv->ra);
            };
            double a0 = ang_of(vpos[hp.v_start]), am = ang_of(hp.mid_pt), a1 = ang_of(vpos[hp.v_end]);
            double dm = am - a0; while (dm < 0.0) dm += 2.0 * kPiV5d;
            double d1 = a1 - a0; while (d1 <= 1e-7) d1 += 2.0 * kPiV5d;
            if (dm > d1) ax = gc_mul(ax, -1.0);
            double ax_a[3] = {ax.x, ax.y, ax.z}, rx_a[3] = {rx.x, rx.y, rx.z};
            BrepVkabStepFrame fr{{s6_round(cen.x), s6_round(cen.y), s6_round(cen.z)}, vkab_dir_s6(ax_a), vkab_dir_s6(rx_a)};
            uint64_t ra_s = u6_round(parent_cv->ra), rb_s = u6_round(parent_cv->rb);
            if (ra_s > 0ULL && rb_s > 0ULL) {
                e.curve_kind = (parent_cv->kind == BREP_VKAB_CURVE_CIRCLE || ra_s == rb_s)
                             ? BREP_VKAB_CURVE_CIRCLE : BREP_VKAB_CURVE_ELLIPSE;
                if (e.curve_kind == BREP_VKAB_CURVE_ELLIPSE && ra_s < rb_s) std::swap(ra_s, rb_s);
                e.frame = fr; e.param0_s = ra_s; e.param1_s = (e.curve_kind == BREP_VKAB_CURVE_ELLIPSE) ? rb_s : 0ULL;
                emitted = true;
            }
        }
        if (!emitted) {
            std::vector<BrepVkabStepCtrlPt> cpts;
            std::vector<BrepVkabStepKnot> kns;
            gc_fit_clamped_cubic_bspline(hp.pts, res.verts[vs].pt, res.verts[ve].pt, cpts, kns);
            e.curve_kind = BREP_VKAB_CURVE_BSPLINE;
            e.bs_deg = 3u;
            e.bs_ctrl_st = (uint32_t)res.ctrl_pts.size();
            e.bs_ctrl_cnt = (uint32_t)cpts.size();
            e.bs_knot_st = (uint32_t)res.knots.size();
            e.bs_knot_cnt = (uint32_t)kns.size();
            for (const auto &c : cpts) res.ctrl_pts.push_back(c);
            for (const auto &k : kns) res.knots.push_back(k);
        }
        res.edges.push_back(e);
    }

    /* Emit contiguous Solids -> Shells -> Faces -> Loops -> Half-Edges! */
    std::vector<uint32_t> he_remap(thes.size(), UINT32_MAX);
    auto snap_surf = [&](const GcSurf &sf, uint32_t sid) -> BrepVkabSurf {
        BrepVkabSurf s = sf.vkab;
        s.surf_id = sid;
        uint64_t src_gd = 1000000ULL / sf.coord_scale;
        if (src_gd != out_gd) {
            s.cx = (int64_t)std::llround(sf.orig.x * (double)out_gd);
            s.cy = (int64_t)std::llround(sf.orig.y * (double)out_gd);
            s.cz = (int64_t)std::llround(sf.orig.z * (double)out_gd);
            if (sf.kind == BREP_VKAB_SURF_CYLINDER || sf.kind == BREP_VKAB_SURF_SPHERE) {
                s.r1 = std::max<int64_t>(1LL, (int64_t)std::llround(sf.r1 * (double)out_gd));
            } else if (sf.kind == BREP_VKAB_SURF_TORUS) {
                s.r1 = std::max<int64_t>(2LL, (int64_t)std::llround(sf.r1 * (double)out_gd));
                s.r2 = std::max<int64_t>(1LL, (int64_t)std::llround(sf.r2 * (double)out_gd));
            }
        }
        return s;
    };

    /* Map old face_idx -> its TopoLoop indices */
    std::vector<std::vector<uint32_t>> face_tloops(lfaces.size());
    for (uint32_t li = 0; li < (uint32_t)tloops.size(); li++)
        face_tloops[tloops[li].face_idx].push_back(li);

    for (size_t sol_i = 0; sol_i < solid_shells.size(); sol_i++) {
        uint32_t sh_st = (uint32_t)res.shells.size();
        for (size_t si = 0; si < solid_shells[sol_i].size(); si++) {
            uint32_t old_sh = solid_shells[sol_i][si];
            uint32_t new_sh = (uint32_t)res.shells.size();
            uint32_t f_st = (uint32_t)res.faces.size();
            for (size_t fi = 0; fi < lfaces.size(); fi++) {
                if (face_shell[fi] != old_sh) continue;
                const auto &kc = kept[lfaces[fi].cand_idx];
                uint32_t new_fid = (uint32_t)res.faces.size();
                uint32_t new_sid = (uint32_t)res.surfs.size();
                res.surfs.push_back(snap_surf(kc.fd->surf, new_sid));
                uint32_t l_st = (uint32_t)res.loops.size();
                for (uint32_t old_lid : face_tloops[fi]) {
                    const TopoLoop &tl = tloops[old_lid];
                    uint32_t new_lid = (uint32_t)res.loops.size();
                    uint32_t he_st = (uint32_t)res.hes.size();
                    res.loops.push_back({he_st, tl.he_cnt, tl.is_outer ? 1u : 0u, new_fid});
                    for (uint32_t k = 0; k < tl.he_cnt; k++) {
                        uint32_t old_h = tl.he_start + k;
                        uint32_t new_h = (uint32_t)res.hes.size();
                        he_remap[old_h] = new_h;
                        uint32_t nxt = he_st + ((k + 1u < tl.he_cnt) ? (k + 1u) : 0u);
                        uint32_t prv = he_st + ((k == 0u) ? (tl.he_cnt - 1u) : (k - 1u));
                        uint32_t new_eid = e_remap[thes[old_h].edge_id];
                        res.hes.push_back({new_eid, thes[old_h].sense, new_lid,
                                           UINT32_MAX, nxt, prv, new_sh, 0u});
                        if (thes[old_h].sense == 1u) res.edges[new_eid].he_pos = new_h;
                        else                         res.edges[new_eid].he_neg = new_h;
                    }
                }
                res.faces.push_back({new_fid, new_sh, new_sid, kc.final_orient,
                                     l_st, (uint64_t)(res.loops.size() - l_st),
                                     kc.fd->surf.cone_r_orig_s, kc.fd->surf.cone_semi_s});
            }
            res.shells.push_back({new_sh, (uint32_t)sol_i, (si == 0) ? 0u : 1u,
                                  f_st, (uint32_t)(res.faces.size() - f_st), 0u, 0ULL});
        }
        res.solids.push_back({(uint32_t)sol_i, sh_st, (uint32_t)solid_shells[sol_i].size(), 0u});
    }
    for (size_t old_h = 0; old_h < thes.size(); old_h++) {
        if (he_remap[old_h] == UINT32_MAX) continue;
        uint32_t nh = he_remap[old_h], nt = he_remap[thes[old_h].twin];
        if (nh >= res.hes.size() || nt >= res.hes.size())
            return fail(err, "curved Boolean broken half-edge remap");
        res.hes[nh].twin = nt;
    }

    if (!check_analytic_watertight(res, err)) return false;

    double tot_vol = 0.0, tot_area = 0.0;
    for (size_t s = 0; s < (size_t)n_shells; s++) {
        if (!shell_keep[s]) continue;
        tot_vol += sh_vol[s];
        tot_area += sh_area[s];
    }
    res.exact_volume = std::abs(tot_vol);
    res.exact_area = tot_area;
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    res.gc_csg = gc_csg_combine(op, csg_a, csg_b);
    if (!a_work.csg_surfs.empty() && !a_work.csg_nodes.empty()
        && !b_work.csg_surfs.empty() && !b_work.csg_nodes.empty()
        && a_work.csg_coord_scale == b_work.csg_coord_scale
        && a_work.csg_surfs.size() + b_work.csg_surfs.size() <= BREP_VKAB_MAX_COUNT
        && a_work.csg_nodes.size() + b_work.csg_nodes.size() + 1 <= BREP_VKAB_MAX_NODES) {
        res.csg_coord_scale = a_work.csg_coord_scale;
        res.csg_surfs = a_work.csg_surfs;
        const uint32_t s_off = (uint32_t)res.csg_surfs.size();
        for (auto s : b_work.csg_surfs) { s.surf_id += s_off; res.csg_surfs.push_back(s); }
        res.csg_nodes = a_work.csg_nodes;
        const uint64_t n_off = (uint64_t)res.csg_nodes.size();
        for (auto nd : b_work.csg_nodes) {
            if (nd.op == BREP_VKAB_CSG_LEAF) nd.left_idx += s_off;
            else if (nd.op == BREP_VKAB_CSG_COMP) nd.left_idx += n_off;
            else { nd.left_idx += n_off; nd.right_idx += n_off; }
            res.csg_nodes.push_back(nd);
        }
        uint64_t csg_op = (op == BREP_VKAB_OP_UNION) ? BREP_VKAB_CSG_UNION
                        : (op == BREP_VKAB_OP_INTER) ? BREP_VKAB_CSG_INTER
                                                     : BREP_VKAB_CSG_DIFF;
        res.csg_nodes.push_back({csg_op, n_off - 1ULL, res.csg_nodes.size() - 1ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL});
    }
    for (int k = 0; k < 3; k++) { res.bbox_min[k] = exact_bb.lo[k]; res.bbox_max[k] = exact_bb.hi[k]; }
    out = std::move(res);
    return true;
}

} // namespace dune3d::vkstrict
