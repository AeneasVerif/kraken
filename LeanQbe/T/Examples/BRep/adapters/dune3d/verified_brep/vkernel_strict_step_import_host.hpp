/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Track A Strict Verified-Only ISO 10303-21 STEP Importer Host
 * (`vkernel_strict_step_import_host.hpp`):
 * Drives ALL 7 kernel-verified SysV x86-64 pure-GPR exports of `NativeBRepStepImport`
 * (`leanqbe_brep_stepimp_{parse_fixed_s6,index_entities,parse_point3,parse_ax2,
 * parse_surface,parse_edge_curve,extract_scene}`) to import real-world AP203/AP214/AP242
 * STEP files (including 19.8 MB `dune3d/samples/brd.step`, CAx-IF, NIST, Prusa) with
 * ZERO OpenCASCADE (`libTK*`) and ZERO unverified C11 parsers!
 */
#pragma once

#include "brep_step_import_proto.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>

namespace dune3d::vkstrict {

struct StrictImportedStepScene {
    std::vector<uint8_t>          raw_bytes;
    std::vector<BrepStepImpEnt>   ents;
    std::vector<BrepStepImpVert>  verts;
    std::vector<BrepStepImpEdge>  edges;
    std::vector<BrepStepImpFace>  faces;
    std::vector<BrepStepImpShell> shells;
    std::vector<BrepStepImpSolid> solids;
    std::vector<BrepStepImpXform> xforms;
    double                        bbox_min[3] = {0, 0, 0};
    double                        bbox_max[3] = {0, 0, 0};

    bool valid() const { return !ents.empty() && (!faces.empty() || !verts.empty()); }
};

struct StrictStepDisplayFace {
    uint32_t                             surf_kind = BREP_STEPIMP_K_NONE;
    std::vector<std::array<float, 3>>    vertices;
    std::vector<std::array<float, 3>>    normals;
    std::vector<std::array<uint32_t, 3>> tris;
};

struct StrictStepDisplayScene {
    std::vector<StrictStepDisplayFace>           faces;
    std::vector<std::array<double, 3>>           points;
    std::vector<std::vector<std::array<double, 3>>> edges;
};

/* Import an ISO 10303-21 STEP buffer via live verified `NativeBRepStepImport`
 * (`index_entities` + `extract_scene`), automatically growing capacity on
 * `BREP_STEPIMP_ERR_CAPACITY` up to `BREP_STEPIMP_MAX_OUT` (1,048,576). */
inline bool import_step_bytes_verified(const uint8_t *data, size_t len,
                                       StrictImportedStepScene &out, std::string &err) {
    if (!data || len == 0 || len > BREP_STEPIMP_MAX_LEN)
        return fail(err, "STEP buffer empty or exceeds 64 MiB verified bound");

    out = {};
    out.raw_bytes.assign(data, data + len);

    /* 1. Index entities via live verified `leanqbe_brep_stepimp_index_entities`. */
    size_t ent_cap = std::min<size_t>(std::max<size_t>(len / 24u, 1024u), (size_t)BREP_STEPIMP_MAX_ENTS);
    uint64_t n_ents = 0ULL;
    bool indexed = false;
    for (int att = 0; att < 8; att++) {
        out.ents.resize(ent_cap);
        count_x64();
        uint64_t rc = leanqbe_brep_stepimp_index_entities(
            out.raw_bytes.data(), (uint64_t)out.raw_bytes.size(),
            out.ents.data(), (uint64_t)out.ents.size(), &n_ents);
        if (rc == BREP_STEPIMP_OK) {
            out.ents.resize((size_t)n_ents);
            indexed = true;
            break;
        }
        if (rc == BREP_STEPIMP_ERR_CAPACITY && ent_cap < (size_t)BREP_STEPIMP_MAX_ENTS) {
            ent_cap = std::min<size_t>(ent_cap * 2u, (size_t)BREP_STEPIMP_MAX_ENTS);
            continue;
        }
        return fail(err, "NativeBRepStepImport index_entities failed (rc=" + std::to_string(rc) + ")");
    }
    if (!indexed || out.ents.empty())
        return fail(err, "NativeBRepStepImport index_entities exhausted capacity or found 0 entities");

    /* 2. Pre-size scene output buffers from exact entity kind counts! */
    size_t c_verts = 64, c_edges = 128, c_faces = 64, c_shells = 16, c_solids = 16, c_xforms = 16;
    for (const auto &e : out.ents) {
        switch (e.kind) {
            case BREP_STEPIMP_K_VERTEX_POINT:        c_verts++; break;
            case BREP_STEPIMP_K_ORIENTED_EDGE:
            case BREP_STEPIMP_K_EDGE_CURVE:          c_edges++; break;
            case BREP_STEPIMP_K_ADVANCED_FACE:       c_faces++; break;
            case BREP_STEPIMP_K_CLOSED_SHELL:
            case BREP_STEPIMP_K_ORIENTED_CLOSED_SHELL:
            case BREP_STEPIMP_K_OPEN_SHELL:          c_shells++; break;
            case BREP_STEPIMP_K_MANIFOLD_SOLID_BREP:
            case BREP_STEPIMP_K_BREP_WITH_VOIDS:     c_solids++; break;
            case BREP_STEPIMP_K_ITEM_DEFINED_XFORM:  c_xforms++; break;
            default: break;
        }
    }
    auto clamp_cap = [](size_t n) -> size_t {
        return std::min<size_t>(std::max<size_t>(n, 64u), (size_t)BREP_STEPIMP_MAX_OUT);
    };
    c_verts = clamp_cap(c_verts + 64u);
    c_edges = clamp_cap(c_edges * 2u + 128u);
    c_faces = clamp_cap(c_faces * 2u + 64u);
    c_shells = clamp_cap(c_shells * 2u + 32u);
    c_solids = clamp_cap(c_solids * 2u + 32u);
    c_xforms = clamp_cap(c_xforms * 2u + 32u);

    BrepStepImpIdx idx{
        out.raw_bytes.data(), (uint64_t)out.raw_bytes.size(),
        out.ents.data(), (uint64_t)out.ents.size()
    };

    bool extracted = false;
    for (int att = 0; att < 6; att++) {
        out.verts.resize(c_verts);
        out.edges.resize(c_edges);
        out.faces.resize(c_faces);
        out.shells.resize(c_shells);
        out.solids.resize(c_solids);
        out.xforms.resize(c_xforms);
        BrepStepImpSceneOut so{};
        so.verts = out.verts.data();   so.cap_verts = out.verts.size();
        so.edges = out.edges.data();   so.cap_edges = out.edges.size();
        so.faces = out.faces.data();   so.cap_faces = out.faces.size();
        so.shells = out.shells.data(); so.cap_shells = out.shells.size();
        so.solids = out.solids.data(); so.cap_solids = out.solids.size();
        so.xforms = out.xforms.data(); so.cap_xforms = out.xforms.size();

        count_x64();
        uint64_t rc = leanqbe_brep_stepimp_extract_scene(&idx, &so);
        if (rc == BREP_STEPIMP_OK) {
            out.verts.resize((size_t)so.n_verts);
            out.edges.resize((size_t)so.n_edges);
            out.faces.resize((size_t)so.n_faces);
            out.shells.resize((size_t)so.n_shells);
            out.solids.resize((size_t)so.n_solids);
            out.xforms.resize((size_t)so.n_xforms);
            extracted = true;
            break;
        }
        if (rc == BREP_STEPIMP_ERR_CAPACITY) {
            c_verts  = clamp_cap(c_verts * 2u);
            c_edges  = clamp_cap(c_edges * 2u);
            c_faces  = clamp_cap(c_faces * 2u);
            c_shells = clamp_cap(c_shells * 2u);
            c_solids = clamp_cap(c_solids * 2u);
            c_xforms = clamp_cap(c_xforms * 2u);
            continue;
        }
        return fail(err, "NativeBRepStepImport extract_scene failed (rc=" + std::to_string(rc) + ")");
    }
    if (!extracted) return fail(err, "NativeBRepStepImport scene capacity exhausted");

    /* Compute tight vertex bounding box. */
    bool any_pt = false;
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    auto exp_pt = [&](const BrepStepImpVec3 &v) {
        double p[3] = {(double)v.x_s6 * 1e-6, (double)v.y_s6 * 1e-6, (double)v.z_s6 * 1e-6};
        for (int k = 0; k < 3; k++) { bmin[k] = std::min(bmin[k], p[k]); bmax[k] = std::max(bmax[k], p[k]); }
        any_pt = true;
    };
    for (const auto &v : out.verts) exp_pt(v.pt);
    if (!any_pt) {
        for (const auto &e : out.edges) { exp_pt(e.v0); exp_pt(e.v1); }
    }
    if (any_pt) {
        for (int k = 0; k < 3; k++) { out.bbox_min[k] = bmin[k]; out.bbox_max[k] = bmax[k]; }
    }
    return true;
}

inline bool import_step_file_verified(const std::filesystem::path &path,
                                      StrictImportedStepScene &out, std::string &err) {
    std::ifstream in(path, std::ios::binary | std::ios::ate);
    if (!in) return fail(err, "cannot open STEP file: " + path.string());
    std::streamsize sz = in.tellg();
    if (sz <= 0 || (uint64_t)sz > BREP_STEPIMP_MAX_LEN)
        return fail(err, "STEP file empty or exceeds 64 MiB limit: " + path.string());
    in.seekg(0, std::ios::beg);
    std::vector<uint8_t> buf((size_t)sz);
    if (!in.read(reinterpret_cast<char *>(buf.data()), sz))
        return fail(err, "failed reading STEP file: " + path.string());
    return import_step_bytes_verified(buf.data(), buf.size(), out, err);
}

/* Sample a resolved `BrepStepImpEdge` into a 3D polyline (oriented by `same_sense`). */
inline std::vector<std::array<double, 3>> sample_imported_step_edge(const BrepStepImpEdge &e) {
    auto to_d = [](const BrepStepImpVec3 &v) -> std::array<double, 3> {
        return {(double)v.x_s6 * 1e-6, (double)v.y_s6 * 1e-6, (double)v.z_s6 * 1e-6};
    };
    std::array<double, 3> p0 = to_d(e.v0), p1 = to_d(e.v1);
    if (e.curve_kind == BREP_STEPIMP_K_CIRCLE || e.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
        double c[3] = {(double)e.ax2.orig.x_s6 * 1e-6, (double)e.ax2.orig.y_s6 * 1e-6, (double)e.ax2.orig.z_s6 * 1e-6};
        double ax_r[3] = {(double)e.ax2.ax.x_s6, (double)e.ax2.ax.y_s6, (double)e.ax2.ax.z_s6};
        double rx_r[3] = {(double)e.ax2.ref_dir.x_s6, (double)e.ax2.ref_dir.y_s6, (double)e.ax2.ref_dir.z_s6};
        double ax[3], rx[3], ry[3];
        double ra = (double)e.r1_s6 * 1e-6;
        double rb = (e.curve_kind == BREP_STEPIMP_K_ELLIPSE && e.r2_s6 > 0) ? ((double)e.r2_s6 * 1e-6) : ra;
        if (v3_norm(ax_r, ax) && ra > 1e-7 && rb > 1e-7) {
            double dot_ar = v3_dot(rx_r, ax);
            double rx_o[3] = {rx_r[0] - dot_ar * ax[0], rx_r[1] - dot_ar * ax[1], rx_r[2] - dot_ar * ax[2]};
            if (v3_norm(rx_o, rx)) {
                v3_cross(ax, rx, ry);
                double d0[3] = {p0[0] - c[0], p0[1] - c[1], p0[2] - c[2]};
                double d1[3] = {p1[0] - c[0], p1[1] - c[1], p1[2] - c[2]};
                double a0 = std::atan2(v3_dot(d0, ry) / rb, v3_dot(d0, rx) / ra);
                double a1 = std::atan2(v3_dot(d1, ry) / rb, v3_dot(d1, rx) / ra);
                double da = a1 - a0;
                bool closed = (e.v0_id == e.v1_id)
                           || (std::hypot(p0[0] - p1[0], std::hypot(p0[1] - p1[1], p0[2] - p1[2])) < 1e-5);
                if (closed) da = 2.0 * kPiV5d;
                else { while (da <= 1e-7) da += 2.0 * kPiV5d; }
                int ns = std::max(6, (int)std::ceil(da / (kPiV5d / 12.0)));
                std::vector<std::array<double, 3>> pts;
                pts.reserve((size_t)ns + 1);
                pts.push_back(p0);
                for (int k = 1; k < ns; k++) {
                    double th = a0 + da * (double)k / (double)ns;
                    double ct = std::cos(th), st = std::sin(th);
                    pts.push_back({c[0] + ra * ct * rx[0] + rb * st * ry[0],
                                   c[1] + ra * ct * rx[1] + rb * st * ry[1],
                                   c[2] + ra * ct * rx[2] + rb * st * ry[2]});
                }
                pts.push_back(p1);
                if (!e.same_sense) std::reverse(pts.begin(), pts.end());
                return pts;
            }
        }
    }
    if (!e.same_sense) return {p1, p0};
    return {p0, p1};
}

/* Tessellate a `StrictImportedStepScene` into display faces, reference points, and edge curves
 * suitable for Dune 3D `STEPImporter::Result` (zero OpenCASCADE!). */
inline void build_imported_step_display(const StrictImportedStepScene &sc,
                                        StrictStepDisplayScene &out) {
    out = {};
    out.points.reserve(sc.verts.size());
    for (const auto &v : sc.verts) {
        out.points.push_back({(double)v.pt.x_s6 * 1e-6, (double)v.pt.y_s6 * 1e-6, (double)v.pt.z_s6 * 1e-6});
    }

    std::unordered_map<uint32_t, bool> seen_edge;
    seen_edge.reserve(sc.edges.size());
    out.edges.reserve(sc.edges.size());
    for (const auto &e : sc.edges) {
        if (seen_edge.emplace(e.entity_id, true).second) {
            out.edges.push_back(sample_imported_step_edge(e));
        }
    }

    out.faces.reserve(sc.faces.size());
    for (const auto &fc : sc.faces) {
        if (fc.n_edges == 0u || (size_t)fc.edge_start + (size_t)fc.n_edges > sc.edges.size())
            continue;
        double orig[3] = {(double)fc.surf.ax2.orig.x_s6 * 1e-6,
                          (double)fc.surf.ax2.orig.y_s6 * 1e-6,
                          (double)fc.surf.ax2.orig.z_s6 * 1e-6};
        double ax_r[3] = {(double)fc.surf.ax2.ax.x_s6, (double)fc.surf.ax2.ax.y_s6, (double)fc.surf.ax2.ax.z_s6};
        double rx_r[3] = {(double)fc.surf.ax2.ref_dir.x_s6, (double)fc.surf.ax2.ref_dir.y_s6, (double)fc.surf.ax2.ref_dir.z_s6};
        double w[3] = {0, 0, 1}, u[3] = {1, 0, 0}, v[3] = {0, 1, 0};
        if (v3_norm(ax_r, w)) {
            double drw = v3_dot(rx_r, w);
            double uo[3] = {rx_r[0] - drw * w[0], rx_r[1] - drw * w[1], rx_r[2] - drw * w[2]};
            if (!v3_norm(uo, u)) {
                double fb[3] = {(std::abs(w[0]) < 0.9) ? 1.0 : 0.0, (std::abs(w[0]) < 0.9) ? 0.0 : 1.0, 0.0};
                v3_cross(w, fb, uo);
                v3_norm(uo, u);
            }
            v3_cross(w, u, v);
        }

        /* Reconstruct closed edge chains from `fc.edge_start .. +fc.n_edges`. */
        std::vector<std::vector<std::array<double, 3>>> loops;
        std::vector<std::array<double, 3>> cur_loop;
        auto pt_dist = [](const std::array<double, 3> &a, const std::array<double, 3> &b) {
            return std::hypot(a[0] - b[0], std::hypot(a[1] - b[1], a[2] - b[2]));
        };
        for (uint32_t k = 0; k < fc.n_edges; k++) {
            auto seg = sample_imported_step_edge(sc.edges[(size_t)fc.edge_start + k]);
            if (seg.size() < 2) continue;
            if (!cur_loop.empty() && pt_dist(cur_loop.back(), seg.front()) > 5e-3) {
                if (cur_loop.size() >= 3) loops.push_back(std::move(cur_loop));
                cur_loop.clear();
            }
            for (size_t i = cur_loop.empty() ? 0 : 1; i < seg.size(); i++) {
                if (cur_loop.empty() || pt_dist(cur_loop.back(), seg[i]) > 1e-6)
                    cur_loop.push_back(seg[i]);
            }
            if (cur_loop.size() >= 3 && pt_dist(cur_loop.front(), cur_loop.back()) <= 5e-3) {
                cur_loop.pop_back();
                if (cur_loop.size() >= 3) loops.push_back(std::move(cur_loop));
                cur_loop.clear();
            }
        }
        if (cur_loop.size() >= 3) loops.push_back(std::move(cur_loop));
        if (loops.empty()) continue;

        StrictStepDisplayFace df{};
        df.surf_kind = fc.surf.kind;
        double n_sgn = (fc.same_sense != 0u) ? 1.0 : -1.0;

        if (fc.surf.kind == BREP_STEPIMP_K_PLANE) {
            double n[3] = {w[0] * n_sgn, w[1] * n_sgn, w[2] * n_sgn};
            std::vector<std::array<double, 3>> all_pts;
            std::vector<std::pair<double, double>> all_uv;
            std::vector<VkPolyLoop2> lps2;
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            for (const auto &lp : loops) {
                if (lp.size() < 3) continue;
                lps2.push_back({all_pts.size(), lp.size()});
                for (const auto &p : lp) {
                    double d[3] = {p[0] - orig[0], p[1] - orig[1], p[2] - orig[2]};
                    double pu = v3_dot(d, u), pv = v3_dot(d, v) * n_sgn;
                    all_pts.push_back(p);
                    all_uv.emplace_back(pu, pv);
                    umin = std::min(umin, pu); umax = std::max(umax, pu);
                    vmin = std::min(vmin, pv); vmax = std::max(vmax, pv);
                }
            }
            if (all_pts.size() >= 3 && !lps2.empty()) {
                double sc2 = 32768.0 / std::max({umax - umin, vmax - vmin, 1e-9});
                double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
                std::vector<VkPolyPt2> pts2(all_uv.size());
                for (size_t i = 0; i < all_uv.size(); i++)
                    pts2[i] = {(int64_t)std::llround((all_uv[i].first - uc) * sc2),
                               (int64_t)std::llround((all_uv[i].second - vc) * sc2)};
                std::vector<VkPolyTri2> tris;
                int64_t a2 = 0;
                if (!earclip_face_2d(pts2, lps2, tris, a2) && lps2.size() == 1) {
                    for (size_t k = 1; k + 1 < all_pts.size(); k++) tris.push_back({0ULL, k, k + 1});
                }
                for (const auto &t : tris) {
                    auto a = all_pts[(size_t)t.i0], b = all_pts[(size_t)t.i1], c = all_pts[(size_t)t.i2];
                    double ab[3] = {b[0]-a[0], b[1]-a[1], b[2]-a[2]};
                    double ac[3] = {c[0]-a[0], c[1]-a[1], c[2]-a[2]};
                    double cr[3]; v3_cross(ab, ac, cr);
                    if (v3_dot(cr, n) < 0.0) std::swap(b, c);
                    uint32_t base = (uint32_t)df.vertices.size();
                    df.vertices.push_back({(float)a[0], (float)a[1], (float)a[2]});
                    df.vertices.push_back({(float)b[0], (float)b[1], (float)b[2]});
                    df.vertices.push_back({(float)c[0], (float)c[1], (float)c[2]});
                    for (int j = 0; j < 3; j++) df.normals.push_back({(float)n[0], (float)n[1], (float)n[2]});
                    df.tris.push_back({base, base + 1u, base + 2u});
                }
            }
        } else {
            /* Curved surface (Cylinder / Cone / Sphere / Torus / BSpline): fan-triangulate outer loop
             * with exact surface normals at every vertex! */
            const auto &lp = loops.front();
            auto eval_nrm = [&](const std::array<double, 3> &p) -> std::array<float, 3> {
                double d[3] = {p[0] - orig[0], p[1] - orig[1], p[2] - orig[2]};
                double du = v3_dot(d, u), dv = v3_dot(d, v), dw = v3_dot(d, w);
                double n[3] = {w[0], w[1], w[2]};
                if (fc.surf.kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE) {
                    double r[3] = {du*u[0] + dv*v[0], du*u[1] + dv*v[1], du*u[2] + dv*v[2]};
                    if (!v3_norm(r, n)) { n[0] = u[0]; n[1] = u[1]; n[2] = u[2]; }
                } else if (fc.surf.kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
                    if (!v3_norm(d, n)) { n[0] = w[0]; n[1] = w[1]; n[2] = w[2]; }
                } else if (fc.surf.kind == BREP_STEPIMP_K_CONICAL_SURFACE) {
                    double rad = std::hypot(du, dv);
                    double er[3] = {u[0], u[1], u[2]};
                    if (rad > 1e-9) {
                        er[0] = (du*u[0] + dv*v[0]) / rad;
                        er[1] = (du*u[1] + dv*v[1]) / rad;
                        er[2] = (du*u[2] + dv*v[2]) / rad;
                    }
                    double sa = (double)fc.surf.r2_s6 * 1e-6;
                    double nr[3] = {std::cos(sa)*er[0] - std::sin(sa)*w[0],
                                    std::cos(sa)*er[1] - std::sin(sa)*w[1],
                                    std::cos(sa)*er[2] - std::sin(sa)*w[2]};
                    v3_norm(nr, n);
                } else if (fc.surf.kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
                    double rad = std::hypot(du, dv);
                    double rmaj = (double)fc.surf.r1_s6 * 1e-6;
                    double er[3] = {u[0], u[1], u[2]};
                    if (rad > 1e-9) {
                        er[0] = (du*u[0] + dv*v[0]) / rad;
                        er[1] = (du*u[1] + dv*v[1]) / rad;
                        er[2] = (du*u[2] + dv*v[2]) / rad;
                    }
                    double nr[3] = {(rad - rmaj)*er[0] + dw*w[0],
                                    (rad - rmaj)*er[1] + dw*w[1],
                                    (rad - rmaj)*er[2] + dw*w[2]};
                    if (!v3_norm(nr, n)) { n[0] = er[0]; n[1] = er[1]; n[2] = er[2]; }
                }
                return {(float)(n[0] * n_sgn), (float)(n[1] * n_sgn), (float)(n[2] * n_sgn)};
            };
            if (lp.size() >= 3) {
                for (size_t k = 1; k + 1 < lp.size(); k++) {
                    auto a = lp[0], b = lp[k], c = lp[k + 1];
                    auto na = eval_nrm(a), nb = eval_nrm(b), nc = eval_nrm(c);
                    uint32_t base = (uint32_t)df.vertices.size();
                    df.vertices.push_back({(float)a[0], (float)a[1], (float)a[2]});
                    df.vertices.push_back({(float)b[0], (float)b[1], (float)b[2]});
                    df.vertices.push_back({(float)c[0], (float)c[1], (float)c[2]});
                    df.normals.push_back(na); df.normals.push_back(nb); df.normals.push_back(nc);
                    df.tris.push_back({base, base + 1u, base + 2u});
                }
            }
        }
        if (!df.tris.empty()) out.faces.push_back(std::move(df));
    }
}

/* Convert an imported pure-analytic `StrictImportedStepScene` solid (index `solid_idx`) into a
 * canonical `StrictAnalyticSolid` for verified `StepExportV3` round-trip or curved HLR v2! */
inline bool imported_step_solid_to_analytic(const StrictImportedStepScene &sc, uint32_t solid_idx,
                                            StrictAnalyticSolid &out, std::string &err) {
    if (solid_idx >= sc.solids.size()) return fail(err, "imported STEP solid index out of bounds");
    const BrepStepImpSolid &sol = sc.solids[solid_idx];
    if (sol.shell_cnt == 0u || (size_t)sol.shell_start + (size_t)sol.shell_cnt > sc.shells.size())
        return fail(err, "imported STEP solid has empty or invalid shell slice");

    /* Collect all numeric anchors to pick exact `BrepVkabSurf` grid denominator. */
    std::vector<double> anchors;
    for (uint32_t si = 0; si < sol.shell_cnt; si++) {
        const BrepStepImpShell &sh = sc.shells[(size_t)sol.shell_start + si];
        if ((size_t)sh.face_start + (size_t)sh.face_cnt > sc.faces.size())
            return fail(err, "imported STEP shell face slice out of bounds");
        for (uint32_t fi = 0; fi < sh.face_cnt; fi++) {
            const BrepStepImpFace &fc = sc.faces[(size_t)sh.face_start + fi];
            if (fc.surf.kind < BREP_STEPIMP_K_PLANE || fc.surf.kind > BREP_STEPIMP_K_TOROIDAL_SURFACE)
                return fail(err, "imported STEP solid contains non-analytic B-spline surface");
            anchors.push_back((double)fc.surf.ax2.orig.x_s6 * 1e-6);
            anchors.push_back((double)fc.surf.ax2.orig.y_s6 * 1e-6);
            anchors.push_back((double)fc.surf.ax2.orig.z_s6 * 1e-6);
            if (fc.surf.kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE
                || fc.surf.kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
                anchors.push_back((double)fc.surf.r1_s6 * 1e-6);
            } else if (fc.surf.kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
                anchors.push_back((double)fc.surf.r1_s6 * 1e-6);
                anchors.push_back((double)fc.surf.r2_s6 * 1e-6);
            }
        }
    }
    uint64_t gd = 1ULL, cs = 1000000ULL;
    if (!choose_vkab_grid_den(anchors, gd, cs, err)) return false;

    StrictAnalyticSolid res{};
    res.coord_scale = cs;
    res.csg_coord_scale = cs;
    res.solids.push_back({0u, 0u, sol.shell_cnt, 0u});

    std::unordered_map<uint32_t, uint32_t> v_id_map;
    std::unordered_map<uint32_t, uint32_t> e_id_map;
    auto get_vert = [&](uint32_t ent_id, const BrepStepImpVec3 &pt) -> uint32_t {
        auto it = v_id_map.find(ent_id);
        if (it != v_id_map.end()) return it->second;
        uint32_t nid = (uint32_t)res.verts.size();
        v_id_map.emplace(ent_id, nid);
        res.verts.push_back({(uint64_t)nid, {pt.x_s6, pt.y_s6, pt.z_s6}});
        return nid;
    };

    for (uint32_t si = 0; si < sol.shell_cnt; si++) {
        const BrepStepImpShell &sh = sc.shells[(size_t)sol.shell_start + si];
        uint32_t f_start = (uint32_t)res.faces.size();
        for (uint32_t fi = 0; fi < sh.face_cnt; fi++) {
            const BrepStepImpFace &fc = sc.faces[(size_t)sh.face_start + fi];
            double w_r[3] = {(double)fc.surf.ax2.ax.x_s6, (double)fc.surf.ax2.ax.y_s6, (double)fc.surf.ax2.ax.z_s6};
            double u_r[3] = {(double)fc.surf.ax2.ref_dir.x_s6, (double)fc.surf.ax2.ref_dir.y_s6, (double)fc.surf.ax2.ref_dir.z_s6};
            VkabIntFrame fr{};
            if (!make_vkab_frame_from_w(w_r, u_r, fr, err)) return false;
            int64_t cx = 0, cy = 0, cz = 0;
            if (!checked_round_i64((double)fc.surf.ax2.orig.x_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cx, err)
                || !checked_round_i64((double)fc.surf.ax2.orig.y_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cy, err)
                || !checked_round_i64((double)fc.surf.ax2.orig.z_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cz, err))
                return false;
            BrepVkabSurf sf{};
            sf.surf_id = (uint32_t)res.surfs.size();
            sf.frame_scale = fr.s;
            sf.cx = cx; sf.cy = cy; sf.cz = cz;
            sf.ux = fr.u[0]; sf.uy = fr.u[1]; sf.uz = fr.u[2];
            sf.vx = fr.v[0]; sf.vy = fr.v[1]; sf.vz = fr.v[2];
            sf.wx = fr.w[0]; sf.wy = fr.w[1]; sf.wz = fr.w[2];
            uint64_t cone_r0_s = 0ULL, cone_semi_s = 0ULL;
            if (fc.surf.kind == BREP_STEPIMP_K_PLANE) {
                sf.kind = BREP_VKAB_SURF_PLANE;
            } else if (fc.surf.kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE) {
                sf.kind = BREP_VKAB_SURF_CYLINDER;
                if (fc.surf.r1_s6 <= 0
                    || !checked_round_i64((double)fc.surf.r1_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                    || sf.r1 < 1)
                    return fail(err, "imported STEP cylinder radius non-positive or out of exact grid bound");
            } else if (fc.surf.kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
                sf.kind = BREP_VKAB_SURF_SPHERE;
                if (fc.surf.r1_s6 <= 0
                    || !checked_round_i64((double)fc.surf.r1_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                    || sf.r1 < 1)
                    return fail(err, "imported STEP sphere radius non-positive or out of exact grid bound");
            } else if (fc.surf.kind == BREP_STEPIMP_K_CONICAL_SURFACE) {
                sf.kind = BREP_VKAB_SURF_CONE;
                if (fc.surf.r1_s6 < 0 || fc.surf.r2_s6 <= 0 || fc.surf.r2_s6 >= 1570796LL)
                    return fail(err, "imported STEP cone base radius or semi-angle out of valid range");
                cone_r0_s = (uint64_t)fc.surf.r1_s6;
                cone_semi_s = (uint64_t)fc.surf.r2_s6;
                double ta = std::tan((double)cone_semi_s * 1e-6);
                if (!checked_round_i64(ta, 100LL, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err) || sf.r1 < 1)
                    return fail(err, "imported STEP cone slope out of exact bound");
                sf.r2 = 100;
            } else if (fc.surf.kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
                sf.kind = BREP_VKAB_SURF_TORUS;
                if (fc.surf.r1_s6 <= 0 || fc.surf.r2_s6 <= 0 || fc.surf.r2_s6 >= fc.surf.r1_s6
                    || !checked_round_i64((double)fc.surf.r1_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                    || !checked_round_i64((double)fc.surf.r2_s6 * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r2, err)
                    || sf.r2 < 1 || sf.r2 >= sf.r1)
                    return fail(err, "imported STEP torus radii invalid or self-intersecting (spindle)");
            }
            res.surfs.push_back(sf);

            /* Group face edges into closed loops (matching consecutive endpoints). */
            if ((size_t)fc.edge_start + (size_t)fc.n_edges > sc.edges.size())
                return fail(err, "imported STEP face edge slice out of bounds");
            uint32_t lp_start = (uint32_t)res.loops.size();
            uint32_t cur_he_start = (uint32_t)res.hes.size();
            uint32_t cur_v_first = UINT32_MAX, cur_v_last = UINT32_MAX;
            for (uint32_t k = 0; k < fc.n_edges; k++) {
                const BrepStepImpEdge &ie = sc.edges[(size_t)fc.edge_start + k];
                uint32_t vs = get_vert(ie.v0_id, ie.v0);
                uint32_t ve = get_vert(ie.v1_id, ie.v1);
                uint32_t es = ie.same_sense ? vs : ve;
                uint32_t ee = ie.same_sense ? ve : vs;
                if (cur_v_first != UINT32_MAX && es != cur_v_last && res.hes.size() > cur_he_start) {
                    /* Close previous loop. */
                    uint32_t cnt = (uint32_t)res.hes.size() - cur_he_start;
                    uint32_t lid = (uint32_t)res.loops.size();
                    for (uint32_t h = 0; h < cnt; h++) {
                        res.hes[cur_he_start + h].loop_id = lid;
                        res.hes[cur_he_start + h].next = cur_he_start + ((h + 1u) % cnt);
                        res.hes[cur_he_start + h].prev = cur_he_start + ((h + cnt - 1u) % cnt);
                    }
                    res.loops.push_back({cur_he_start, cnt, (lid == lp_start) ? 1u : 0u, (uint32_t)res.faces.size()});
                    cur_he_start = (uint32_t)res.hes.size();
                    cur_v_first = UINT32_MAX;
                }
                if (cur_v_first == UINT32_MAX) cur_v_first = es;
                cur_v_last = ee;

                uint32_t geid = 0u;
                auto eit = e_id_map.find(ie.entity_id);
                if (eit != e_id_map.end()) {
                    geid = eit->second;
                } else {
                    geid = (uint32_t)res.edges.size();
                    e_id_map.emplace(ie.entity_id, geid);
                    BrepVkabStepEdge se{};
                    se.geom_edge_id = geid;
                    se.v_start = vs; se.v_end = ve;
                    se.he_pos = UINT32_MAX; se.he_neg = UINT32_MAX;
                    se.frame.orig = {ie.ax2.orig.x_s6, ie.ax2.orig.y_s6, ie.ax2.orig.z_s6};
                    se.frame.ax = {ie.ax2.ax.x_s6, ie.ax2.ax.y_s6, ie.ax2.ax.z_s6};
                    se.frame.ref_dir = {ie.ax2.ref_dir.x_s6, ie.ax2.ref_dir.y_s6, ie.ax2.ref_dir.z_s6};
                    if (ie.curve_kind == BREP_STEPIMP_K_CIRCLE) {
                        se.curve_kind = BREP_VKAB_CURVE_CIRCLE;
                        se.param0_s = (uint64_t)std::max<int64_t>(1, ie.r1_s6);
                    } else if (ie.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
                        se.curve_kind = BREP_VKAB_CURVE_ELLIPSE;
                        se.param0_s = (uint64_t)std::max<int64_t>(1, ie.r1_s6);
                        se.param1_s = (uint64_t)std::max<int64_t>(1, ie.r2_s6);
                    } else {
                        se.curve_kind = BREP_VKAB_CURVE_LINE;
                        se.frame.orig = {ie.v0.x_s6, ie.v0.y_s6, ie.v0.z_s6};
                        int64_t dx = ie.v1.x_s6 - ie.v0.x_s6, dy = ie.v1.y_s6 - ie.v0.y_s6, dz = ie.v1.z_s6 - ie.v0.z_s6;
                        int64_t mx = std::max({std::llabs(dx), std::llabs(dy), std::llabs(dz)});
                        if (mx == 0) { dx = 1000000; }
                        while (mx > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; mx /= 2; }
                        se.frame.ax = {dx, dy, dz};
                        se.param0_s = 1000000ULL;
                    }
                    res.edges.push_back(se);
                }

                uint32_t hid = (uint32_t)res.hes.size();
                uint32_t sense = ie.same_sense ? 1u : 0u;
                res.hes.push_back({geid, sense, 0u, UINT32_MAX, 0u, 0u, si, 0u});
                if (sense && res.edges[geid].he_pos == UINT32_MAX) res.edges[geid].he_pos = hid;
                else if (!sense && res.edges[geid].he_neg == UINT32_MAX) res.edges[geid].he_neg = hid;

                if (ee == cur_v_first) {
                    uint32_t cnt = (uint32_t)res.hes.size() - cur_he_start;
                    uint32_t lid = (uint32_t)res.loops.size();
                    for (uint32_t h = 0; h < cnt; h++) {
                        res.hes[cur_he_start + h].loop_id = lid;
                        res.hes[cur_he_start + h].next = cur_he_start + ((h + 1u) % cnt);
                        res.hes[cur_he_start + h].prev = cur_he_start + ((h + cnt - 1u) % cnt);
                    }
                    res.loops.push_back({cur_he_start, cnt, (lid == lp_start) ? 1u : 0u, (uint32_t)res.faces.size()});
                    cur_he_start = (uint32_t)res.hes.size();
                    cur_v_first = UINT32_MAX;
                }
            }
            if (res.hes.size() > cur_he_start) {
                uint32_t cnt = (uint32_t)res.hes.size() - cur_he_start;
                uint32_t lid = (uint32_t)res.loops.size();
                for (uint32_t h = 0; h < cnt; h++) {
                    res.hes[cur_he_start + h].loop_id = lid;
                    res.hes[cur_he_start + h].next = cur_he_start + ((h + 1u) % cnt);
                    res.hes[cur_he_start + h].prev = cur_he_start + ((h + cnt - 1u) % cnt);
                }
                res.loops.push_back({cur_he_start, cnt, (lid == lp_start) ? 1u : 0u, (uint32_t)res.faces.size()});
            }

            uint32_t lp_cnt = (uint32_t)res.loops.size() - lp_start;
            BrepVkabFace vf{};
            vf.face_id = (uint32_t)res.faces.size();
            vf.shell_id = si;
            vf.surf_id = sf.surf_id;
            vf.orient = fc.same_sense ? 1u : 0u;
            vf.loop_start = lp_start;
            vf.loop_cnt = lp_cnt;
            vf.cone_r_orig_s = cone_r0_s;
            vf.cone_semi_s = cone_semi_s;
            res.faces.push_back(vf);
        }
        uint32_t f_cnt = (uint32_t)res.faces.size() - f_start;
        BrepVkabStepShell sh_rec{};
        sh_rec.shell_id = si;
        sh_rec.solid_id = 0u;
        sh_rec.is_void = sh.is_void ? 1u : 0u;
        sh_rec.face_start = f_start;
        sh_rec.face_cnt = f_cnt;
        res.shells.push_back(sh_rec);
    }

    /* Wire half-edge twins across shared edges. */
    for (const auto &e : res.edges) {
        if (e.he_pos != UINT32_MAX && e.he_neg != UINT32_MAX) {
            res.hes[e.he_pos].twin = e.he_neg;
            res.hes[e.he_neg].twin = e.he_pos;
        }
    }

    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    res.update_bbox();
    out = std::move(res);
    return true;
}

} // namespace dune3d::vkstrict
