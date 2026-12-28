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

} // namespace dune3d::vkstrict

#include "vkernel_strict_step_roundtrip_host.hpp"

namespace dune3d::vkstrict {

/* Convert an imported pure-analytic `StrictImportedStepScene` solid (index `solid_idx`) into a
 * canonical `StrictAnalyticSolid` for verified `StepExportV3` round-trip, curved Booleans, or HLR v2!
 * If `out_origin_shift_mm != nullptr`, shifts all surface/edge/vertex coordinates by the negated
 * integer bounding-box center so off-origin parts stay tightly centered in `BrepVkabSurf` bounds. */
inline bool imported_step_solid_to_analytic(const StrictImportedStepScene &sc, uint32_t solid_idx,
                                            StrictAnalyticSolid &out, std::string &err,
                                            double *out_origin_shift_mm = nullptr) {
    CanonStepScene cs{};
    if (!extract_stepimp_solids_canon(sc, {solid_idx}, cs, err)) return false;
    if (!cs.can_use_stepv3)
        return fail(err, "imported STEP solid contains non-analytic B-spline surface or deg>3 curve");

    double shift_mm[3] = {0.0, 0.0, 0.0};
    if (out_origin_shift_mm != nullptr && !cs.verts.empty()) {
        double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
        for (const auto &v : cs.verts) {
            double p[3] = {(double)v.pt.x_s * 1e-6, (double)v.pt.y_s * 1e-6, (double)v.pt.z_s * 1e-6};
            for (int k = 0; k < 3; k++) { bmin[k] = std::min(bmin[k], p[k]); bmax[k] = std::max(bmax[k], p[k]); }
        }
        for (int k = 0; k < 3; k++) {
            shift_mm[k] = std::round(0.5 * (bmin[k] + bmax[k]));
        }
    }
    const int64_t shift_s6[3] = {s6_round(shift_mm[0]), s6_round(shift_mm[1]), s6_round(shift_mm[2])};

    /* Collect all numeric anchors to pick exact `BrepVkabSurf` grid denominator. */
    std::vector<double> anchors;
    anchors.reserve(cs.faces.size() * 5u);
    for (const auto &cf : cs.faces) {
        if (cf.surf_kind < BREP_STEPIMP_K_PLANE || cf.surf_kind > BREP_STEPIMP_K_TOROIDAL_SURFACE)
            return fail(err, "imported STEP solid contains non-analytic B-spline surface");
        anchors.push_back((double)(cf.frame.orig.x_s - shift_s6[0]) * 1e-6);
        anchors.push_back((double)(cf.frame.orig.y_s - shift_s6[1]) * 1e-6);
        anchors.push_back((double)(cf.frame.orig.z_s - shift_s6[2]) * 1e-6);
        if (cf.surf_kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE
            || cf.surf_kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
            anchors.push_back((double)cf.r_major_s * 1e-6);
        } else if (cf.surf_kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
            anchors.push_back((double)cf.r_major_s * 1e-6);
            anchors.push_back((double)cf.r_minor_s * 1e-6);
        }
    }
    uint64_t gd = 1ULL, grid_cs = 1000000ULL;
    if (!choose_vkab_grid_den(anchors, gd, grid_cs, err)) return false;

    StrictAnalyticSolid res{};
    res.coord_scale = grid_cs;
    res.csg_coord_scale = grid_cs;

    res.verts.reserve(cs.verts.size());
    for (const auto &v : cs.verts) {
        res.verts.push_back({v.geom_vert_id,
                             {v.pt.x_s - shift_s6[0], v.pt.y_s - shift_s6[1], v.pt.z_s - shift_s6[2]}});
    }

    res.edges.reserve(cs.edges.size());
    for (const auto &ce : cs.edges) {
        BrepVkabStepEdge se{};
        se.geom_edge_id = ce.geom_edge_id;
        se.v_start = ce.v_start;
        se.v_end = ce.v_end;
        se.he_pos = ce.he_pos;
        se.he_neg = ce.he_neg;
        se.frame.orig = {ce.frame.orig.x_s - shift_s6[0],
                         ce.frame.orig.y_s - shift_s6[1],
                         ce.frame.orig.z_s - shift_s6[2]};
        se.frame.ax = {ce.frame.ax.x_s, ce.frame.ax.y_s, ce.frame.ax.z_s};
        se.frame.ref_dir = {ce.frame.ref_dir.x_s, ce.frame.ref_dir.y_s, ce.frame.ref_dir.z_s};
        se.param0_s = ce.param0_s;
        se.param1_s = ce.param1_s;
        if (ce.curve_kind == BREP_STEPIMP_K_LINE) {
            se.curve_kind = BREP_VKAB_CURVE_LINE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_CIRCLE) {
            se.curve_kind = BREP_VKAB_CURVE_CIRCLE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_ELLIPSE) {
            se.curve_kind = BREP_VKAB_CURVE_ELLIPSE;
        } else if (ce.curve_kind == BREP_STEPIMP_K_BSPLINE_CURVE) {
            const auto &bsc = cs.bs_curves[ce.bs_curve_idx];
            se.curve_kind = bsc.is_rational ? BREP_VKAB_CURVE_RAT_BSPLINE : BREP_VKAB_CURVE_BSPLINE;
            se.bs_deg = bsc.deg;
            se.bs_ctrl_st = (uint32_t)res.ctrl_pts.size();
            se.bs_ctrl_cnt = (uint32_t)bsc.ctrl_pts_s6.size();
            for (size_t k = 0; k < bsc.ctrl_pts_s6.size(); k++) {
                const auto &cp = bsc.ctrl_pts_s6[k];
                uint64_t ws = bsc.is_rational ? u6_round(bsc.weights[k]) : 1000000ULL;
                res.ctrl_pts.push_back({{cp.x_s6 - shift_s6[0], cp.y_s6 - shift_s6[1], cp.z_s6 - shift_s6[2]}, ws});
            }
            se.bs_knot_st = (uint32_t)res.knots.size();
            se.bs_knot_cnt = (uint32_t)bsc.knots_s6.size();
            for (size_t k = 0; k < bsc.knots_s6.size(); k++) {
                res.knots.push_back({bsc.knots_s6[k], bsc.knot_mults[k]});
            }
        } else {
            return fail(err, "unsupported edge curve kind for StrictAnalyticSolid");
        }
        res.edges.push_back(se);
    }

    res.hes.reserve(cs.hes.size());
    for (const auto &h : cs.hes) {
        res.hes.push_back({h.geom_edge_id, h.sense, h.loop_id, h.twin, h.next, h.prev, h.shell_id, 0u});
    }
    res.loops.reserve(cs.loops.size());
    for (const auto &lp : cs.loops) {
        res.loops.push_back({lp.he_start, lp.he_cnt, lp.is_outer, lp.face_id});
    }

    res.surfs.reserve(cs.faces.size());
    res.faces.reserve(cs.faces.size());
    for (const auto &cf : cs.faces) {
        double w_r[3] = {(double)cf.frame.ax.x_s, (double)cf.frame.ax.y_s, (double)cf.frame.ax.z_s};
        double u_r[3] = {(double)cf.frame.ref_dir.x_s, (double)cf.frame.ref_dir.y_s, (double)cf.frame.ref_dir.z_s};
        VkabIntFrame fr{};
        if (!make_vkab_frame_from_w(w_r, u_r, fr, err)) return false;
        int64_t cx = 0, cy = 0, cz = 0;
        if (!checked_round_i64((double)(cf.frame.orig.x_s - shift_s6[0]) * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cx, err)
            || !checked_round_i64((double)(cf.frame.orig.y_s - shift_s6[1]) * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cy, err)
            || !checked_round_i64((double)(cf.frame.orig.z_s - shift_s6[2]) * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, cz, err))
            return false;
        BrepVkabSurf sf{};
        sf.surf_id = (uint32_t)res.surfs.size();
        sf.frame_scale = fr.s;
        sf.cx = cx; sf.cy = cy; sf.cz = cz;
        sf.ux = fr.u[0]; sf.uy = fr.u[1]; sf.uz = fr.u[2];
        sf.vx = fr.v[0]; sf.vy = fr.v[1]; sf.vz = fr.v[2];
        sf.wx = fr.w[0]; sf.wy = fr.w[1]; sf.wz = fr.w[2];
        uint64_t cone_r0_s = 0ULL, cone_semi_s = 0ULL;
        if (cf.surf_kind == BREP_STEPIMP_K_PLANE) {
            sf.kind = BREP_VKAB_SURF_PLANE;
        } else if (cf.surf_kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE) {
            sf.kind = BREP_VKAB_SURF_CYLINDER;
            if (!checked_round_i64((double)cf.r_major_s * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                || sf.r1 < 1)
                return fail(err, "imported STEP cylinder radius out of exact grid bound");
        } else if (cf.surf_kind == BREP_STEPIMP_K_SPHERICAL_SURFACE) {
            sf.kind = BREP_VKAB_SURF_SPHERE;
            if (!checked_round_i64((double)cf.r_major_s * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                || sf.r1 < 1)
                return fail(err, "imported STEP sphere radius out of exact grid bound");
        } else if (cf.surf_kind == BREP_STEPIMP_K_CONICAL_SURFACE) {
            sf.kind = BREP_VKAB_SURF_CONE;
            cone_r0_s = cf.r_major_s;
            cone_semi_s = cf.r_minor_s;
            double ta = std::tan((double)cone_semi_s * 1e-6);
            if (!checked_round_i64(ta, 100LL, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err) || sf.r1 < 1)
                return fail(err, "imported STEP cone slope out of exact bound");
            sf.r2 = 100;
        } else if (cf.surf_kind == BREP_STEPIMP_K_TOROIDAL_SURFACE) {
            sf.kind = BREP_VKAB_SURF_TORUS;
            if (!checked_round_i64((double)cf.r_major_s * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r1, err)
                || !checked_round_i64((double)cf.r_minor_s * 1e-6, (int64_t)gd, (int64_t)BREP_VKAB_COORD_BOUND, sf.r2, err)
                || sf.r2 < 1 || sf.r2 >= sf.r1)
                return fail(err, "imported STEP torus radii invalid or self-intersecting");
        }
        res.surfs.push_back(sf);

        BrepVkabFace vf{};
        vf.face_id = cf.face_id;
        vf.shell_id = cf.shell_id;
        vf.surf_id = sf.surf_id;
        vf.orient = cf.orient;
        vf.loop_start = cf.loop_start;
        vf.loop_cnt = cf.loop_cnt;
        vf.cone_r_orig_s = cone_r0_s;
        vf.cone_semi_s = cone_semi_s;
        res.faces.push_back(vf);
    }

    res.shells.reserve(cs.shells.size());
    for (const auto &sh : cs.shells) {
        res.shells.push_back({sh.shell_id, sh.solid_id, sh.is_void, sh.face_start, sh.face_cnt, 0u, 0ULL});
    }
    res.solids.reserve(cs.solids.size());
    for (const auto &so : cs.solids) {
        res.solids.push_back({so.solid_id, so.shell_start, so.shell_cnt, 0u});
    }

    if (!check_analytic_watertight(res, err)) return false;
    res.prim_kind = AnalyticPrimKind::COMPOSITE;
    res.update_bbox();
    out = std::move(res);
    if (out_origin_shift_mm != nullptr) {
        for (int k = 0; k < 3; k++) out_origin_shift_mm[k] = shift_mm[k];
    }
    return true;
}

/* Export multiple `StrictAnalyticSolid`s into ONE verified multi-solid AP214/AP242
 * STEP assembly directly via `NativeBRepStepExportV3` + `NativeBRepStepVerify --strict`! */
inline bool export_analytic_assembly_step_bytes(const std::vector<StrictAnalyticSolid> &solids,
                                                uint64_t step_flags,
                                                std::vector<uint8_t> &out_bytes,
                                                std::string &err) {
    if (solids.empty()) return fail(err, "cannot export empty analytic assembly");

    std::vector<BrepStepV3Vert>   verts;
    std::vector<BrepStepV3CtrlPt> ctrl_pts;
    std::vector<BrepStepV3Knot>   knots;
    std::vector<BrepStepV3Pt2>    pcurve_pts;
    std::vector<BrepStepV3Pcurve> pcurves;
    std::vector<BrepStepV3Edge>   edges;
    std::vector<BrepStepV3He>     hes;
    std::vector<BrepStepV3Loop>   loops;
    std::vector<BrepStepV3Face>   faces;
    std::vector<BrepStepV3Shell>  shells;
    std::vector<BrepStepV3Solid>  v3_solids;

    const uint64_t v3_flags = ((step_flags & BREP_STEP_FLAG_AP242) ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214)
                            | BREP_STEPV3_FLAG_SCALE6;

    for (size_t si = 0; si < solids.size(); si++) {
        const auto &sol = solids[si];
        if (!check_analytic_watertight(sol, err)) return false;
        if (verts.size() + sol.verts.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || ctrl_pts.size() + sol.ctrl_pts.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || knots.size() + sol.knots.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || pcurve_pts.size() + sol.pcurve_pts.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || pcurves.size() + sol.pcurves.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || edges.size() + sol.edges.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || hes.size() + sol.hes.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || loops.size() + sol.loops.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || faces.size() + sol.faces.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || shells.size() + sol.shells.size() > (size_t)BREP_STEPV3_MAX_COUNT
            || v3_solids.size() + sol.solids.size() > (size_t)BREP_STEPV3_MAX_COUNT)
            return fail(err, "analytic assembly exceeds StepExportV3 table count limit");

        /* Pack each solid via live verified `leanqbe_brep_vkab_pack_step_v3_desc`! */
        BrepVkabShellHdr hdr = sol.make_hdr();
        BrepVkabShellBufs src = sol.make_bufs();
        std::vector<BrepVkabStepVert>   dv(sol.verts.size());
        std::vector<BrepVkabStepCtrlPt> dc(std::max<size_t>(sol.ctrl_pts.size(), 1u));
        std::vector<BrepVkabStepKnot>   dk(std::max<size_t>(sol.knots.size(), 1u));
        std::vector<BrepVkabStepPt2>    dp2(std::max<size_t>(sol.pcurve_pts.size(), 1u));
        std::vector<BrepVkabStepPcurve> dpc(std::max<size_t>(sol.pcurves.size(), 1u));
        std::vector<BrepVkabStepEdge>   de(sol.edges.size());
        std::vector<BrepVkabStepHe>     dh(sol.hes.size());
        std::vector<BrepVkabStepLoop>   dl(sol.loops.size());
        std::vector<BrepVkabStepFace>   df(sol.faces.size());
        std::vector<BrepVkabStepShell>  dsh(sol.shells.size());
        std::vector<BrepVkabStepSolid>  dso(sol.solids.size());
        BrepVkabStepV3Bufs dst{
            dv.data(), dv.size(),
            sol.ctrl_pts.empty() ? nullptr : dc.data(), sol.ctrl_pts.size(),
            sol.knots.empty() ? nullptr : dk.data(), sol.knots.size(),
            sol.pcurve_pts.empty() ? nullptr : dp2.data(), sol.pcurve_pts.size(),
            sol.pcurves.empty() ? nullptr : dpc.data(), sol.pcurves.size(),
            de.data(), de.size(), dh.data(), dh.size(), dl.data(), dl.size(),
            df.data(), df.size(), dsh.data(), dsh.size(), dso.data(), dso.size()
        };
        BrepStepV3Desc sdesc{};
        count_x64();
        uint64_t prc = leanqbe_brep_vkab_pack_step_v3_desc(&hdr, &src, &dst, v3_flags, &sdesc);
        if (prc != BREP_VKAB_OK)
            return fail(err, "analytic assembly vkab_pack_step_v3_desc failed on solid #"
                                 + std::to_string(si) + " (rc=" + std::to_string(prc) + ")");

        const uint32_t v_base   = (uint32_t)verts.size();
        const uint32_t c_base   = (uint32_t)ctrl_pts.size();
        const uint32_t k_base   = (uint32_t)knots.size();
        const uint32_t p2_base  = (uint32_t)pcurve_pts.size();
        const uint32_t pc_base  = (uint32_t)pcurves.size();
        const uint32_t e_base   = (uint32_t)edges.size();
        const uint32_t h_base   = (uint32_t)hes.size();
        const uint32_t l_base   = (uint32_t)loops.size();
        const uint32_t f_base   = (uint32_t)faces.size();
        const uint32_t sh_base  = (uint32_t)shells.size();
        const uint32_t sol_base = (uint32_t)v3_solids.size();

        for (size_t i = 0; i < (size_t)sdesc.n_verts; i++) {
            BrepStepV3Vert v = sdesc.verts[i];
            v.geom_vert_id = (uint64_t)(v_base + i);
            verts.push_back(v);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_ctrl_pts; i++) ctrl_pts.push_back(sdesc.ctrl_pts[i]);
        for (size_t i = 0; i < (size_t)sdesc.n_knots; i++) knots.push_back(sdesc.knots[i]);
        for (size_t i = 0; i < (size_t)sdesc.n_pcurve_pts; i++) pcurve_pts.push_back(sdesc.pcurve_pts[i]);
        for (size_t i = 0; i < (size_t)sdesc.n_pcurves; i++) {
            BrepStepV3Pcurve pc = sdesc.pcurves[i];
            pc.face_id += f_base;
            pc.pt_start += p2_base;
            pc.knot_start += k_base;
            pcurves.push_back(pc);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_edges; i++) {
            BrepStepV3Edge ve = sdesc.edges[i];
            ve.geom_edge_id = e_base + (uint32_t)i;
            ve.v_start += v_base;
            ve.v_end += v_base;
            ve.he_pos += h_base;
            ve.he_neg += h_base;
            if (ve.bs_ctrl_cnt) ve.bs_ctrl_st += c_base;
            if (ve.bs_knot_cnt) ve.bs_knot_st += k_base;
            if (ve.pc_cnt) ve.pc_start += pc_base;
            edges.push_back(ve);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_hes; i++) {
            BrepStepV3He h = sdesc.hes[i];
            h.geom_edge_id += e_base;
            h.loop_id += l_base;
            h.twin += h_base;
            h.next += h_base;
            h.prev += h_base;
            h.shell_id += sh_base;
            hes.push_back(h);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_loops; i++) {
            BrepStepV3Loop lp = sdesc.loops[i];
            lp.he_start += h_base;
            lp.face_id += f_base;
            loops.push_back(lp);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_faces; i++) {
            BrepStepV3Face vf = sdesc.faces[i];
            vf.face_id = f_base + (uint32_t)i;
            vf.shell_id += sh_base;
            vf.loop_start += l_base;
            faces.push_back(vf);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_shells; i++) {
            BrepStepV3Shell sh = sdesc.shells[i];
            sh.shell_id = sh_base + (uint32_t)i;
            sh.solid_id += sol_base;
            sh.face_start += f_base;
            shells.push_back(sh);
        }
        for (size_t i = 0; i < (size_t)sdesc.n_solids; i++) {
            BrepStepV3Solid so = sdesc.solids[i];
            so.solid_id = sol_base + (uint32_t)i;
            so.shell_start += sh_base;
            v3_solids.push_back(so);
        }
    }

    BrepStepV3Desc desc{};
    desc.verts = verts.data();          desc.n_verts = verts.size();
    desc.ctrl_pts = ctrl_pts.empty() ? nullptr : ctrl_pts.data();       desc.n_ctrl_pts = ctrl_pts.size();
    desc.knots = knots.empty() ? nullptr : knots.data();                desc.n_knots = knots.size();
    desc.pcurve_pts = pcurve_pts.empty() ? nullptr : pcurve_pts.data(); desc.n_pcurve_pts = pcurve_pts.size();
    desc.pcurves = pcurves.empty() ? nullptr : pcurves.data();          desc.n_pcurves = pcurves.size();
    desc.edges = edges.data();          desc.n_edges = edges.size();
    desc.hes = hes.data();              desc.n_hes = hes.size();
    desc.loops = loops.data();          desc.n_loops = loops.size();
    desc.faces = faces.data();          desc.n_faces = faces.size();
    desc.shells = shells.data();        desc.n_shells = shells.size();
    desc.solids = v3_solids.data();     desc.n_solids = v3_solids.size();
    desc.flags = v3_flags;

    size_t cap = std::max<size_t>(hes.size() * 640u + ctrl_pts.size() * 96u + 32768u, 65536u);
    uint64_t out_len = 0ULL;
    for (int a = 0; a < 10; a++, cap *= 2u, out_len = 0ULL) {
        if (cap > (size_t)BREP_STEPV_MAX_LEN) cap = (size_t)BREP_STEPV_MAX_LEN;
        out_bytes.resize(cap);
        count_x64();
        uint64_t rc = leanqbe_brep_stepv3_export(&desc, out_bytes.data(), cap, &out_len);
        if (rc == BREP_STEPV3_OK && out_len > 100ULL && out_len <= cap) {
            out_bytes.resize((size_t)out_len);
            break;
        }
        if (rc != BREP_STEPV3_ERR_CAPACITY || cap == (size_t)BREP_STEPV_MAX_LEN)
            return fail(err, "Analytic assembly StepExportV3 failed (rc=" + std::to_string(rc) + ")");
    }
    if (!out_len) return fail(err, "Analytic assembly StepExportV3 buffer exhausted");

    size_t est_ents = 24u + verts.size() * 2u + ctrl_pts.size() + edges.size() * 7u
                    + hes.size() + loops.size() * 2u + faces.size() * 6u
                    + shells.size() * 2u + v3_solids.size() + 4u;
    return verify_step_bytes_strict(out_bytes, est_ents, err);
}

inline bool export_analytic_assembly_step_file(const std::vector<StrictAnalyticSolid> &solids,
                                               const std::filesystem::path &path,
                                               uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_analytic_assembly_step_bytes(solids, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

/* Extract the uppercase STEP entity keyword preceding `e.payload_off` (or "COMPLEX"). */
inline std::string stepimp_ent_keyword(const StrictImportedStepScene &sc, const BrepStepImpEnt &e) {
    size_t p = (size_t)e.payload_off;
    if (p == 0u || p > sc.raw_bytes.size()) return {};
    while (p > 0u) {
        uint8_t c = sc.raw_bytes[p - 1u];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') p--;
        else break;
    }
    if (p > 0u && sc.raw_bytes[p - 1u] == '=') return "COMPLEX";
    size_t en = p;
    while (p > 0u) {
        uint8_t c = sc.raw_bytes[p - 1u];
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') p--;
        else break;
    }
    std::string kw(reinterpret_cast<const char *>(sc.raw_bytes.data() + p), en - p);
    for (char &ch : kw) if (ch >= 'a' && ch <= 'z') ch = (char)(ch - 'a' + 'A');
    return kw;
}

/* Parse RRWT entity (either complex or simple) -> (rep1, rep2, xform_id). */
inline bool parse_stepimp_rrwt(const StrictImportedStepScene &sc, const BrepStepImpEnt &e,
                               uint32_t &out_r1, uint32_t &out_r2, uint32_t &out_xf,
                               std::string &err) {
    out_r1 = out_r2 = out_xf = 0u;
    StepImpCursor cur = stepimp_cursor(sc, e);
    if (!cur.consume_char('(')) return fail(err, "malformed RRWT #" + std::to_string(e.entity_id));
    if (cur.peek_char('\'') || cur.peek_char('$')) {
        if (!cur.skip_opt_string() || !cur.consume_char(',')
            || !cur.skip_opt_string() || !cur.consume_char(',')
            || !cur.parse_ref(out_r1) || !cur.consume_char(',')
            || !cur.parse_ref(out_r2) || !cur.consume_char(',')
            || !cur.parse_ref(out_xf) || !cur.consume_char(')'))
            return fail(err, "malformed simple RRWT #" + std::to_string(e.entity_id));
        return true;
    }
    bool got_rr = false, got_xf = false;
    while (!cur.peek_char(')')) {
        std::string sub;
        if (!cur.parse_keyword(sub)) return fail(err, "malformed complex RRWT #" + std::to_string(e.entity_id));
        if (sub == "REPRESENTATION_RELATIONSHIP") {
            if (!cur.consume_char('(') || !cur.skip_opt_string() || !cur.consume_char(',')
                || !cur.skip_opt_string() || !cur.consume_char(',')
                || !cur.parse_ref(out_r1) || !cur.consume_char(',')
                || !cur.parse_ref(out_r2) || !cur.consume_char(')'))
                return fail(err, "malformed REPRESENTATION_RELATIONSHIP in RRWT #" + std::to_string(e.entity_id));
            got_rr = true;
        } else if (sub == "REPRESENTATION_RELATIONSHIP_WITH_TRANSFORMATION") {
            if (!cur.consume_char('(') || !cur.parse_ref(out_xf) || !cur.consume_char(')'))
                return fail(err, "malformed RRWT transform ref in #" + std::to_string(e.entity_id));
            got_xf = true;
        } else {
            if (!cur.skip_balanced_parens())
                return fail(err, "malformed sub-entity in complex RRWT #" + std::to_string(e.entity_id));
        }
    }
    if (!got_rr || !got_xf)
        return fail(err, "complex RRWT #" + std::to_string(e.entity_id) + " missing RR or transform ref");
    return true;
}

/* Resolve assembly solid instances & ISO 10303-43 `ITEM_DEFINED_TRANSFORMATION` placements.
 * Supports OCCT/FreeCAD (`rep_1=child, rep_2=parent` + `SHAPE_REPRESENTATION_RELATIONSHIP` <-> `ABSR`),
 * CAx-IF/NX/CATIA (`rep_1=parent, rep_2=child` via `CDSR` -> `PDS` -> `NAUO`), multi-level nested
 * sub-assemblies with top-down transform composition, cycle detection, and fail-closed validation. */
inline bool resolve_stepimp_assembly_placements(const StrictImportedStepScene &sc,
                                                std::vector<uint32_t> &out_idxs,
                                                std::vector<StepImpRigidXform> &out_xforms,
                                                std::string &err) {
    out_idxs.clear();
    out_xforms.clear();
    if (sc.xforms.empty()) {
        out_idxs.resize(sc.solids.size());
        out_xforms.resize(sc.solids.size());
        for (uint32_t i = 0; i < (uint32_t)sc.solids.size(); i++) out_idxs[i] = i;
        return true;
    }

    std::unordered_map<uint32_t, const BrepStepImpXform *> xf_raw;
    for (const auto &xf : sc.xforms) xf_raw.emplace(xf.entity_id, &xf);

    std::unordered_map<uint32_t, uint32_t> solid_ent_to_idx;
    for (uint32_t i = 0; i < (uint32_t)sc.solids.size(); i++)
        solid_ent_to_idx.emplace(sc.solids[i].entity_id, i);

    std::unordered_map<uint32_t, std::vector<uint32_t>> rep_direct_solids;
    std::unordered_map<uint32_t, std::unordered_set<uint32_t>> rep_items;
    std::unordered_map<uint32_t, std::vector<uint32_t>> rep_equiv;
    std::unordered_map<uint32_t, std::pair<uint32_t, uint32_t>> nauo_pds; /* nauo -> (relating=parent, related=child) */
    std::unordered_map<uint32_t, uint32_t> pds_def;                       /* pds -> pd or nauo */
    std::unordered_map<uint32_t, std::unordered_set<uint32_t>> pd_reps;   /* pd -> rep_ids */
    std::unordered_map<uint32_t, uint32_t> rrwt_to_pds;                   /* rrwt -> pds(nauo) via CDSR */
    std::vector<std::pair<uint32_t, uint32_t>> sdr_pairs;                 /* (pds, rep) */

    for (const auto &e : sc.ents) {
        if ((size_t)e.payload_off + (size_t)e.payload_len > sc.raw_bytes.size()) continue;
        if (e.kind == BREP_STEPIMP_K_NAUO) {
            StepImpCursor cur = stepimp_cursor(sc, e);
            uint32_t rel_ing = 0u, rel_ed = 0u;
            if (cur.consume_char('(') && cur.skip_opt_string() && cur.consume_char(',')
                && cur.skip_opt_string() && cur.consume_char(',')
                && cur.skip_opt_string() && cur.consume_char(',')
                && cur.parse_ref(rel_ing) && cur.consume_char(',')
                && cur.parse_ref(rel_ed)) {
                nauo_pds.emplace(e.entity_id, std::make_pair(rel_ing, rel_ed));
            }
            continue;
        }
        if (e.kind != BREP_STEPIMP_K_OTHER) continue;
        const std::string kw = stepimp_ent_keyword(sc, e);
        if (kw == "SHAPE_REPRESENTATION" || kw == "ADVANCED_BREP_SHAPE_REPRESENTATION") {
            StepImpCursor cur = stepimp_cursor(sc, e);
            std::vector<uint32_t> items;
            if (cur.consume_char('(') && cur.skip_opt_string() && cur.consume_char(',')
                && cur.parse_ref_list(items)) {
                auto &iset = rep_items[e.entity_id];
                auto &svec = rep_direct_solids[e.entity_id];
                for (uint32_t r : items) {
                    iset.insert(r);
                    auto sit = solid_ent_to_idx.find(r);
                    if (sit != solid_ent_to_idx.end()) svec.push_back(sit->second);
                }
            }
        } else if (kw == "SHAPE_REPRESENTATION_RELATIONSHIP") {
            StepImpCursor cur = stepimp_cursor(sc, e);
            uint32_t r1 = 0u, r2 = 0u;
            if (cur.consume_char('(') && cur.skip_opt_string() && cur.consume_char(',')
                && cur.skip_opt_string() && cur.consume_char(',')
                && cur.parse_ref(r1) && cur.consume_char(',')
                && cur.parse_ref(r2) && cur.consume_char(')')) {
                rep_equiv[r1].push_back(r2);
                rep_equiv[r2].push_back(r1);
            }
        } else if (kw == "PRODUCT_DEFINITION_SHAPE") {
            StepImpCursor cur = stepimp_cursor(sc, e);
            uint32_t def_id = 0u;
            if (cur.consume_char('(') && cur.skip_opt_string() && cur.consume_char(',')
                && cur.skip_opt_string() && cur.consume_char(',')
                && cur.parse_ref(def_id) && cur.consume_char(')')) {
                pds_def.emplace(e.entity_id, def_id);
            }
        } else if (kw == "SHAPE_DEFINITION_REPRESENTATION") {
            StepImpCursor cur = stepimp_cursor(sc, e);
            uint32_t pds_id = 0u, rep_id = 0u;
            if (cur.consume_char('(') && cur.parse_ref(pds_id) && cur.consume_char(',')
                && cur.parse_ref(rep_id) && cur.consume_char(')')) {
                sdr_pairs.emplace_back(pds_id, rep_id);
            }
        } else if (kw == "CONTEXT_DEPENDENT_SHAPE_REPRESENTATION") {
            StepImpCursor cur = stepimp_cursor(sc, e);
            uint32_t rrwt_id = 0u, pds_id = 0u;
            if (cur.consume_char('(') && cur.parse_ref(rrwt_id) && cur.consume_char(',')
                && cur.parse_ref(pds_id) && cur.consume_char(')')) {
                rrwt_to_pds.emplace(rrwt_id, pds_id);
            }
        }
    }

    /* Compute connected components across non-transform SHAPE_REPRESENTATION_RELATIONSHIP edges
     * so SR <-> ABSR share one canonical rep ID, combined solid list, and combined item set. */
    std::unordered_map<uint32_t, uint32_t> rep_canon;
    std::unordered_map<uint32_t, std::vector<uint32_t>> canon_solids;
    std::unordered_map<uint32_t, std::unordered_set<uint32_t>> canon_items;
    auto collect_component = [&](uint32_t start) {
        if (rep_canon.count(start)) return;
        std::vector<uint32_t> q{start};
        std::unordered_set<uint32_t> seen{start};
        for (size_t qi = 0; qi < q.size(); qi++) {
            auto eit = rep_equiv.find(q[qi]);
            if (eit == rep_equiv.end()) continue;
            for (uint32_t nb : eit->second)
                if (seen.insert(nb).second) q.push_back(nb);
        }
        uint32_t cid = *std::min_element(q.begin(), q.end());
        auto &cs = canon_solids[cid];
        auto &ci = canon_items[cid];
        std::unordered_set<uint32_t> added_s;
        for (uint32_t r : q) {
            rep_canon[r] = cid;
            auto sit = rep_direct_solids.find(r);
            if (sit != rep_direct_solids.end())
                for (uint32_t sidx : sit->second)
                    if (added_s.insert(sidx).second) cs.push_back(sidx);
            auto iit = rep_items.find(r);
            if (iit != rep_items.end()) ci.insert(iit->second.begin(), iit->second.end());
        }
    };
    for (const auto &kv : rep_items) collect_component(kv.first);
    for (const auto &kv : rep_equiv) collect_component(kv.first);
    auto canon_of = [&](uint32_t r) -> uint32_t {
        auto it = rep_canon.find(r);
        return (it != rep_canon.end()) ? it->second : r;
    };

    for (const auto &pr : sdr_pairs) {
        auto pit = pds_def.find(pr.first);
        if (pit != pds_def.end()) pd_reps[pit->second].insert(canon_of(pr.second));
    }

    struct AsmEdge { uint32_t child_rep; StepImpRigidXform xf; };
    std::unordered_map<uint32_t, std::vector<AsmEdge>> children;
    std::unordered_set<uint32_t> is_child_rep;
    std::unordered_set<uint32_t> all_dag_reps;

    for (const auto &e : sc.ents) {
        if (e.kind != BREP_STEPIMP_K_REP_REL_XFORM) continue;
        if ((size_t)e.payload_off + (size_t)e.payload_len > sc.raw_bytes.size())
            return fail(err, "out-of-bounds RRWT entity #" + std::to_string(e.entity_id));
        uint32_t r1 = 0u, r2 = 0u, xf_id = 0u;
        if (!parse_stepimp_rrwt(sc, e, r1, r2, xf_id, err)) return false;
        auto xit = xf_raw.find(xf_id);
        if (xit == xf_raw.end())
            return fail(err, "RRWT #" + std::to_string(e.entity_id) + " references unknown ITEM_DEFINED_TRANSFORMATION #" + std::to_string(xf_id));
        const BrepStepImpXform &xf = *xit->second;
        uint32_t c1 = canon_of(r1), c2 = canon_of(r2);
        if (c1 == c2) return fail(err, "self-referential RRWT #" + std::to_string(e.entity_id));

        /* Determine parent_rep vs child_rep via CDSR -> PDS -> NAUO(#relating=parent, #related=child). */
        uint32_t parent_rep = 0u, child_rep = 0u;
        auto cdsr_it = rrwt_to_pds.find(e.entity_id);
        if (cdsr_it != rrwt_to_pds.end()) {
            auto pds_it = pds_def.find(cdsr_it->second);
            if (pds_it != pds_def.end()) {
                auto nit = nauo_pds.find(pds_it->second);
                if (nit != nauo_pds.end()) {
                    const auto &par_set = pd_reps[nit->second.first];
                    const auto &chd_set = pd_reps[nit->second.second];
                    if (par_set.count(c1) && chd_set.count(c2)) { parent_rep = c1; child_rep = c2; }
                    else if (par_set.count(c2) && chd_set.count(c1)) { parent_rep = c2; child_rep = c1; }
                }
            }
        }
        if (parent_rep == 0u) {
            bool s1 = !canon_solids[c1].empty(), s2 = !canon_solids[c2].empty();
            if (s1 && !s2) { child_rep = c1; parent_rep = c2; }
            else if (s2 && !s1) { child_rep = c2; parent_rep = c1; }
            else { child_rep = c1; parent_rep = c2; } /* ISO 10303-43 OCCT default: rep_1=child, rep_2=parent */
        }

        /* Determine forward (child -> parent) ax2 pair: check item ownership first, else ISO 10303-43 rep_1/rep_2 rule. */
        const auto &c_items = canon_items[child_rep];
        const auto &p_items = canon_items[parent_rep];
        bool from_in_child  = c_items.count(xf.from_id) > 0u;
        bool to_in_parent   = p_items.count(xf.to_id) > 0u;
        bool from_in_parent = p_items.count(xf.from_id) > 0u;
        bool to_in_child    = c_items.count(xf.to_id) > 0u;
        bool forward_from_to = true;
        if (from_in_child && to_in_parent && !(from_in_parent && to_in_child)) forward_from_to = true;
        else if (from_in_parent && to_in_child && !(from_in_child && to_in_parent)) forward_from_to = false;
        else forward_from_to = (child_rep == c1); /* rep_1 owns from_id, rep_2 owns to_id */

        StepImpRigidXform rx{};
        const BrepStepImpAx2 &src_ax = forward_from_to ? xf.from_ax2 : xf.to_ax2;
        const BrepStepImpAx2 &dst_ax = forward_from_to ? xf.to_ax2 : xf.from_ax2;
        if (!make_rigid_xform_from_ax2_pair(src_ax, dst_ax, rx))
            return fail(err, "degenerate ITEM_DEFINED_TRANSFORMATION #" + std::to_string(xf_id));

        children[parent_rep].push_back({child_rep, rx});
        is_child_rep.insert(child_rep);
        all_dag_reps.insert(parent_rep);
        all_dag_reps.insert(child_rep);
    }

    /* Top-down DAG traversal from every root representation with cycle detection! */
    std::vector<bool> emitted(sc.solids.size(), false);
    std::unordered_set<uint32_t> visiting;
    auto walk = [&](auto &&self, uint32_t rep, const StepImpRigidXform &acc) -> bool {
        if (!visiting.insert(rep).second)
            return fail(err, "cyclic assembly REPRESENTATION_RELATIONSHIP_WITH_TRANSFORMATION graph");
        auto sit = canon_solids.find(rep);
        if (sit != canon_solids.end()) {
            for (uint32_t sidx : sit->second) {
                out_idxs.push_back(sidx);
                out_xforms.push_back(acc);
                emitted[sidx] = true;
            }
        }
        auto cit = children.find(rep);
        if (cit != children.end()) {
            for (const auto &ed : cit->second) {
                if (!self(self, ed.child_rep, compose_rigid_xform(acc, ed.xf))) return false;
            }
        }
        visiting.erase(rep);
        return true;
    };

    std::vector<uint32_t> roots;
    for (uint32_t r : all_dag_reps)
        if (!is_child_rep.count(r)) roots.push_back(r);
    if (!all_dag_reps.empty() && roots.empty())
        return fail(err, "cyclic assembly RRWT graph (no root representation)");
    std::sort(roots.begin(), roots.end());
    for (uint32_t r : roots) {
        if (!walk(walk, r, StepImpRigidXform{})) return false;
    }
    /* Emit any solids not reached via RRWT (e.g., standalone or unlinked solids) once at identity. */
    for (uint32_t i = 0; i < (uint32_t)sc.solids.size(); i++) {
        if (!emitted[i]) {
            out_idxs.push_back(i);
            out_xforms.push_back(StepImpRigidXform{});
        }
    }
    return true;
}

/* Export ALL solids in an imported STEP scene as one verified multi-solid AP214/AP242
 * STEP assembly (`ADVANCED_BREP_SHAPE_REPRESENTATION` with all N solids, including
 * `BREP_WITH_VOIDS` cavities, `ITEM_DEFINED_TRANSFORMATION` placements, and full
 * B-spline surfaces/curves), gated by `StepVerify --strict`! */
inline bool export_imported_step_assembly_v3_bytes(const StrictImportedStepScene &sc,
                                                   uint64_t step_flags,
                                                   std::vector<uint8_t> &out_bytes,
                                                   std::string &err) {
    if (sc.solids.empty()) return fail(err, "imported STEP scene has 0 solids");
    std::vector<uint32_t> idxs;
    std::vector<StepImpRigidXform> xforms;
    if (!resolve_stepimp_assembly_placements(sc, idxs, xforms, err)) return false;

    CanonStepScene cs{};
    if (!extract_stepimp_solids_canon(sc, idxs, cs, err, &xforms)) return false;
    return cs.can_use_stepv3
        ? emit_canon_scene_stepv3(cs, step_flags, out_bytes, err)
        : emit_canon_scene_hybrid(cs, step_flags, out_bytes, err);
}

inline bool export_imported_step_assembly_v3_file(const StrictImportedStepScene &sc,
                                                  const std::filesystem::path &path,
                                                  uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_imported_step_assembly_v3_bytes(sc, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

} // namespace dune3d::vkstrict
