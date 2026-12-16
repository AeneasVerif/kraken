/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Complete Zero-OCCT Feature, Freeform, HLR, and STEP Bridges for Dune 3D:
 *   - EntityBezier2D mixed Line+Arc+Bezier2D GroupExtrude (`brep_extrude_bezier2d_*`)
 *   - GroupChamfer (`brep_chamfer_edges`)
 *   - GroupFillet (`brep_fillet_edges`, `brep_fillet_nonconvex_notch`)
 *   - GroupPipe (`brep_pipe_sweep_mitered`, `brep_pipe_sweep_cubic_rail`)
 *   - GroupLoft (`brep_loft_profiles_shell`, `brep_loft_profiles_smooth`)
 *   - SolidModel::export_projections via native `brep_hlr_project_shells` (SVG & DXF)
 *   - All 12 SolidModel::create(...) dispatchers (sole SolidModelVerified backend)
 *   - Zero-OCCT single- & multi-body AP214 STEPExporter
 *   - Honest fail-closed zero-OCCT STEPImporter diagnostic stub
 */
#include "solid_model_verified_internal.hpp"

#include "document/document.hpp"
#include "document/entity/entity.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
#include "document/entity/entity_bezier3d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_line3d.hpp"
#include "document/entity/entity_step.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group.hpp"
#include "document/group/group_chamfer.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_fillet.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_loft.hpp"
#include "document/group/group_mirror_hv.hpp"
#include "document/group/group_pipe.hpp"
#include "document/group/group_polar_array.hpp"
#include "document/group/group_revolve.hpp"
#include "document/group/group_sketch.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "import_step/import.hpp"
#include "import_step/shapes.hpp"
#include "logger/logger.hpp"
#include "util/fs_util.hpp"
#include "util/paths.hpp"
#include "util/step_exporter.hpp"

extern "C" {
#include "brep_freeform.h"
#include "brep_hlr.h"
#include "brep_minkowski.h"
}

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <cctype>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <deque>
#include <filesystem>
#include <format>
#include <fstream>
#include <iomanip>
#include <limits>
#include <locale>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace dune3d {

namespace {

/* ============================================================================
 * 1. Mixed 2D Profile Extraction (Line2D + Arc2D + Circle2D + Bezier2D)
 * ============================================================================ */

struct FfSegData {
    BrepFfSegKind kind = BREP_FF_SEG_LINE;
    glm::dvec2 p0{0, 0};
    glm::dvec2 p1{0, 0};
    glm::dvec2 center{0, 0};
    bool ccw = true;
    glm::dvec2 c1{0, 0};
    glm::dvec2 c2{0, 0};
    u64 face_entity = 0ULL;
};

struct FfLoopData {
    bool is_circle = false;
    glm::dvec2 center{0, 0};
    double radius = 0.0;
    u64 circle_entity = 0ULL;
    std::vector<FfSegData> segs;
    std::vector<glm::dvec2> sample_poly;
    int depth = 0;
    int parent = -1;
};

inline bool is_finite_vec2(const glm::dvec2 &v)
{
    return std::isfinite(v.x) && std::isfinite(v.y);
}

inline bool is_finite_vec3(const glm::dvec3 &v)
{
    return std::isfinite(v.x) && std::isfinite(v.y) && std::isfinite(v.z);
}

glm::dvec2 eval_cubic2d(const glm::dvec2 &p0, const glm::dvec2 &c1, const glm::dvec2 &c2, const glm::dvec2 &p1,
                        double t)
{
    const double s = 1.0 - t;
    return (s * s * s) * p0 + (3.0 * s * s * t) * c1 + (3.0 * s * t * t) * c2 + (t * t * t) * p1;
}

double poly_area2d(const std::vector<glm::dvec2> &pts)
{
    double a = 0.0;
    const size_t n = pts.size();
    for (size_t i = 0; i < n; i++) {
        const auto &p = pts[i];
        const auto &q = pts[(i + 1) % n];
        a += p.x * q.y - q.x * p.y;
    }
    return 0.5 * a;
}

bool pt_in_poly2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts)
{
    bool inside = false;
    const size_t n = pts.size();
    for (size_t i = 0, j = n - 1; i < n; j = i++) {
        const auto &pi = pts[i];
        const auto &pj = pts[j];
        if (((pi.y > p.y) != (pj.y > p.y)) && (p.x < (pj.x - pi.x) * (p.y - pi.y) / (pj.y - pi.y) + pi.x))
            inside = !inside;
    }
    return inside;
}

void build_ff_sample_poly(FfLoopData &lp)
{
    lp.sample_poly.clear();
    if (lp.is_circle) {
        const int N = 32;
        lp.sample_poly.reserve(N);
        for (int i = 0; i < N; i++) {
            double a = (2.0 * M_PI * i) / (double)N;
            lp.sample_poly.emplace_back(lp.center.x + lp.radius * std::cos(a), lp.center.y + lp.radius * std::sin(a));
        }
        return;
    }
    for (const auto &s : lp.segs) {
        if (s.kind == BREP_FF_SEG_LINE) {
            lp.sample_poly.push_back(s.p0);
        }
        else if (s.kind == BREP_FF_SEG_ARC) {
            double a0 = std::atan2(s.p0.y - s.center.y, s.p0.x - s.center.x);
            double a1 = std::atan2(s.p1.y - s.center.y, s.p1.x - s.center.x);
            double r = 0.5 * (glm::length(s.p0 - s.center) + glm::length(s.p1 - s.center));
            double da = a1 - a0;
            if (s.ccw) {
                while (da <= 1e-9)
                    da += 2.0 * M_PI;
            }
            else {
                while (da >= -1e-9)
                    da -= 2.0 * M_PI;
            }
            const int steps = 16;
            for (int k = 0; k < steps; k++) {
                double a = a0 + da * ((double)k / (double)steps);
                lp.sample_poly.emplace_back(s.center.x + r * std::cos(a), s.center.y + r * std::sin(a));
            }
        }
        else {
            const int steps = 16;
            for (int k = 0; k < steps; k++) {
                lp.sample_poly.push_back(eval_cubic2d(s.p0, s.c1, s.c2, s.p1, (double)k / (double)steps));
            }
        }
    }
}

void reverse_ff_loop(FfLoopData &lp)
{
    if (lp.is_circle)
        return;
    std::reverse(lp.segs.begin(), lp.segs.end());
    for (auto &s : lp.segs) {
        std::swap(s.p0, s.p1);
        if (s.kind == BREP_FF_SEG_ARC)
            s.ccw = !s.ccw;
        else if (s.kind == BREP_FF_SEG_BEZIER2D)
            std::swap(s.c1, s.c2);
    }
    build_ff_sample_poly(lp);
}

bool pt_in_ff_loop(const glm::dvec2 &p, const FfLoopData &lp)
{
    if (lp.is_circle)
        return glm::length(p - lp.center) < lp.radius - 1e-7;
    return pt_in_poly2d(p, lp.sample_poly);
}

glm::dvec2 ff_loop_sample_pt(const FfLoopData &lp)
{
    if (lp.is_circle)
        return lp.center + glm::dvec2(lp.radius, 0.0);
    if (!lp.sample_poly.empty())
        return lp.sample_poly.front();
    return lp.segs.front().p0;
}

bool edge_xform_flips_2d(const paths::Edge &edge)
{
    if (!edge.transform_fn)
        return false;
    const glm::dvec2 o = edge.transform({0.0, 0.0});
    const glm::dvec2 ex = edge.transform({1.0, 0.0}) - o;
    const glm::dvec2 ey = edge.transform({0.0, 1.0}) - o;
    return (ex.x * ey.y - ex.y * ey.x) < 0.0;
}

template <typename MapFn>
bool extract_ff_loops(const paths::Paths &paths, u32 grp_tag, MapFn &&map_pt, bool map_flips_orient,
                      std::vector<FfLoopData> &loops, std::string &error_reason)
{
    loops.clear();
    for (const auto &path : paths.paths) {
        if (path.size() == 1) {
            const auto &edge = path.front().second;
            if (auto circle = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(circle->m_center));
                glm::dvec2 cp = map_pt(edge.transform(circle->m_center + glm::dvec2(circle->m_radius, 0.0)));
                double r = glm::length(cp - c);
                if (r < 1e-6) {
                    error_reason = "degenerate circle radius";
                    return false;
                }
                FfLoopData lp{};
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                lp.circle_entity = verified_detail::uuid_ent64(circle->m_uuid, (u64)grp_tag);
                build_ff_sample_poly(lp);
                loops.push_back(std::move(lp));
                continue;
            }
            if (auto arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                glm::dvec2 p0 = map_pt(edge.transform(arc->m_from));
                glm::dvec2 p1 = map_pt(edge.transform(arc->m_to));
                double r = glm::length(p0 - c);
                if (r < 1e-6 || glm::length(p1 - p0) > 1e-5) {
                    error_reason = "open single-arc contour";
                    return false;
                }
                FfLoopData lp{};
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                lp.circle_entity = verified_detail::uuid_ent64(arc->m_uuid, (u64)grp_tag);
                build_ff_sample_poly(lp);
                loops.push_back(std::move(lp));
                continue;
            }
            continue;
        }
        if (path.size() < 2)
            continue;

        FfLoopData lp{};
        lp.is_circle = false;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            const unsigned int pt0 = node.get_pt_for_edge(edge);
            const unsigned int pt1 = (pt0 == 1u) ? 2u : 1u;
            const u64 ent = verified_detail::uuid_ent64(edge.entity.m_uuid, (u64)grp_tag);

            if (auto bez = dynamic_cast<const EntityBezier2D *>(&edge.entity)) {
                glm::dvec2 p0 = map_pt(edge.transform(pt0 == 1u ? bez->m_p1 : bez->m_p2));
                glm::dvec2 p1 = map_pt(edge.transform(pt0 == 1u ? bez->m_p2 : bez->m_p1));
                glm::dvec2 c1 = map_pt(edge.transform(pt0 == 1u ? bez->m_c1 : bez->m_c2));
                glm::dvec2 c2 = map_pt(edge.transform(pt0 == 1u ? bez->m_c2 : bez->m_c1));
                if (!is_finite_vec2(p0) || !is_finite_vec2(p1) || !is_finite_vec2(c1) || !is_finite_vec2(c2)) {
                    error_reason = "non-finite bezier2d control point";
                    return false;
                }
                FfSegData s{};
                s.kind = BREP_FF_SEG_BEZIER2D;
                s.p0 = p0;
                s.p1 = p1;
                s.c1 = c1;
                s.c2 = c2;
                s.face_entity = ent;
                lp.segs.push_back(s);
            }
            else if (auto arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 p0 = map_pt(paths::Paths::get_pt(edge.entity, pt0, edge.transform_fn));
                glm::dvec2 p1 = map_pt(paths::Paths::get_pt(edge.entity, pt1, edge.transform_fn));
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                if (!is_finite_vec2(p0) || !is_finite_vec2(p1) || !is_finite_vec2(c)) {
                    error_reason = "non-finite circular arc endpoint or center";
                    return false;
                }
                double r0 = glm::length(p0 - c);
                double r1 = glm::length(p1 - c);
                if (!std::isfinite(r0) || !std::isfinite(r1) || r0 < 1e-6 || r1 < 1e-6
                    || std::abs(r0 - r1) > 1e-2 * std::max(1.0, r0)) {
                    error_reason = "degenerate circular arc";
                    return false;
                }
                if (glm::length(p1 - p0) < 1e-7)
                    continue;
                bool ccw = (pt0 == 1u);
                if (edge_xform_flips_2d(edge))
                    ccw = !ccw;
                if (map_flips_orient)
                    ccw = !ccw;
                FfSegData s{};
                s.kind = BREP_FF_SEG_ARC;
                s.p0 = p0;
                s.p1 = p1;
                s.center = c;
                s.ccw = ccw;
                s.face_entity = ent;
                lp.segs.push_back(s);
            }
            else if (edge.entity.of_type(Entity::Type::LINE_2D)) {
                glm::dvec2 p0 = map_pt(paths::Paths::get_pt(edge.entity, pt0, edge.transform_fn));
                glm::dvec2 p1 = map_pt(paths::Paths::get_pt(edge.entity, pt1, edge.transform_fn));
                if (glm::length(p1 - p0) < 1e-7)
                    continue;
                FfSegData s{};
                s.kind = BREP_FF_SEG_LINE;
                s.p0 = p0;
                s.p1 = p1;
                s.face_entity = ent;
                lp.segs.push_back(s);
            }
            else {
                error_reason = "unsupported 2D entity in sketch contour";
                return false;
            }
        }
        if (lp.segs.size() < 2)
            continue;
        /* Snap contiguous endpoints so micro solver drift does not trip strict contour closure */
        for (size_t i = 0; i < lp.segs.size(); i++) {
            const size_t nxt = (i + 1) % lp.segs.size();
            if (glm::length(lp.segs[i].p1 - lp.segs[nxt].p0) < 1e-4) {
                lp.segs[i].p1 = lp.segs[nxt].p0;
            }
        }
        build_ff_sample_poly(lp);
        double area = poly_area2d(lp.sample_poly);
        if (!std::isfinite(area) || std::abs(area) < 1e-9) {
            error_reason = "degenerate or non-finite profile area";
            return false;
        }
        if (area < 0.0)
            reverse_ff_loop(lp);
        loops.push_back(std::move(lp));
    }
    if (loops.empty()) {
        error_reason = "no valid closed loops";
        return false;
    }
    return true;
}

struct OwnedFfLoop {
    std::vector<BrepFfSeg2D> segs;
    BrepFfLoop2D cloop{};
};

void populate_owned_ff_loop(const FfLoopData &src, bool is_hole, OwnedFfLoop &dst)
{
    dst.segs.clear();
    std::memset(&dst.cloop, 0, sizeof(dst.cloop));
    dst.cloop.is_hole = is_hole;
    if (src.is_circle) {
        dst.cloop.is_circle = true;
        dst.cloop.circle_center[0] = src.center.x;
        dst.cloop.circle_center[1] = src.center.y;
        dst.cloop.circle_radius = src.radius;
        dst.cloop.circle_face_entity = src.circle_entity;
        return;
    }
    FfLoopData oriented = src;
    if (is_hole)
        reverse_ff_loop(oriented);
    dst.segs.resize(oriented.segs.size());
    for (size_t i = 0; i < oriented.segs.size(); i++) {
        const auto &s = oriented.segs[i];
        BrepFfSeg2D &cs = dst.segs[i];
        std::memset(&cs, 0, sizeof(cs));
        cs.kind = s.kind;
        cs.p0[0] = s.p0.x;
        cs.p0[1] = s.p0.y;
        cs.p1[0] = s.p1.x;
        cs.p1[1] = s.p1.y;
        cs.center[0] = s.center.x;
        cs.center[1] = s.center.y;
        cs.ccw = s.ccw;
        cs.c1[0] = s.c1.x;
        cs.c1[1] = s.c1.y;
        cs.c2[0] = s.c2.x;
        cs.c2[1] = s.c2.y;
        cs.face_entity = s.face_entity;
    }
    dst.cloop.is_circle = false;
    dst.cloop.n_segs = (u32)dst.segs.size();
    dst.cloop.segs = dst.segs.data();
}

/* ============================================================================
 * 2. Edge Selection Mapping for GroupChamfer / GroupFillet
 * ============================================================================ */

bool build_edge_selections(const SolidModelVerified &src, const std::set<unsigned int> &edge_ids,
                           std::vector<BrepFfEdgeSel> &out_sels, std::string &error_reason)
{
    out_sels.clear();
    if (edge_ids.empty()) {
        error_reason = "no edges selected";
        return false;
    }
    if (!src.m_has_acc || src.m_shell_acc.n_faces == 0) {
        error_reason = "source solid has no BrepShell";
        return false;
    }
    out_sels.reserve(edge_ids.size());
    for (unsigned int eid : edge_ids) {
        BrepFfEdgeSel sel{};
        auto git = src.m_edge_key_to_gcurve.find(eid);
        if (git != src.m_edge_key_to_gcurve.end()) {
            sel.by_curve_id = true;
            sel.geom_curve_id = git->second;
            out_sels.push_back(sel);
            continue;
        }
        auto pit = src.m_edges.find(eid);
        if (pit != src.m_edges.end() && pit->second.size() >= 2) {
            const auto &a = pit->second.front();
            const auto &b = pit->second.back();
            sel.by_curve_id = false;
            sel.p0[0] = a.x;
            sel.p0[1] = a.y;
            sel.p0[2] = a.z;
            sel.p1[0] = b.x;
            sel.p1[1] = b.y;
            sel.p1[2] = b.z;
            sel.tol = 1e-3;
            out_sels.push_back(sel);
            continue;
        }
        if (eid < src.m_shell_acc.n_tedges) {
            sel.by_curve_id = true;
            sel.geom_curve_id = src.m_shell_acc.tedges[eid].geom_curve_id;
            out_sels.push_back(sel);
            continue;
        }
        error_reason = "selected edge id " + std::to_string(eid) + " not found on solid model";
        return false;
    }
    return !out_sels.empty();
}

/* Check if every sharp planar edge selected on `sh` is concave (reflex) and all reflex edges are selected,
 * so `brep_fillet_nonconvex_notch` applies without modifying unselected convex edges. */
bool selections_match_all_concave_notch_edges(const BrepShell &sh, const std::vector<BrepFfEdgeSel> &sels)
{
    auto face_nrm = [&](u32 fi) -> glm::dvec3 {
        if (fi >= sh.n_faces)
            return {0, 0, 1};
        const BrepFace &f = sh.faces[fi];
        if (f.surf_id >= sh.n_surfs)
            return {0, 0, 1};
        const BrepSurf &s = sh.surfs[f.surf_id];
        glm::dvec3 ax = verified_detail::nfv3_to_dvec3(sh.nf, s.axis);
        double l = glm::length(ax);
        if (l < 1e-12)
            return {0, 0, 1};
        return (double)(s.orient * f.orient) * (ax / l);
    };

    std::set<u32> selected_tes;
    for (const auto &sel : sels) {
        if (sel.by_curve_id) {
            for (u32 ti = 0; ti < sh.n_tedges; ti++) {
                if (sh.tedges[ti].geom_curve_id == sel.geom_curve_id) {
                    selected_tes.insert(ti);
                    break;
                }
            }
        }
        else {
            const glm::dvec3 q0(sel.p0[0], sel.p0[1], sel.p0[2]);
            const glm::dvec3 q1(sel.p1[0], sel.p1[1], sel.p1[2]);
            const double tol = (sel.tol > 0.0) ? sel.tol : 1e-3;
            for (u32 ti = 0; ti < sh.n_tedges; ti++) {
                u32 gc = sh.tedges[ti].geom_curve_id;
                if (gc >= sh.n_gcurves || sh.gcurves[gc].is_pole)
                    continue;
                u32 v0 = sh.gcurves[gc].v_start, v1 = sh.gcurves[gc].v_end;
                if (v0 >= sh.n_gverts || v1 >= sh.n_gverts)
                    continue;
                glm::dvec3 a(sh.gverts[v0].dx, sh.gverts[v0].dy, sh.gverts[v0].dz);
                glm::dvec3 b(sh.gverts[v1].dx, sh.gverts[v1].dy, sh.gverts[v1].dz);
                if ((glm::length(a - q0) <= tol && glm::length(b - q1) <= tol)
                    || (glm::length(a - q1) <= tol && glm::length(b - q0) <= tol)) {
                    selected_tes.insert(ti);
                    break;
                }
            }
        }
    }
    if (selected_tes.empty())
        return false;

    std::set<u32> all_reflex;
    for (u32 ti = 0; ti < sh.n_tedges; ti++) {
        const BrepTopoEdge &te = sh.tedges[ti];
        if (te.he0 >= sh.n_hes || te.he1 >= sh.n_hes)
            continue;
        const BrepHalfEdge &he0 = sh.hes[te.he0];
        const BrepHalfEdge &he1 = sh.hes[te.he1];
        if (he0.is_pole || he1.is_pole)
            continue;
        u32 fa = he0.face_id, fb = he1.face_id;
        if (fa >= sh.n_faces || fb >= sh.n_faces || fa == fb)
            continue;
        if (sh.faces[fa].surf_id >= sh.n_surfs || sh.faces[fb].surf_id >= sh.n_surfs)
            continue;
        if (sh.surfs[sh.faces[fa].surf_id].kind != BREP_SURF_PLANE
            || sh.surfs[sh.faces[fb].surf_id].kind != BREP_SURF_PLANE)
            continue;
        u32 v0 = he0.src_geom_vert, v1 = he0.dst_geom_vert;
        if (v0 >= sh.n_gverts || v1 >= sh.n_gverts)
            continue;
        glm::dvec3 dv(sh.gverts[v1].dx - sh.gverts[v0].dx, sh.gverts[v1].dy - sh.gverts[v0].dy,
                      sh.gverts[v1].dz - sh.gverts[v0].dz);
        if (glm::length(dv) < 1e-9)
            continue;
        glm::dvec3 dir = glm::normalize(dv);
        glm::dvec3 n1 = face_nrm(fa);
        glm::dvec3 n2 = face_nrm(fb);
        if (std::abs(glm::dot(n1, n2)) > 0.9999)
            continue;
        glm::dvec3 t1 = glm::cross(n1, dir);
        if (glm::length(t1) < 1e-9)
            continue;
        if (glm::dot(glm::normalize(t1), n2) > 1e-9)
            all_reflex.insert(ti);
    }
    return !all_reflex.empty() && selected_tes == all_reflex;
}

/* ============================================================================
 * 3. Spine Chaining for GroupPipe
 * ============================================================================ */

struct DirectedSpineSeg {
    const Entity *entity = nullptr;
    bool reversed = false;
    glm::dvec3 p_start{0, 0, 0};
    glm::dvec3 p_end{0, 0, 0};
};

bool get_spine_endpoints(const Entity &e, const Document &doc, glm::dvec3 &p1, glm::dvec3 &p2)
{
    if (e.of_type(Entity::Type::LINE_2D, Entity::Type::ARC_2D, Entity::Type::BEZIER_2D, Entity::Type::LINE_3D,
                  Entity::Type::BEZIER_3D)) {
        p1 = e.get_point(1, doc);
        p2 = e.get_point(2, doc);
        if (!is_finite_vec3(p1) || !is_finite_vec3(p2))
            return false;
        if (auto a2 = dynamic_cast<const EntityArc2D *>(&e)) {
            if (!is_finite_vec2(a2->m_center))
                return false;
        }
        else if (auto b2 = dynamic_cast<const EntityBezier2D *>(&e)) {
            if (!is_finite_vec2(b2->m_c1) || !is_finite_vec2(b2->m_c2))
                return false;
        }
        else if (auto b3 = dynamic_cast<const EntityBezier3D *>(&e)) {
            if (!is_finite_vec3(b3->m_c1) || !is_finite_vec3(b3->m_c2))
                return false;
        }
        return true;
    }
    return false;
}

void sample_spine_seg_3d(const DirectedSpineSeg &seg, const Document &doc, std::vector<glm::dvec3> &pts)
{
    auto push_pt = [&](const glm::dvec3 &p) {
        if (pts.empty() || glm::length(p - pts.back()) > 1e-6)
            pts.push_back(p);
    };
    if (auto l2 = dynamic_cast<const EntityLine2D *>(seg.entity)) {
        (void)l2;
        push_pt(seg.p_start);
        push_pt(seg.p_end);
    }
    else if (auto l3 = dynamic_cast<const EntityLine3D *>(seg.entity)) {
        (void)l3;
        push_pt(seg.p_start);
        push_pt(seg.p_end);
    }
    else if (auto a2 = dynamic_cast<const EntityArc2D *>(seg.entity)) {
        const auto &wp = doc.get_entity<EntityWorkplane>(a2->m_wrkpl);
        const glm::dvec2 c = a2->m_center;
        const glm::dvec2 pf = seg.reversed ? a2->m_to : a2->m_from;
        const glm::dvec2 pt = seg.reversed ? a2->m_from : a2->m_to;
        const double r = a2->get_radius();
        double a0 = std::atan2(pf.y - c.y, pf.x - c.x);
        double a1 = std::atan2(pt.y - c.y, pt.x - c.x);
        double da = a1 - a0;
        if (!seg.reversed) {
            while (da <= 1e-9)
                da += 2.0 * M_PI;
        }
        else {
            while (da >= -1e-9)
                da -= 2.0 * M_PI;
        }
        const int steps = std::max(6, (int)std::ceil(std::abs(da) / (M_PI / 12.0)));
        for (int k = 0; k <= steps; k++) {
            double ang = a0 + da * ((double)k / (double)steps);
            push_pt(wp.transform(c + glm::dvec2(r * std::cos(ang), r * std::sin(ang))));
        }
    }
    else if (auto b2 = dynamic_cast<const EntityBezier2D *>(seg.entity)) {
        const auto &wp = doc.get_entity<EntityWorkplane>(b2->m_wrkpl);
        const glm::dvec2 p0 = seg.reversed ? b2->m_p2 : b2->m_p1;
        const glm::dvec2 c1 = seg.reversed ? b2->m_c2 : b2->m_c1;
        const glm::dvec2 c2 = seg.reversed ? b2->m_c1 : b2->m_c2;
        const glm::dvec2 p1 = seg.reversed ? b2->m_p1 : b2->m_p2;
        const int steps = 16;
        for (int k = 0; k <= steps; k++) {
            push_pt(wp.transform(eval_cubic2d(p0, c1, c2, p1, (double)k / (double)steps)));
        }
    }
    else if (auto b3 = dynamic_cast<const EntityBezier3D *>(seg.entity)) {
        const glm::dvec3 p0 = seg.reversed ? b3->m_p2 : b3->m_p1;
        const glm::dvec3 c1 = seg.reversed ? b3->m_c2 : b3->m_c1;
        const glm::dvec3 c2 = seg.reversed ? b3->m_c1 : b3->m_c2;
        const glm::dvec3 p1 = seg.reversed ? b3->m_p1 : b3->m_p2;
        const int steps = 16;
        for (int k = 0; k <= steps; k++) {
            double t = (double)k / (double)steps;
            double s = 1.0 - t;
            push_pt((s * s * s) * p0 + (3.0 * s * s * t) * c1 + (3.0 * s * t * t) * c2 + (t * t * t) * p1);
        }
    }
}

/* ============================================================================
 * 4. Native HLR 2D DXF Export Helper
 * ============================================================================ */

bool export_hlr_dxf(const BrepHlrResult &res, const std::filesystem::path &path)
{
    std::ofstream out(path, std::ios::trunc);
    if (!out)
        return false;
    out.imbue(std::locale::classic());
    out << std::setprecision(10);
    out << "0\nSECTION\n2\nHEADER\n9\n$ACADVER\n1\nAC1009\n0\nENDSEC\n";
    out << "0\nSECTION\n2\nTABLES\n0\nTABLE\n2\nLAYER\n70\n2\n";
    out << "0\nLAYER\n2\nVISIBLE\n70\n0\n62\n7\n6\nCONTINUOUS\n";
    out << "0\nLAYER\n2\nHIDDEN\n70\n0\n62\n8\n6\nDASHED\n";
    out << "0\nENDTAB\n0\nENDSEC\n";
    out << "0\nSECTION\n2\nENTITIES\n";

    auto emit_line = [&](const char *layer, double x0, double y0, double x1, double y1) {
        out << "0\nLINE\n8\n" << layer << "\n10\n" << x0 << "\n20\n" << y0 << "\n30\n0.0\n11\n" << x1 << "\n21\n" << y1
            << "\n31\n0.0\n";
    };

    for (u32 i = 0; i < res.n_curves; i++) {
        const BrepHlrCurve2D &c = res.curves[i];
        const char *layer = c.visible ? "VISIBLE" : "HIDDEN";
        if (c.kind == BREP_HLR_LINE) {
            emit_line(layer, c.p0[0], c.p0[1], c.p1[0], c.p1[1]);
        }
        else if (c.kind == BREP_HLR_ARC) {
            const double span = std::abs(c.a1 - c.a0);
            if (span >= 2.0 * M_PI - 1e-6) {
                out << "0\nCIRCLE\n8\n" << layer << "\n10\n" << c.center[0] << "\n20\n" << c.center[1]
                    << "\n30\n0.0\n40\n" << c.rx << "\n";
            }
            else {
                auto norm_deg = [](double deg) -> double {
                    double r = std::fmod(deg, 360.0);
                    if (r < 0.0)
                        r += 360.0;
                    return r;
                };
                const double rot = std::atan2(c.major_dir[1], c.major_dir[0]);
                double deg0 = norm_deg((rot + std::min(c.a0, c.a1)) * (180.0 / M_PI));
                double deg1 = norm_deg((rot + std::max(c.a0, c.a1)) * (180.0 / M_PI));
                out << "0\nARC\n8\n" << layer << "\n10\n" << c.center[0] << "\n20\n" << c.center[1]
                    << "\n30\n0.0\n40\n" << c.rx << "\n50\n" << deg0 << "\n51\n" << deg1 << "\n";
            }
        }
        else if (c.kind == BREP_HLR_ELLIPSE) {
            const int n_seg = 32;
            double prev[2];
            brep_hlr_curve_eval_2d(&c, 0.0, prev);
            for (int k = 1; k <= n_seg; k++) {
                double cur[2];
                brep_hlr_curve_eval_2d(&c, (double)k / (double)n_seg, cur);
                emit_line(layer, prev[0], prev[1], cur[0], cur[1]);
                prev[0] = cur[0];
                prev[1] = cur[1];
            }
        }
        else if (c.kind == BREP_HLR_POLYLINE && c.n_pts >= 2u && c.pts_2d) {
            for (u32 k = 0; k + 1u < c.n_pts; k++) {
                emit_line(layer, c.pts_2d[2u * k], c.pts_2d[2u * k + 1u], c.pts_2d[2u * (k + 1u)],
                          c.pts_2d[2u * (k + 1u) + 1u]);
            }
        }
    }

    out << "0\nENDSEC\n0\nEOF\n";
    out.flush();
    return out.good();
}

} // namespace

/* ============================================================================
 * 5. EntityBezier2D Mixed Line + Arc + Cubic-Bezier GroupExtrude
 * ============================================================================ */

namespace verified_detail {

std::shared_ptr<SolidModelVerified> try_create_extrude_bezier(
        const Document &doc, GroupExtrude &group, const SolidModelVerified *last_v, const glm::dvec3 &wu,
        const glm::dvec3 &wv, const glm::dvec3 &wn, const glm::dvec3 &wrkpl_origin, double off_u, double off_v,
        double z0, double z1, const paths::Paths &paths, u32 grp_tag, u32 user_color,
        std::chrono::steady_clock::time_point t0, std::string &error_reason)
{
    (void)wn;
    (void)user_color;
    std::vector<FfLoopData> loops;
    auto map_uv = [off_u, off_v](const glm::dvec2 &p) { return p + glm::dvec2(off_u, off_v); };
    if (!extract_ff_loops(paths, grp_tag, map_uv, false, loops, error_reason))
        return nullptr;

    /* Even-Odd nesting depth + immediate parent */
    for (size_t i = 0; i < loops.size(); i++) {
        glm::dvec2 sample = ff_loop_sample_pt(loops[i]);
        int d = 0;
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && pt_in_ff_loop(sample, loops[j]))
                d++;
        }
        loops[i].depth = d;
    }
    for (size_t i = 0; i < loops.size(); i++) {
        if (loops[i].depth == 0)
            continue;
        glm::dvec2 sample = ff_loop_sample_pt(loops[i]);
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && loops[j].depth == loops[i].depth - 1 && pt_in_ff_loop(sample, loops[j])) {
                loops[i].parent = (int)j;
                break;
            }
        }
    }

    struct Island {
        size_t outer_idx = 0;
        std::vector<const FfLoopData *> holes;
    };
    std::vector<Island> islands;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) == 0) {
            Island ig{};
            ig.outer_idx = i;
            for (size_t h = 0; h < loops.size(); h++) {
                if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)i)
                    ig.holes.push_back(&loops[h]);
            }
            islands.push_back(std::move(ig));
        }
        else if (loops[i].parent < 0) {
            error_reason = "orphan hole loop in bezier profile";
            return nullptr;
        }
    }
    if (islands.empty()) {
        error_reason = "no outer contour in bezier profile";
        return nullptr;
    }

    BrepFfWorkplane wp{};
    const double wp_o[3] = {wrkpl_origin.x, wrkpl_origin.y, wrkpl_origin.z};
    const double wp_u[3] = {wu.x, wu.y, wu.z};
    const double wp_v[3] = {wv.x, wv.y, wv.z};
    brep_ff_workplane_init(&wp, wp_o, wp_u, wp_v);
    const double tbot[3] = {z0 * wp.normal[0], z0 * wp.normal[1], z0 * wp.normal[2]};
    const double ttop[3] = {z1 * wp.normal[0], z1 * wp.normal[1], z1 * wp.normal[2]};

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    /* Standalone single-island EntityBezier2D extrude: build BOTH exact rational deg-(3,1)
     * BrepFreeformSolid (live NativeBRepBezierCert + NURBS AP214 STEP) AND companion BrepShell
     * (ready for downstream Booleans, chamfers, fillets, and HLR projections)! */
    if (!last_v && islands.size() == 1) {
        const auto &ig = islands.front();
        const size_t n_loops = 1 + ig.holes.size();
        std::vector<OwnedFfLoop> owned(n_loops);
        populate_owned_ff_loop(loops[ig.outer_idx], false, owned[0]);
        for (size_t h = 0; h < ig.holes.size(); h++)
            populate_owned_ff_loop(*ig.holes[h], true, owned[1 + h]);
        std::vector<BrepFfLoop2D> c_loops(n_loops);
        for (size_t i = 0; i < n_loops; i++)
            c_loops[i] = owned[i].cloop;

        BrepFreeformSolid ff_sol{};
        BrepFfReport ff_rep{};
        u64 frc = brep_extrude_bezier2d_freeform(&ctx, &ff_sol, &wp, tbot, ttop, c_loops.data(), (u32)n_loops, &ff_rep);
        if (frc == BREP_OK && ff_sol.n_faces > 0) {
            auto mod = std::make_shared<SolidModelVerified>();
            mod->m_freeform = ff_sol;
            mod->m_has_freeform = true;
            mod->m_stats.used_multiloop_extrude = !ig.holes.empty();

            /* Also build companion Boolean-ready BrepShell for seamless downstream operations & HLR */
            BrepShell comp_sh{};
            BrepFfReport srep{};
            u64 src = brep_extrude_bezier2d_shell(&ctx, &comp_sh, &wp, tbot, ttop, c_loops.data(), (u32)n_loops, 12u,
                                                  &srep);
            if (src == BREP_OK && comp_sh.n_faces > 0) {
                brep_common::tag_shell_faces(comp_sh, grp_tag, uuid_ent64(group.m_uuid, 0xBE21E801ULL), false);
                mod->m_shell = comp_sh;
                mod->m_has_shell = true;
                brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
                mod->m_has_acc = true;
            }
            else {
                brep_shell_free(&comp_sh);
            }

            auto t1 = std::chrono::steady_clock::now();
            mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            mod->finish_freeform(doc, group, ctx, ff_rep);
            if (mod->m_stats.cert_rc == (int)BREP_OK && mod->m_stats.x64_watertight_ok && mod->m_stats.naked_edges == 0)
                return mod;
        }
        else {
            brep_freeform_solid_free(&ff_sol);
        }
    }

    /* Multi-island or Boolean-with-predecessor path: build Boolean-ready BrepShell via
     * `brep_extrude_bezier2d_shell` and combine via certified `finalize_feature_model`! */
    BrepShell feature_sh{};
    bool has_feature = false;
    bool used_multiloop = false;
    for (const auto &ig : islands) {
        if (!ig.holes.empty())
            used_multiloop = true;
        const size_t n_loops = 1 + ig.holes.size();
        std::vector<OwnedFfLoop> owned(n_loops);
        populate_owned_ff_loop(loops[ig.outer_idx], false, owned[0]);
        for (size_t h = 0; h < ig.holes.size(); h++)
            populate_owned_ff_loop(*ig.holes[h], true, owned[1 + h]);
        std::vector<BrepFfLoop2D> c_loops(n_loops);
        for (size_t i = 0; i < n_loops; i++)
            c_loops[i] = owned[i].cloop;

        BrepShell island_sh{};
        BrepFfReport rep{};
        u64 rc = brep_extrude_bezier2d_shell(&ctx, &island_sh, &wp, tbot, ttop, c_loops.data(), (u32)n_loops, 12u,
                                             &rep);
        if (rc != BREP_OK || island_sh.n_faces == 0) {
            brep_shell_free(&island_sh);
            if (has_feature)
                brep_shell_free(&feature_sh);
            error_reason = rep.detail[0] ? rep.detail : "bezier2d shell extrusion failed";
            return nullptr;
        }
        brep_common::tag_shell_faces(island_sh, grp_tag, uuid_ent64(group.m_uuid, 0xBE21E802ULL), false);
        if (!has_feature) {
            feature_sh = island_sh;
            has_feature = true;
        }
        else {
            BrepShell next_sh{};
            BrepBoolWitness wit{};
            brep_witness_init(&wit);
            u64 brc = brep_boolean_exec(&ctx, &next_sh, &wit, &feature_sh, &island_sh, BREP_OP_UNION);
            BrepCertReport crep{};
            u64 crc = (brc == BREP_OK) ? brep_cert_check(&ctx, &crep, &wit, &next_sh, &feature_sh, &island_sh)
                                       : BREP_ERR_CERT_FAIL;
            brep_witness_free(&wit);
            brep_shell_free(&feature_sh);
            brep_shell_free(&island_sh);
            if (brc != BREP_OK || crc != BREP_OK) {
                brep_shell_free(&next_sh);
                error_reason = crep.fail_reason[0] ? crep.fail_reason : "bezier multi-island union failed";
                return nullptr;
            }
            feature_sh = next_sh;
        }
    }
    return finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, used_multiloop, false,
                                  error_reason);
}

} // namespace verified_detail

/* ============================================================================
 * 6. GroupChamfer (`brep_chamfer_edges`) & GroupFillet (`brep_fillet_edges`)
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_chamfer(
        const Document &doc, GroupChamfer &group, std::string &error_reason)
{
    auto t0 = std::chrono::steady_clock::now();
    const auto *last_group = SolidModel::get_last_solid_model_group(doc, group);
    if (!last_group) {
        error_reason = "no solid model group";
        return nullptr;
    }
    group.m_operation = last_group->get_operation();
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_group->get_solid_model());
    if (!last_v || !last_v->m_has_acc || last_v->m_shell_acc.n_faces == 0) {
        error_reason = "no BrepShell solid model for chamfer";
        return nullptr;
    }

    std::vector<BrepFfEdgeSel> sels;
    if (!build_edge_selections(*last_v, group.m_edges, sels, error_reason))
        return nullptr;

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell out_sh{};
    BrepFfReport rep{};
    const double d1 = group.m_radius;
    const double d2 = group.m_radius2.value_or(group.m_radius);
    u64 rc = brep_chamfer_edges(&ctx, &out_sh, &last_v->m_shell_acc, sels.data(), (u32)sels.size(), d1, d2, &rep);
    if (rc != BREP_OK || out_sh.n_faces == 0) {
        brep_shell_free(&out_sh);
        error_reason = rep.detail[0] ? rep.detail : "chamfer operation failed";
        return nullptr;
    }

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    brep_common::tag_shell_faces(out_sh, grp_tag, verified_detail::uuid_ent64(group.m_uuid, 0xC4A3FE80ULL), false);

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell_acc = out_sh;
    mod->m_has_acc = true;
    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->m_stats.x64_sheet_topo_ok = rep.topo_ok;
    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    mod->finish(doc, group, ctx);
    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        error_reason = "chamfer mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_fillet(
        const Document &doc, GroupFillet &group, std::string &error_reason)
{
    auto t0 = std::chrono::steady_clock::now();
    const auto *last_group = SolidModel::get_last_solid_model_group(doc, group);
    if (!last_group) {
        error_reason = "no solid model group";
        return nullptr;
    }
    group.m_operation = last_group->get_operation();
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_group->get_solid_model());
    if (!last_v || !last_v->m_has_acc || last_v->m_shell_acc.n_faces == 0) {
        error_reason = "no BrepShell solid model for fillet";
        return nullptr;
    }

    std::vector<BrepFfEdgeSel> sels;
    if (!build_edge_selections(*last_v, group.m_edges, sels, error_reason))
        return nullptr;

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell out_sh{};
    BrepFfReport rep{};
    u64 rc = brep_fillet_edges(&ctx, &out_sh, &last_v->m_shell_acc, sels.data(), (u32)sels.size(), group.m_radius,
                               &rep);
    if (rc != BREP_OK && selections_match_all_concave_notch_edges(last_v->m_shell_acc, sels)) {
        brep_shell_free(&out_sh);
        BrepFfReport nrep{};
        u64 nrc = brep_fillet_nonconvex_notch(&ctx, &out_sh, &last_v->m_shell_acc, group.m_radius, &nrep);
        if (nrc == BREP_OK && out_sh.n_faces > 0) {
            rc = nrc;
            rep = nrep;
        }
    }
    if (rc != BREP_OK || out_sh.n_faces == 0) {
        brep_shell_free(&out_sh);
        error_reason = rep.detail[0] ? rep.detail : "fillet operation failed";
        return nullptr;
    }

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    brep_common::tag_shell_faces(out_sh, grp_tag, verified_detail::uuid_ent64(group.m_uuid, 0xF111E700ULL), false);

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell_acc = out_sh;
    mod->m_has_acc = true;
    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->m_stats.x64_sheet_topo_ok = rep.topo_ok;
    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    mod->finish(doc, group, ctx);
    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        error_reason = "fillet mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

/* ============================================================================
 * 7. GroupPipe (`brep_pipe_sweep_mitered` & `brep_pipe_sweep_cubic_rail`)
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_pipe(
        const Document &doc, GroupPipe &group, std::string &error_reason)
{
    auto t0 = std::chrono::steady_clock::now();
    if (group.m_spine_entities.empty()) {
        error_reason = "no spine entities";
        return nullptr;
    }

    /* 1. Chain spine entities into an ordered head-to-tail polyline / cubic curve */
    std::map<UUID, const Entity *> remaining;
    for (const auto &uu : group.m_spine_entities) {
        remaining.emplace(uu, &doc.get_entity(uu));
    }

    std::deque<DirectedSpineSeg> chain;
    auto seed_it = remaining.find(group.m_start_point.entity);
    if (seed_it == remaining.end())
        seed_it = remaining.begin();
    {
        glm::dvec3 p1, p2;
        if (!get_spine_endpoints(*seed_it->second, doc, p1, p2)) {
            error_reason = "unsupported spine entity type";
            return nullptr;
        }
        bool rev = false;
        if (group.m_start_point.entity == seed_it->first && group.m_start_point.point == 2u) {
            rev = true;
            std::swap(p1, p2);
        }
        chain.push_back({seed_it->second, rev, p1, p2});
        remaining.erase(seed_it);
    }

    bool progress = false;
    do {
        progress = false;
        for (auto it = remaining.begin(); it != remaining.end();) {
            glm::dvec3 p1, p2;
            if (!get_spine_endpoints(*it->second, doc, p1, p2)) {
                ++it;
                continue;
            }
            const glm::dvec3 front_pt = chain.front().p_start;
            const glm::dvec3 back_pt = chain.back().p_end;
            if (glm::length(p1 - back_pt) < 1e-5) {
                chain.push_back({it->second, false, p1, p2});
                it = remaining.erase(it);
                progress = true;
            }
            else if (glm::length(p2 - back_pt) < 1e-5) {
                chain.push_back({it->second, true, p2, p1});
                it = remaining.erase(it);
                progress = true;
            }
            else if (glm::length(p2 - front_pt) < 1e-5) {
                chain.push_front({it->second, false, p1, p2});
                it = remaining.erase(it);
                progress = true;
            }
            else if (glm::length(p1 - front_pt) < 1e-5) {
                chain.push_front({it->second, true, p2, p1});
                it = remaining.erase(it);
                progress = true;
            }
            else {
                ++it;
            }
        }
    } while (!remaining.empty() && progress);

    if (!remaining.empty()) {
        std::string msg = std::format("Could not add {} {} to spine", remaining.size(),
                                      Entity::get_type_name_for_n(Entity::Type::INVALID, remaining.size()));
        group.m_sweep_messages.emplace_back(GroupStatusMessage::Status::WARN, msg);
    }

    /* If closed loop and m_start_point is specified, rotate chain so m_start_point sits at index 0! */
    if (chain.size() >= 3 && glm::length(chain.front().p_start - chain.back().p_end) < 1e-4
        && group.m_start_point.entity) {
        const glm::dvec3 sp = doc.get_point(group.m_start_point);
        for (size_t k = 0; k < chain.size(); k++) {
            if (chain[k].entity->m_uuid == group.m_start_point.entity && glm::length(chain[k].p_start - sp) < 1e-4) {
                std::rotate(chain.begin(), chain.begin() + (std::ptrdiff_t)k, chain.end());
                break;
            }
        }
    }

    /* 2. Extract profile paths on group.m_wrkpl */
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) {
        error_reason = "no closed profile paths";
        return nullptr;
    }
    if (paths.paths.size() != 1) {
        error_reason = "GroupPipe requires a single closed profile loop without holes";
        return nullptr;
    }

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    const glm::dvec3 offset = group.m_start_point.entity ? -doc.get_point(group.m_start_point) : glm::dvec3(0.0);

    auto project_profile_into_basis = [&](const glm::dvec3 &U, const glm::dvec3 &V, OwnedFfLoop &owned_prof) -> bool {
        auto map_pt = [&](const glm::dvec2 &p2) -> glm::dvec2 {
            glm::dvec3 q3 = wrkpl.transform(p2) + offset;
            return {glm::dot(q3, U), glm::dot(q3, V)};
        };
        double det = glm::dot(wu, U) * glm::dot(wv, V) - glm::dot(wu, V) * glm::dot(wv, U);
        std::vector<FfLoopData> loops;
        if (!extract_ff_loops(paths, grp_tag, map_pt, det < 0.0, loops, error_reason) || loops.empty())
            return false;
        populate_owned_ff_loop(loops.front(), false, owned_prof);
        return true;
    };

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    /* 3a. Single cubic Bezier rail (EntityBezier2D or EntityBezier3D) -> exact Bishop RMF sweep!
     *     Standalone single cubic rail fails closed rather than silently degrading to a faceted polyline. */
    if (chain.size() == 1 && !last_solid
        && (chain.front().entity->of_type(Entity::Type::BEZIER_2D, Entity::Type::BEZIER_3D))) {
        double rail[4][3]{};
        const auto &seg = chain.front();
        bool rail_finite = true;
        if (auto b2 = dynamic_cast<const EntityBezier2D *>(seg.entity)) {
            const auto &bwp = doc.get_entity<EntityWorkplane>(b2->m_wrkpl);
            glm::dvec3 pts[4] = {
                    bwp.transform(seg.reversed ? b2->m_p2 : b2->m_p1),
                    bwp.transform(seg.reversed ? b2->m_c2 : b2->m_c1),
                    bwp.transform(seg.reversed ? b2->m_c1 : b2->m_c2),
                    bwp.transform(seg.reversed ? b2->m_p1 : b2->m_p2),
            };
            for (int k = 0; k < 4; k++) {
                if (!is_finite_vec3(pts[k]))
                    rail_finite = false;
                rail[k][0] = pts[k].x;
                rail[k][1] = pts[k].y;
                rail[k][2] = pts[k].z;
            }
        }
        else if (auto b3 = dynamic_cast<const EntityBezier3D *>(seg.entity)) {
            glm::dvec3 pts[4] = {
                    seg.reversed ? b3->m_p2 : b3->m_p1,
                    seg.reversed ? b3->m_c2 : b3->m_c1,
                    seg.reversed ? b3->m_c1 : b3->m_c2,
                    seg.reversed ? b3->m_p1 : b3->m_p2,
            };
            for (int k = 0; k < 4; k++) {
                if (!is_finite_vec3(pts[k]))
                    rail_finite = false;
                rail[k][0] = pts[k].x;
                rail[k][1] = pts[k].y;
                rail[k][2] = pts[k].z;
            }
        }
        if (!rail_finite) {
            error_reason = "non-finite cubic Bezier pipe rail control points";
            return nullptr;
        }

        glm::dvec3 d0(rail[1][0] - rail[0][0], rail[1][1] - rail[0][1], rail[1][2] - rail[0][2]);
        if (glm::length(d0) <= 1e-8) {
            error_reason = "degenerate initial tangent on cubic Bezier pipe rail";
            return nullptr;
        }
        glm::dvec3 rT = glm::normalize(d0);
        glm::dvec3 ref = (std::abs(rT.y) < 0.9) ? glm::dvec3(0, 1, 0) : glm::dvec3(1, 0, 0);
        glm::dvec3 rN = glm::normalize(ref - glm::dot(ref, rT) * rT);
        glm::dvec3 rB = glm::normalize(glm::cross(rT, rN));

        OwnedFfLoop owned_prof{};
        if (!project_profile_into_basis(rN, rB, owned_prof)) {
            if (error_reason.empty())
                error_reason = "cubic Bezier pipe profile projection failed";
            return nullptr;
        }

        BrepFreeformSolid ff_sol{};
        BrepFfReport ff_rep{};
        u64 frc = brep_pipe_sweep_cubic_rail(&ctx, &ff_sol, rail, &owned_prof.cloop, 4u, &ff_rep);
        if (frc != BREP_OK || ff_sol.n_faces == 0) {
            brep_freeform_solid_free(&ff_sol);
            error_reason = ff_rep.detail[0] ? ff_rep.detail : "cubic Bezier pipe sweep failed";
            return nullptr;
        }
        auto mod = std::make_shared<SolidModelVerified>();
        mod->m_freeform = ff_sol;
        mod->m_has_freeform = true;
        auto t1 = std::chrono::steady_clock::now();
        mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        mod->finish_freeform(doc, group, ctx, ff_rep);
        if (mod->m_stats.cert_rc != (int)BREP_OK || !mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
            error_reason = ff_rep.detail[0] ? ff_rep.detail : "cubic Bezier pipe certification/watertightness failed";
            return nullptr;
        }
        return mod;
    }

    /* 3b. General planar / non-planar 3D polyline / closed mitered pipe sweep -> certified BrepShell! */
    std::vector<glm::dvec3> spine_pts;
    for (const auto &seg : chain)
        sample_spine_seg_3d(seg, doc, spine_pts);
    if (spine_pts.size() < 2) {
        error_reason = "degenerate pipe spine";
        return nullptr;
    }

    bool closed = false;
    if (spine_pts.size() >= 4 && glm::length(spine_pts.front() - spine_pts.back()) < 1e-4) {
        closed = true;
        spine_pts.pop_back();
    }
    if (spine_pts.size() < (closed ? 3u : 2u)) {
        error_reason = "degenerate pipe spine vertex count";
        return nullptr;
    }

    const glm::dvec3 d0 = glm::normalize(spine_pts[1] - spine_pts[0]);
    /* Pick up_hint matching sketch workplane's vertical/tangent vector (fallback to +Z / +Y) */
    glm::dvec3 up_hint = wv;
    if (std::abs(glm::dot(up_hint, d0)) > 0.99)
        up_hint = wu;
    if (std::abs(glm::dot(up_hint, d0)) > 0.99)
        up_hint = wn;
    if (std::abs(glm::dot(up_hint, d0)) > 0.99)
        up_hint = (std::abs(d0.z) < 0.9) ? glm::dvec3(0, 0, 1) : glm::dvec3(0, 1, 0);
    up_hint = glm::normalize(up_hint);

    /* Match exact (U0, V0, d0) constructed inside `brep_pipe_sweep_mitered` */
    const glm::dvec3 V0 = glm::normalize(up_hint - glm::dot(up_hint, d0) * d0);
    const glm::dvec3 U0 = glm::normalize(glm::cross(V0, d0));

    OwnedFfLoop owned_prof{};
    if (!project_profile_into_basis(U0, V0, owned_prof))
        return nullptr;

    std::vector<double[3]> c_pts(spine_pts.size());
    for (size_t i = 0; i < spine_pts.size(); i++) {
        c_pts[i][0] = spine_pts[i].x;
        c_pts[i][1] = spine_pts[i].y;
        c_pts[i][2] = spine_pts[i].z;
    }

    BrepPipeMiterSpec spec{};
    spec.n_pts = (u32)c_pts.size();
    spec.pts = c_pts.data();
    spec.closed = closed;
    spec.has_up_hint = true;
    spec.up_hint[0] = up_hint.x;
    spec.up_hint[1] = up_hint.y;
    spec.up_hint[2] = up_hint.z;
    spec.circle_segs = 16u;

    BrepShell feature_sh{};
    BrepFfReport rep{};
    u64 rc = brep_pipe_sweep_mitered(&ctx, &feature_sh, &owned_prof.cloop, &spec, &rep);
    if (rc != BREP_OK || feature_sh.n_faces == 0) {
        brep_shell_free(&feature_sh);
        error_reason = rep.detail[0] ? rep.detail : "pipe sweep failed";
        return nullptr;
    }

    brep_common::tag_shell_faces(feature_sh, grp_tag, verified_detail::uuid_ent64(group.m_uuid, 0x919E0001ULL), false);
    return verified_detail::finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, false, false,
                                                   error_reason);
}

/* ============================================================================
 * 8. GroupLoft (`brep_loft_profiles_shell` & `brep_loft_profiles_smooth`)
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_loft(
        const Document &doc, GroupLoft &group, std::string &error_reason)
{
    auto t0 = std::chrono::steady_clock::now();
    if (group.m_sources.size() < 2) {
        error_reason = "GroupLoft requires at least 2 sections";
        return nullptr;
    }

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    const size_t n_sec = group.m_sources.size();
    std::vector<OwnedFfLoop> owned_loops(n_sec);
    std::vector<BrepLoftSection> c_secs(n_sec);

    for (size_t i = 0; i < n_sec; i++) {
        const auto &src = group.m_sources[i];
        const auto &wrkpl = doc.get_entity<EntityWorkplane>(src.wrkpl);
        auto paths = paths::Paths::from_document(doc, src.wrkpl, src.group);
        if (paths.paths.size() != 1) {
            auto &gname = doc.get_group(src.group).m_name;
            error_reason = std::format("Source group {} has {} paths, need 1", gname, paths.paths.size());
            return nullptr;
        }
        std::vector<FfLoopData> loops;
        auto id_map = [](const glm::dvec2 &p) { return p; };
        if (!extract_ff_loops(paths, grp_tag, id_map, false, loops, error_reason) || loops.size() != 1) {
            if (error_reason.empty())
                error_reason = "invalid loft section profile";
            return nullptr;
        }
        populate_owned_ff_loop(loops.front(), false, owned_loops[i]);

        const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
        const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
        const double wp_o[3] = {wrkpl.m_origin.x, wrkpl.m_origin.y, wrkpl.m_origin.z};
        const double wp_u[3] = {wu.x, wu.y, wu.z};
        const double wp_v[3] = {wv.x, wv.y, wv.z};
        std::memset(&c_secs[i], 0, sizeof(c_secs[i]));
        brep_ff_workplane_init(&c_secs[i].wp, wp_o, wp_u, wp_v);
        c_secs[i].profile = owned_loops[i].cloop;
    }

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    /* Smooth C^2 rational Bezier loft when `!group.m_ruled` and standalone (no Boolean predecessor):
     * also attaches companion ruled BrepShell for seamless downstream Booleans & HLR! */
    if (!group.m_ruled && !last_solid) {
        BrepFreeformSolid ff_sol{};
        BrepFfReport ff_rep{};
        u64 frc = brep_loft_profiles_smooth(&ctx, &ff_sol, c_secs.data(), (u32)n_sec, &ff_rep);
        if (frc == BREP_OK && ff_sol.n_faces > 0) {
            auto mod = std::make_shared<SolidModelVerified>();
            mod->m_freeform = ff_sol;
            mod->m_has_freeform = true;

            BrepShell comp_sh{};
            BrepFfReport srep{};
            u64 src = brep_loft_profiles_shell(&ctx, &comp_sh, c_secs.data(), (u32)n_sec, 16u, &srep);
            if (src == BREP_OK && comp_sh.n_faces > 0) {
                brep_common::tag_shell_faces(comp_sh, grp_tag, verified_detail::uuid_ent64(group.m_uuid, 0x10F70001ULL),
                                             false);
                mod->m_shell = comp_sh;
                mod->m_has_shell = true;
                brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
                mod->m_has_acc = true;
            }
            else {
                brep_shell_free(&comp_sh);
            }

            auto t1 = std::chrono::steady_clock::now();
            mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
            mod->finish_freeform(doc, group, ctx, ff_rep);
            if (mod->m_stats.cert_rc == (int)BREP_OK && mod->m_stats.x64_watertight_ok && mod->m_stats.naked_edges == 0)
                return mod;
        }
        else {
            brep_freeform_solid_free(&ff_sol);
        }
    }

    /* Ruled / Boolean-ready multi-section BrepShell loft */
    BrepShell feature_sh{};
    BrepFfReport rep{};
    u64 rc = brep_loft_profiles_shell(&ctx, &feature_sh, c_secs.data(), (u32)n_sec, 16u, &rep);
    if (rc != BREP_OK || feature_sh.n_faces == 0) {
        brep_shell_free(&feature_sh);
        error_reason = rep.detail[0] ? rep.detail : "loft operation failed";
        return nullptr;
    }

    brep_common::tag_shell_faces(feature_sh, grp_tag, verified_detail::uuid_ent64(group.m_uuid, 0x10F70002ULL), false);
    return verified_detail::finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, false, false,
                                                   error_reason);
}

/* ============================================================================
 * 9. Native Analytical 2D HLR Projection Export (`brep_hlr_project_shells`)
 * ============================================================================ */

void SolidModel::export_projections(const std::filesystem::path &path, std::vector<const SolidModel *> models,
                                    const glm::dvec3 &origin, const glm::dquat &normal)
{
    brep_common::ScopedCLocaleNumeric loc_guard{};
    std::vector<const BrepShell *> shells;
    shells.reserve(models.size());
    for (const SolidModel *m : models) {
        const auto *sv = dynamic_cast<const SolidModelVerified *>(m);
        if (sv && sv->m_has_acc && sv->m_shell_acc.n_faces > 0) {
            shells.push_back(&sv->m_shell_acc);
        }
    }
    if (shells.empty())
        throw std::runtime_error("SolidModel::export_projections: no valid BrepShell models to project");

    BrepHlrProj proj{};
    const double orig[3] = {origin.x, origin.y, origin.z};
    const double quat_xyzw[4] = {normal.x, normal.y, normal.z, normal.w};
    brep_hlr_proj_from_quat(&proj, orig, quat_xyzw);
    proj.include_hidden = true;
    proj.include_outlines = true;
    proj.include_smooth_edges = false;

    BrepHlrResult res{};
    u64 rc = brep_hlr_project_shells(shells.data(), (u32)shells.size(), &proj, &res);
    if (rc != BREP_OK) {
        brep_hlr_result_free(&res);
        throw std::runtime_error("SolidModel::export_projections: brep_hlr_project_shells failed");
    }

    std::string ext = path.extension().string();
    std::transform(ext.begin(), ext.end(), ext.begin(), [](unsigned char c) { return (char)std::tolower(c); });
    bool ok = false;
    if (ext == ".dxf") {
        ok = export_hlr_dxf(res, path);
    }
    else {
        ok = (brep_hlr_export_svg(&res, path_to_string(path).c_str(), 0.0, true) == BREP_OK);
    }
    brep_hlr_result_free(&res);
    if (!ok)
        throw std::runtime_error("SolidModel::export_projections: failed writing output file");
}

/* ============================================================================
 * 10. All 12 Sole Zero-OCCT `SolidModel::create(...)` Dispatchers
 * ============================================================================ */

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupExtrude &group)
{
    group.m_sweep_messages.clear();
    glm::dvec3 offset = {0, 0, 0};
    glm::dvec3 dvec = group.m_dvec;
    switch (group.m_mode) {
    case GroupExtrude::Mode::SINGLE:
        break;
    case GroupExtrude::Mode::OFFSET_SYMMETRIC:
        offset = -group.m_dvec;
        dvec = group.m_dvec * 2.0;
        break;
    case GroupExtrude::Mode::OFFSET:
        offset = group.m_dvec * group.m_offset_mul;
        dvec = group.m_dvec * (1.0 - group.m_offset_mul);
        break;
    }

    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_extrude(doc, group, offset, dvec, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_sweep_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLathe &group)
{
    group.m_sweep_messages.clear();
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_lathe(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_sweep_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupRevolve &group)
{
    group.m_sweep_messages.clear();
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_revolve(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_sweep_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLinearArray &group)
{
    group.m_array_messages.clear();
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_linear_array(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_array_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupPolarArray &group)
{
    group.m_array_messages.clear();
    if (!group.m_active_wrkpl) {
        group.m_array_messages.emplace_back(GroupStatusMessage::Status::ERR, "no workplane");
        return nullptr;
    }
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_polar_array(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_array_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupMirrorHV &group)
{
    group.m_array_messages.clear();
    if (!group.m_active_wrkpl) {
        group.m_array_messages.emplace_back(GroupStatusMessage::Status::ERR, "no workplane");
        return nullptr;
    }
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_mirror(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_array_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupSolidModelOperation &group)
{
    auto &groups = doc.get_groups();
    group.m_solid_model_messages.clear();
    if (!groups.contains(group.m_source_group_argument)) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR, "no argument source group");
        return nullptr;
    }
    if (!groups.contains(group.m_source_group_tool)) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR, "no tool source group");
        return nullptr;
    }
    const auto *src_arg = dynamic_cast<const IGroupSolidModel *>(groups.at(group.m_source_group_argument).get());
    if (!src_arg || !src_arg->get_solid_model()) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                                  "argument source group has no solid model");
        return nullptr;
    }
    const auto *src_tool = dynamic_cast<const IGroupSolidModel *>(groups.at(group.m_source_group_tool).get());
    if (!src_tool || !src_tool->get_solid_model()) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                                  "tool source group has no solid model");
        return nullptr;
    }
    const auto *arg_v = dynamic_cast<const SolidModelVerified *>(src_arg->get_solid_model());
    const auto *tool_v = dynamic_cast<const SolidModelVerified *>(src_tool->get_solid_model());
    if (!arg_v || !arg_v->has_valid_solid()) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                                  "argument source group has no shape");
        return nullptr;
    }
    if (!tool_v || !tool_v->has_valid_solid()) {
        group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR, "tool source group has no shape");
        return nullptr;
    }

    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_boolean(doc, group, *arg_v, *tool_v, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_solid_model_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                              err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupChamfer &group)
{
    group.m_local_operation_messages.clear();
    if (group.m_edges.empty()) {
        group.m_local_operation_messages.emplace_back(GroupStatusMessage::Status::ERR, "no edges");
        return nullptr;
    }
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_chamfer(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_local_operation_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                                  err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupFillet &group)
{
    group.m_local_operation_messages.clear();
    if (group.m_edges.empty()) {
        group.m_local_operation_messages.emplace_back(GroupStatusMessage::Status::ERR, "no edges");
        return nullptr;
    }
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_fillet(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_local_operation_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                                  err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupPipe &group)
{
    group.m_sweep_messages.clear();
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_pipe(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_sweep_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                        err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLoft &group)
{
    group.m_loft_messages.clear();
    std::string err;
    try {
        if (auto mod = SolidModelVerified::try_create_loft(doc, group, err))
            return mod;
    }
    catch (const std::exception &e) {
        err = std::string{"exception: "} + e.what();
    }
    catch (...) {
        err = "unknown exception";
    }
    group.m_loft_messages.emplace_back(GroupStatusMessage::Status::ERR,
                                       err.empty() ? "didn't generate a shape" : err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupSketch &group)
{
    bool has_included_step = false;
    for (const auto &[uu, en] : doc.m_entities) {
        if (en->m_group != group.m_uuid)
            continue;
        if (const auto *step = dynamic_cast<const EntitySTEP *>(en.get())) {
            if (step->m_include_in_solid_model) {
                has_included_step = true;
                break;
            }
        }
    }
    if (has_included_step) {
        Logger::log_warning(group.m_name + ": STEP import solid inclusion is not yet supported in zero-OCCT mode",
                            Logger::Domain::IMPORT);
    }
    return nullptr;
}

/* ============================================================================
 * 11. Zero-OCCT Single- & Multi-Body ISO 10303-214 AP214 STEPExporter
 * ============================================================================ */

struct STEPExporter::Impl {
    std::string assy_name;
    struct Entry {
        std::string name;
        const SolidModel *model = nullptr;
        Color color{0.75, 0.78, 0.82};
    };
    std::vector<Entry> entries;
};

STEPExporter::STEPExporter(const char *assy_name) : m_impl(std::make_unique<Impl>())
{
    m_impl->assy_name = (assy_name && assy_name[0]) ? assy_name : "Dune3D_Assembly";
}

STEPExporter::~STEPExporter() = default;

void STEPExporter::add_model(const char *name, const SolidModel &model, const Color &color)
{
    if (!model.has_valid_solid())
        return;
    m_impl->entries.push_back({(name && name[0]) ? name : "Body", &model, color});
}

static std::string renumber_step_refs(const std::string &rhs, u32 offset)
{
    std::string out;
    out.reserve(rhs.size() + 32);
    bool in_str = false;
    for (size_t i = 0; i < rhs.size();) {
        char ch = rhs[i];
        if (ch == '\'') {
            in_str = !in_str;
            out.push_back(ch);
            i++;
            continue;
        }
        if (!in_str && ch == '#' && i + 1 < rhs.size() && std::isdigit((unsigned char)rhs[i + 1])) {
            size_t j = i + 1;
            u32 id = 0;
            while (j < rhs.size() && std::isdigit((unsigned char)rhs[j])) {
                id = id * 10u + (u32)(rhs[j] - '0');
                j++;
            }
            out.push_back('#');
            out += std::to_string(id + offset);
            i = j;
            continue;
        }
        out.push_back(ch);
        i++;
    }
    return out;
}

void STEPExporter::write(const std::filesystem::path &path) const
{
    brep_common::ScopedCLocaleNumeric loc_guard{};
    if (m_impl->entries.empty())
        throw std::runtime_error("STEPExporter::write: no valid solid models to export");
    if (m_impl->entries.size() == 1) {
        m_impl->entries.front().model->export_step(path);
        return;
    }

    struct ScopedTempFile {
        std::filesystem::path p;
        ~ScopedTempFile()
        {
            if (!p.empty()) {
                std::error_code ec;
                std::filesystem::remove(p, ec);
            }
        }
    };

    /* Multi-body AP214 assembly: export each body individually, strip boilerplate root entities,
     * renumber #IDs disjointly, and reference EVERY MANIFOLD_SOLID_BREP / BREP_WITH_VOIDS in
     * a unified ADVANCED_BREP_SHAPE_REPRESENTATION! */
    std::vector<std::string> body_lines;
    std::vector<u32> solid_ids;
    u32 id_offset = 100u;

    auto is_root_entity = [](const std::string &rhs) -> bool {
        /* Normalize optional space right after opening '(' (e.g. "( GEOMETRIC_REPRESENTATION_CONTEXT(3)"). */
        std::string norm = rhs;
        if (norm.size() >= 2 && norm[0] == '(' && norm[1] == ' ')
            norm.erase(1, 1);
        static const char *const kRoots[] = {
                "APPLICATION_CONTEXT(",
                "APPLICATION_PROTOCOL_DEFINITION(",
                "PRODUCT_CONTEXT(",
                "PRODUCT(",
                "PRODUCT_RELATED_PRODUCT_CATEGORY(",
                "PRODUCT_DEFINITION_FORMATION(",
                "PRODUCT_DEFINITION(",
                "PRODUCT_DEFINITION_CONTEXT(",
                "PRODUCT_DEFINITION_SHAPE(",
                "SHAPE_DEFINITION_REPRESENTATION(",
                "ADVANCED_BREP_SHAPE_REPRESENTATION(",
                "(LENGTH_UNIT()",
                "(NAMED_UNIT(",
                "(GEOMETRIC_REPRESENTATION_CONTEXT(3)",
                "UNCERTAINTY_MEASURE_WITH_UNIT(",
        };
        for (const char *pfx : kRoots) {
            if (norm.rfind(pfx, 0) == 0)
                return true;
        }
        return false;
    };

    for (size_t idx = 0; idx < m_impl->entries.size(); idx++) {
        const auto &ent = m_impl->entries[idx];
        ScopedTempFile tmp_guard{path};
        tmp_guard.p += ".part" + std::to_string(idx) + ".tmp.step";
        ent.model->export_step(tmp_guard.p);

        std::ifstream in(tmp_guard.p);
        if (!in)
            throw std::runtime_error("STEPExporter::write: failed reading intermediate part STEP");

        u32 max_local = 0;
        bool in_data = false;
        std::string line;
        while (std::getline(in, line)) {
            if (!line.empty() && line.back() == '\r')
                line.pop_back();
            if (line == "DATA;") {
                in_data = true;
                continue;
            }
            if (in_data && line == "ENDSEC;")
                break;
            if (!in_data || line.empty() || line[0] != '#')
                continue;
            auto eq = line.find('=');
            if (eq == std::string::npos)
                continue;
            u32 local_id = (u32)std::strtoul(line.c_str() + 1, nullptr, 10);
            if (local_id > max_local)
                max_local = local_id;
            std::string rhs = line.substr(eq + 1);
            if (is_root_entity(rhs))
                continue;
            /* Keep PCURVE / DEFINITIONAL_REPRESENTATION intact only if referenced; note we keep
             * GEOMETRIC_REPRESENTATION_CONTEXT(2) for 2D PCURVEs! */
            u32 new_id = local_id + id_offset;
            if (rhs.rfind("MANIFOLD_SOLID_BREP(", 0) == 0 || rhs.rfind("BREP_WITH_VOIDS(", 0) == 0) {
                solid_ids.push_back(new_id);
                const auto q1 = rhs.find('\'');
                const auto q2 = (q1 != std::string::npos) ? rhs.find('\'', q1 + 1) : std::string::npos;
                if (q1 != std::string::npos && q2 != std::string::npos) {
                    const std::string clean_part = brep_common::sanitize_step_string(ent.name.c_str());
                    rhs = rhs.substr(0, q1 + 1) + clean_part + rhs.substr(q2);
                }
            }
            body_lines.push_back("#" + std::to_string(new_id) + "=" + renumber_step_refs(rhs, id_offset));
        }
        in.close();
        id_offset += max_local + 32u;
    }

    if (solid_ids.empty())
        throw std::runtime_error("STEPExporter::write: no MANIFOLD_SOLID_BREP entities produced");

    const std::string aname = brep_common::sanitize_step_string(m_impl->assy_name.c_str());
    const std::string out_p = path_to_string(path);
    std::vector<char> tmp_buf(out_p.size() + 64u, '\0');
    const bool use_tmp = brep_step_make_temp_path(out_p.c_str(), tmp_buf.data(), tmp_buf.size());
    const std::filesystem::path write_path = use_tmp ? std::filesystem::path(tmp_buf.data()) : path;
    const std::string write_p = use_tmp ? std::string(tmp_buf.data()) : out_p;
    std::ofstream out(write_path, std::ios::binary | std::ios::trunc);
    if (!out)
        throw std::runtime_error("STEPExporter::write: cannot open output STEP file");
    out.imbue(std::locale::classic());

    out << "ISO-10303-21;\nHEADER;\n";
    out << "FILE_DESCRIPTION(('Dune 3D Zero-OCCT Verified B-Rep AP214 Assembly'),'2;1');\n";
    out << "FILE_NAME('" << aname << ".step','2026-12-16T00:00:00',('Dune 3D'),('LeanQbe'),'LeanQbe Verified B-Rep','Dune 3D Zero-OCCT','');\n";
    out << "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n";
    out << "ENDSEC;\nDATA;\n";
    out << "#1=APPLICATION_CONTEXT('automotive design');\n";
    out << "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#1);\n";
    out << "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n";
    out << "#4=PRODUCT('" << aname << "','" << aname << "','',(#3));\n";
    out << "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n";
    out << "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n";
    out << "#7=PRODUCT_DEFINITION('design','',#5,#6);\n";
    out << "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n";
    out << "#9=CARTESIAN_POINT('',(0.,0.,0.));\n";
    out << "#10=DIRECTION('',(0.,0.,1.));\n";
    out << "#11=DIRECTION('',(1.,0.,0.));\n";
    out << "#12=AXIS2_PLACEMENT_3D('',#9,#10,#11);\n";
    out << "#13=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n";
    out << "#14=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n";
    out << "#15=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n";
    out << "#16=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-06),#13,'distance_accuracy_value','confusion accuracy');\n";
    out << "#17=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#16))GLOBAL_UNIT_ASSIGNED_CONTEXT((#13,#14,#15))REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY'));\n";
    for (const auto &ln : body_lines)
        out << ln << "\n";
    out << "#18=ADVANCED_BREP_SHAPE_REPRESENTATION('" << aname << "',(#12";
    for (u32 sid : solid_ids)
        out << ",#" << sid;
    out << "),#17);\n";
    out << "#19=SHAPE_DEFINITION_REPRESENTATION(#8,#18);\n";
    out << "ENDSEC;\nEND-ISO-10303-21;\n";
    out.flush();
    out.close();
    if (!out.good()) {
        std::error_code ec;
        std::filesystem::remove(write_path, ec);
        throw std::runtime_error("STEPExporter::write: write error");
    }
    if (brep_step_v2_verify_x64_available()) {
        BrepStepVerifyReport vrep;
        if (brep_verify_step_file_x64(nullptr, write_p.c_str(), BREP_STEPV_FLAG_STRICT, &vrep) != BREP_OK || !vrep.ok) {
            std::error_code ec;
            std::filesystem::remove(write_path, ec);
            throw std::runtime_error(std::string("STEPExporter::write: NativeBRepStepVerify --strict failed: ")
                                     + vrep.fail_reason);
        }
    }
    if (use_tmp) {
        std::error_code ec;
        std::filesystem::rename(write_path, path, ec);
        if (ec) {
            std::filesystem::remove(write_path, ec);
            throw std::runtime_error("STEPExporter::write: atomic rename failed");
        }
    }
}

/* ============================================================================
 * 12. Honest Fail-Closed Zero-OCCT STEPImporter Stub
 * ============================================================================ */

namespace STEPImporter {

Result::~Result() = default;

Result import(const std::filesystem::path &filename)
{
    Logger::log_warning("STEP import is not yet supported in zero-OCCT mode: " + path_to_string(filename),
                        Logger::Domain::IMPORT);
    return {};
}

std::shared_ptr<const Shapes> import_shapes(const std::filesystem::path &filename)
{
    Logger::log_warning("STEP import is not yet supported in zero-OCCT mode: " + path_to_string(filename),
                        Logger::Domain::IMPORT);
    return nullptr;
}

} // namespace STEPImporter

} // namespace dune3d
