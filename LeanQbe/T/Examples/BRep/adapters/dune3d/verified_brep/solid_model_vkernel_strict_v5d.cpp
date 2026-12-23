/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Strict Verified-Only Curved Analytic Dune 3D SolidModel Implementation:
 * Wires verified curved analytic `GroupExtrude` (circles, arcs, circular holes),
 * `GroupLathe`/`GroupRevolve` (Plane, Cylinder, Cone, Sphere, Torus), curved analytic
 * `GroupSolidModelOperation` Booleans (Box-Cyl, Coaxial Cyl-Cyl, Steinmetz, Viviani,
 * `BREP_WITH_VOIDS`, Tangent CAD escalation), and curved display/STL tessellation
 * exclusively through LeanQbe's 18 verified SysV x86-64 objects (ZERO OCCT, ZERO C11).
 */
#include "solid_model_vkernel_strict_v5d.hpp"

#include "document/document.hpp"
#include "document/entity/entity.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group.hpp"
#include "document/group/group_circular_sweep.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_solid_model_operation.hpp"

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <cmath>
#include <utility>
#include <vector>

namespace dune3d {
namespace {

inline bool finite_v2(const glm::dvec2 &v) { return std::isfinite(v.x) && std::isfinite(v.y); }
inline bool finite_v3(const glm::dvec3 &v) { return std::isfinite(v.x) && std::isfinite(v.y) && std::isfinite(v.z); }

inline std::shared_ptr<const SolidModel> err_msg(std::list<GroupStatusMessage> &m, const std::string &e) {
    m.emplace_back(GroupStatusMessage::Status::ERR, e);
    return nullptr;
}

bool edge_transform_flips_2d(const paths::Edge &edge) {
    if (!edge.transform_fn) return false;
    const glm::dvec2 o = edge.transform({0.0, 0.0});
    const glm::dvec2 ex = edge.transform({1.0, 0.0}) - o;
    const glm::dvec2 ey = edge.transform({0.0, 1.0}) - o;
    return (ex.x * ey.y - ex.y * ey.x) < 0.0;
}

struct ExtractedLoop2D {
    vkstrict::AnalyticLoop2D lp{};
    std::vector<glm::dvec2>  sample_poly;
    int                      depth = 0;
    int                      parent = -1;
};

void build_sample_poly(ExtractedLoop2D &el) {
    el.sample_poly.clear();
    if (el.lp.is_circle) {
        for (int k = 0; k < 32; k++) {
            double a = (2.0 * M_PI * (double)k) / 32.0;
            el.sample_poly.emplace_back(el.lp.cx + el.lp.r * std::cos(a), el.lp.cy + el.lp.r * std::sin(a));
        }
        return;
    }
    for (const auto &s : el.lp.segs) {
        if (!s.is_arc) {
            el.sample_poly.emplace_back(s.x0, s.y0);
        } else {
            double a0 = std::atan2(s.y0 - s.cy, s.x0 - s.cx);
            double a1 = std::atan2(s.y1 - s.cy, s.x1 - s.cx);
            double da = a1 - a0;
            if (s.ccw) { while (da <= 1e-9) da += 2.0 * M_PI; }
            else       { while (da >= -1e-9) da -= 2.0 * M_PI; }
            for (int k = 0; k < 16; k++) {
                double a = a0 + da * ((double)k / 16.0);
                el.sample_poly.emplace_back(s.cx + s.r * std::cos(a), s.cy + s.r * std::sin(a));
            }
        }
    }
}

void reverse_analytic_loop(vkstrict::AnalyticLoop2D &lp) {
    if (lp.is_circle) return;
    std::reverse(lp.segs.begin(), lp.segs.end());
    for (auto &s : lp.segs) {
        std::swap(s.x0, s.x1);
        std::swap(s.y0, s.y1);
        if (s.is_arc) s.ccw = !s.ccw;
    }
}

bool pt_in_poly_2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts) {
    bool in = false;
    const size_t n = pts.size();
    for (size_t i = 0, j = n - 1; i < n; j = i++) {
        if (((pts[i].y > p.y) != (pts[j].y > p.y))
            && (p.x < (pts[j].x - pts[i].x) * (p.y - pts[i].y) / (pts[j].y - pts[i].y) + pts[i].x))
            in = !in;
    }
    return in;
}

bool pt_in_extracted_loop(const glm::dvec2 &p, const ExtractedLoop2D &el) {
    if (el.lp.is_circle)
        return std::hypot(p.x - el.lp.cx, p.y - el.lp.cy) < el.lp.r - 1e-7;
    return pt_in_poly_2d(p, el.sample_poly);
}

glm::dvec2 sample_pt_of_loop(const ExtractedLoop2D &el) {
    if (el.lp.is_circle) return {el.lp.cx + el.lp.r, el.lp.cy};
    if (!el.sample_poly.empty()) return el.sample_poly.front();
    return {el.lp.segs.front().x0, el.lp.segs.front().y0};
}

template <typename MapFn>
bool extract_analytic_loops_2d(const paths::Paths &paths, MapFn &&map_pt, bool map_flips_orient,
                               std::vector<ExtractedLoop2D> &out, std::string &err) {
    out.clear();
    for (const auto &path : paths.paths) {
        if (path.size() == 1) {
            const auto &edge = path.front().second;
            if (edge.entity.of_type(Entity::Type::BEZIER_2D))
                return vkstrict::fail(err, "Stage V5d strict verified-only mode does not support BEZIER_2D contours (requires optional certified freeform plugin)");
            if (const auto *ci = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(ci->m_center));
                glm::dvec2 cp = map_pt(edge.transform(ci->m_center + glm::dvec2(ci->m_radius, 0.0)));
                double r = glm::length(cp - c);
                if (!finite_v2(c) || !std::isfinite(r) || r < 1e-6)
                    return vkstrict::fail(err, "degenerate or non-finite circle contour");
                ExtractedLoop2D el{};
                el.lp.is_circle = true; el.lp.is_hole = false;
                el.lp.cx = c.x; el.lp.cy = c.y; el.lp.r = r;
                build_sample_poly(el);
                out.push_back(std::move(el));
                continue;
            }
            if (const auto *arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                glm::dvec2 p0 = map_pt(edge.transform(arc->m_from));
                glm::dvec2 p1 = map_pt(edge.transform(arc->m_to));
                double r = glm::length(p0 - c);
                if (!finite_v2(c) || !finite_v2(p0) || !std::isfinite(r) || r < 1e-6 || glm::length(p1 - p0) > 1e-5)
                    return vkstrict::fail(err, "open or degenerate single-arc contour");
                ExtractedLoop2D el{};
                el.lp.is_circle = true; el.lp.is_hole = false;
                el.lp.cx = c.x; el.lp.cy = c.y; el.lp.r = r;
                build_sample_poly(el);
                out.push_back(std::move(el));
                continue;
            }
            continue;
        }
        if (path.size() < 2) continue;

        ExtractedLoop2D el{};
        el.lp.is_circle = false; el.lp.is_hole = false;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (edge.entity.of_type(Entity::Type::BEZIER_2D))
                return vkstrict::fail(err, "Stage V5d strict verified-only mode does not support BEZIER_2D contours (requires optional certified freeform plugin)");
            if (!edge.entity.of_type(Entity::Type::LINE_2D, Entity::Type::ARC_2D))
                return vkstrict::fail(err, "unsupported 2D entity in strict V5d analytic contour");
            const unsigned int pt0 = node.get_pt_for_edge(edge);
            const unsigned int pt1 = (pt0 == 1u) ? 2u : 1u;
            glm::dvec2 p0 = map_pt(paths::Paths::get_pt(edge.entity, pt0, edge.transform_fn));
            glm::dvec2 p1 = map_pt(paths::Paths::get_pt(edge.entity, pt1, edge.transform_fn));
            if (!finite_v2(p0) || !finite_v2(p1))
                return vkstrict::fail(err, "non-finite 2D sketch point");
            if (glm::length(p1 - p0) < 1e-7) continue;

            if (const auto *arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                if (!finite_v2(c)) return vkstrict::fail(err, "non-finite arc center");
                double r0 = glm::length(p0 - c), r1 = glm::length(p1 - c);
                if (r0 < 1e-6 || r1 < 1e-6 || std::abs(r0 - r1) > 1e-3 * std::max(1.0, r0))
                    return vkstrict::fail(err, "degenerate or inconsistent circular arc radius");
                bool ccw = (pt0 == 1u);
                if (edge_transform_flips_2d(edge)) ccw = !ccw;
                if (map_flips_orient) ccw = !ccw;
                el.lp.segs.push_back({true, p0.x, p0.y, p1.x, p1.y, c.x, c.y, 0.5 * (r0 + r1), ccw});
            } else {
                el.lp.segs.push_back({false, p0.x, p0.y, p1.x, p1.y, 0.0, 0.0, 0.0, true});
            }
        }
        if (el.lp.segs.size() < 2) continue;
        double area = vkstrict::analytic_loop_area(el.lp);
        if (!std::isfinite(area) || std::abs(area) < 1e-9)
            return vkstrict::fail(err, "degenerate zero-area analytic contour");
        if (area < 0.0) reverse_analytic_loop(el.lp);
        build_sample_poly(el);
        out.push_back(std::move(el));
    }
    if (out.empty()) return vkstrict::fail(err, "no valid closed analytic contour loops");

    /* [P0-5] Verify pairwise non-intersection across ALL extracted loops (including multi-island sketches)
     * and self-simplicity of every loop BEFORE Even-Odd nesting and downstream solid emission! */
    {
        struct PrimRec { size_t li, si, n; bool is_c; vkstrict::AnalyticSeg2D s; };
        std::vector<PrimRec> ps;
        for (size_t li = 0; li < out.size(); li++) {
            const auto &lp = out[li].lp;
            if (lp.is_circle) {
                vkstrict::AnalyticSeg2D cs{true, lp.cx + lp.r, lp.cy, lp.cx + lp.r, lp.cy, lp.cx, lp.cy, lp.r, true};
                ps.push_back({li, 0, 1, true, cs});
            } else {
                for (size_t si = 0; si < lp.segs.size(); si++)
                    ps.push_back({li, si, lp.segs.size(), false, lp.segs[si]});
            }
        }
        for (size_t i = 0; i < ps.size(); i++) {
            for (size_t j = i + 1; j < ps.size(); j++) {
                bool same = (ps[i].li == ps[j].li);
                bool adj = same && !ps[i].is_c && !ps[j].is_c
                    && ((ps[i].si + 1) % ps[i].n == ps[j].si || (ps[j].si + 1) % ps[j].n == ps[i].si);
                bool bad = (!ps[i].s.is_arc && !ps[j].s.is_arc) ? vkstrict::geom2d::seg_line_line_bad(ps[i].s, ps[j].s, adj)
                         : (!ps[i].s.is_arc &&  ps[j].s.is_arc) ? vkstrict::geom2d::seg_line_arc_bad(ps[i].s, ps[j].s, ps[j].is_c, adj)
                         : ( ps[i].s.is_arc && !ps[j].s.is_arc) ? vkstrict::geom2d::seg_line_arc_bad(ps[j].s, ps[i].s, ps[i].is_c, adj)
                         : vkstrict::geom2d::seg_arc_arc_bad(ps[i].s, ps[i].is_c, ps[j].s, ps[j].is_c, adj);
                if (bad) return vkstrict::fail(err, same ? "self-intersecting 2D sketch contour rejected fail-closed"
                                                         : "intersecting 2D sketch loops rejected fail-closed");
            }
        }
    }

    for (size_t i = 0; i < out.size(); i++) {
        glm::dvec2 sp = sample_pt_of_loop(out[i]);
        for (size_t j = 0; j < out.size(); j++)
            if (i != j && pt_in_extracted_loop(sp, out[j])) out[i].depth++;
    }
    for (size_t i = 0; i < out.size(); i++) {
        if (out[i].depth == 0) continue;
        glm::dvec2 sp = sample_pt_of_loop(out[i]);
        for (size_t j = 0; j < out.size(); j++) {
            if (i != j && out[j].depth == out[i].depth - 1 && pt_in_extracted_loop(sp, out[j])) {
                out[i].parent = (int)j;
                break;
            }
        }
    }
    return true;
}

/* Evaluate a 3D curved/linear edge of `StrictAnalyticSolid` into a display polyline. */
std::vector<glm::dvec3> sample_analytic_edge(const vkstrict::StrictAnalyticSolid &sol, uint32_t eid) {
    const BrepVkabStepEdge &e = sol.edges[eid];
    auto vpt = [&](uint32_t vi) -> glm::dvec3 {
        return {(double)sol.verts[vi].pt.x_s * 1e-6,
                (double)sol.verts[vi].pt.y_s * 1e-6,
                (double)sol.verts[vi].pt.z_s * 1e-6};
    };
    glm::dvec3 p0 = vpt(e.v_start), p1 = vpt(e.v_end);
    if (e.curve_kind == BREP_VKAB_CURVE_LINE) return {p0, p1};

    if (e.curve_kind == BREP_VKAB_CURVE_CIRCLE || e.curve_kind == BREP_VKAB_CURVE_ELLIPSE) {
        glm::dvec3 c{(double)e.frame.orig.x_s * 1e-6, (double)e.frame.orig.y_s * 1e-6, (double)e.frame.orig.z_s * 1e-6};
        glm::dvec3 ax = glm::normalize(glm::dvec3{(double)e.frame.ax.x_s, (double)e.frame.ax.y_s, (double)e.frame.ax.z_s});
        glm::dvec3 rx_raw{(double)e.frame.ref_dir.x_s, (double)e.frame.ref_dir.y_s, (double)e.frame.ref_dir.z_s};
        glm::dvec3 rx = glm::normalize(rx_raw - glm::dot(rx_raw, ax) * ax);
        glm::dvec3 ry = glm::normalize(glm::cross(ax, rx));
        double a = (double)e.param0_s * 1e-6;
        double b = (e.curve_kind == BREP_VKAB_CURVE_ELLIPSE) ? ((double)e.param1_s * 1e-6) : a;
        if (!(a > 1e-9) || !(b > 1e-9)) return {p0, p1};
        glm::dvec3 d0 = p0 - c, d1 = p1 - c;
        double t0 = std::atan2(glm::dot(d0, ry) / b, glm::dot(d0, rx) / a);
        double t1 = std::atan2(glm::dot(d1, ry) / b, glm::dot(d1, rx) / a);
        double dt = t1 - t0;
        if (e.v_start == e.v_end) dt = 2.0 * M_PI;
        else { while (dt <= 1e-7) dt += 2.0 * M_PI; }
        int segs = std::max(4, (int)std::ceil(dt / (M_PI / 12.0)));
        std::vector<glm::dvec3> pts;
        pts.reserve((size_t)segs + 1);
        pts.push_back(p0);
        for (int k = 1; k < segs; k++) {
            double t = t0 + dt * (double)k / (double)segs;
            pts.push_back(c + a * std::cos(t) * rx + b * std::sin(t) * ry);
        }
        pts.push_back(p1);
        return pts;
    }

    if ((e.curve_kind == BREP_VKAB_CURVE_BSPLINE || e.curve_kind == BREP_VKAB_CURVE_RAT_BSPLINE)
        && e.bs_ctrl_cnt == 4u && e.bs_deg == 3u && e.bs_ctrl_st + 4u <= sol.ctrl_pts.size()) {
        glm::dvec3 q[4];
        double w[4];
        for (uint32_t k = 0; k < 4u; k++) {
            const auto &cp = sol.ctrl_pts[e.bs_ctrl_st + k];
            q[k] = {(double)cp.pt.x_s * 1e-6, (double)cp.pt.y_s * 1e-6, (double)cp.pt.z_s * 1e-6};
            w[k] = (e.curve_kind == BREP_VKAB_CURVE_RAT_BSPLINE && cp.w_s > 0ULL) ? ((double)cp.w_s * 1e-6) : 1.0;
        }
        static constexpr int kBS = 4;
        std::vector<glm::dvec3> pts;
        pts.reserve(kBS + 1);
        pts.push_back(p0);
        for (int k = 1; k < kBS; k++) {
            double u = (double)k / (double)kBS, v = 1.0 - u;
            double b0 = v*v*v*w[0], b1 = 3.0*v*v*u*w[1], b2 = 3.0*v*u*u*w[2], b3 = u*u*u*w[3];
            double ws = b0 + b1 + b2 + b3;
            pts.push_back((b0*q[0] + b1*q[1] + b2*q[2] + b3*q[3]) / ws);
        }
        pts.push_back(p1);
        return pts;
    }
    return {p0, p1};
}

} // namespace

void SolidModelStrictVerified::build_analytic_display_mesh_and_edges() {
    m_faces.clear();
    m_edges.clear();
    m_edge_faces.clear();
    const vkstrict::StrictAnalyticSolid &sol = m_analytic_acc;
    if (!sol.valid()) return;

    const face::Color fc(m_color.r, m_color.g, m_color.b);
    const double inv_g = (double)sol.coord_scale * 1e-6;
    uint32_t total_tris = 0;

    std::vector<std::vector<glm::dvec3>> edge_pts(sol.edges.size());
    for (uint32_t e = 0; e < (uint32_t)sol.edges.size(); e++) {
        edge_pts[e] = sample_analytic_edge(sol, e);
        m_edges.emplace((unsigned int)e, edge_pts[e]);
        uint64_t f0 = sol.loops[sol.hes[sol.edges[e].he_pos].loop_id].face_id;
        uint64_t f1 = sol.loops[sol.hes[sol.edges[e].he_neg].loop_id].face_id;
        m_edge_faces.emplace((unsigned int)e, std::make_pair(f0, f1));
    }

    auto push_tri = [&](face::Face &df, const glm::dvec3 &a, const glm::dvec3 &b, const glm::dvec3 &c,
                        const glm::dvec3 &na, const glm::dvec3 &nb, const glm::dvec3 &nc) {
        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)a.x, (float)a.y, (float)a.z);
        df.vertices.emplace_back((float)b.x, (float)b.y, (float)b.z);
        df.vertices.emplace_back((float)c.x, (float)c.y, (float)c.z);
        df.normals.emplace_back((float)na.x, (float)na.y, (float)na.z);
        df.normals.emplace_back((float)nb.x, (float)nb.y, (float)nb.z);
        df.normals.emplace_back((float)nc.x, (float)nc.y, (float)nc.z);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);
        total_tris++;
    };

    auto collect_loop_pts = [&](uint32_t lid) -> std::vector<glm::dvec3> {
        const BrepVkabStepLoop &lp = sol.loops[lid];
        std::vector<glm::dvec3> poly;
        uint32_t cur = lp.he_start;
        for (uint32_t k = 0; k < lp.he_cnt; k++, cur = sol.hes[cur].next) {
            const BrepVkabStepHe &he = sol.hes[cur];
            const auto &ep = edge_pts[he.geom_edge_id];
            if (ep.size() < 2) continue;
            if (he.sense == 1u) {
                for (size_t i = 0; i + 1 < ep.size(); i++) poly.push_back(ep[i]);
            } else {
                for (size_t i = ep.size() - 1; i > 0; i--) poly.push_back(ep[i]);
            }
        }
        return poly;
    };

    for (uint32_t fi = 0; fi < (uint32_t)sol.faces.size(); fi++) {
        const BrepVkabFace &f = sol.faces[fi];
        const BrepVkabSurf &s = sol.surfs[f.surf_id];
        const bool void_flip = (sol.shells[f.shell_id].is_void != 0u);
        const bool flip_n = (f.orient == 0u) ^ void_flip;
        const double inv_fs = 1.0 / (double)s.frame_scale;
        const glm::dvec3 su{(double)s.ux * inv_fs, (double)s.uy * inv_fs, (double)s.uz * inv_fs};
        const glm::dvec3 sv{(double)s.vx * inv_fs, (double)s.vy * inv_fs, (double)s.vz * inv_fs};
        const glm::dvec3 sw{(double)s.wx * inv_fs, (double)s.wy * inv_fs, (double)s.wz * inv_fs};
        const glm::dvec3 so{(double)s.cx * inv_g,  (double)s.cy * inv_g,  (double)s.cz * inv_g};

        face::Face df;
        df.color = fc;

        if (s.kind == BREP_VKAB_SURF_PLANE) {
            glm::dvec3 n_out = flip_n ? -sw : sw;
            std::vector<glm::dvec3> all_pts;
            std::vector<std::pair<double, double>> all_uv;
            std::vector<VkPolyLoop2> lps2;
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            for (uint64_t lk = 0; lk < f.loop_cnt; lk++) {
                auto poly = collect_loop_pts((uint32_t)(f.loop_start + lk));
                if (poly.size() < 3) continue;
                lps2.push_back({all_pts.size(), poly.size()});
                for (const auto &p : poly) {
                    glm::dvec3 d = p - so;
                    double u = glm::dot(d, su), v = glm::dot(d, sv);
                    if (flip_n) v = -v;
                    all_pts.push_back(p);
                    all_uv.emplace_back(u, v);
                    umin = std::min(umin, u); umax = std::max(umax, u);
                    vmin = std::min(vmin, v); vmax = std::max(vmax, v);
                }
            }
            if (all_pts.size() >= 3 && !lps2.empty()) {
                double sc = 65536.0 / std::max({umax - umin, vmax - vmin, 1e-9});
                double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
                std::vector<VkPolyPt2> pts2(all_uv.size());
                for (size_t i = 0; i < all_uv.size(); i++)
                    pts2[i] = {(int64_t)std::llround((all_uv[i].first - uc) * sc),
                               (int64_t)std::llround((all_uv[i].second - vc) * sc)};
                std::vector<VkPolyTri2> tris;
                int64_t a2 = 0;
                if (!vkstrict::earclip_face_2d(pts2, lps2, tris, a2) && lps2.size() == 1)
                    for (size_t k = 1; k + 1 < all_pts.size(); k++) tris.push_back({0ULL, k, k + 1});
                for (const auto &t : tris) {
                    glm::dvec3 a = all_pts[(size_t)t.i0], b = all_pts[(size_t)t.i1], c = all_pts[(size_t)t.i2];
                    if (glm::dot(glm::cross(b - a, c - a), n_out) < 0.0) std::swap(b, c);
                    push_tri(df, a, b, c, n_out, n_out, n_out);
                }
            }
            m_faces.push_back(std::move(df));
            continue;
        }

        /* Curved analytic surface (CYLINDER / CONE / SPHERE / TORUS): unwrapped UV triangulation + exact eval! */
        const double R1 = (double)s.r1 * inv_g, R2 = (double)s.r2 * inv_g;
        const double cone_r0 = (double)f.cone_r_orig_s * 1e-6;
        const double cone_a = (double)f.cone_semi_s * 1e-6;
        auto eval_surf = [&](double u, double v, glm::dvec3 &pos, glm::dvec3 &nrm) {
            double cu = std::cos(u), su_s = std::sin(u);
            glm::dvec3 er = cu * su + su_s * sv;
            if (s.kind == BREP_VKAB_SURF_CYLINDER) {
                pos = so + R1 * er + v * sw;
                nrm = er;
            } else if (s.kind == BREP_VKAB_SURF_CONE) {
                double r = std::max(0.0, cone_r0 + v * std::tan(cone_a));
                pos = so + r * er + v * sw;
                nrm = glm::normalize(std::cos(cone_a) * er - std::sin(cone_a) * sw);
            } else if (s.kind == BREP_VKAB_SURF_SPHERE) {
                double cv = std::cos(v), sv_s = std::sin(v);
                nrm = glm::normalize(cv * er + sv_s * sw);
                pos = so + R1 * nrm;
            } else { /* TORUS */
                double cv = std::cos(v), sv_s = std::sin(v);
                nrm = glm::normalize(cv * er + sv_s * sw);
                pos = so + (R1 + R2 * cv) * er + (R2 * sv_s) * sw;
            }
            if (flip_n) nrm = -nrm;
        };

        auto poly = collect_loop_pts((uint32_t)f.loop_start);
        if (poly.size() >= 3) {
            std::vector<std::pair<double, double>> uv(poly.size());
            std::vector<bool> u_degen(poly.size(), false);
            for (size_t i = 0; i < poly.size(); i++) {
                glm::dvec3 d = poly[i] - so;
                double du = glm::dot(d, su), dv = glm::dot(d, sv), dw = glm::dot(d, sw);
                double rad = std::hypot(du, dv);
                double u = (rad > 1e-7) ? std::atan2(dv, du) : 0.0;
                if (rad <= 1e-7) u_degen[i] = true;
                double v = dw;
                if (s.kind == BREP_VKAB_SURF_SPHERE)
                    v = std::asin(std::clamp(dw / std::max(R1, 1e-9), -1.0, 1.0));
                else if (s.kind == BREP_VKAB_SURF_TORUS)
                    v = std::atan2(dw, rad - R1);
                uv[i] = {u, v};
            }
            /* Fix degenerate pole/apex u from nearest non-degenerate neighbor, then unwrap continuously! */
            double ref_u = 0.0;
            for (size_t i = 0; i < poly.size(); i++) if (!u_degen[i]) { ref_u = uv[i].first; break; }
            for (size_t i = 0; i < poly.size(); i++) if (u_degen[i]) uv[i].first = ref_u;
            for (size_t i = 1; i < poly.size(); i++) {
                while (uv[i].first - uv[i - 1].first >  M_PI) uv[i].first -= 2.0 * M_PI;
                while (uv[i].first - uv[i - 1].first < -M_PI) uv[i].first += 2.0 * M_PI;
                if (s.kind == BREP_VKAB_SURF_TORUS) {
                    while (uv[i].second - uv[i - 1].second >  M_PI) uv[i].second -= 2.0 * M_PI;
                    while (uv[i].second - uv[i - 1].second < -M_PI) uv[i].second += 2.0 * M_PI;
                }
            }
            /* Filter duplicate UV vertices before earclipping. */
            std::vector<std::pair<double, double>> uv_clean;
            for (const auto &q : uv) {
                if (uv_clean.empty() || std::hypot(q.first - uv_clean.back().first, q.second - uv_clean.back().second) > 1e-7)
                    uv_clean.push_back(q);
            }
            if (uv_clean.size() >= 2
                && std::hypot(uv_clean.front().first - uv_clean.back().first,
                              uv_clean.front().second - uv_clean.back().second) <= 1e-7)
                uv_clean.pop_back();

            if (uv_clean.size() >= 3) {
                double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
                double area2 = 0.0;
                for (size_t i = 0; i < uv_clean.size(); i++) {
                    size_t j = (i + 1) % uv_clean.size();
                    area2 += uv_clean[i].first * uv_clean[j].second - uv_clean[j].first * uv_clean[i].second;
                    umin = std::min(umin, uv_clean[i].first); umax = std::max(umax, uv_clean[i].first);
                    vmin = std::min(vmin, uv_clean[i].second); vmax = std::max(vmax, uv_clean[i].second);
                }
                if (area2 < 0.0) std::reverse(uv_clean.begin(), uv_clean.end());
                double sc = 65536.0 / std::max({umax - umin, vmax - vmin, 1e-9});
                double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
                std::vector<VkPolyPt2> pts2(uv_clean.size());
                for (size_t i = 0; i < uv_clean.size(); i++)
                    pts2[i] = {(int64_t)std::llround((uv_clean[i].first - uc) * sc),
                               (int64_t)std::llround((uv_clean[i].second - vc) * sc)};
                std::vector<VkPolyLoop2> lps2 = {{0ULL, uv_clean.size()}};
                std::vector<VkPolyTri2> tris;
                int64_t a2 = 0;
                if (!vkstrict::earclip_face_2d(pts2, lps2, tris, a2))
                    for (size_t k = 1; k + 1 < uv_clean.size(); k++) tris.push_back({0ULL, k, k + 1});

                auto emit_uv_tri = [&](auto &&self, std::pair<double, double> a,
                                       std::pair<double, double> b, std::pair<double, double> c, int depth) -> void {
                    double du_max = std::max({std::abs(a.first - b.first), std::abs(b.first - c.first), std::abs(c.first - a.first)});
                    double dv_max = (s.kind == BREP_VKAB_SURF_SPHERE || s.kind == BREP_VKAB_SURF_TORUS)
                        ? std::max({std::abs(a.second - b.second), std::abs(b.second - c.second), std::abs(c.second - a.second)}) : 0.0;
                    if (depth < 2 && (du_max > 0.6 || dv_max > 0.6)) {
                        std::pair<double, double> ab{0.5*(a.first+b.first), 0.5*(a.second+b.second)};
                        std::pair<double, double> bc{0.5*(b.first+c.first), 0.5*(b.second+c.second)};
                        std::pair<double, double> ca{0.5*(c.first+a.first), 0.5*(c.second+a.second)};
                        self(self, a, ab, ca, depth + 1);
                        self(self, ab, b, bc, depth + 1);
                        self(self, ca, bc, c, depth + 1);
                        self(self, ab, bc, ca, depth + 1);
                        return;
                    }
                    glm::dvec3 pa, pb, pc, na, nb, nc;
                    eval_surf(a.first, a.second, pa, na);
                    eval_surf(b.first, b.second, pb, nb);
                    eval_surf(c.first, c.second, pc, nc);
                    glm::dvec3 fn = glm::cross(pb - pa, pc - pa);
                    if (glm::length(fn) < 1e-12) return;
                    if (glm::dot(fn, na + nb + nc) < 0.0) push_tri(df, pa, pc, pb, na, nc, nb);
                    else                                  push_tri(df, pa, pb, pc, na, nb, nc);
                };
                for (const auto &t : tris)
                    emit_uv_tri(emit_uv_tri, uv_clean[(size_t)t.i0], uv_clean[(size_t)t.i1], uv_clean[(size_t)t.i2], 0);
            }
        }
        m_faces.push_back(std::move(df));
    }

    m_stats.volume = sol.exact_volume;
    m_stats.n_faces = (uint32_t)sol.faces.size();
    m_stats.n_shells = (uint32_t)sol.shells.size();
    m_stats.n_tris = total_tris;
    m_stats.n_edges = (uint32_t)sol.edges.size();
    m_stats.scale_den = (int64_t)(1000000ULL / sol.coord_scale);
}

namespace v5d_detail {

void scan_paths_entity_kinds(const paths::Paths &paths, bool &has_curved, bool &has_bezier) {
    has_curved = false;
    has_bezier = false;
    for (const auto &path : paths.paths) {
        for (const auto &[node, edge] : path) {
            (void)node;
            if (edge.entity.of_type(Entity::Type::BEZIER_2D)) has_bezier = true;
            else if (edge.entity.of_type(Entity::Type::CIRCLE_2D, Entity::Type::ARC_2D)) has_curved = true;
        }
    }
}

std::shared_ptr<SolidModelStrictVerified> make_finished_analytic_model(
        const Document &doc, const Group &group,
        vkstrict::StrictAnalyticSolid &&feat, vkstrict::StrictAnalyticSolid &&acc,
        std::chrono::steady_clock::time_point t0, uint64_t calls0) {
    auto mod = std::make_shared<SolidModelStrictVerified>();
    mod->m_analytic = std::move(feat);
    mod->m_analytic_acc = std::move(acc);
    mod->m_has_analytic = mod->m_has_analytic_acc = mod->m_stats.wf_ok = mod->m_stats.dcel2d_ok = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    mod->finish(doc, group, calls0);
    return mod;
}

std::shared_ptr<SolidModelStrictVerified> finalize_strict_analytic_model(
        const Document &doc, const Group &group, IGroupSolidModel::Operation op,
        vkstrict::StrictAnalyticSolid &&feat,
        std::chrono::steady_clock::time_point t0, uint64_t calls0, std::string &err) {
    if (!vkstrict::check_analytic_watertight(feat, err)) return nullptr;
    vkstrict::StrictAnalyticSolid acc;
    if (const SolidModel *last = SolidModel::get_last_solid_model(doc, group)) {
        const auto *lsv = dynamic_cast<const SolidModelStrictVerified *>(last);
        if (!lsv || !lsv->has_valid_solid()) { err = "predecessor solid invalid"; return nullptr; }
        if (lsv->m_has_fillet) {
            err = "curved Boolean on VKernelFillet solid unsupported in Stage V5d (fails closed)";
            return nullptr;
        }
        vkstrict::StrictAnalyticSolid pred_an;
        const vkstrict::StrictAnalyticSolid *pred_ptr = nullptr;
        if (lsv->m_has_analytic_acc && lsv->m_analytic_acc.valid()) {
            pred_ptr = &lsv->m_analytic_acc;
        } else if (lsv->m_has_acc && lsv->m_shell_acc.valid()) {
            if (!vkstrict::promote_box_shell_to_analytic(lsv->m_shell_acc, pred_an, err)) return nullptr;
            pred_ptr = &pred_an;
        } else {
            err = "predecessor solid cannot feed Stage V5d curved Boolean";
            return nullptr;
        }
        if (!vkstrict::analytic_boolean_op(*pred_ptr, feat, op_to_vkab(op), acc, err)) return nullptr;
    } else {
        if (op == IGroupSolidModel::Operation::DIFFERENCE || op == IGroupSolidModel::Operation::INTERSECTION) {
            err = "DIFFERENCE/INTERSECTION feature has no valid predecessor solid (earlier base feature missing or failed closed)";
            return nullptr;
        }
        acc = feat;
    }
    return make_finished_analytic_model(doc, group, std::move(feat), std::move(acc), t0, calls0);
}

std::shared_ptr<const SolidModel> create_analytic_extrude(
        const Document &doc, GroupExtrude &group, const paths::Paths &paths,
        const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
        const glm::dvec3 &origin, double off_u, double off_v, double z0_d, double z1_d,
        std::chrono::steady_clock::time_point t0, uint64_t calls0) {
    std::string err;
    std::vector<ExtractedLoop2D> loops;
    if (!extract_analytic_loops_2d(paths,
            [&](const glm::dvec2 &p) { return p + glm::dvec2(off_u, off_v); },
            false, loops, err))
        return err_msg(group.m_sweep_messages, err);

    const double o_arr[3] = {origin.x, origin.y, origin.z};
    const double u_arr[3] = {wu.x, wu.y, wu.z};
    const double v_arr[3] = {wv.x, wv.y, wv.z};
    const double w_arr[3] = {wn.x, wn.y, wn.z};

    vkstrict::StrictAnalyticSolid feat;
    bool has_feat = false;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0) continue;
        std::vector<vkstrict::AnalyticLoop2D> island;
        island.push_back(loops[i].lp);
        island.back().is_hole = false;
        for (size_t h = 0; h < loops.size(); h++) {
            if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)i) {
                vkstrict::AnalyticLoop2D hl = loops[h].lp;
                hl.is_hole = true;
                if (!hl.is_circle) reverse_analytic_loop(hl); /* Holes MUST be CW! */
                island.push_back(std::move(hl));
            }
        }
        vkstrict::StrictAnalyticSolid part;
        if (!vkstrict::produce_analytic_extrude(island, o_arr, u_arr, v_arr, w_arr, z0_d, z1_d, part, err))
            return err_msg(group.m_sweep_messages, err);
        if (!has_feat) {
            feat = std::move(part);
            has_feat = true;
        } else {
            vkstrict::StrictAnalyticSolid merged;
            if (!vkstrict::merge_disjoint_analytic(feat, part, merged, err))
                return err_msg(group.m_sweep_messages, err);
            feat = std::move(merged);
        }
    }
    if (!has_feat) return err_msg(group.m_sweep_messages, "empty analytic extrude feature");
    auto mod = finalize_strict_analytic_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_sweep_messages, err);
}

std::shared_ptr<const SolidModel> create_analytic_circular_sweep(
        const Document &doc, GroupCircularSweep &group,
        double start_deg, double sweep_deg, bool full_360) {
    group.m_sweep_messages.clear();
    auto t0 = std::chrono::steady_clock::now();
    const uint64_t calls0 = vkstrict::total_x64_calls();

    if (!std::isfinite(start_deg) || !std::isfinite(sweep_deg))
        return err_msg(group.m_sweep_messages, "non-finite revolve angle");
    if (!full_360 && std::abs(sweep_deg) < 1e-6)
        return err_msg(group.m_sweep_messages, "zero revolve angle");
    if (!full_360 && std::abs(sweep_deg) >= 360.0 - 1e-5) { full_360 = true; sweep_deg = 360.0; }

    const glm::dvec3 axis_origin = doc.get_point(group.m_origin);
    auto odir = group.get_direction(doc);
    if (!finite_v3(axis_origin) || !odir || !finite_v3(*odir) || glm::length(*odir) < 1e-9)
        return err_msg(group.m_sweep_messages, "invalid revolve axis");
    glm::dvec3 axis_dir = glm::normalize(*odir);
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (!finite_v3(wrkpl.m_origin) || !finite_v3(wn)
        || std::abs(glm::dot(axis_dir, wn)) > 1e-6
        || std::abs(glm::dot(axis_origin - wrkpl.m_origin, wn)) > 1e-5)
        return err_msg(group.m_sweep_messages, "revolve axis not in sketch workplane");

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) return err_msg(group.m_sweep_messages, "empty revolve sketch");
    if (!full_360 && sweep_deg < 0.0) { axis_dir = -axis_dir; sweep_deg = -sweep_deg; start_deg = -start_deg; }

    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    glm::dvec3 r_dir = glm::normalize(glm::cross(wn, axis_dir));
    glm::dvec3 t_dir = glm::normalize(glm::cross(axis_dir, r_dir));

    auto check_map_flips = [&]() -> bool {
        glm::dvec2 ex{glm::dot(wu, r_dir), glm::dot(wu, axis_dir)};
        glm::dvec2 ey{glm::dot(wv, r_dir), glm::dot(wv, axis_dir)};
        return (ex.x * ey.y - ex.y * ey.x) < 0.0;
    };
    auto proj_rz = [&](const glm::dvec2 &p2) {
        glm::dvec3 p3 = wrkpl.transform(p2) - axis_origin;
        return glm::dvec2{glm::dot(p3, r_dir), glm::dot(p3, axis_dir)};
    };

    std::string err;
    std::vector<ExtractedLoop2D> loops;
    if (!extract_analytic_loops_2d(paths, proj_rz, check_map_flips(), loops, err))
        return err_msg(group.m_sweep_messages, err);

    double rmin = 1e30, rmax = -1e30;
    for (const auto &el : loops) {
        for (const auto &p : el.sample_poly) { rmin = std::min(rmin, p.x); rmax = std::max(rmax, p.x); }
    }
    if (rmax <= 1e-6 && rmin < -1e-6) {
        r_dir = -r_dir; t_dir = -t_dir;
        if (!extract_analytic_loops_2d(paths, proj_rz, check_map_flips(), loops, err))
            return err_msg(group.m_sweep_messages, err);
    } else if (rmin < -1e-5 && rmax > 1e-5) {
        return err_msg(group.m_sweep_messages, "revolve profile crosses axis");
    }

    if (!full_360 && std::abs(start_deg) > 1e-7) {
        double rad = glm::radians(start_deg), c = std::cos(rad), s = std::sin(rad);
        glm::dvec3 rr = glm::normalize(c * r_dir + s * t_dir);
        glm::dvec3 tr = glm::normalize(-s * r_dir + c * t_dir);
        r_dir = rr; t_dir = tr;
    }

    const double o_arr[3] = {axis_origin.x, axis_origin.y, axis_origin.z};
    const double r_arr[3] = {r_dir.x, r_dir.y, r_dir.z};
    const double t_arr[3] = {t_dir.x, t_dir.y, t_dir.z};
    const double a_arr[3] = {axis_dir.x, axis_dir.y, axis_dir.z};

    vkstrict::StrictAnalyticSolid feat;
    bool has_feat = false;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0)
            return err_msg(group.m_sweep_messages, "nested hole inside revolve cross-section unsupported in Stage V5d");
        vkstrict::StrictAnalyticSolid part;
        if (!vkstrict::produce_analytic_revolve(loops[i].lp, o_arr, r_arr, t_arr, a_arr, sweep_deg, full_360, part, err))
            return err_msg(group.m_sweep_messages, err);
        if (!has_feat) {
            feat = std::move(part);
            has_feat = true;
        } else {
            vkstrict::StrictAnalyticSolid merged;
            if (!vkstrict::merge_disjoint_analytic(feat, part, merged, err))
                return err_msg(group.m_sweep_messages, err);
            feat = std::move(merged);
        }
    }
    if (!has_feat) return err_msg(group.m_sweep_messages, "empty analytic revolve feature");
    auto mod = finalize_strict_analytic_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_sweep_messages, err);
}

std::shared_ptr<const SolidModel> create_analytic_boolean_op(
        const Document &doc, GroupSolidModelOperation &group,
        const SolidModelStrictVerified &arg, const SolidModelStrictVerified &tool,
        std::chrono::steady_clock::time_point t0, uint64_t calls0) {
    std::string err;
    vkstrict::StrictAnalyticSolid arg_prom, tool_prom;
    const vkstrict::StrictAnalyticSolid *pa = nullptr;
    const vkstrict::StrictAnalyticSolid *pb = nullptr;

    if (arg.m_has_analytic_acc && arg.m_analytic_acc.valid()) {
        pa = &arg.m_analytic_acc;
    } else if (arg.m_has_acc && arg.m_shell_acc.valid()) {
        if (!vkstrict::promote_box_shell_to_analytic(arg.m_shell_acc, arg_prom, err))
            return err_msg(group.m_solid_model_messages, "curved Boolean argument: " + err);
        pa = &arg_prom;
    } else {
        return err_msg(group.m_solid_model_messages, "unsupported argument solid for Stage V5d curved Boolean");
    }

    if (tool.m_has_analytic_acc && tool.m_analytic_acc.valid()) {
        pb = &tool.m_analytic_acc;
    } else if (tool.m_has_acc && tool.m_shell_acc.valid()) {
        if (!vkstrict::promote_box_shell_to_analytic(tool.m_shell_acc, tool_prom, err))
            return err_msg(group.m_solid_model_messages, "curved Boolean tool: " + err);
        pb = &tool_prom;
    } else {
        return err_msg(group.m_solid_model_messages, "unsupported tool solid for Stage V5d curved Boolean");
    }

    vkstrict::StrictAnalyticSolid res;
    if (!vkstrict::analytic_boolean_op(*pa, *pb, op_to_vkab(group.m_operation), res, err))
        return err_msg(group.m_solid_model_messages, err);
    vkstrict::StrictAnalyticSolid cp = res;
    return make_finished_analytic_model(doc, group, std::move(cp), std::move(res), t0, calls0);
}

} // namespace v5d_detail
} // namespace dune3d
