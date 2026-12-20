/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V1b Strict Verified-Only Dune 3D SolidModel Backend (`-DBREP_STRICT_VERIFIED_ONLY`):
 * Drives ALL supported polyhedral CAD operations exclusively through LeanQbe's
 * 10 kernel-verified SysV x86-64 machine-code objects (ZERO OCCT, ZERO unverified B-Rep).
 */
#include "solid_model_vkernel_strict.hpp"

#include "canvas/color_palette.hpp"
#include "document/document.hpp"
#include "document/entity/entity.hpp"
#include "document/entity/entity_step.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group.hpp"
#include "document/group/group_chamfer.hpp"
#include "document/group/group_circular_sweep.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_fillet.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_loft.hpp"
#include "document/group/group_mirror_hv.hpp"
#include "document/group/group_pipe.hpp"
#include "document/group/group_polar_array.hpp"
#include "document/group/group_replicate.hpp"
#include "document/group/group_revolve.hpp"
#include "document/group/group_sketch.hpp"
#include "document/group/group_solid_model_operation.hpp"
#include "import_step/import.hpp"
#include "import_step/shapes.hpp"
#include "logger/logger.hpp"
#include "preferences/preferences.hpp"
#include "util/fs_util.hpp"
#include "util/paths.hpp"
#include "util/step_exporter.hpp"

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <cctype>
#include <chrono>
#include <cmath>
#include <fstream>
#include <locale>
#include <sstream>
#include <stdexcept>

namespace dune3d {
namespace {

using vkstrict::StrictShell;
inline std::shared_ptr<const SolidModel> err_msg(std::list<GroupStatusMessage> &m, const std::string &e) {
    m.emplace_back(GroupStatusMessage::Status::ERR, e); return nullptr;
}
inline uint64_t op_to_bsp3d(IGroupSolidModel::Operation op) {
    return (op == IGroupSolidModel::Operation::INTERSECTION) ? BREP_BSP3D_OP_INTER
         : (op == IGroupSolidModel::Operation::DIFFERENCE)   ? BREP_BSP3D_OP_DIFF : BREP_BSP3D_OP_UNION;
}
inline uint64_t uuid_tag64(const UUID &uu) {
    const auto *p = uu.get_bytes(); uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < UUID::size; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h ? h : 1ULL;
}

struct PolyLoop2D { std::vector<glm::dvec2> pts; std::vector<uint64_t> ents; int depth = 0, parent = -1; };

bool pt_in_poly2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts) {
    bool in = false;
    for (size_t i = 0, j = pts.size() - 1; i < pts.size(); j = i++)
        if (((pts[i].y > p.y) != (pts[j].y > p.y)) && (p.x < (pts[j].x - pts[i].x) * (p.y - pts[i].y) / (pts[j].y - pts[i].y) + pts[i].x)) in = !in;
    return in;
}

template <typename MapFn>
bool extract_poly_loops(const paths::Paths &paths, MapFn &&map_pt, std::vector<PolyLoop2D> &out, std::string &err) {
    out.clear();
    for (const auto &path : paths.paths) {
        if (path.size() < 3) {
            for (const auto &[n, e] : path)
                if (e.entity.of_type(Entity::Type::CIRCLE_2D, Entity::Type::ARC_2D, Entity::Type::BEZIER_2D))
                    return vkstrict::fail(err, "Stage V1b strict polyhedral mode does not yet support curved circle/arc/bezier contours (planned Stage V3/V4)");
            continue;
        }
        PolyLoop2D lp;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (!edge.entity.of_type(Entity::Type::LINE_2D))
                return vkstrict::fail(err, "Stage V1b strict polyhedral mode supports LINE_2D contours only (planned Stage V3/V4)");
            glm::dvec2 p = map_pt(paths::Paths::get_pt(edge.entity, node.get_pt_for_edge(edge), edge.transform_fn));
            if (lp.pts.empty() || glm::length(p - lp.pts.back()) > 1e-7) { lp.pts.push_back(p); lp.ents.push_back(uuid_tag64(edge.entity.m_uuid)); }
        }
        if (lp.pts.size() >= 2 && glm::length(lp.pts.front() - lp.pts.back()) <= 1e-7) { lp.pts.pop_back(); lp.ents.pop_back(); }
        if (lp.pts.size() < 3) continue;
        double area = 0.0;
        for (size_t i = 0; i < lp.pts.size(); i++) area += lp.pts[i].x * lp.pts[(i + 1) % lp.pts.size()].y - lp.pts[(i + 1) % lp.pts.size()].x * lp.pts[i].y;
        if (!std::isfinite(area) || std::abs(area) < 1e-9) return vkstrict::fail(err, "degenerate zero-area polygon");
        if (area < 0.0) {
            const size_t n = lp.pts.size(); std::vector<glm::dvec2> rp(n); std::vector<uint64_t> re(n);
            for (size_t k = 0; k < n; k++) { rp[k] = lp.pts[n - 1 - k]; re[k] = lp.ents[(n - 2 - k + n) % n]; }
            lp.pts = std::move(rp); lp.ents = std::move(re);
        }
        if (!vkstrict::validate_loop_dcel2d(lp.pts.size())) return vkstrict::fail(err, "verified NativeBRepDcel2D rejected 2D sketch loop");
        out.push_back(std::move(lp));
    }
    if (out.empty()) return vkstrict::fail(err, "no valid closed polygon loops");
    for (size_t i = 0; i < out.size(); i++)
        for (size_t j = 0; j < out.size(); j++) if (i != j && pt_in_poly2d(out[i].pts.front(), out[j].pts)) out[i].depth++;
    for (size_t i = 0; i < out.size(); i++)
        for (size_t j = 0; out[i].depth > 0 && j < out.size(); j++)
            if (i != j && out[j].depth == out[i].depth - 1 && pt_in_poly2d(out[i].pts.front(), out[j].pts)) { out[i].parent = (int)j; break; }
    return true;
}

void pack_island_prof_loops(const std::vector<PolyLoop2D> &loops, size_t outer_idx, int64_t sd, bool clamp_x_nonneg,
                            std::vector<BrepProfLoop> &plps, std::vector<BrepProfSeg> &psegs) {
    auto add_lp = [&](const PolyLoop2D &lp, bool hole, uint64_t lid) {
        uint64_t st = psegs.size(); size_t n = lp.pts.size();
        for (size_t k = 0; k < n; k++) {
            size_t a = hole ? (n - 1 - k) : k, b = hole ? ((n - 2 - k + n) % n) : ((k + 1) % n);
            int64_t x0 = (int64_t)std::llround(lp.pts[a].x * sd), x1 = (int64_t)std::llround(lp.pts[b].x * sd);
            if (clamp_x_nonneg) { x0 = std::max<int64_t>(0, x0); x1 = std::max<int64_t>(0, x1); }
            psegs.push_back({BREP_PPROD_SEG_LINE, x0, (int64_t)std::llround(lp.pts[a].y * sd), x1, (int64_t)std::llround(lp.pts[b].y * sd), 0, 0, lp.ents[a]});
        }
        plps.push_back({st, n, hole ? 1ULL : 0ULL, lid});
    };
    add_lp(loops[outer_idx], false, outer_idx);
    for (size_t h = 0; h < loops.size(); h++)
        if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)outer_idx) add_lp(loops[h], true, h);
}

bool build_frame_xform_mat(const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
                           const glm::dvec3 &origin, int64_t sd, BrepXformMat3 &mat, bool &is_id, std::string &err) {
    is_id = false; glm::dvec3 cols[3] = {wu, wv, wn}; int perm[3][3] = {}; bool is_perm = true;
    for (int c = 0; c < 3; c++) {
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            if (std::abs(cols[c][r]) < 1e-10) perm[r][c] = 0;
            else if (std::abs(std::abs(cols[c][r]) - 1.0) < 1e-10) { perm[r][c] = (cols[c][r] > 0.0) ? 1 : -1; nz++; }
            else { is_perm = false; break; }
        }
        if (nz != 1) is_perm = false;
    }
    int64_t ox = (int64_t)std::llround(origin.x * sd), oy = (int64_t)std::llround(origin.y * sd), oz = (int64_t)std::llround(origin.z * sd);
    if (is_perm) {
        int det = perm[0][0] * (perm[1][1] * perm[2][2] - perm[1][2] * perm[2][1])
                - perm[0][1] * (perm[1][0] * perm[2][2] - perm[1][2] * perm[2][0])
                + perm[0][2] * (perm[1][0] * perm[2][1] - perm[1][1] * perm[2][0]);
        if (det == 1) {
            mat = {{perm[0][0], perm[0][1], perm[0][2], perm[1][0], perm[1][1], perm[1][2], perm[2][0], perm[2][1], perm[2][2]}, 1, ox, oy, oz, 1, 0, 0};
            is_id = (perm[0][0] == 1 && perm[1][1] == 1 && perm[2][2] == 1 && !ox && !oy && !oz);
            return true;
        }
    }
    glm::dmat3 dm(wu, wv, wn); if (glm::determinant(dm) < 0.0) return vkstrict::fail(err, "left-handed workplane");
    glm::dquat q = glm::normalize(glm::quat_cast(dm)); vkstrict::count_x64();
    if (leanqbe_brep_xform_make_cayley_quat((int64_t)std::llround(q.w * 32.0), (int64_t)std::llround(q.x * 32.0),
                                            (int64_t)std::llround(q.y * 32.0), (int64_t)std::llround(q.z * 32.0), &mat) != BREP_OK)
        return vkstrict::fail(err, "XformProd make_cayley_quat failed");
    mat.tx = ox * mat.s; mat.ty = oy * mat.s; mat.tz = oz * mat.s; int64_t ds = 0; vkstrict::count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1) ? true : vkstrict::fail(err, "frame ortho check failed");
}

bool build_polar_rot_mat(const glm::dvec3 &ax, const glm::dvec3 &ctr, double deg_in, int64_t sd, BrepXformMat3 &mat, std::string &err) {
    double deg = std::fmod(deg_in, 360.0); if (deg > 180.0) deg -= 360.0; if (deg <= -180.0) deg += 360.0;
    int64_t cx = (int64_t)std::llround(ctr.x * sd), cy = (int64_t)std::llround(ctr.y * sd), cz = (int64_t)std::llround(ctr.z * sd);
    if (std::abs(ax.x) < 1e-9 && std::abs(ax.y) < 1e-9 && std::abs(std::abs(ax.z) - 1.0) < 1e-9) {
        double eff = (ax.z > 0.0) ? deg : -deg;
        if (std::abs(std::abs(eff) - 180.0) > 1e-5) {
            double t = std::tan(eff * M_PI / 360.0), be = 1e30; int64_t bp = 0, bq = 1;
            for (int64_t q = 1; q <= 32; q++) {
                int64_t p = (int64_t)std::llround(t * q); if (std::abs(p) > BREP_XFORM_CAYLEY_BOUND) continue;
                double e = std::abs(t - (double)p / q); if (e < be) { be = e; bp = p; bq = q; } if (e < 1e-9) break;
            }
            vkstrict::count_x64();
            if (leanqbe_brep_xform_make_cayley_rot_z(bp, bq, cx, cy, cz, &mat) == BREP_OK) return true;
        }
    }
    double half = deg * M_PI / 360.0, qw = std::cos(half), sw = std::sin(half);
    double qx = ax.x * sw, qy = ax.y * sw, qz = ax.z * sw; int64_t iw = 0, ix = 0, iy = 0, iz = 0; bool ok = false;
    for (double sc : {1.0, 1.4142135623730951, 2.0, 16.0, 32.0}) {
        double rw = std::round(qw * sc), rx = std::round(qx * sc), ry = std::round(qy * sc), rz = std::round(qz * sc);
        if ((sc <= 2.1 && std::abs(qw * sc - rw) + std::abs(qx * sc - rx) + std::abs(qy * sc - ry) + std::abs(qz * sc - rz) < 1e-6) || sc >= 16.0) {
            iw = (int64_t)rw; ix = (int64_t)rx; iy = (int64_t)ry; iz = (int64_t)rz;
            if ((iw | ix | iy | iz) != 0) { ok = true; break; }
        }
    }
    vkstrict::count_x64();
    if (!ok || leanqbe_brep_xform_make_cayley_quat(iw, ix, iy, iz, &mat) != BREP_OK) return vkstrict::fail(err, "make_cayley_quat failed");
    mat.tx = mat.s * cx - (mat.m[0] * cx + mat.m[1] * cy + mat.m[2] * cz);
    mat.ty = mat.s * cy - (mat.m[3] * cx + mat.m[4] * cy + mat.m[5] * cz);
    mat.tz = mat.s * cz - (mat.m[6] * cx + mat.m[7] * cy + mat.m[8] * cz);
    int64_t ds = 0; vkstrict::count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1) ? true : vkstrict::fail(err, "polar ortho check failed");
}

std::shared_ptr<SolidModelStrictVerified> make_finished_model(
        const Document &doc, const Group &group, StrictShell &&feat, StrictShell &&acc,
        std::chrono::steady_clock::time_point t0, uint64_t calls0) {
    auto mod = std::make_shared<SolidModelStrictVerified>();
    mod->m_shell = std::move(feat); mod->m_shell_acc = std::move(acc);
    mod->m_has_shell = mod->m_has_acc = mod->m_stats.wf_ok = mod->m_stats.dcel2d_ok = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    mod->finish(doc, group, calls0);
    return mod;
}

std::shared_ptr<SolidModelStrictVerified> finalize_strict_model(
        const Document &doc, const Group &group, IGroupSolidModel::Operation op, StrictShell &&feat,
        std::chrono::steady_clock::time_point t0, uint64_t calls0, std::string &err) {
    if (!vkstrict::check_shell_wf(feat)) { err = "feature failed check_shell_wf"; return nullptr; }
    StrictShell acc;
    if (const SolidModel *last = SolidModel::get_last_solid_model(doc, group)) {
        const auto *lsv = dynamic_cast<const SolidModelStrictVerified *>(last);
        if (!lsv || !lsv->has_valid_solid()) { err = "predecessor solid invalid"; return nullptr; }
        if (!vkstrict::boolean_op(lsv->m_shell_acc, feat, op_to_bsp3d(op), acc, err)) return nullptr;
    } else acc = feat;
    return make_finished_model(doc, group, std::move(feat), std::move(acc), t0, calls0);
}

bool extract_replicate_source(const Document &doc, GroupReplicate &group, StrictShell &out, std::string &err) {
    if (group.m_sources != GroupReplicate::Sources::RANGE) {
        const auto *sg = dynamic_cast<const IGroupSolidModel *>(&doc.get_group(group.m_source_group));
        if (!sg) return vkstrict::fail(err, "no source solid model group");
        if (group.m_sources == GroupReplicate::Sources::SINGLE) group.m_operation = sg->get_operation();
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(sg->get_solid_model());
        if (!sv || !sv->has_valid_solid()) return vkstrict::fail(err, "source solid is empty");
        out = (group.m_sources == GroupReplicate::Sources::SINGLE && sv->m_has_shell && sv->m_shell.valid()) ? sv->m_shell : sv->m_shell_acc;
        return true;
    }
    bool has = false; StrictShell acc;
    for (const auto *sg : group.get_source_groups_sorted(doc)) {
        const auto *sgs = dynamic_cast<const IGroupSolidModel *>(sg);
        const auto *sv = sgs ? dynamic_cast<const SolidModelStrictVerified *>(sgs->get_solid_model()) : nullptr;
        if (!sv || !sv->m_has_shell || !sv->m_shell.valid()) continue;
        if (!has) { acc = sv->m_shell; has = true; }
        else { StrictShell nxt; if (!vkstrict::boolean_op(acc, sv->m_shell, op_to_bsp3d(sgs->get_operation()), nxt, err)) return false; acc = std::move(nxt); }
    }
    if (!has) return vkstrict::fail(err, "empty replicate range source");
    out = std::move(acc); return true;
}

std::string renumber_step_refs(const std::string &rhs, uint32_t offset) {
    std::string out; out.reserve(rhs.size() + 32); bool in_str = false;
    for (size_t i = 0; i < rhs.size();) {
        if (rhs[i] == '\'') { in_str = !in_str; out.push_back(rhs[i++]); continue; }
        if (!in_str && rhs[i] == '#' && i + 1 < rhs.size() && std::isdigit((unsigned char)rhs[i + 1])) {
            size_t j = i + 1; uint32_t id = 0;
            while (j < rhs.size() && std::isdigit((unsigned char)rhs[j])) id = id * 10u + (uint32_t)(rhs[j++] - '0');
            out.push_back('#'); out += std::to_string(id + offset); i = j; continue;
        }
        out.push_back(rhs[i++]);
    }
    return out;
}

} // namespace

void SolidModelStrictVerified::build_display_mesh_and_edges() {
    m_faces.clear(); m_edges.clear(); m_edge_faces.clear();
    const StrictShell &sh = m_shell_acc; if (!sh.valid()) return;
    const face::Color fc(m_color.r, m_color.g, m_color.b); uint32_t total_tris = 0;
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2}, kV[6] = {1, 0, 0, 2, 2, 1};

    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        const VkPolySurf &sf = sh.surfs[sh.faces[f].surf_id];
        int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2; if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
        double nl = std::sqrt((double)pa * pa + (double)pb * pb + (double)pc * pc);
        float nx = nl > 1e-12 ? (float)(pa / nl) : 0.f, ny = nl > 1e-12 ? (float)(pb / nl) : 0.f, nz = nl > 1e-12 ? (float)(pc / nl) : 1.f;
        uint64_t proj = vkstrict::dominant_proj_for_normal(pa, pb, pc);

        std::vector<uint64_t> vids; std::vector<VkPolyLoop2> lps2; bool exact = true;
        for (uint64_t lk = 0; lk < sh.faces[f].n_loops; lk++) {
            const VkPolyLoop &lp = sh.loops[sh.faces[f].first_loop + lk]; lps2.push_back({vids.size(), lp.n_hes});
            for (uint64_t hk = 0, cur = lp.first_he; hk < lp.n_hes; hk++, cur = sh.hes[cur].next) {
                const VkPolyVert &vt = sh.verts[sh.hes[cur].v0];
                if (vt.w != 1LL || vkstrict::uabs_i64(vt.x) > VKPOLY_COORD_BOUND || vkstrict::uabs_i64(vt.y) > VKPOLY_COORD_BOUND || vkstrict::uabs_i64(vt.z) > VKPOLY_COORD_BOUND) exact = false;
                vids.push_back(sh.hes[cur].v0);
            }
        }
        std::vector<VkPolyPt2> pts2(vids.size());
        if (exact) {
            for (size_t i = 0; i < vids.size(); i++) vkstrict::proj_uv_i64(sh.verts[vids[i]], proj, pts2[i].u, pts2[i].v);
        } else {
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            std::vector<std::pair<double, double>> uv(vids.size());
            for (size_t i = 0; i < vids.size(); i++) {
                double c[3]; vkstrict::vert_to_double(sh, vids[i], c[0], c[1], c[2]);
                double u = c[kU[proj]], v = c[kV[proj]]; uv[i] = {u, v};
                umin = std::min(umin, u); umax = std::max(umax, u); vmin = std::min(vmin, v); vmax = std::max(vmax, v);
            }
            double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9}), uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
            for (size_t i = 0; i < vids.size(); i++)
                pts2[i] = {(int64_t)std::llround((uv[i].first - uc) * sc), (int64_t)std::llround((uv[i].second - vc) * sc)};
        }
        std::vector<VkPolyTri2> tris; int64_t a2 = 0;
        if (!vkstrict::earclip_face_2d(pts2, lps2, tris, a2) && lps2.size() == 1 && vids.size() >= 3)
            for (size_t k = 1; k + 1 < vids.size(); k++) tris.push_back({0ULL, k, k + 1});

        face::Face df; df.color = fc;
        for (const auto &t : tris) {
            double p0[3], p1[3], p2[3];
            vkstrict::vert_to_double(sh, vids[(size_t)t.i0], p0[0], p0[1], p0[2]);
            vkstrict::vert_to_double(sh, vids[(size_t)t.i1], p1[0], p1[1], p1[2]);
            vkstrict::vert_to_double(sh, vids[(size_t)t.i2], p2[0], p2[1], p2[2]);
            size_t b = df.vertices.size();
            df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
            df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
            df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
            for (int k = 0; k < 3; k++) df.normals.emplace_back(nx, ny, nz);
            df.triangle_indices.emplace_back(b, b + 1, b + 2); total_tris++;
        }
        m_faces.push_back(std::move(df));
    }
    unsigned int eid = 0;
    for (uint64_t h = 0; h < sh.hdr.n_hes; h++) {
        uint64_t tw = sh.hes[h].twin;
        if (h < tw) {
            double p0[3], p1[3];
            vkstrict::vert_to_double(sh, sh.hes[h].v0, p0[0], p0[1], p0[2]);
            vkstrict::vert_to_double(sh, sh.hes[h].v1, p1[0], p1[1], p1[2]);
            m_edges.emplace(eid, std::vector<glm::dvec3>{{p0[0], p0[1], p0[2]}, {p1[0], p1[1], p1[2]}});
            m_edge_faces.emplace(eid, std::make_pair(sh.loops[sh.hes[h].loop_id].face_id, sh.loops[sh.hes[tw].loop_id].face_id));
            eid++;
        }
    }
    m_stats.volume = vkstrict::shell_signed_volume(sh);
    m_stats.n_faces = (uint32_t)sh.hdr.n_faces; m_stats.n_shells = (uint32_t)sh.hdr.n_shells;
    m_stats.n_tris = total_tris; m_stats.n_edges = eid; m_stats.scale_den = sh.hdr.scale_den;
}

void SolidModelStrictVerified::finish(const Document &doc, const Group &group, uint64_t calls_before) {
    auto body = group.find_body(doc).body;
    m_color = body.m_color ? *body.m_color : Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    build_display_mesh_and_edges();
    m_stats.verified_x64_calls = vkstrict::total_x64_calls() - calls_before;
    std::ostringstream oss; oss.imbue(std::locale::classic());
    oss << "STRICT-VERIFIED-ONLY (0-OCCT · 0-UNVERIFIED-BREP · " << m_stats.verified_x64_calls << " x64)";
    m_status_string = oss.str();
    Logger::log_info(group.m_name + ": " + m_status_string, Logger::Domain::DOCUMENT);
}

void SolidModelStrictVerified::export_stl(const std::filesystem::path &path) const {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    if (!out) throw std::runtime_error("export_stl: cannot open output STL");
    char hdr[80] = "SolidModelStrictVerified - 100% Verified-Only B-Rep Kernel (Dune3D)";
    out.write(hdr, 80); uint32_t total = 0; for (const auto &f : m_faces) total += (uint32_t)f.triangle_indices.size();
    out.write(reinterpret_cast<const char *>(&total), 4); uint16_t attr = 0;
    for (const auto &f : m_faces)
        for (const auto &[i0, i1, i2] : f.triangle_indices) {
            float rec[12] = {f.normals[i0].x, f.normals[i0].y, f.normals[i0].z, f.vertices[i0].x, f.vertices[i0].y, f.vertices[i0].z,
                             f.vertices[i1].x, f.vertices[i1].y, f.vertices[i1].z, f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z};
            out.write(reinterpret_cast<const char *>(rec), 48); out.write(reinterpret_cast<const char *>(&attr), 2);
        }
    if (!out.good()) throw std::runtime_error("export_stl: write error");
}

void SolidModelStrictVerified::export_step(const std::filesystem::path &path) const {
    std::string err;
    if (!has_valid_solid() || !vkstrict::export_step_file(m_shell_acc, path, BREP_STEP_FLAG_AP214, err))
        throw std::runtime_error("SolidModelStrictVerified::export_step: " + err);
}
void SolidModelStrictVerified::export_step_ap242(const std::filesystem::path &path) const {
    std::string err;
    if (!has_valid_solid() || !vkstrict::export_step_file(m_shell_acc, path, BREP_STEP_FLAG_AP242, err))
        throw std::runtime_error("SolidModelStrictVerified::export_step_ap242: " + err);
}
void SolidModelStrictVerified::add_to_step_exporter(STEPExporter &exporter, const char *name) const {
    if (has_valid_solid()) exporter.add_model(name, *this, m_color);
}

bool SolidModelStrictVerified::preview_sketch_faces(const Document &doc, const GroupSketch &group,
                                                    face::Faces &out_faces, uint64_t &out_loops_checked, std::string &err) {
    out_faces.clear(); out_loops_checked = 0;
    if (!group.m_active_wrkpl) return false;
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    auto paths = paths::Paths::from_document(doc, group.m_active_wrkpl, group.m_uuid);
    std::vector<PolyLoop2D> loops;
    if (paths.paths.empty() || !extract_poly_loops(paths, [](const glm::dvec2 &p) { return p; }, loops, err)) return false;
    out_loops_checked = loops.size(); std::vector<double> vals;
    for (const auto &lp : loops) for (const auto &p : lp.pts) { vals.push_back(p.x); vals.push_back(p.y); }
    int64_t sd = vkstrict::choose_scale_den(vals, err); if (!sd) return false;
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0) continue;
        std::vector<VkPolyPt2> pts2; std::vector<VkPolyLoop2> lps2; std::vector<glm::dvec2> raw;
        auto push_lp = [&](const PolyLoop2D &lp, bool rev) {
            lps2.push_back({pts2.size(), lp.pts.size()});
            for (size_t k = 0; k < lp.pts.size(); k++) {
                const auto &p = lp.pts[rev ? (lp.pts.size() - 1 - k) : k];
                pts2.push_back({(int64_t)std::llround(p.x * sd), (int64_t)std::llround(p.y * sd)}); raw.push_back(p);
            }
        };
        push_lp(loops[i], false);
        for (size_t h = 0; h < loops.size(); h++) if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)i) push_lp(loops[h], true);
        std::vector<VkPolyTri2> tris; int64_t a2 = 0;
        if (!vkstrict::earclip_face_2d(pts2, lps2, tris, a2)) return false;
        face::Face df; df.color = face::Color(0.55, 0.72, 0.85);
        for (const auto &t : tris) {
            glm::dvec3 q0 = wrkpl.transform(raw[(size_t)t.i0]), q1 = wrkpl.transform(raw[(size_t)t.i1]), q2 = wrkpl.transform(raw[(size_t)t.i2]);
            size_t b = df.vertices.size();
            df.vertices.emplace_back((float)q0.x, (float)q0.y, (float)q0.z); df.vertices.emplace_back((float)q1.x, (float)q1.y, (float)q1.z); df.vertices.emplace_back((float)q2.x, (float)q2.y, (float)q2.z);
            for (int k = 0; k < 3; k++) df.normals.emplace_back((float)wn.x, (float)wn.y, (float)wn.z);
            df.triangle_indices.emplace_back(b, b + 1, b + 2);
        }
        out_faces.push_back(std::move(df));
    }
    return !out_faces.empty();
}

/* ============================================================================
 * All 12 Strict Verified-Only `SolidModel::create(...)` Dispatchers
 * ============================================================================ */

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupExtrude &group) {
    group.m_sweep_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    glm::dvec3 offset{0, 0, 0}, dvec = group.m_dvec;
    if (group.m_mode == GroupExtrude::Mode::OFFSET_SYMMETRIC) { offset = -group.m_dvec; dvec = group.m_dvec * 2.0; }
    else if (group.m_mode == GroupExtrude::Mode::OFFSET) { offset = group.m_dvec * group.m_offset_mul; dvec = group.m_dvec * (1.0 - group.m_offset_mul); }
    if (!std::isfinite(dvec.x) || !std::isfinite(dvec.y) || !std::isfinite(dvec.z) || glm::length(dvec) < 1e-6)
        return err_msg(group.m_sweep_messages, "degenerate extrusion vector");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (std::abs(glm::dot(glm::normalize(dvec), wn)) < 1.0 - 1e-6) return err_msg(group.m_sweep_messages, "oblique extrusion unsupported in Stage V1b");
    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) return err_msg(group.m_sweep_messages, "no closed sketch paths");
    const double off_u = glm::dot(offset, wu), off_v = glm::dot(offset, wv), off_z = glm::dot(offset, wn), dz = glm::dot(dvec, wn);
    const double z0_d = std::min(off_z, off_z + dz), z1_d = std::max(off_z, off_z + dz);
    if (z1_d - z0_d < 1e-6) return err_msg(group.m_sweep_messages, "degenerate axial span");

    std::string err; std::vector<PolyLoop2D> loops;
    if (!extract_poly_loops(paths, [&](const glm::dvec2 &p) { return p + glm::dvec2(off_u, off_v); }, loops, err))
        return err_msg(group.m_sweep_messages, err);
    std::vector<double> vals = {z0_d, z1_d, wrkpl.m_origin.x, wrkpl.m_origin.y, wrkpl.m_origin.z};
    for (const auto &lp : loops) for (const auto &p : lp.pts) { vals.push_back(p.x); vals.push_back(p.y); }
    int64_t sd = vkstrict::choose_scale_den(vals, err); if (!sd) return err_msg(group.m_sweep_messages, err);
    BrepXformMat3 fmat{}; bool frame_id = false;
    if (!build_frame_xform_mat(wu, wv, wn, wrkpl.m_origin, sd, fmat, frame_id, err)) return err_msg(group.m_sweep_messages, err);

    StrictShell feat; bool has_feat = false;
    const int64_t z0 = (int64_t)std::llround(z0_d * sd), z1 = (int64_t)std::llround(z1_d * sd);
    const uint64_t bot_tag = uuid_tag64(group.m_uuid) ^ 0xB070ULL, top_tag = uuid_tag64(group.m_uuid) ^ 0x7090ULL;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0) continue;
        std::vector<BrepProfLoop> plps; std::vector<BrepProfSeg> psegs;
        pack_island_prof_loops(loops, i, sd, false, plps, psegs);
        StrictShell loc, wld;
        if (!vkstrict::produce_extrude(plps, psegs, z0, z1, sd, bot_tag, top_tag, loc, err)) return err_msg(group.m_sweep_messages, err);
        if (frame_id) wld = std::move(loc);
        else if (!vkstrict::apply_xform_mat(loc, fmat, wld, err)) return err_msg(group.m_sweep_messages, err);
        if (!has_feat) { feat = std::move(wld); has_feat = true; }
        else { StrictShell nxt; if (!vkstrict::boolean_op(feat, wld, BREP_BSP3D_OP_UNION, nxt, err)) return err_msg(group.m_sweep_messages, err); feat = std::move(nxt); }
    }
    if (!has_feat) return err_msg(group.m_sweep_messages, "empty extrude feature");
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_sweep_messages, err);
}

static std::shared_ptr<const SolidModel> create_circular_sweep_strict(
        const Document &doc, GroupCircularSweep &group, double start_deg, double sweep_deg, bool full_360) {
    group.m_sweep_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    if (!full_360 && std::abs(sweep_deg) < 1e-6) return err_msg(group.m_sweep_messages, "zero revolve angle");
    if (!full_360 && std::abs(sweep_deg) >= 360.0 - 1e-5) { full_360 = true; sweep_deg = 360.0; }
    const glm::dvec3 axis_origin = doc.get_point(group.m_origin); auto odir = group.get_direction(doc);
    if (!odir || glm::length(*odir) < 1e-9) return err_msg(group.m_sweep_messages, "no revolve axis");
    glm::dvec3 axis_dir = glm::normalize(*odir);
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl); const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (std::abs(glm::dot(axis_dir, wn)) > 1e-6 || std::abs(glm::dot(axis_origin - wrkpl.m_origin, wn)) > 1e-5)
        return err_msg(group.m_sweep_messages, "revolve axis not in sketch workplane");
    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) return err_msg(group.m_sweep_messages, "empty revolve sketch");
    if (!full_360 && sweep_deg < 0.0) { axis_dir = -axis_dir; sweep_deg = -sweep_deg; start_deg = -start_deg; }
    glm::dvec3 r_dir = glm::normalize(glm::cross(wn, axis_dir)), t_dir = glm::normalize(glm::cross(axis_dir, r_dir));
    auto proj_rz = [&](const glm::dvec2 &p2) { glm::dvec3 p3 = wrkpl.transform(p2) - axis_origin; return glm::dvec2{glm::dot(p3, r_dir), glm::dot(p3, axis_dir)}; };
    std::string err; std::vector<PolyLoop2D> loops;
    if (!extract_poly_loops(paths, proj_rz, loops, err)) return err_msg(group.m_sweep_messages, err);
    double rmin = 1e30, rmax = -1e30;
    for (const auto &lp : loops) for (const auto &p : lp.pts) { rmin = std::min(rmin, p.x); rmax = std::max(rmax, p.x); }
    if (rmax <= 1e-6 && rmin < -1e-6) { r_dir = -r_dir; t_dir = -t_dir; if (!extract_poly_loops(paths, proj_rz, loops, err)) return err_msg(group.m_sweep_messages, err); }
    else if (rmin < -1e-5 && rmax > 1e-5) return err_msg(group.m_sweep_messages, "revolve profile crosses axis");
    if (!full_360 && std::abs(start_deg) > 1e-7) {
        double rad = glm::radians(start_deg), c = std::cos(rad), s = std::sin(rad);
        glm::dvec3 rr = glm::normalize(c * r_dir + s * t_dir), tr = glm::normalize(-s * r_dir + c * t_dir); r_dir = rr; t_dir = tr;
    }
    std::vector<double> vals = {axis_origin.x, axis_origin.y, axis_origin.z};
    for (const auto &lp : loops) for (const auto &p : lp.pts) { vals.push_back(std::max(0.0, p.x)); vals.push_back(p.y); }
    int64_t sd = vkstrict::choose_scale_den(vals, err); if (!sd) return err_msg(group.m_sweep_messages, err);
    BrepProfRevolveParams rpar{full_360 ? 1ULL : 0ULL, 0ULL, 0LL, 1LL, uuid_tag64(group.m_uuid) ^ 0xCA90ULL, uuid_tag64(group.m_uuid) ^ 0xCA91ULL, 0ULL, 0ULL};
    if (!full_360) {
        rpar.q_quads = std::min<uint64_t>(3ULL, (uint64_t)std::floor((sweep_deg + 1e-7) / 90.0));
        double rem = sweep_deg - 90.0 * (double)rpar.q_quads;
        if (rem > 1e-5) {
            double t = std::tan(rem * M_PI / 360.0), be = 1e30;
            for (int64_t q = 2; q <= 16; q++) {
                int64_t p = std::clamp((int64_t)std::llround(t * q), (int64_t)1, q - 1);
                if (std::abs(t - (double)p / q) < be) { be = std::abs(t - (double)p / q); rpar.t_num = p; rpar.t_den = q; }
            }
        }
    }
    BrepXformMat3 fmat{}; bool frame_id = false;
    if (!build_frame_xform_mat(r_dir, t_dir, axis_dir, axis_origin, sd, fmat, frame_id, err)) return err_msg(group.m_sweep_messages, err);
    StrictShell feat; bool has_feat = false;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0) continue;
        std::vector<BrepProfLoop> plps; std::vector<BrepProfSeg> psegs;
        pack_island_prof_loops(loops, i, sd, true, plps, psegs);
        StrictShell loc, wld;
        if (!vkstrict::produce_revolve_planar(plps, psegs, rpar, sd, loc, err)) return err_msg(group.m_sweep_messages, err);
        if (frame_id) wld = std::move(loc);
        else {
            int64_t eff_sd = vkstrict::compute_w1_scale_den(loc); BrepXformMat3 fm = fmat;
            if (eff_sd > sd) { int64_t m = eff_sd / sd; fm.tx *= m; fm.ty *= m; fm.tz *= m; }
            if (!vkstrict::apply_xform_mat(loc, fm, wld, err)) return err_msg(group.m_sweep_messages, err);
        }
        if (!has_feat) { feat = std::move(wld); has_feat = true; }
        else { StrictShell nxt; if (!vkstrict::boolean_op(feat, wld, BREP_BSP3D_OP_UNION, nxt, err)) return err_msg(group.m_sweep_messages, err); feat = std::move(nxt); }
    }
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_sweep_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLathe &group) {
    return create_circular_sweep_strict(doc, group, 0.0, 360.0, true);
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupRevolve &group) {
    double s = 0.0, sw = group.m_angle;
    if (group.m_mode == GroupRevolve::Mode::OFFSET || group.m_mode == GroupRevolve::Mode::OFFSET_SYMMETRIC)
        { s = group.m_angle * group.get_side_mul(GroupRevolve::Side::BOTTOM); sw = group.m_angle - s; }
    return create_circular_sweep_strict(doc, group, s, sw, false);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLinearArray &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, feat;
    if (!group.m_count || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, group.m_count ? err : "zero linear array count");
    const glm::dvec3 off0 = group.get_shift3(doc, 0), step = group.m_count > 1u ? (group.get_shift3(doc, 1) - off0) : glm::dvec3(0.0);
    int64_t sd = src.hdr.scale_den;
    if (glm::length(off0) > 1e-12) {
        BrepXformMat3 sm{{1, 0, 0, 0, 1, 0, 0, 0, 1}, 1, (int64_t)std::llround(off0.x * sd), (int64_t)std::llround(off0.y * sd), (int64_t)std::llround(off0.z * sd), 1, 0, 0};
        StrictShell sh; if (!vkstrict::apply_xform_mat(src, sm, sh, err)) return err_msg(group.m_array_messages, err);
        src = std::move(sh); sd = src.hdr.scale_den;
    }
    if (!vkstrict::produce_linear_array(src, (int64_t)std::llround(step.x * sd), (int64_t)std::llround(step.y * sd), (int64_t)std::llround(step.z * sd), group.m_count, feat, err))
        return err_msg(group.m_array_messages, err);
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_array_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupPolarArray &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, feat;
    if (!group.m_active_wrkpl || !group.m_count || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, (!group.m_active_wrkpl || !group.m_count) ? "polar array requires workplane and count > 0" : err);
    int64_t eff_sd = vkstrict::compute_w1_scale_den(src);
    if (!eff_sd) return err_msg(group.m_array_messages, "polar source denominator overflow");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector()), ctr = wrkpl.transform(group.m_center);
    std::vector<BrepXformMat3> mats(group.m_count);
    for (unsigned int k = 0; k < group.m_count; k++)
        if (!build_polar_rot_mat(wn, ctr, group.get_angle(k), eff_sd, mats[k], err)) return err_msg(group.m_array_messages, err);
    if (!vkstrict::produce_polar_array(src, mats, feat, err)) return err_msg(group.m_array_messages, err);
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_array_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupMirrorHV &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, mir, feat;
    if (!group.m_active_wrkpl || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, !group.m_active_wrkpl ? "mirror has no workplane" : err);
    int64_t eff_sd = vkstrict::compute_w1_scale_den(src); if (!eff_sd) return err_msg(group.m_array_messages, "mirror denominator overflow");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    glm::dvec3 vn = glm::rotate(wrkpl.m_normal, group.get_n_vector());
    double ma = std::max({std::abs(vn.x), std::abs(vn.y), std::abs(vn.z)}); if (ma < 1e-9) return err_msg(group.m_array_messages, "degenerate mirror normal");
    vn /= ma; int64_t nx = 0, ny = 0, nz = 0;
    for (int64_t m : {1LL, 2LL, 4LL, 8LL, 16LL}) {
        double rx = std::round(vn.x * m), ry = std::round(vn.y * m), rz = std::round(vn.z * m);
        if (std::abs(vn.x * m - rx) + std::abs(vn.y * m - ry) + std::abs(vn.z * m - rz) < 1e-5 || m == 16LL) { nx = (int64_t)rx; ny = (int64_t)ry; nz = (int64_t)rz; break; }
    }
    int64_t d = (int64_t)std::llround(((double)nx * wrkpl.m_origin.x + (double)ny * wrkpl.m_origin.y + (double)nz * wrkpl.m_origin.z) * eff_sd);
    BrepXformMat3 mm{}; vkstrict::count_x64();
    if (leanqbe_brep_xform_make_mirror_plane(nx, ny, nz, d, &mm) != BREP_OK || !vkstrict::apply_xform_mat(src, mm, mir, err))
        return err_msg(group.m_array_messages, err.empty() ? "make_mirror_plane failed" : err);
    if (group.m_include_source) { if (!vkstrict::boolean_op(src, mir, BREP_BSP3D_OP_UNION, feat, err)) return err_msg(group.m_array_messages, err); }
    else feat = std::move(mir);
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_array_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupChamfer &group) {
    group.m_local_operation_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    const auto *last = dynamic_cast<const SolidModelStrictVerified *>(SolidModel::get_last_solid_model(doc, group));
    if (group.m_edges.empty() || group.m_radius <= 1e-6 || !last || !last->has_valid_solid())
        return err_msg(group.m_local_operation_messages, "invalid chamfer inputs or missing predecessor");
    const int64_t sd = last->m_shell_acc.hdr.scale_den; const double r2_d = group.m_radius2.value_or(group.m_radius);
    if (r2_d <= 1e-6) return err_msg(group.m_local_operation_messages, "non-positive chamfer radius2");
    int64_t r1 = std::max<int64_t>(1, (int64_t)std::llround(group.m_radius * sd)), r2 = std::max<int64_t>(1, (int64_t)std::llround(r2_d * sd));
    uint64_t rg = vkstrict::gcd_u64((uint64_t)r1, (uint64_t)r2);
    int64_t s1 = r2 / (int64_t)rg, s2 = r1 / (int64_t)rg, setback = s1 * r1;
    std::vector<vkstrict::ChamferEdgeSpec> specs;
    for (unsigned int eid : group.m_edges) {
        auto it = last->m_edge_faces.find(eid);
        if (it == last->m_edge_faces.end()) return err_msg(group.m_local_operation_messages, "selected edge not found");
        specs.push_back({it->second.first, it->second.second, s1, s2, setback});
    }
    std::string err; StrictShell out_sh;
    if (!vkstrict::produce_chamfer_convex(last->m_shell_acc, specs, out_sh, err)) return err_msg(group.m_local_operation_messages, err);
    StrictShell cp = out_sh;
    return make_finished_model(doc, group, std::move(cp), std::move(out_sh), t0, calls0);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupSolidModelOperation &group) {
    group.m_solid_model_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    auto &gs = doc.get_groups();
    if (!gs.contains(group.m_source_group_argument) || !gs.contains(group.m_source_group_tool))
        return err_msg(group.m_solid_model_messages, "missing argument or tool group");
    const auto *ga = dynamic_cast<const IGroupSolidModel *>(gs.at(group.m_source_group_argument).get());
    const auto *gt = dynamic_cast<const IGroupSolidModel *>(gs.at(group.m_source_group_tool).get());
    const auto *arg = ga ? dynamic_cast<const SolidModelStrictVerified *>(ga->get_solid_model()) : nullptr;
    const auto *tool = gt ? dynamic_cast<const SolidModelStrictVerified *>(gt->get_solid_model()) : nullptr;
    if (!arg || !arg->has_valid_solid() || !tool || !tool->has_valid_solid())
        return err_msg(group.m_solid_model_messages, "argument or tool has no solid");
    std::string err; StrictShell res;
    if (!vkstrict::boolean_op(arg->m_shell_acc, tool->m_shell_acc, op_to_bsp3d(group.m_operation), res, err))
        return err_msg(group.m_solid_model_messages, err);
    StrictShell cp = res;
    return make_finished_model(doc, group, std::move(cp), std::move(res), t0, calls0);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupSketch &group) {
    for (const auto &[uu, en] : doc.m_entities)
        if (en->m_group == group.m_uuid)
            if (const auto *st = dynamic_cast<const EntitySTEP *>(en.get()); st && st->m_include_in_solid_model)
                { Logger::log_warning(group.m_name + ": STEP inclusion unsupported in Stage V1b strict mode", Logger::Domain::IMPORT); break; }
    face::Faces preview; uint64_t n_loops = 0; std::string err;
    (void)SolidModelStrictVerified::preview_sketch_faces(doc, group, preview, n_loops, err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &, GroupFillet &g) {
    g.m_local_operation_messages.clear(); return err_msg(g.m_local_operation_messages, "GroupFillet unsupported in Stage V1b strict verified-only mode (planned Stage V5b)");
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &, GroupPipe &g) {
    g.m_sweep_messages.clear(); return err_msg(g.m_sweep_messages, "GroupPipe unsupported in Stage V1b strict verified-only mode (planned Stage V5b)");
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &, GroupLoft &g) {
    g.m_loft_messages.clear(); return err_msg(g.m_loft_messages, "GroupLoft unsupported in Stage V1b strict verified-only mode (planned Stage V5b)");
}
void SolidModel::export_projections(const std::filesystem::path &, std::vector<const SolidModel *>, const glm::dvec3 &, const glm::dquat &) {
    throw std::runtime_error("SolidModel::export_projections (2D HLR) unsupported in Stage V1b strict verified-only mode");
}

struct STEPExporter::Impl { std::string assy_name; struct Entry { std::string name; const SolidModel *model; Color color; }; std::vector<Entry> entries; };
STEPExporter::STEPExporter(const char *n) : m_impl(std::make_unique<Impl>()) { m_impl->assy_name = (n && n[0]) ? n : "Dune3D_StrictVerified"; }
STEPExporter::~STEPExporter() = default;
void STEPExporter::add_model(const char *n, const SolidModel &m, const Color &c) { if (m.has_valid_solid()) m_impl->entries.push_back({(n && n[0]) ? n : "Body", &m, c}); }

void STEPExporter::write(const std::filesystem::path &path) const {
    if (m_impl->entries.empty()) throw std::runtime_error("STEPExporter::write: no valid solids");
    if (m_impl->entries.size() == 1) { m_impl->entries.front().model->export_step(path); return; }
    std::vector<std::string> body_lines; std::vector<uint32_t> solid_ids; uint32_t id_off = 100u;
    for (const auto &ent : m_impl->entries) {
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(ent.model);
        std::vector<uint8_t> bytes; std::string err;
        if (!sv || !vkstrict::export_step_bytes(sv->m_shell_acc, BREP_STEP_FLAG_AP214, bytes, err)) throw std::runtime_error("STEPExporter::write: " + err);
        std::istringstream in(std::string(bytes.begin(), bytes.end()));
        uint32_t max_id = 0; bool in_data = false; std::string line;
        while (std::getline(in, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line == "DATA;") { in_data = true; continue; }
            if (in_data && line == "ENDSEC;") break;
            if (!in_data || line.empty() || line[0] != '#') continue;
            auto eq = line.find('='); if (eq == std::string::npos) continue;
            uint32_t lid = (uint32_t)std::strtoul(line.c_str() + 1, nullptr, 10); max_id = std::max(max_id, lid);
            std::string rhs = line.substr(eq + 1);
            if (lid <= 17u || rhs.rfind("ADVANCED_BREP_SHAPE_REPRESENTATION(", 0) == 0 || rhs.rfind("SHAPE_DEFINITION_REPRESENTATION(", 0) == 0) continue;
            uint32_t nid = lid + id_off;
            if (rhs.rfind("MANIFOLD_SOLID_BREP(", 0) == 0) solid_ids.push_back(nid);
            body_lines.push_back("#" + std::to_string(nid) + "=" + renumber_step_refs(rhs, id_off));
        }
        id_off += max_id + 32u;
    }
    std::ostringstream oss; oss.imbue(std::locale::classic());
    std::vector<uint8_t> hdr(2048); vkstrict::count_x64();
    uint64_t hlen = leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF) throw std::runtime_error("STEPExporter::write: header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), (std::streamsize)hlen);
    for (const auto &ln : body_lines) oss << ln << "\n";
    uint32_t absr = id_off + 1u, sdr = id_off + 2u;
    oss << "#" << absr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17";
    for (uint32_t sid : solid_ids) oss << ",#" << sid;
    oss << "),#13);\n#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << absr << ");\n";
    uint8_t ftr[64]{}; vkstrict::count_x64();
    oss.write(reinterpret_cast<const char *>(ftr), (std::streamsize)leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL));
    const std::string merged = oss.str(); size_t scap = std::max<size_t>((size_t)sdr + 1024u, 16384u);
    std::vector<BrepStepVSlot> slots(scap); std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
    BrepStepVerifyDesc vd{reinterpret_cast<const uint8_t *>(merged.data()), merged.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
    vkstrict::count_x64();
    if (leanqbe_brep_step_verify_bytes(&vd) != BREP_OK || vd.err_code != 0ULL)
        throw std::runtime_error("STEPExporter::write: StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    std::string err;
    if (!vkstrict::write_bytes_atomic(path, reinterpret_cast<const uint8_t *>(merged.data()), merged.size(), err))
        throw std::runtime_error("STEPExporter::write: " + err);
}

namespace STEPImporter {
Result::~Result() = default;
Result import(const std::filesystem::path &f) { Logger::log_warning("STEP import unsupported in Stage V1b strict mode: " + path_to_string(f), Logger::Domain::IMPORT); return {}; }
std::shared_ptr<const Shapes> import_shapes(const std::filesystem::path &f) { Logger::log_warning("STEP import unsupported in Stage V1b strict mode: " + path_to_string(f), Logger::Domain::IMPORT); return nullptr; }
} // namespace STEPImporter

} // namespace dune3d
