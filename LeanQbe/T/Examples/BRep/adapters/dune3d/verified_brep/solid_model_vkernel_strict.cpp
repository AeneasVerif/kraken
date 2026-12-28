/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V1b/V5c/V5d Strict Verified-Only Dune 3D SolidModel Backend (`-DBREP_STRICT_VERIFIED_ONLY`):
 * Drives ALL supported CAD operations (polyhedral B-Rep, curved analytic extrude/lathe/revolve/Booleans,
 * 2D analytical HLR, analytic box fillets/rounding, cyclotomic Q(cos 2pi/n) polar arrays, and
 * StepExportV3 + StepVerify --strict) exclusively through LeanQbe's 18 kernel-verified SysV x86-64
 * machine-code objects (ZERO OCCT, ZERO unverified C11 B-Rep).
 */
#include "solid_model_vkernel_strict.hpp"
#include "solid_model_vkernel_strict_v5d.hpp"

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
inline bool finite_v3(const glm::dvec3 &v) { return std::isfinite(v.x) && std::isfinite(v.y) && std::isfinite(v.z); }
inline bool finite_v2(const glm::dvec2 &v) { return std::isfinite(v.x) && std::isfinite(v.y); }
inline uint64_t op_to_bsp3d(IGroupSolidModel::Operation op) {
    return (op == IGroupSolidModel::Operation::INTERSECTION) ? BREP_BSP3D_OP_INTER
         : (op == IGroupSolidModel::Operation::DIFFERENCE)   ? BREP_BSP3D_OP_DIFF : BREP_BSP3D_OP_UNION;
}
inline uint64_t uuid_tag64(const UUID &uu) {
    const auto *p = uu.get_bytes(); uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < UUID::size; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h ? h : 1ULL;
}
inline uint64_t exact_isqrt_u64(uint64_t n) {
    uint64_t r = (uint64_t)std::sqrt((double)n);
    while ((r + 1ULL) * (r + 1ULL) <= n) r++;
    while (r * r > n) r--;
    return r;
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
                    return vkstrict::fail(err, "Stage V5d polyhedral preview supports LINE_2D contours only");
            continue;
        }
        PolyLoop2D lp;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (!edge.entity.of_type(Entity::Type::LINE_2D))
                return vkstrict::fail(err, "Stage V5d polyhedral preview supports LINE_2D contours only");
            glm::dvec2 p = map_pt(paths::Paths::get_pt(edge.entity, node.get_pt_for_edge(edge), edge.transform_fn));
            if (!finite_v2(p)) return vkstrict::fail(err, "non-finite 2D sketch point");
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

bool pack_island_prof_loops(const std::vector<PolyLoop2D> &loops, size_t outer_idx, int64_t sd, bool clamp_x_nonneg,
                            std::vector<BrepProfLoop> &plps, std::vector<BrepProfSeg> &psegs, std::string &err) {
    auto add_lp = [&](const PolyLoop2D &lp, bool hole, uint64_t lid) -> bool {
        uint64_t st = psegs.size(); size_t n = lp.pts.size();
        for (size_t k = 0; k < n; k++) {
            size_t a = hole ? (n - 1 - k) : k, b = hole ? ((n - 2 - k + n) % n) : ((k + 1) % n);
            int64_t x0 = 0, y0 = 0, x1 = 0, y1 = 0;
            if (!vkstrict::checked_round_i64(lp.pts[a].x, sd, VKPOLY_COORD_BOUND, x0, err)
                || !vkstrict::checked_round_i64(lp.pts[a].y, sd, VKPOLY_COORD_BOUND, y0, err)
                || !vkstrict::checked_round_i64(lp.pts[b].x, sd, VKPOLY_COORD_BOUND, x1, err)
                || !vkstrict::checked_round_i64(lp.pts[b].y, sd, VKPOLY_COORD_BOUND, y1, err)) return false;
            if (clamp_x_nonneg) { x0 = std::max<int64_t>(0, x0); x1 = std::max<int64_t>(0, x1); }
            psegs.push_back({BREP_PPROD_SEG_LINE, x0, y0, x1, y1, 0, 0, lp.ents[hole ? b : a]});
        }
        plps.push_back({st, n, hole ? 1ULL : 0ULL, lid});
        return true;
    };
    if (!add_lp(loops[outer_idx], false, outer_idx)) return false;
    for (size_t h = 0; h < loops.size(); h++)
        if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)outer_idx)
            if (!add_lp(loops[h], true, h)) return false;
    return true;
}

bool snap_quat_exact(const glm::dquat &q, int64_t &bw, int64_t &bx, int64_t &by, int64_t &bz, double max_ang_rad, std::string &err) {
    double best_ang = 1e30; bool found = false;
    for (int sc = 1; sc <= (int)BREP_XFORM_QUAT_BOUND; sc++) {
        int64_t iw = (int64_t)std::llround(q.w * sc), ix = (int64_t)std::llround(q.x * sc);
        int64_t iy = (int64_t)std::llround(q.y * sc), iz = (int64_t)std::llround(q.z * sc);
        if ((iw | ix | iy | iz) == 0) continue;
        vkstrict::gcd_reduce4(iw, ix, iy, iz);
        if (std::max({vkstrict::uabs_i64(iw), vkstrict::uabs_i64(ix), vkstrict::uabs_i64(iy), vkstrict::uabs_i64(iz)}) > (uint64_t)BREP_XFORM_QUAT_BOUND) continue;
        double nrm = std::sqrt((double)iw * iw + (double)ix * ix + (double)iy * iy + (double)iz * iz);
        double dot = std::clamp(std::abs((q.w * iw + q.x * ix + q.y * iy + q.z * iz) / nrm), 0.0, 1.0);
        double ang = 2.0 * std::acos(dot);
        if (ang < best_ang - 1e-12) { best_ang = ang; bw = iw; bx = ix; by = iy; bz = iz; found = true; }
        if (best_ang < 1e-9) break;
    }
    if (!found || best_ang > max_ang_rad)
        return vkstrict::fail(err, "tilted frame/rotation cannot be snapped within 1e-3 rad rational quaternion tolerance");
    return true;
}

bool build_frame_xform_mat(const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
                           const glm::dvec3 &origin, int64_t sd, BrepXformMat3 &mat, bool &is_id, std::string &err) {
    if (!finite_v3(wu) || !finite_v3(wv) || !finite_v3(wn) || !finite_v3(origin)) return vkstrict::fail(err, "non-finite workplane frame");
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
    int64_t ox = 0, oy = 0, oz = 0;
    if (!vkstrict::checked_round_i64(origin.x, sd, BREP_XFORM_COORD_BOUND, ox, err)
        || !vkstrict::checked_round_i64(origin.y, sd, BREP_XFORM_COORD_BOUND, oy, err)
        || !vkstrict::checked_round_i64(origin.z, sd, BREP_XFORM_COORD_BOUND, oz, err)) return false;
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
    int64_t qw = 1, qx = 0, qy = 0, qz = 0;
    if (!snap_quat_exact(glm::normalize(glm::quat_cast(dm)), qw, qx, qy, qz, 1e-3, err)) return false;
    vkstrict::count_x64();
    if (leanqbe_brep_xform_make_cayley_quat(qw, qx, qy, qz, &mat) != BREP_OK) return vkstrict::fail(err, "XformProd make_cayley_quat failed");
    __int128 tx = (__int128)ox * mat.s, ty = (__int128)oy * mat.s, tz = (__int128)oz * mat.s;
    if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND || ty < -BREP_XFORM_COORD_BOUND
        || ty > BREP_XFORM_COORD_BOUND || tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND)
        return vkstrict::fail(err, "tilted frame translation exceeds 2^18 bound");
    mat.tx = (int64_t)tx; mat.ty = (int64_t)ty; mat.tz = (int64_t)tz;
    int64_t ds = 0; vkstrict::count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1) ? true : vkstrict::fail(err, "frame ortho check failed");
}

bool build_polar_rot_mat(const glm::dvec3 &ax, const glm::dvec3 &ctr, double deg_in, int64_t sd, BrepXformMat3 &mat, std::string &err) {
    if (!finite_v3(ax) || !finite_v3(ctr) || !std::isfinite(deg_in)) return vkstrict::fail(err, "non-finite polar rotation inputs");
    double deg = std::fmod(deg_in, 360.0); if (deg > 180.0) deg -= 360.0; if (deg <= -180.0) deg += 360.0;
    int64_t cx = 0, cy = 0, cz = 0;
    if (!vkstrict::checked_round_i64(ctr.x, sd, BREP_XFORM_COORD_BOUND, cx, err)
        || !vkstrict::checked_round_i64(ctr.y, sd, BREP_XFORM_COORD_BOUND, cy, err)
        || !vkstrict::checked_round_i64(ctr.z, sd, BREP_XFORM_COORD_BOUND, cz, err)) return false;
    if (std::abs(ax.x) < 1e-9 && std::abs(ax.y) < 1e-9 && std::abs(std::abs(ax.z) - 1.0) < 1e-9) {
        double eff = (ax.z > 0.0) ? deg : -deg;
        if (std::abs(std::abs(eff) - 180.0) > 1e-5) {
            double t = std::tan(eff * M_PI / 360.0), be = 1e30; int64_t bp = 0, bq = 1;
            for (int64_t q = 1; q <= 32; q++) {
                int64_t p = (int64_t)std::llround(t * q); if (std::abs(p) > BREP_XFORM_CAYLEY_BOUND) continue;
                double e = std::abs(t - (double)p / q); if (e < be) { be = e; bp = p; bq = q; } if (e < 1e-9) break;
            }
            if (be < 1e30 && 2.0 * std::abs(std::atan(t) - std::atan((double)bp / (double)bq)) <= 1e-3) {
                vkstrict::count_x64();
                if (leanqbe_brep_xform_make_cayley_rot_z(bp, bq, cx, cy, cz, &mat) == BREP_OK) return true;
            }
        }
    }
    double half = deg * M_PI / 360.0, sw = std::sin(half);
    int64_t iw = 1, ix = 0, iy = 0, iz = 0;
    if (!snap_quat_exact(glm::dquat(std::cos(half), ax.x * sw, ax.y * sw, ax.z * sw), iw, ix, iy, iz, 1e-3, err)) return false;
    vkstrict::count_x64();
    if (leanqbe_brep_xform_make_cayley_quat(iw, ix, iy, iz, &mat) != BREP_OK) return vkstrict::fail(err, "make_cayley_quat failed");
    __int128 tx = (__int128)mat.s * cx - ((__int128)mat.m[0] * cx + (__int128)mat.m[1] * cy + (__int128)mat.m[2] * cz);
    __int128 ty = (__int128)mat.s * cy - ((__int128)mat.m[3] * cx + (__int128)mat.m[4] * cy + (__int128)mat.m[5] * cz);
    __int128 tz = (__int128)mat.s * cz - ((__int128)mat.m[6] * cx + (__int128)mat.m[7] * cy + (__int128)mat.m[8] * cz);
    if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND || ty < -BREP_XFORM_COORD_BOUND
        || ty > BREP_XFORM_COORD_BOUND || tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND)
        return vkstrict::fail(err, "polar translation exceeds 2^18 bound");
    mat.tx = (int64_t)tx; mat.ty = (int64_t)ty; mat.tz = (int64_t)tz;
    int64_t ds = 0; vkstrict::count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1) ? true : vkstrict::fail(err, "polar ortho check failed");
}

/* Build verified XformProd rotation matrix from verified VKernelAlg (cos, sin) pair (ZERO std::cos/sin/tan!). */
bool build_polar_rot_mat_from_cs(const glm::dvec3 &ax, const glm::dvec3 &ctr, double c_in, double s_in,
                                 int64_t sd, BrepXformMat3 &mat, std::string &err) {
    if (!finite_v3(ax) || !finite_v3(ctr) || !std::isfinite(c_in) || !std::isfinite(s_in))
        return vkstrict::fail(err, "non-finite cyclotomic polar rotation inputs");
    int64_t cx = 0, cy = 0, cz = 0;
    if (!vkstrict::checked_round_i64(ctr.x, sd, BREP_XFORM_COORD_BOUND, cx, err)
        || !vkstrict::checked_round_i64(ctr.y, sd, BREP_XFORM_COORD_BOUND, cy, err)
        || !vkstrict::checked_round_i64(ctr.z, sd, BREP_XFORM_COORD_BOUND, cz, err)) return false;
    if (std::abs(ax.x) < 1e-9 && std::abs(ax.y) < 1e-9 && std::abs(std::abs(ax.z) - 1.0) < 1e-9) {
        double s_eff = (ax.z > 0.0) ? s_in : -s_in;
        return vkstrict::build_cayley_rot_z_from_cs(c_in, s_eff, cx, cy, cz, mat, err);
    }
    double cw = std::sqrt(std::max(0.0, 0.5 * (1.0 + c_in)));
    double sw = std::copysign(std::sqrt(std::max(0.0, 0.5 * (1.0 - c_in))), s_in);
    int64_t iw = 1, ix = 0, iy = 0, iz = 0;
    if (!snap_quat_exact(glm::dquat(cw, ax.x * sw, ax.y * sw, ax.z * sw), iw, ix, iy, iz, 1e-3, err)) return false;
    vkstrict::count_x64();
    if (leanqbe_brep_xform_make_cayley_quat(iw, ix, iy, iz, &mat) != BREP_OK) return vkstrict::fail(err, "make_cayley_quat failed");
    __int128 tx = (__int128)mat.s * cx - ((__int128)mat.m[0] * cx + (__int128)mat.m[1] * cy + (__int128)mat.m[2] * cz);
    __int128 ty = (__int128)mat.s * cy - ((__int128)mat.m[3] * cx + (__int128)mat.m[4] * cy + (__int128)mat.m[5] * cz);
    __int128 tz = (__int128)mat.s * cz - ((__int128)mat.m[6] * cx + (__int128)mat.m[7] * cy + (__int128)mat.m[8] * cz);
    if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND || ty < -BREP_XFORM_COORD_BOUND
        || ty > BREP_XFORM_COORD_BOUND || tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND)
        return vkstrict::fail(err, "cyclotomic polar translation exceeds 2^18 bound");
    mat.tx = (int64_t)tx; mat.ty = (int64_t)ty; mat.tz = (int64_t)tz;
    int64_t ds = 0; vkstrict::count_x64();
    return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1) ? true : vkstrict::fail(err, "cyclotomic polar ortho check failed");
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
        if (lsv->m_has_analytic_acc && lsv->m_analytic_acc.valid()) {
            vkstrict::StrictAnalyticSolid feat_an;
            if (!vkstrict::promote_poly_shell_to_analytic(feat, feat_an, err)) return nullptr;
            return v5d_detail::finalize_strict_analytic_model(doc, group, op, std::move(feat_an), t0, calls0, err);
        }
        if (lsv->m_has_fillet && lsv->m_fillet_acc.valid()) {
            vkstrict::StrictAnalyticSolid pred_an, feat_an;
            if (!vkstrict::promote_fillet_shell_to_analytic(lsv->m_fillet_acc, pred_an, err)
                || !vkstrict::promote_poly_shell_to_analytic(feat, feat_an, err)) return nullptr;
            vkstrict::StrictAnalyticSolid acc_an;
            if (!vkstrict::analytic_boolean_op(pred_an, feat_an, v5d_detail::op_to_vkab(op), acc_an, err)) return nullptr;
            return v5d_detail::make_finished_analytic_model(doc, group, std::move(feat_an), std::move(acc_an), t0, calls0);
        }
        if (!lsv->m_has_acc || !lsv->m_shell_acc.valid()) {
            err = "predecessor solid cannot feed polyhedral Boolean";
            return nullptr;
        }
        if (!vkstrict::boolean_op(lsv->m_shell_acc, feat, op_to_bsp3d(op), acc, err)) return nullptr;
    } else {
        if (op == IGroupSolidModel::Operation::DIFFERENCE || op == IGroupSolidModel::Operation::INTERSECTION) {
            err = "DIFFERENCE/INTERSECTION feature has no valid predecessor solid (earlier base feature missing or failed closed)";
            return nullptr;
        }
        acc = feat;
    }
    return make_finished_model(doc, group, std::move(feat), std::move(acc), t0, calls0);
}

bool extract_replicate_analytic_source(const Document &doc, GroupReplicate &group,
                                       vkstrict::StrictAnalyticSolid &out, bool &is_analytic, std::string &err) {
    is_analytic = false;
    if (group.m_sources != GroupReplicate::Sources::RANGE) {
        const auto *sg = dynamic_cast<const IGroupSolidModel *>(&doc.get_group(group.m_source_group));
        if (!sg) return vkstrict::fail(err, "no source solid model group");
        if (group.m_sources == GroupReplicate::Sources::SINGLE) group.m_operation = sg->get_operation();
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(sg->get_solid_model());
        if (!sv || !sv->has_valid_solid()) return vkstrict::fail(err, "source solid is empty");
        if (sv->m_has_analytic_acc && sv->m_analytic_acc.valid()) {
            out = (group.m_sources == GroupReplicate::Sources::SINGLE && sv->m_has_analytic && sv->m_analytic.valid())
                ? sv->m_analytic : sv->m_analytic_acc;
            is_analytic = true;
            return true;
        }
        if (sv->m_has_fillet && sv->m_fillet_acc.valid()) {
            if (!vkstrict::promote_fillet_shell_to_analytic(sv->m_fillet_acc, out, err)) return false;
            is_analytic = true;
            return true;
        }
        return true;
    }
    return true;
}

bool extract_replicate_source(const Document &doc, GroupReplicate &group, StrictShell &out, std::string &err) {
    if (group.m_sources != GroupReplicate::Sources::RANGE) {
        const auto *sg = dynamic_cast<const IGroupSolidModel *>(&doc.get_group(group.m_source_group));
        if (!sg) return vkstrict::fail(err, "no source solid model group");
        if (group.m_sources == GroupReplicate::Sources::SINGLE) group.m_operation = sg->get_operation();
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(sg->get_solid_model());
        if (!sv || !sv->has_valid_solid()) return vkstrict::fail(err, "source solid is empty");
        if (sv->m_has_fillet || sv->m_has_analytic_acc || !sv->m_has_acc || !sv->m_shell_acc.valid())
            return vkstrict::fail(err, "curved analytic/filleted solid replicate unsupported in Stage V5d");
        out = (group.m_sources == GroupReplicate::Sources::SINGLE && sv->m_has_shell && sv->m_shell.valid()) ? sv->m_shell : sv->m_shell_acc;
        return true;
    }
    bool has = false; StrictShell acc;
    for (const auto *sg : group.get_source_groups_sorted(doc)) {
        const auto *sgs = dynamic_cast<const IGroupSolidModel *>(sg);
        const auto *sv = sgs ? dynamic_cast<const SolidModelStrictVerified *>(sgs->get_solid_model()) : nullptr;
        if (sv && (sv->m_has_fillet || sv->m_has_analytic_acc))
            return vkstrict::fail(err, "curved analytic/filleted solid in replicate range unsupported in Stage V5d");
        if (!sv || !sv->m_has_shell || !sv->m_shell.valid()) continue;
        if (!has) { acc = sv->m_shell; has = true; }
        else { StrictShell nxt; if (!vkstrict::boolean_op(acc, sv->m_shell, op_to_bsp3d(sgs->get_operation()), nxt, err)) return false; acc = std::move(nxt); }
    }
    if (!has) return vkstrict::fail(err, "empty replicate range source");
    out = std::move(acc); return true;
}

std::string renumber_step_refs(const std::string &rhs, uint32_t offset, bool preserve_18 = false) {
    std::string out; out.reserve(rhs.size() + 32); bool in_str = false;
    for (size_t i = 0; i < rhs.size();) {
        if (rhs[i] == '\'') { in_str = !in_str; out.push_back(rhs[i++]); continue; }
        if (!in_str && rhs[i] == '#' && i + 1 < rhs.size() && std::isdigit((unsigned char)rhs[i + 1])) {
            size_t j = i + 1; uint32_t id = 0;
            while (j < rhs.size() && std::isdigit((unsigned char)rhs[j])) id = id * 10u + (uint32_t)(rhs[j++] - '0');
            out.push_back('#');
            out += std::to_string((preserve_18 && id == 18u) ? id : (id + offset));
            i = j; continue;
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

void SolidModelStrictVerified::build_fillet_display_mesh_and_edges() {
    m_faces.clear(); m_edges.clear(); m_edge_faces.clear();
    const vkstrict::StrictFilletShell &fsh = m_fillet_acc;
    if (!fsh.valid()) return;
    const face::Color fc(m_color.r, m_color.g, m_color.b);
    const double inv = 1.0 / (double)fsh.scale_den;
    uint32_t total_tris = 0;

    auto vert_pt = [&](uint64_t vi) -> glm::dvec3 {
        return {(double)fsh.verts[(size_t)vi].x * inv, (double)fsh.verts[(size_t)vi].y * inv, (double)fsh.verts[(size_t)vi].z * inv};
    };
    auto arc_frame = [&](const BrepVkFilletHe &he, glm::dvec3 &ctr, double &R, glm::dvec3 &e0, glm::dvec3 &e1) -> bool {
        const BrepVkFilletHe &tw = fsh.hes[(size_t)he.twin];
        const BrepVkFilletSurf &s0 = fsh.surfs[(size_t)fsh.faces[(size_t)he.face].surf_id];
        const BrepVkFilletSurf &s1 = fsh.surfs[(size_t)fsh.faces[(size_t)tw.face].surf_id];
        glm::dvec3 p0 = vert_pt(he.v0), p1 = vert_pt(he.v1);
        if (s0.kind == BREP_VKFILLET_SURF_SPHERE) {
            ctr = {(double)s0.ox * inv, (double)s0.oy * inv, (double)s0.oz * inv}; R = (double)s0.r_maj * inv;
        } else if (s1.kind == BREP_VKFILLET_SURF_SPHERE) {
            ctr = {(double)s1.ox * inv, (double)s1.oy * inv, (double)s1.oz * inv}; R = (double)s1.r_maj * inv;
        } else {
            const BrepVkFilletSurf &cs = (s0.kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
            glm::dvec3 co{(double)cs.ox * inv, (double)cs.oy * inv, (double)cs.oz * inv};
            glm::dvec3 ca = glm::normalize(glm::dvec3{(double)cs.ax, (double)cs.ay, (double)cs.az});
            ctr = co + glm::dot(p0 - co, ca) * ca;
            R = (double)cs.r_maj * inv;
        }
        glm::dvec3 r0 = p0 - ctr, r1 = p1 - ctr;
        if (glm::length(r0) < 1e-12 || glm::length(r1) < 1e-12) return false;
        e0 = glm::normalize(r0); e1 = glm::normalize(r1);
        return true;
    };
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

    static constexpr int kArcSegs = 8;
    static constexpr int kSphSegs = 6;
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2}, kV[6] = {1, 0, 0, 2, 2, 1};

    for (uint64_t fi = 0; fi < fsh.cnt.n_faces; fi++) {
        const BrepVkFilletFace &f = fsh.faces[(size_t)fi];
        const BrepVkFilletSurf &s = fsh.surfs[(size_t)f.surf_id];
        face::Face df; df.color = fc;
        if (s.kind == BREP_VKFILLET_SURF_PLANE) {
            glm::dvec3 n = glm::normalize(glm::dvec3{(double)s.ax, (double)s.ay, (double)s.az});
            std::vector<glm::dvec3> poly;
            uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[(size_t)cur].next) {
                const BrepVkFilletHe &he = fsh.hes[(size_t)cur];
                poly.push_back(vert_pt(he.v0));
                if (he.flags == BREP_VKFILLET_HE_ARC) {
                    glm::dvec3 ctr, e0, e1; double R = 0.0;
                    if (arc_frame(he, ctr, R, e0, e1)) {
                        for (int j = 1; j < kArcSegs; j++) {
                            double ang = (M_PI * 0.5) * (double)j / (double)kArcSegs;
                            poly.push_back(ctr + R * (std::cos(ang) * e0 + std::sin(ang) * e1));
                        }
                    }
                }
            }
            uint64_t proj = vkstrict::dominant_proj_for_normal(s.ax, s.ay, s.az);
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            std::vector<std::pair<double, double>> uv(poly.size());
            for (size_t i = 0; i < poly.size(); i++) {
                double c[3] = {poly[i].x, poly[i].y, poly[i].z};
                double u = c[kU[proj]], v = c[kV[proj]]; uv[i] = {u, v};
                umin = std::min(umin, u); umax = std::max(umax, u); vmin = std::min(vmin, v); vmax = std::max(vmax, v);
            }
            double sc = 65536.0 / std::max({umax - umin, vmax - vmin, 1e-9}), uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
            std::vector<VkPolyPt2> pts2(poly.size());
            for (size_t i = 0; i < poly.size(); i++)
                pts2[i] = {(int64_t)std::llround((uv[i].first - uc) * sc), (int64_t)std::llround((uv[i].second - vc) * sc)};
            std::vector<VkPolyLoop2> lps2 = {{0ULL, poly.size()}};
            std::vector<VkPolyTri2> tris; int64_t a2 = 0;
            if (!vkstrict::earclip_face_2d(pts2, lps2, tris, a2) && poly.size() >= 3)
                for (size_t k = 1; k + 1 < poly.size(); k++) tris.push_back({0ULL, k, k + 1});
            for (const auto &t : tris) {
                glm::dvec3 a = poly[(size_t)t.i0], b = poly[(size_t)t.i1], c = poly[(size_t)t.i2];
                if (glm::dot(glm::cross(b - a, c - a), n) < 0.0) std::swap(b, c);
                push_tri(df, a, b, c, n, n, n);
            }
        } else if (s.kind == BREP_VKFILLET_SURF_CYLINDER) {
            uint64_t h_arc0 = UINT64_MAX, cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[(size_t)cur].next) {
                if (fsh.hes[(size_t)cur].flags == BREP_VKFILLET_HE_ARC) { h_arc0 = cur; break; }
            }
            if (h_arc0 != UINT64_MAX) {
                const BrepVkFilletHe &he0 = fsh.hes[(size_t)h_arc0];
                const BrepVkFilletHe &he2 = fsh.hes[(size_t)fsh.hes[(size_t)he0.next].next];
                glm::dvec3 c0, e0a, e0b, c1, e1a, e1b; double R0 = 0.0, R1 = 0.0;
                if (arc_frame(he0, c0, R0, e0a, e0b) && arc_frame(he2, c1, R1, e1a, e1b)) {
                    /* he2 runs opposite along arc: match he0(0)->he2(end) and he0(end)->he2(0). */
                    std::vector<glm::dvec3> pA(kArcSegs + 1), pB(kArcSegs + 1), nA(kArcSegs + 1);
                    for (int j = 0; j <= kArcSegs; j++) {
                        double ang = (M_PI * 0.5) * (double)j / (double)kArcSegs;
                        glm::dvec3 dir = glm::normalize(std::cos(ang) * e0a + std::sin(ang) * e0b);
                        pA[(size_t)j] = c0 + R0 * dir;
                        pB[(size_t)j] = c1 + R1 * dir;
                        nA[(size_t)j] = dir;
                    }
                    for (int j = 0; j < kArcSegs; j++) {
                        glm::dvec3 a = pA[(size_t)j], b = pA[(size_t)(j + 1)], c = pB[(size_t)(j + 1)], d = pB[(size_t)j];
                        glm::dvec3 na = nA[(size_t)j], nb = nA[(size_t)(j + 1)];
                        if (glm::dot(glm::cross(b - a, c - a), na) >= 0.0) {
                            push_tri(df, a, b, c, na, nb, nb);
                            push_tri(df, a, c, d, na, nb, na);
                        } else {
                            push_tri(df, a, c, b, na, nb, nb);
                            push_tri(df, a, d, c, na, na, nb);
                        }
                    }
                }
            }
        } else if (s.kind == BREP_VKFILLET_SURF_SPHERE) {
            glm::dvec3 ctr{(double)s.ox * inv, (double)s.oy * inv, (double)s.oz * inv};
            double R = (double)s.r_maj * inv;
            uint64_t h0 = f.first_he, h1 = fsh.hes[(size_t)h0].next, h2 = fsh.hes[(size_t)h1].next;
            glm::dvec3 eA = glm::normalize(vert_pt(fsh.hes[(size_t)h0].v0) - ctr);
            glm::dvec3 eB = glm::normalize(vert_pt(fsh.hes[(size_t)h1].v0) - ctr);
            glm::dvec3 eC = glm::normalize(vert_pt(fsh.hes[(size_t)h2].v0) - ctr);
            auto sp_n = [&](int i, int j) {
                int k = kSphSegs - i - j;
                return glm::normalize((double)k * eA + (double)i * eB + (double)j * eC);
            };
            auto emit_sp = [&](const glm::dvec3 &na, const glm::dvec3 &nb, const glm::dvec3 &nc) {
                glm::dvec3 a = ctr + R * na, b = ctr + R * nb, c = ctr + R * nc;
                if (glm::dot(glm::cross(b - a, c - a), na + nb + nc) < 0.0)
                    push_tri(df, a, c, b, na, nc, nb);
                else
                    push_tri(df, a, b, c, na, nb, nc);
            };
            for (int i = 0; i < kSphSegs; i++) {
                for (int j = 0; j < kSphSegs - i; j++) {
                    emit_sp(sp_n(i, j), sp_n(i + 1, j), sp_n(i, j + 1));
                    if (i + j + 2 <= kSphSegs)
                        emit_sp(sp_n(i + 1, j), sp_n(i + 1, j + 1), sp_n(i, j + 1));
                }
            }
        }
        m_faces.push_back(std::move(df));
    }

    std::vector<bool> edge_seen((size_t)fsh.cnt.n_edges, false);
    for (uint64_t h = 0; h < fsh.cnt.n_hes; h++) {
        const BrepVkFilletHe &he = fsh.hes[(size_t)h];
        uint64_t e = he.edge_id;
        if (e >= fsh.cnt.n_edges || edge_seen[(size_t)e]) continue;
        edge_seen[(size_t)e] = true;
        std::vector<glm::dvec3> pts;
        if (he.flags == BREP_VKFILLET_HE_ARC) {
            glm::dvec3 ctr, e0, e1; double R = 0.0;
            if (arc_frame(he, ctr, R, e0, e1)) {
                for (int j = 0; j <= kArcSegs; j++) {
                    double ang = (M_PI * 0.5) * (double)j / (double)kArcSegs;
                    pts.push_back(ctr + R * (std::cos(ang) * e0 + std::sin(ang) * e1));
                }
            }
        }
        if (pts.size() < 2) pts = {vert_pt(he.v0), vert_pt(he.v1)};
        m_edges.emplace((unsigned int)e, std::move(pts));
        m_edge_faces.emplace((unsigned int)e, std::make_pair(he.face, fsh.hes[(size_t)he.twin].face));
    }

    m_stats.volume = vkstrict::fillet_shell_exact_volume(fsh);
    m_stats.n_faces = (uint32_t)fsh.cnt.n_faces;
    m_stats.n_shells = 1u;
    m_stats.n_tris = total_tris;
    m_stats.n_edges = (uint32_t)fsh.cnt.n_edges;
    m_stats.scale_den = fsh.scale_den;
}

void SolidModelStrictVerified::finish(const Document &doc, const Group &group, uint64_t calls_before) {
    auto body = group.find_body(doc).body;
    m_color = body.m_color ? *body.m_color : Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    if (m_has_freeform) build_freeform_display_mesh_and_edges();
    else if (m_has_fillet) build_fillet_display_mesh_and_edges();
    else if (m_has_analytic_acc) build_analytic_display_mesh_and_edges();
    else build_display_mesh_and_edges();
    m_stats.verified_x64_calls = vkstrict::total_x64_calls() - calls_before;
    std::ostringstream oss; oss.imbue(std::locale::classic());
    oss << "STRICT-VERIFIED-ONLY (0-OCCT · 0-UNVERIFIED-BREP · " << m_stats.verified_x64_calls << " x64)";
    m_status_string = oss.str();
    Logger::log_info(group.m_name + ": " + m_status_string, Logger::Domain::DOCUMENT);
}

void SolidModelStrictVerified::export_stl(const std::filesystem::path &path) const {
    if (!has_valid_solid() || m_faces.empty()) throw std::runtime_error("export_stl: no valid solid");
    uint32_t total = 0; for (const auto &f : m_faces) total += (uint32_t)f.triangle_indices.size();
    std::vector<uint8_t> buf(84u + (size_t)total * 50u, 0u);
    const char *hdr = "SolidModelStrictVerified - 100% Verified-Only B-Rep Kernel (Dune3D)";
    std::memcpy(buf.data(), hdr, std::strlen(hdr));
    std::memcpy(buf.data() + 80, &total, 4);
    size_t off = 84;
    for (const auto &f : m_faces)
        for (const auto &[i0, i1, i2] : f.triangle_indices) {
            float rec[12] = {f.normals[i0].x, f.normals[i0].y, f.normals[i0].z, f.vertices[i0].x, f.vertices[i0].y, f.vertices[i0].z,
                             f.vertices[i1].x, f.vertices[i1].y, f.vertices[i1].z, f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z};
            std::memcpy(buf.data() + off, rec, 48); off += 50;
        }
    std::string err;
    if (!vkstrict::write_bytes_atomic(path, buf.data(), buf.size(), err))
        throw std::runtime_error("export_stl: " + err);
}

void SolidModelStrictVerified::export_step(const std::filesystem::path &path) const {
    std::string err;
    bool ok = has_valid_solid() && (m_has_freeform
        ? vkstrict::export_freeform_step_file(m_freeform, path, BREP_STEP_FLAG_AP214, err)
        : m_has_fillet
            ? vkstrict::export_fillet_step_file(m_fillet_acc, path, BREP_STEP_FLAG_AP214, err)
            : m_has_analytic_acc
                ? vkstrict::export_analytic_step_file(m_analytic_acc, path, BREP_STEP_FLAG_AP214, err)
                : vkstrict::export_step_file(m_shell_acc, path, BREP_STEP_FLAG_AP214, err));
    if (!ok) throw std::runtime_error("SolidModelStrictVerified::export_step: " + err);
}
void SolidModelStrictVerified::export_step_ap242(const std::filesystem::path &path) const {
    std::string err;
    bool ok = has_valid_solid() && (m_has_freeform
        ? vkstrict::export_freeform_step_file(m_freeform, path, BREP_STEP_FLAG_AP242, err)
        : m_has_fillet
            ? vkstrict::export_fillet_step_file(m_fillet_acc, path, BREP_STEP_FLAG_AP242, err)
            : m_has_analytic_acc
                ? vkstrict::export_analytic_step_file(m_analytic_acc, path, BREP_STEP_FLAG_AP242, err)
                : vkstrict::export_step_file(m_shell_acc, path, BREP_STEP_FLAG_AP242, err));
    if (!ok) throw std::runtime_error("SolidModelStrictVerified::export_step_ap242: " + err);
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
        auto push_lp = [&](const PolyLoop2D &lp, bool rev) -> bool {
            lps2.push_back({pts2.size(), lp.pts.size()});
            for (size_t k = 0; k < lp.pts.size(); k++) {
                const auto &p = lp.pts[rev ? (lp.pts.size() - 1 - k) : k];
                int64_t u = 0, v = 0;
                if (!vkstrict::checked_round_i64(p.x, sd, VKPOLY_COORD_BOUND, u, err)
                    || !vkstrict::checked_round_i64(p.y, sd, VKPOLY_COORD_BOUND, v, err)) return false;
                pts2.push_back({u, v}); raw.push_back(p);
            }
            return true;
        };
        if (!push_lp(loops[i], false)) return false;
        for (size_t h = 0; h < loops.size(); h++)
            if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)i) if (!push_lp(loops[h], true)) return false;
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
    if (!finite_v3(offset) || !finite_v3(dvec) || glm::length(dvec) < 1e-6)
        return err_msg(group.m_sweep_messages, "degenerate or non-finite extrusion vector");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (std::abs(glm::dot(glm::normalize(dvec), wn)) < 1.0 - 1e-6) return err_msg(group.m_sweep_messages, "oblique extrusion unsupported in Stage V5d");
    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) return err_msg(group.m_sweep_messages, "no closed sketch paths");
    const double off_u = glm::dot(offset, wu), off_v = glm::dot(offset, wv), off_z = glm::dot(offset, wn), dz = glm::dot(dvec, wn);
    const double z0_d = std::min(off_z, off_z + dz), z1_d = std::max(off_z, off_z + dz);
    if (z1_d - z0_d < 1e-6) return err_msg(group.m_sweep_messages, "degenerate axial span");

    bool has_curved = false, has_bezier = false;
    v5d_detail::scan_paths_entity_kinds(paths, has_curved, has_bezier);
    if (has_bezier)
        return v5d_detail::create_freeform_bezier_extrude(doc, group, paths, wu, wv, wn, wrkpl.m_origin, off_u, off_v, z0_d, z1_d, t0, calls0);
    if (has_curved)
        return v5d_detail::create_analytic_extrude(doc, group, paths, wu, wv, wn, wrkpl.m_origin, off_u, off_v, z0_d, z1_d, t0, calls0);

    std::string err; std::vector<PolyLoop2D> loops;
    if (!extract_poly_loops(paths, [&](const glm::dvec2 &p) { return p + glm::dvec2(off_u, off_v); }, loops, err))
        return err_msg(group.m_sweep_messages, err);
    std::vector<double> vals = {z0_d, z1_d, wrkpl.m_origin.x, wrkpl.m_origin.y, wrkpl.m_origin.z};
    for (const auto &lp : loops) for (const auto &p : lp.pts) { vals.push_back(p.x); vals.push_back(p.y); }
    int64_t sd = vkstrict::choose_scale_den(vals, err), z0 = 0, z1 = 0;
    if (!sd || !vkstrict::checked_round_i64(z0_d, sd, VKPOLY_COORD_BOUND, z0, err)
        || !vkstrict::checked_round_i64(z1_d, sd, VKPOLY_COORD_BOUND, z1, err)) return err_msg(group.m_sweep_messages, err);
    BrepXformMat3 fmat{}; bool frame_id = false;
    if (!build_frame_xform_mat(wu, wv, wn, wrkpl.m_origin, sd, fmat, frame_id, err)) return err_msg(group.m_sweep_messages, err);

    StrictShell feat; bool has_feat = false;
    const uint64_t bot_tag = uuid_tag64(group.m_uuid) ^ 0xB070ULL, top_tag = uuid_tag64(group.m_uuid) ^ 0x7090ULL;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) != 0) continue;
        std::vector<BrepProfLoop> plps; std::vector<BrepProfSeg> psegs;
        if (!pack_island_prof_loops(loops, i, sd, false, plps, psegs, err)) return err_msg(group.m_sweep_messages, err);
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

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLathe &group) {
    return v5d_detail::create_analytic_circular_sweep(doc, group, 0.0, 360.0, true);
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupRevolve &group) {
    double s = 0.0, sw = group.m_angle;
    if (group.m_mode == GroupRevolve::Mode::OFFSET || group.m_mode == GroupRevolve::Mode::OFFSET_SYMMETRIC)
        { s = group.m_angle * group.get_side_mul(GroupRevolve::Side::BOTTOM); sw = group.m_angle - s; }
    return v5d_detail::create_analytic_circular_sweep(doc, group, s, sw, false);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLinearArray &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, feat;
    vkstrict::StrictAnalyticSolid an_src; bool is_an = false;
    if (!extract_replicate_analytic_source(doc, group, an_src, is_an, err))
        return err_msg(group.m_array_messages, err);
    if (is_an) return v5d_detail::create_analytic_linear_array(doc, group, an_src, t0, calls0);
    if (!group.m_count || group.m_count > BREP_XFORM_MAX_COPIES || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, (!group.m_count || group.m_count > BREP_XFORM_MAX_COPIES) ? "invalid linear array count" : err);
    const glm::dvec3 off0 = group.get_shift3(doc, 0), step = group.m_count > 1u ? (group.get_shift3(doc, 1) - off0) : glm::dvec3(0.0);
    if (!finite_v3(off0) || !finite_v3(step)) return err_msg(group.m_array_messages, "non-finite linear array shift");
    int64_t req_sd = vkstrict::choose_scale_den({off0.x, off0.y, off0.z, step.x, step.y, step.z}, err);
    int64_t src_sd = vkstrict::compute_w1_scale_den(src);
    uint64_t eff_sd = (req_sd && src_sd) ? vkstrict::lcm_u64_capped((uint64_t)src_sd, (uint64_t)req_sd, VKPOLY_COORD_BOUND) : 0ULL;
    if (!eff_sd) return err_msg(group.m_array_messages, err.empty() ? "linear array grid denominator overflow" : err);
    StrictShell norm_src;
    if (!vkstrict::rescale_shell_to_w1(src, (int64_t)eff_sd, norm_src, err)) return err_msg(group.m_array_messages, err);
    src = std::move(norm_src);
    if (glm::length(off0) > 1e-12) {
        int64_t ox = 0, oy = 0, oz = 0;
        if (!vkstrict::checked_round_i64(off0.x, (int64_t)eff_sd, BREP_XFORM_COORD_BOUND, ox, err)
            || !vkstrict::checked_round_i64(off0.y, (int64_t)eff_sd, BREP_XFORM_COORD_BOUND, oy, err)
            || !vkstrict::checked_round_i64(off0.z, (int64_t)eff_sd, BREP_XFORM_COORD_BOUND, oz, err))
            return err_msg(group.m_array_messages, err);
        BrepXformMat3 sm{{1, 0, 0, 0, 1, 0, 0, 0, 1}, 1, ox, oy, oz, 1, 0, 0};
        StrictShell sh; if (!vkstrict::apply_xform_mat(src, sm, sh, err)) return err_msg(group.m_array_messages, err);
        src = std::move(sh);
    }
    int64_t dx = 0, dy = 0, dz = 0;
    if (!vkstrict::checked_round_i64(step.x, src.hdr.scale_den, BREP_XFORM_COORD_BOUND, dx, err)
        || !vkstrict::checked_round_i64(step.y, src.hdr.scale_den, BREP_XFORM_COORD_BOUND, dy, err)
        || !vkstrict::checked_round_i64(step.z, src.hdr.scale_den, BREP_XFORM_COORD_BOUND, dz, err))
        return err_msg(group.m_array_messages, err);
    if (!vkstrict::produce_linear_array(src, dx, dy, dz, group.m_count, feat, err)) return err_msg(group.m_array_messages, err);
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_array_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupPolarArray &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, feat;
    vkstrict::StrictAnalyticSolid an_src; bool is_an = false;
    if (!extract_replicate_analytic_source(doc, group, an_src, is_an, err))
        return err_msg(group.m_array_messages, err);
    if (is_an) return v5d_detail::create_analytic_polar_array(doc, group, an_src, t0, calls0);
    if (!group.m_active_wrkpl || !group.m_count || group.m_count > BREP_XFORM_MAX_COPIES || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, (!group.m_active_wrkpl || !group.m_count || group.m_count > BREP_XFORM_MAX_COPIES) ? "invalid polar array inputs" : err);
    if (!finite_v2(group.m_center)) return err_msg(group.m_array_messages, "non-finite polar center");
    int64_t eff_sd = vkstrict::compute_w1_scale_den(src);
    if (!eff_sd) return err_msg(group.m_array_messages, "polar source denominator overflow");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector()), ctr = wrkpl.transform(group.m_center);
    std::vector<BrepXformMat3> mats(group.m_count);

    /* Stage V5c: For n-fold cyclotomic symmetry (3 <= n <= 32, e.g. 5-fold pentagon, 6-fold hex,
     * 7-fold heptagon), compute exact isolating (cos(2pi/n), sin(2pi/n)) brackets via live verified
     * NativeBRepVKernelAlg (`cyclotomic_cos_minpoly` + `algreal_refine`) instead of std::cos/sin! */
    bool used_cyclo = false;
    if (std::isfinite(group.m_delta_angle) && std::abs(group.m_delta_angle) > 1e-9) {
        double n_real = 360.0 / std::abs(group.m_delta_angle);
        uint64_t n_cand = (uint64_t)std::llround(n_real);
        int64_t k_start = 0;
        bool off_ok = false;
        if (group.m_offset == GroupArray::Offset::ZERO) { k_start = 0; off_ok = true; }
        else if (group.m_offset == GroupArray::Offset::ONE) { k_start = 1; off_ok = true; }
        else if (std::isfinite(group.m_offset_angle)) {
            double ko = group.m_offset_angle / group.m_delta_angle;
            if (std::isfinite(ko) && std::abs(ko) < 1e9) {
                int64_t kor = (int64_t)std::llround(ko);
                if (std::abs(ko - (double)kor) < 1e-6) { k_start = kor; off_ok = true; }
            }
        }
        if (off_ok && n_cand >= 3ULL && n_cand <= BREP_VKALG_MAX_CYC_N && std::abs(n_real - (double)n_cand) < 1e-5) {
            vkstrict::CyclotomicTrig ctrig{};
            if (!vkstrict::compute_cyclotomic_trig(n_cand, ctrig, err)) return err_msg(group.m_array_messages, err);
            const double c1 = ctrig.cos_val;
            const double s1 = (group.m_delta_angle >= 0.0) ? ctrig.sin_val : -ctrig.sin_val;
            for (unsigned int k = 0; k < group.m_count; k++) {
                int64_t raw_step = k_start + (int64_t)k;
                int64_t step = ((raw_step % (int64_t)n_cand) + (int64_t)n_cand) % (int64_t)n_cand;
                double ck = 1.0, sk = 0.0;
                for (int64_t s_it = 0; s_it < step; s_it++) {
                    double nc = ck * c1 - sk * s1, ns = sk * c1 + ck * s1;
                    ck = nc; sk = ns;
                }
                if (!build_polar_rot_mat_from_cs(wn, ctr, ck, sk, eff_sd, mats[k], err))
                    return err_msg(group.m_array_messages, err);
            }
            used_cyclo = true;
        }
    }
    if (!used_cyclo) {
        for (unsigned int k = 0; k < group.m_count; k++)
            if (!build_polar_rot_mat(wn, ctr, group.get_angle(k), eff_sd, mats[k], err)) return err_msg(group.m_array_messages, err);
    }
    if (!vkstrict::produce_polar_array(src, mats, feat, err)) return err_msg(group.m_array_messages, err);
    auto mod = finalize_strict_model(doc, group, group.get_operation(), std::move(feat), t0, calls0, err);
    return mod ? mod : err_msg(group.m_array_messages, err);
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupMirrorHV &group) {
    group.m_array_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    std::string err; StrictShell src, mir, feat;
    vkstrict::StrictAnalyticSolid an_src; bool is_an = false;
    if (!extract_replicate_analytic_source(doc, group, an_src, is_an, err))
        return err_msg(group.m_array_messages, err);
    if (is_an) return v5d_detail::create_analytic_mirror_hv(doc, group, an_src, t0, calls0);
    if (!group.m_active_wrkpl || !extract_replicate_source(doc, group, src, err))
        return err_msg(group.m_array_messages, !group.m_active_wrkpl ? "mirror has no workplane" : err);
    int64_t eff_sd = vkstrict::compute_w1_scale_den(src); if (!eff_sd) return err_msg(group.m_array_messages, "mirror denominator overflow");
    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    glm::dvec3 vn = glm::rotate(wrkpl.m_normal, group.get_n_vector());
    if (!finite_v3(vn) || !finite_v3(wrkpl.m_origin)) return err_msg(group.m_array_messages, "non-finite mirror plane");
    double ma = std::max({std::abs(vn.x), std::abs(vn.y), std::abs(vn.z)}); if (ma < 1e-9) return err_msg(group.m_array_messages, "degenerate mirror normal");
    vn /= ma; int64_t nx = 0, ny = 0, nz = 0;
    for (int64_t m : {1LL, 2LL, 4LL, 8LL, 16LL}) {
        double rx = std::round(vn.x * m), ry = std::round(vn.y * m), rz = std::round(vn.z * m);
        if (std::abs(vn.x * m - rx) + std::abs(vn.y * m - ry) + std::abs(vn.z * m - rz) < 1e-5 || m == 16LL) { nx = (int64_t)rx; ny = (int64_t)ry; nz = (int64_t)rz; break; }
    }
    int64_t d = 0;
    double ndot = (double)nx * wrkpl.m_origin.x + (double)ny * wrkpl.m_origin.y + (double)nz * wrkpl.m_origin.z;
    if (!vkstrict::checked_round_i64(ndot, eff_sd, BREP_XFORM_COORD_BOUND, d, err)) return err_msg(group.m_array_messages, err);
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
    const double r1_d = group.m_radius, r2_d = group.m_radius2.value_or(r1_d);
    if (group.m_edges.empty() || !std::isfinite(r1_d) || !std::isfinite(r2_d) || r1_d <= 1e-6 || r2_d <= 1e-6 || !last || !last->has_valid_solid())
        return err_msg(group.m_local_operation_messages, "invalid chamfer inputs or missing predecessor");
    if (last->m_has_analytic_acc && last->m_analytic_acc.valid())
        return v5d_detail::create_analytic_chamfer(doc, group, last->m_analytic_acc, t0, calls0);
    if (last->m_has_fillet && last->m_fillet_acc.valid()) {
        std::string perr; vkstrict::StrictAnalyticSolid prom;
        if (!vkstrict::promote_fillet_shell_to_analytic(last->m_fillet_acc, prom, perr))
            return err_msg(group.m_local_operation_messages, perr);
        return v5d_detail::create_analytic_chamfer(doc, group, prom, t0, calls0);
    }
    if (!last->m_has_acc || !last->m_shell_acc.valid())
        return err_msg(group.m_local_operation_messages, "chamfer predecessor has no valid solid");
    std::string err;
    int64_t r_sd = vkstrict::choose_scale_den({r1_d, r2_d}, err), src_sd = vkstrict::compute_w1_scale_den(last->m_shell_acc);
    uint64_t tsd = (r_sd && src_sd) ? vkstrict::lcm_u64_capped((uint64_t)src_sd, (uint64_t)r_sd, VKPOLY_COORD_BOUND) : 0ULL;
    if (!tsd) return err_msg(group.m_local_operation_messages, err.empty() ? "chamfer grid denominator overflow" : err);
    StrictShell norm_src;
    if (!vkstrict::rescale_shell_to_w1(last->m_shell_acc, (int64_t)tsd, norm_src, err))
        return err_msg(group.m_local_operation_messages, err);
    int64_t r1 = 0, r2 = 0;
    if (!vkstrict::checked_round_i64(r1_d, (int64_t)tsd, VKPOLY_COORD_BOUND, r1, err)
        || !vkstrict::checked_round_i64(r2_d, (int64_t)tsd, VKPOLY_COORD_BOUND, r2, err) || r1 < 1 || r2 < 1)
        return err_msg(group.m_local_operation_messages, err.empty() ? "chamfer radius rounds below grid resolution" : err);
    if (std::abs((double)r1 / (double)tsd - r1_d) > 1e-3 || std::abs((double)r2 / (double)tsd - r2_d) > 1e-3)
        return err_msg(group.m_local_operation_messages, "fractional chamfer radius quantization exceeds 1e-3 mm");

    std::vector<BrepMinkPlane> base;
    if (!vkstrict::shell_extract_convex_hspaces(norm_src, base, err)) return err_msg(group.m_local_operation_messages, err);
    std::vector<vkstrict::ChamferEdgeSpec> specs;
    for (unsigned int eid : group.m_edges) {
        auto it = last->m_edge_faces.find(eid);
        if (it == last->m_edge_faces.end() || it->second.first >= base.size() || it->second.second >= base.size())
            return err_msg(group.m_local_operation_messages, "selected edge not found");
        const BrepMinkPlane &p1 = base[it->second.first], &p2 = base[it->second.second];
        uint64_t n1sq = (uint64_t)(p1.a * p1.a + p1.b * p1.b + p1.c * p1.c);
        uint64_t n2sq = (uint64_t)(p2.a * p2.a + p2.b * p2.b + p2.c * p2.c);
        uint64_t l1 = exact_isqrt_u64(n1sq), l2 = exact_isqrt_u64(n2sq);
        if (!l1 || !l2 || l1 * l1 != n1sq || l2 * l2 != n2sq)
            return err_msg(group.m_local_operation_messages, "non-unit/irrational face normal chamfer unsupported in Stage V5d");
        __int128 s1_w = (__int128)r2 * l2, s2_w = (__int128)r1 * l1;
        if (s1_w > INT64_MAX || s2_w > INT64_MAX) return err_msg(group.m_local_operation_messages, "chamfer weight overflow");
        uint64_t rg = vkstrict::gcd_u64((uint64_t)s1_w, (uint64_t)s2_w);
        int64_t s1 = (int64_t)((uint64_t)s1_w / rg), s2 = (int64_t)((uint64_t)s2_w / rg);
        __int128 sb = (__int128)s1 * r1 * l1;
        if (s1 > BREP_MINKP_COORD_BOUND || s2 > BREP_MINKP_COORD_BOUND || sb < 1 || sb > BREP_MINKP_PLANE_D_BOUND)
            return err_msg(group.m_local_operation_messages, "chamfer setback exceeds exact integer bound");
        specs.push_back({it->second.first, it->second.second, s1, s2, (int64_t)sb});
    }
    StrictShell out_sh;
    if (!vkstrict::produce_chamfer_convex(norm_src, specs, out_sh, err)) return err_msg(group.m_local_operation_messages, err);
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
    if (arg->m_has_analytic_acc || tool->m_has_analytic_acc || arg->m_has_fillet || tool->m_has_fillet)
        return v5d_detail::create_analytic_boolean_op(doc, group, *arg, *tool, t0, calls0);
    if (!arg->m_has_acc || !tool->m_has_acc)
        return err_msg(group.m_solid_model_messages, "Boolean operand missing valid strict shell");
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
                { Logger::log_warning(group.m_name + ": STEP inclusion unsupported in Stage V5d strict mode", Logger::Domain::IMPORT); break; }
    face::Faces preview; uint64_t n_loops = 0; std::string err;
    (void)SolidModelStrictVerified::preview_sketch_faces(doc, group, preview, n_loops, err);
    return nullptr;
}

std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupFillet &group) {
    group.m_local_operation_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    const auto *last = dynamic_cast<const SolidModelStrictVerified *>(SolidModel::get_last_solid_model(doc, group));
    const double r_d = group.m_radius;
    if (group.m_edges.empty() || !std::isfinite(r_d) || r_d <= 1e-6 || !last || !last->has_valid_solid())
        return err_msg(group.m_local_operation_messages, "invalid fillet inputs or missing predecessor");
    if (last->m_has_analytic_acc && last->m_analytic_acc.valid())
        return v5d_detail::create_analytic_fillet(doc, group, last->m_analytic_acc, t0, calls0);
    if (last->m_has_fillet && last->m_fillet_acc.valid()) {
        std::string perr; vkstrict::StrictAnalyticSolid prom;
        if (!vkstrict::promote_fillet_shell_to_analytic(last->m_fillet_acc, prom, perr))
            return err_msg(group.m_local_operation_messages, perr);
        return v5d_detail::create_analytic_fillet(doc, group, prom, t0, calls0);
    }
    if (!last->m_has_acc || !last->m_shell_acc.valid())
        return err_msg(group.m_local_operation_messages, "GroupFillet predecessor has no valid solid");
    const StrictShell &raw = last->m_shell_acc;
    if (raw.hdr.n_shells != 1ULL || raw.hdr.n_faces != 6ULL || raw.hdr.n_verts != 8ULL || raw.hdr.n_hes != 24ULL) {
        std::string perr; vkstrict::StrictAnalyticSolid prom;
        if (!vkstrict::promote_poly_shell_to_analytic(raw, prom, perr))
            return err_msg(group.m_local_operation_messages, perr);
        return v5d_detail::create_analytic_fillet(doc, group, prom, t0, calls0);
    }

    std::string err;
    int64_t r_sd = vkstrict::choose_scale_den({r_d}, err), src_sd = vkstrict::compute_w1_scale_den(raw);
    uint64_t tsd = (r_sd && src_sd) ? vkstrict::lcm_u64_capped((uint64_t)src_sd, (uint64_t)r_sd, VKPOLY_COORD_BOUND) : 0ULL;
    if (!tsd) return err_msg(group.m_local_operation_messages, err.empty() ? "fillet grid denominator overflow" : err);
    StrictShell norm_src;
    if (!vkstrict::rescale_shell_to_w1(raw, (int64_t)tsd, norm_src, err))
        return err_msg(group.m_local_operation_messages, err);
    int64_t r_grid = 0;
    if (!vkstrict::checked_round_i64(r_d, (int64_t)tsd, BREP_VKFILLET_COORD_BOUND_I, r_grid, err) || r_grid < 1LL)
        return err_msg(group.m_local_operation_messages, err.empty() ? "fillet radius outside exact integer bound" : err);
    if (std::abs((double)r_grid / (double)tsd - r_d) > 1e-3)
        return err_msg(group.m_local_operation_messages, "fractional fillet radius quantization exceeds 1e-3 mm");

    /* Verify exact axis-aligned box normals & 8 corners. */
    int face_dir[6] = {-1, -1, -1, -1, -1, -1};
    unsigned int dir_mask = 0u;
    for (uint64_t f = 0; f < 6ULL; f++) {
        const VkPolySurf &sf = norm_src.surfs[(size_t)norm_src.faces[(size_t)f].surf_id];
        if (sf.kind != VKPOLY_SURF_PLANE)
            return err_msg(group.m_local_operation_messages, "non-planar face unsupported in Stage V5d GroupFillet");
        int64_t a = sf.p0, b = sf.p1, c = sf.p2, d = sf.p3;
        if (sf.orient < 0LL) { a = -a; b = -b; c = -c; d = -d; }
        vkstrict::gcd_reduce4(a, b, c, d);
        int di = -1;
        if (a == -1 && b == 0 && c == 0) di = 0;
        else if (a == 1 && b == 0 && c == 0) di = 1;
        else if (a == 0 && b == -1 && c == 0) di = 2;
        else if (a == 0 && b == 1 && c == 0) di = 3;
        else if (a == 0 && b == 0 && c == -1) di = 4;
        else if (a == 0 && b == 0 && c == 1) di = 5;
        if (di < 0 || (dir_mask & (1u << di)))
            return err_msg(group.m_local_operation_messages, "non-axis-aligned or slanted box unsupported in Stage V5d GroupFillet");
        dir_mask |= (1u << di);
        face_dir[f] = di;
    }
    if (dir_mask != 0x3Fu)
        return err_msg(group.m_local_operation_messages, "incomplete axis-aligned box face set");

    int64_t wmin[3] = {norm_src.verts[0].x, norm_src.verts[0].y, norm_src.verts[0].z};
    int64_t wmax[3] = {wmin[0], wmin[1], wmin[2]};
    for (uint64_t i = 1; i < 8ULL; i++) {
        wmin[0] = std::min(wmin[0], norm_src.verts[(size_t)i].x); wmax[0] = std::max(wmax[0], norm_src.verts[(size_t)i].x);
        wmin[1] = std::min(wmin[1], norm_src.verts[(size_t)i].y); wmax[1] = std::max(wmax[1], norm_src.verts[(size_t)i].y);
        wmin[2] = std::min(wmin[2], norm_src.verts[(size_t)i].z); wmax[2] = std::max(wmax[2], norm_src.verts[(size_t)i].z);
    }
    for (uint64_t i = 0; i < 8ULL; i++) {
        const VkPolyVert &v = norm_src.verts[(size_t)i];
        if ((v.x != wmin[0] && v.x != wmax[0]) || (v.y != wmin[1] && v.y != wmax[1]) || (v.z != wmin[2] && v.z != wmax[2]))
            return err_msg(group.m_local_operation_messages, "non-rectangular box vertices unsupported in Stage V5d GroupFillet");
    }

    /* Map selected Dune 3D edges -> unordered orthogonal face-direction pairs. */
    std::vector<std::pair<int, int>> sel_pairs;
    for (unsigned int eid : group.m_edges) {
        auto it = last->m_edge_faces.find(eid);
        if (it == last->m_edge_faces.end() || it->second.first >= 6ULL || it->second.second >= 6ULL)
            return err_msg(group.m_local_operation_messages, "selected fillet edge not found on box");
        int d1 = face_dir[it->second.first], d2 = face_dir[it->second.second];
        if ((d1 / 2) == (d2 / 2))
            return err_msg(group.m_local_operation_messages, "non-orthogonal fillet edge");
        if (d1 > d2) std::swap(d1, d2);
        if (std::find(sel_pairs.begin(), sel_pairs.end(), std::make_pair(d1, d2)) == sel_pairs.end())
            sel_pairs.emplace_back(d1, d2);
    }

    static constexpr int kDirVec[6][3] = {{-1,0,0}, {1,0,0}, {0,-1,0}, {0,1,0}, {0,0,-1}, {0,0,1}};
    int perm_w2c[3][3] = {{1,0,0}, {0,1,0}, {0,0,1}};
    uint64_t mode = 99ULL;

    if (sel_pairs.size() == 1u) {
        mode = BREP_VKFILLET_MODE_FILLET1;
        int d1 = sel_pairs[0].first, d2 = sel_pairs[0].second;
        /* Canonical mode=1 edge is (+X=1, +Z=5); map d1->+X, d2->+Z with det=+1. */
        if (d1 == 1 && d2 == 5) {
            /* already identity */
        } else {
            const int *r0 = kDirVec[d1], *r2 = kDirVec[d2];
            int r1[3] = {r2[1]*r0[2] - r2[2]*r0[1], r2[2]*r0[0] - r2[0]*r0[2], r2[0]*r0[1] - r2[1]*r0[0]};
            for (int c = 0; c < 3; c++) { perm_w2c[0][c] = r0[c]; perm_w2c[1][c] = r1[c]; perm_w2c[2][c] = r2[c]; }
        }
    } else if (sel_pairs.size() == 8u) {
        /* Exact 8-edge topology: 4 face-ring edges of `d_top` + 4 lateral edges perpendicular to `d_top`
         * (none incident to opposite face `opp = d_top ^ 1`) -> BREP_VKFILLET_MODE_FILLET4TOP (18F). */
        int d_top = -1;
        for (int cand = 0; cand < 6; cand++) {
            int opp = cand ^ 1;
            bool ok = true;
            for (auto [a, b] : sel_pairs) if (a == opp || b == opp) { ok = false; break; }
            if (ok) { d_top = cand; break; }
        }
        if (d_top >= 0) {
            mode = BREP_VKFILLET_MODE_FILLET4TOP;
            static constexpr int kTopPerm[6][3][3] = {
                {{0,0,1}, {0,1,0}, {-1,0,0}},  /* -X -> +Z */
                {{0,0,-1}, {0,1,0}, {1,0,0}},  /* +X -> +Z */
                {{1,0,0}, {0,0,1}, {0,-1,0}},  /* -Y -> +Z */
                {{1,0,0}, {0,0,-1}, {0,1,0}},  /* +Y -> +Z */
                {{1,0,0}, {0,-1,0}, {0,0,-1}}, /* -Z -> +Z */
                {{1,0,0}, {0,1,0}, {0,0,1}},   /* +Z -> +Z (identity) */
            };
            std::memcpy(perm_w2c, kTopPerm[d_top], sizeof(perm_w2c));
        }
    } else if (sel_pairs.size() == 12u) {
        /* Inward all-12-edge box fillet: require 2*r < min_dim and inset core box by r_grid so
         * `produce_rounded_box` (core (+) B_r^2) preserves the exact outer box [wmin, wmax]! */
        for (int k = 0; k < 3; k++) {
            if (2LL * r_grid >= wmax[k] - wmin[k])
                return err_msg(group.m_local_operation_messages,
                               "12-edge GroupFillet requires 2*r < min box dimension");
        }
        mode = BREP_VKFILLET_MODE_ROUNDED;
    }

    if (mode > BREP_VKFILLET_MODE_FILLET4TOP)
        return err_msg(group.m_local_operation_messages,
                       "GroupFillet in Stage V5d covers 1-edge, 8-edge (face ring + 4 side edges), and 12-edge (inward all-edge) box topologies; selected "
                           + std::to_string(sel_pairs.size()) + " edges unsupported");

    int64_t fmin[3] = {wmin[0], wmin[1], wmin[2]};
    int64_t fmax[3] = {wmax[0], wmax[1], wmax[2]};
    if (mode == BREP_VKFILLET_MODE_ROUNDED) {
        for (int k = 0; k < 3; k++) { fmin[k] += r_grid; fmax[k] -= r_grid; }
    }

    vkstrict::StrictFilletShell fsh;
    if (!vkstrict::produce_filleted_box_world(fmin, fmax, r_grid, mode, (int64_t)tsd, perm_w2c, fsh, err))
        return err_msg(group.m_local_operation_messages, err);

    auto mod = std::make_shared<SolidModelStrictVerified>();
    mod->m_fillet_acc = std::move(fsh);
    mod->m_has_fillet = mod->m_stats.wf_ok = mod->m_stats.dcel2d_ok = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    mod->finish(doc, group, calls0);
    return mod;
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupPipe &g) {
    g.m_sweep_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    return v5d_detail::create_freeform_pipe(doc, g, t0, calls0);
}
std::shared_ptr<const SolidModel> SolidModel::create(const Document &doc, GroupLoft &g) {
    g.m_loft_messages.clear();
    auto t0 = std::chrono::steady_clock::now(); const uint64_t calls0 = vkstrict::total_x64_calls();
    return v5d_detail::create_freeform_loft(doc, g, t0, calls0);
}

bool SolidModelStrictVerified::project_models_hlr(std::vector<const SolidModel *> models, const glm::dvec3 &origin,
                                                  const glm::dquat &normal, vkstrict::HlrResult &out, std::string &err) {
    if (!finite_v3(origin) || !std::isfinite(normal.w) || !std::isfinite(normal.x)
        || !std::isfinite(normal.y) || !std::isfinite(normal.z))
        return vkstrict::fail(err, "non-finite HLR projection origin or camera quaternion");
    double qlen = glm::length(normal);
    if (!(qlen > 1e-9)) return vkstrict::fail(err, "zero HLR camera quaternion");
    glm::dquat q = normal / qlen;
    glm::dvec3 wu = glm::rotate(q, glm::dvec3(1.0, 0.0, 0.0));
    glm::dvec3 wv = glm::rotate(q, glm::dvec3(0.0, 1.0, 0.0));
    glm::dvec3 wd = glm::rotate(q, glm::dvec3(0.0, 0.0, 1.0));
    std::vector<const StrictShell *> shells;
    std::vector<const vkstrict::StrictAnalyticSolid *> an_solids;
    std::vector<vkstrict::StrictAnalyticSolid> promoted_fillets;
    shells.reserve(models.size());
    for (const SolidModel *m : models) {
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(m);
        if (!sv || !sv->has_valid_solid()) continue;
        if (sv->m_has_freeform)
            return vkstrict::fail(err, "HLR projection on freeform NURBS solid unsupported in strict mode");
        if (sv->m_has_analytic_acc && sv->m_analytic_acc.valid()) {
            an_solids.push_back(&sv->m_analytic_acc);
        } else if (sv->m_has_fillet && sv->m_fillet_acc.valid()) {
            vkstrict::StrictAnalyticSolid prom;
            if (!vkstrict::promote_fillet_shell_to_analytic(sv->m_fillet_acc, prom, err)) return false;
            promoted_fillets.push_back(std::move(prom));
        } else if (sv->m_has_acc && sv->m_shell_acc.valid()) {
            shells.push_back(&sv->m_shell_acc);
        }
    }
    for (const auto &pf : promoted_fillets) an_solids.push_back(&pf);
    const double o_arr[3] = {origin.x, origin.y, origin.z};
    const double u_arr[3] = {wu.x, wu.y, wu.z};
    const double v_arr[3] = {wv.x, wv.y, wv.z};
    const double d_arr[3] = {wd.x, wd.y, wd.z};
    if (!an_solids.empty()) {
        out = {};
        for (const auto *as : an_solids) {
            vkstrict::HlrResult sub{};
            if (!vkstrict::run_curved_hlr_v2(*as, o_arr, u_arr, v_arr, d_arr, true, sub, err)) return false;
            out.segs.insert(out.segs.end(), sub.segs.begin(), sub.segs.end());
            out.n_visible += sub.n_visible;
            out.n_hidden += sub.n_hidden;
        }
        if (!shells.empty()) {
            vkstrict::HlrResult psub{};
            if (!vkstrict::run_hlr_shells(shells, o_arr, u_arr, v_arr, d_arr, true, true, psub, err))
                return false;
            out.segs.insert(out.segs.end(), psub.segs.begin(), psub.segs.end());
            out.n_visible += psub.n_visible;
            out.n_hidden += psub.n_hidden;
        }
        return !out.segs.empty();
    }
    if (shells.empty()) return vkstrict::fail(err, "no valid strict solids to project");
    return vkstrict::run_hlr_shells(shells, o_arr, u_arr, v_arr, d_arr, true, true, out, err);
}

void SolidModel::export_projections(const std::filesystem::path &path, std::vector<const SolidModel *> models,
                                    const glm::dvec3 &origin, const glm::dquat &normal) {
    vkstrict::HlrResult res; std::string err;
    if (!SolidModelStrictVerified::project_models_hlr(std::move(models), origin, normal, res, err))
        throw std::runtime_error("SolidModel::export_projections: " + err);
    std::string ext = path.extension().string();
    std::transform(ext.begin(), ext.end(), ext.begin(), [](unsigned char c) { return (char)std::tolower(c); });
    bool ok = (ext == ".dxf") ? vkstrict::export_hlr_dxf(res, path, err) : vkstrict::export_hlr_svg(res, path, err);
    if (!ok) throw std::runtime_error("SolidModel::export_projections: " + err);
}

struct STEPExporter::Impl { std::string assy_name; struct Entry { std::string name; const SolidModel *model; Color color; }; std::vector<Entry> entries; };
STEPExporter::STEPExporter(const char *n) : m_impl(std::make_unique<Impl>()) { m_impl->assy_name = (n && n[0]) ? n : "Dune3D_StrictVerified"; }
STEPExporter::~STEPExporter() = default;
void STEPExporter::add_model(const char *n, const SolidModel &m, const Color &c) { if (m.has_valid_solid()) m_impl->entries.push_back({(n && n[0]) ? n : "Body", &m, c}); }

void STEPExporter::write(const std::filesystem::path &path) const {
    if (m_impl->entries.empty()) throw std::runtime_error("STEPExporter::write: no valid solids");
    if (m_impl->entries.size() == 1) { m_impl->entries.front().model->export_step(path); return; }
    std::vector<std::string> body_lines; std::vector<uint32_t> solid_ids; uint32_t id_off = 100u;
    bool any_v3 = false;
    for (const auto &ent : m_impl->entries) {
        const auto *sv = dynamic_cast<const SolidModelStrictVerified *>(ent.model);
        std::vector<uint8_t> bytes; std::string err;
        const bool is_v3 = sv && sv->m_has_analytic_acc && !sv->m_has_fillet;
        if (is_v3) any_v3 = true;
        bool ok = sv && sv->has_valid_solid() && (sv->m_has_fillet
            ? vkstrict::export_fillet_step_bytes(sv->m_fillet_acc, BREP_STEP_FLAG_AP214, bytes, err)
            : is_v3
                ? vkstrict::export_analytic_step_bytes(sv->m_analytic_acc, BREP_STEP_FLAG_AP214, bytes, err)
                : vkstrict::export_step_bytes(sv->m_shell_acc, BREP_STEP_FLAG_AP214, bytes, err));
        if (!ok) throw std::runtime_error("STEPExporter::write: " + err);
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
            if (lid <= 17u || (is_v3 && lid == 18u && rhs.rfind("(GEOMETRIC_REPRESENTATION_CONTEXT(2)", 0) == 0)
                || rhs.rfind("ADVANCED_BREP_SHAPE_REPRESENTATION(", 0) == 0
                || rhs.rfind("SHAPE_DEFINITION_REPRESENTATION(", 0) == 0) continue;
            uint32_t nid = lid + id_off;
            if (rhs.rfind("MANIFOLD_SOLID_BREP(", 0) == 0 || rhs.rfind("BREP_WITH_VOIDS(", 0) == 0)
                solid_ids.push_back(nid);
            body_lines.push_back("#" + std::to_string(nid) + "=" + renumber_step_refs(rhs, id_off, is_v3));
        }
        id_off += max_id + 32u;
    }
    std::ostringstream oss; oss.imbue(std::locale::classic());
    std::vector<uint8_t> hdr(2048); vkstrict::count_x64();
    uint64_t hlen = leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > hdr.size()) throw std::runtime_error("STEPExporter::write: header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), (std::streamsize)hlen);
    if (any_v3)
        oss << "#18=(GEOMETRIC_REPRESENTATION_CONTEXT(2)PARAMETRIC_REPRESENTATION_CONTEXT()REPRESENTATION_CONTEXT('2D SPACE',''));\n";
    for (const auto &ln : body_lines) oss << ln << "\n";
    uint32_t absr = id_off + 1u, sdr = id_off + 2u;
    oss << "#" << absr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17";
    for (uint32_t sid : solid_ids) oss << ",#" << sid;
    oss << "),#13);\n#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << absr << ");\n";
    uint8_t ftr[64]{}; vkstrict::count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr)) throw std::runtime_error("STEPExporter::write: footer emit failed");
    oss.write(reinterpret_cast<const char *>(ftr), (std::streamsize)flen);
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
Result import(const std::filesystem::path &f) {
    Result res{};
    vkstrict::StrictImportedStepScene scene;
    std::string err;
    if (!vkstrict::import_step_file_verified(f, scene, err)) {
        Logger::log_warning("Verified NativeBRepStepImport failed on " + path_to_string(f) + ": " + err, Logger::Domain::IMPORT);
        return res;
    }
    vkstrict::StrictStepDisplayScene disp;
    vkstrict::build_imported_step_display(scene, disp);
    res.points.reserve(disp.points.size());
    for (const auto &p : disp.points) res.points.emplace_back(p[0], p[1], p[2]);
    res.edges.reserve(disp.edges.size());
    for (const auto &ev : disp.edges) {
        std::vector<Point> pts; pts.reserve(ev.size());
        for (const auto &p : ev) pts.emplace_back(p[0], p[1], p[2]);
        res.edges.push_back(std::move(pts));
    }
    for (const auto &sf : disp.faces) {
        face::Face df;
        df.color = face::Color(0.72f, 0.75f, 0.78f);
        df.vertices.reserve(sf.vertices.size());
        df.normals.reserve(sf.normals.size());
        df.triangle_indices.reserve(sf.tris.size());
        for (const auto &v : sf.vertices) df.vertices.emplace_back(v[0], v[1], v[2]);
        for (const auto &n : sf.normals) df.normals.emplace_back(n[0], n[1], n[2]);
        for (const auto &t : sf.tris) df.triangle_indices.emplace_back(t[0], t[1], t[2]);
        res.faces.push_back(std::move(df));
    }
    res.shapes = std::make_shared<Shapes>();
    Logger::log_info("Verified NativeBRepStepImport loaded " + path_to_string(f)
                     + " (" + std::to_string(scene.solids.size()) + " solids, "
                     + std::to_string(scene.faces.size()) + " faces, "
                     + std::to_string(scene.verts.size()) + " verts, 0 OCCT)",
                     Logger::Domain::IMPORT);
    return res;
}
std::shared_ptr<const Shapes> import_shapes(const std::filesystem::path &f) {
    vkstrict::StrictImportedStepScene scene;
    std::string err;
    if (!vkstrict::import_step_file_verified(f, scene, err)) {
        Logger::log_warning("Verified NativeBRepStepImport shapes failed on " + path_to_string(f) + ": " + err, Logger::Domain::IMPORT);
        return nullptr;
    }
    return std::make_shared<Shapes>();
}
} // namespace STEPImporter

} // namespace dune3d
