/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Exact Algebraic Profile & Transform Builders for Dune 3D's `SolidModelVerified`:
 *   - Mixed Line2D + EntityArc2D + EntityCircle2D multi-loop `GroupExtrude`
 *     (`brep_make_extrude_profile_rat` + `brep_prof_snap_arc_f64`)
 *   - General Polygon + Arc `GroupLathe` (360 deg) & `GroupRevolve` (partial angle,
 *     SINGLE / OFFSET / OFFSET_SYMMETRIC modes with exact planar caps)
 *     (`brep_make_revolve_profile_rat` + `brep_revolve_angle_from_deg`)
 *   - Native `GroupLinearArray` (`brep_make_linear_array_rat`, SINGLE/BODY/RANGE)
 *   - Native `GroupMirrorHV` (`brep_make_mirror_plane_rat`, det = -1,
 *     Horizontal & Vertical, m_include_source = false/true)
 */
#include "solid_model_verified_internal.hpp"

#include "canvas/color_palette.hpp"
#include "document/document.hpp"
#include "document/entity/entity.hpp"
#include "document/entity/entity_arc2d.hpp"
#include "document/entity/entity_bezier2d.hpp"
#include "document/entity/entity_circle2d.hpp"
#include "document/entity/entity_line2d.hpp"
#include "document/entity/entity_workplane.hpp"
#include "document/group/group.hpp"
#include "document/group/group_extrude.hpp"
#include "document/group/group_lathe.hpp"
#include "document/group/group_linear_array.hpp"
#include "document/group/group_mirror_hv.hpp"
#include "document/group/group_polar_array.hpp"
#include "document/group/group_revolve.hpp"
#include "preferences/preferences.hpp"
#include "util/paths.hpp"

extern "C" {
#include "brep_profiles.h"
}

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <vector>

namespace dune3d {

namespace {

constexpr i64 kSnapMaxDen = 1000000LL;
constexpr double kSnapTol = 1e-9;

double signed_area_2d(const std::vector<glm::dvec2> &pts)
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

bool point_in_poly_2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts)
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

struct Seg2D {
    bool is_arc = false;
    glm::dvec2 p0{0, 0};
    glm::dvec2 p1{0, 0};
    glm::dvec2 center{0, 0};
    bool ccw = true;
    u64 face_entity = 0ULL;
};

struct ProfLoop2D {
    bool is_circle = false;
    glm::dvec2 center{0, 0};
    double radius = 0.0;
    u64 circle_entity = 0ULL;
    std::vector<Seg2D> segs;
    std::vector<glm::dvec2> sample_poly;
    int depth = 0;
    int parent = -1;
};

void build_sample_poly(ProfLoop2D &lp)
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
        if (!s.is_arc) {
            lp.sample_poly.push_back(s.p0);
        }
        else {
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
    }
}

void reverse_prof_loop(ProfLoop2D &lp)
{
    if (lp.is_circle)
        return;
    std::reverse(lp.segs.begin(), lp.segs.end());
    for (auto &s : lp.segs) {
        std::swap(s.p0, s.p1);
        if (s.is_arc)
            s.ccw = !s.ccw;
    }
    build_sample_poly(lp);
}

bool point_in_prof_loop(const glm::dvec2 &p, const ProfLoop2D &lp)
{
    if (lp.is_circle)
        return glm::length(p - lp.center) < lp.radius - 1e-7;
    return point_in_poly_2d(p, lp.sample_poly);
}

glm::dvec2 prof_loop_sample_pt(const ProfLoop2D &lp)
{
    if (lp.is_circle)
        return lp.center + glm::dvec2(lp.radius, 0.0);
    if (!lp.sample_poly.empty())
        return lp.sample_poly.front();
    return lp.segs.front().p0;
}

bool edge_transform_flips_2d(const paths::Edge &edge)
{
    if (!edge.transform_fn)
        return false;
    const glm::dvec2 o = edge.transform({0.0, 0.0});
    const glm::dvec2 ex = edge.transform({1.0, 0.0}) - o;
    const glm::dvec2 ey = edge.transform({0.0, 1.0}) - o;
    return (ex.x * ey.y - ex.y * ey.x) < 0.0;
}

/* Extract closed 2D loops (mixing EntityLine2D, EntityArc2D, EntityCircle2D) with a custom
 * 2D affine projection `map_pt` and `map_flips_orient` flag (e.g. workplane -> (r, z)). */
template <typename MapFn>
bool extract_prof_loops(const paths::Paths &paths, u32 grp_tag, MapFn &&map_pt, bool map_flips_orient,
                        std::vector<ProfLoop2D> &loops, std::string &fallback_reason)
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
                    fallback_reason = "degenerate circle radius";
                    return false;
                }
                ProfLoop2D lp{};
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                lp.circle_entity = verified_detail::uuid_ent64(circle->m_uuid, (u64)grp_tag);
                build_sample_poly(lp);
                loops.push_back(std::move(lp));
                continue;
            }
            if (auto arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                glm::dvec2 p0 = map_pt(edge.transform(arc->m_from));
                glm::dvec2 p1 = map_pt(edge.transform(arc->m_to));
                double r = glm::length(p0 - c);
                if (r < 1e-6 || glm::length(p1 - p0) > 1e-5) {
                    fallback_reason = "open single-arc contour";
                    return false;
                }
                ProfLoop2D lp{};
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                lp.circle_entity = verified_detail::uuid_ent64(arc->m_uuid, (u64)grp_tag);
                build_sample_poly(lp);
                loops.push_back(std::move(lp));
                continue;
            }
            continue;
        }

        if (path.size() < 2)
            continue;

        ProfLoop2D lp{};
        lp.is_circle = false;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (edge.entity.of_type(Entity::Type::BEZIER_2D)) {
                fallback_reason = "bezier contour";
                return false;
            }
            if (!edge.entity.of_type(Entity::Type::LINE_2D, Entity::Type::ARC_2D)) {
                fallback_reason = "unsupported 2D entity in contour";
                return false;
            }
            const unsigned int pt0 = node.get_pt_for_edge(edge);
            const unsigned int pt1 = (pt0 == 1u) ? 2u : 1u;
            glm::dvec2 p0 = map_pt(paths::Paths::get_pt(edge.entity, pt0, edge.transform_fn));
            glm::dvec2 p1 = map_pt(paths::Paths::get_pt(edge.entity, pt1, edge.transform_fn));
            const u64 ent = verified_detail::uuid_ent64(edge.entity.m_uuid, (u64)grp_tag);

            if (auto arc = dynamic_cast<const EntityArc2D *>(&edge.entity)) {
                glm::dvec2 c = map_pt(edge.transform(arc->m_center));
                double r0 = glm::length(p0 - c);
                double r1 = glm::length(p1 - c);
                if (r0 < 1e-6 || r1 < 1e-6 || std::abs(r0 - r1) > 1e-3 * std::max(1.0, r0)) {
                    fallback_reason = "degenerate circular arc";
                    return false;
                }
                if (glm::length(p1 - p0) < 1e-7)
                    continue;
                bool ccw = (pt0 == 1u);
                if (edge_transform_flips_2d(edge))
                    ccw = !ccw;
                if (map_flips_orient)
                    ccw = !ccw;
                Seg2D s{};
                s.is_arc = true;
                s.p0 = p0;
                s.p1 = p1;
                s.center = c;
                s.ccw = ccw;
                s.face_entity = ent;
                lp.segs.push_back(s);
            }
            else {
                if (glm::length(p1 - p0) < 1e-7)
                    continue;
                Seg2D s{};
                s.is_arc = false;
                s.p0 = p0;
                s.p1 = p1;
                s.face_entity = ent;
                lp.segs.push_back(s);
            }
        }
        if (lp.segs.size() < 2)
            continue;
        build_sample_poly(lp);
        double area = signed_area_2d(lp.sample_poly);
        if (std::abs(area) < 1e-9) {
            fallback_reason = "degenerate zero-area profile";
            return false;
        }
        if (area < 0.0)
            reverse_prof_loop(lp);
        loops.push_back(std::move(lp));
    }
    if (loops.empty()) {
        fallback_reason = "no valid closed profile loops";
        return false;
    }
    return true;
}

/* RAII container holding owned BrepProfSeg2D / BrepProfLoop2D arrays for brep_profiles calls */
struct OwnedProfLoop {
    bool is_circle = false;
    bool is_hole = false;
    std::vector<BrepProfSeg2D> segs;
    BrepProfLoop2D cloop{};
    bool cloop_inited = false;

    ~OwnedProfLoop()
    {
        for (auto &s : segs)
            brep_prof_seg_clear(&s);
        if (cloop_inited)
            brep_prof_loop_clear(&cloop);
    }
};

bool populate_owned_prof_loop(const ProfLoop2D &src, bool is_hole, OwnedProfLoop &dst)
{
    dst.is_circle = src.is_circle;
    dst.is_hole = is_hole;
    if (src.is_circle) {
        brep_prof_loop_init(&dst.cloop, BREP_PROF_LOOP_CIRCLE, is_hole);
        dst.cloop_inited = true;
        br_snap_from_double(&dst.cloop.cu, src.center.x, kSnapMaxDen, kSnapTol);
        br_snap_from_double(&dst.cloop.cv, src.center.y, kSnapMaxDen, kSnapTol);
        br_snap_from_double(&dst.cloop.radius, src.radius, kSnapMaxDen, kSnapTol);
        dst.cloop.circle_face_entity = src.circle_entity;
        return dst.cloop.radius.num.sign > 0;
    }

    ProfLoop2D oriented = src;
    if (is_hole)
        reverse_prof_loop(oriented);

    const size_t n = oriented.segs.size();
    if (n >= 2) {
        /* Rotate loop start to follow a LINE segment when one exists so arc-to-arc chains
         * (e.g. wrap-around [ARC0, LINE1, ARC2]) are always anchored contiguously! */
        for (size_t k = 0; k < n; k++) {
            if (!oriented.segs[k].is_arc) {
                std::rotate(oriented.segs.begin(), oriented.segs.begin() + ((k + 1) % n), oriented.segs.end());
                break;
            }
        }
    }

    dst.segs.resize(n);
    for (size_t i = 0; i < n; i++)
        brep_prof_seg_init(&dst.segs[i]);

    for (size_t i = 0; i < n; i++) {
        const Seg2D &s = oriented.segs[i];
        /* Use the exact previous segment's snapped endpoint for seamless closure */
        const glm::dvec2 p0 = s.p0;
        const glm::dvec2 p1 = oriented.segs[(i + 1) % n].p0;
        if (s.is_arc) {
            bool prev_was_arc = (i > 0 && oriented.segs[i - 1].is_arc);
            bool ok_arc = false;
            if (prev_was_arc) {
                const glm::dvec2 prev_end(br_to_double(&dst.segs[i - 1].u1), br_to_double(&dst.segs[i - 1].v1));
                const double prev_drift = glm::length(prev_end - p0);
                const double anc_tol = std::max(kSnapTol, 2.0 * prev_drift + 1e-9);
                ok_arc = brep_prof_snap_arc_anchored_start_f64(&dst.segs[i], &dst.segs[i - 1].u1, &dst.segs[i - 1].v1,
                                                               p1.x, p1.y, s.center.x, s.center.y, s.ccw, s.face_entity,
                                                               kSnapMaxDen, anc_tol);
            }
            else {
                ok_arc = brep_prof_snap_arc_f64(&dst.segs[i], p0.x, p0.y, p1.x, p1.y, s.center.x, s.center.y, s.ccw,
                                                s.face_entity, kSnapMaxDen, kSnapTol);
            }
            if (!ok_arc)
                return false;
        }
        else {
            BrepBigRat u0{}, v0{}, u1{}, v1{};
            br_init(&u0);
            br_init(&v0);
            br_init(&u1);
            br_init(&v1);
            br_snap_from_double(&u0, p0.x, kSnapMaxDen, kSnapTol);
            br_snap_from_double(&v0, p0.y, kSnapMaxDen, kSnapTol);
            br_snap_from_double(&u1, p1.x, kSnapMaxDen, kSnapTol);
            br_snap_from_double(&v1, p1.y, kSnapMaxDen, kSnapTol);
            brep_prof_seg_set_line_rat(&dst.segs[i], &u0, &v0, &u1, &v1, s.face_entity);
            br_clear(&u0);
            br_clear(&v0);
            br_clear(&u1);
            br_clear(&v1);
        }
    }
    /* Sew adjacent line endpoints bit-identically onto Cayley-snapped non-90-deg arc endpoints! */
    if (!brep_prof_sew_loop_segments(dst.segs.data(), (u32)n))
        return false;

    brep_prof_loop_init(&dst.cloop, BREP_PROF_LOOP_SEGMENTS, is_hole);
    dst.cloop_inited = true;
    dst.cloop.n_segs = (u32)n;
    dst.cloop.segs = dst.segs.data();
    return true;
}

bool build_island_extrude_profile(const ProfLoop2D &outer, const std::vector<const ProfLoop2D *> &holes,
                                  const verified_detail::ExactFrameNf &frame, double z0, double z1, u64 bot_ent,
                                  u64 top_ent, u32 user_color, u32 user_tag, BrepShell &world_sh)
{
    if (z1 <= z0 + 1e-9)
        return false;

    const size_t n_loops = 1 + holes.size();
    std::vector<OwnedProfLoop> owned(n_loops);
    if (!populate_owned_prof_loop(outer, false, owned[0]))
        return false;
    for (size_t h = 0; h < holes.size(); h++) {
        if (!populate_owned_prof_loop(*holes[h], true, owned[1 + h]))
            return false;
    }

    std::vector<BrepProfLoop2D> c_loops(n_loops);
    for (size_t i = 0; i < n_loops; i++)
        c_loops[i] = owned[i].cloop;

    BrepBigRat rz0{}, rz1{};
    brep_common::init_coord_rat(&rz0, z0);
    brep_common::init_coord_rat(&rz1, z1);

    bool ok = false;
    if (frame.has_rat_frame) {
        BrepBigRat tbot[3]{}, ttop[3]{};
        for (int c = 0; c < 3; c++) {
            br_init(&tbot[c]);
            br_init(&ttop[c]);
            br_mul(&tbot[c], &rz0, &frame.rat_n[c]);
            br_mul(&ttop[c], &rz1, &frame.rat_n[c]);
        }
        u64 rc = brep_make_extrude_profile_rat(&world_sh, frame.rat_origin, frame.rat_u, frame.rat_v, frame.rat_n, tbot,
                                               ttop, c_loops.data(), (u32)n_loops, bot_ent, top_ent, user_color,
                                               user_tag);
        for (int c = 0; c < 3; c++) {
            br_clear(&tbot[c]);
            br_clear(&ttop[c]);
        }
        ok = (rc == BREP_OK && world_sh.n_faces > 0);
        if (!ok)
            brep_shell_free(&world_sh);
    }
    else {
        BrepBigRat zero3[3]{}, ex3[3]{}, ey3[3]{}, ez3[3]{}, tbot[3]{}, ttop[3]{};
        for (int c = 0; c < 3; c++) {
            br_init(&zero3[c]);
            br_init(&ex3[c]);
            br_init(&ey3[c]);
            br_init(&ez3[c]);
            br_init(&tbot[c]);
            br_init(&ttop[c]);
            br_set_i64(&zero3[c], 0, 1);
            br_set_i64(&ex3[c], (c == 0) ? 1 : 0, 1);
            br_set_i64(&ey3[c], (c == 1) ? 1 : 0, 1);
            br_set_i64(&ez3[c], (c == 2) ? 1 : 0, 1);
            br_set_i64(&tbot[c], 0, 1);
            br_set_i64(&ttop[c], 0, 1);
        }
        br_copy(&tbot[2], &rz0);
        br_copy(&ttop[2], &rz1);

        BrepShell local_sh{};
        u64 rc = brep_make_extrude_profile_rat(&local_sh, zero3, ex3, ey3, ez3, tbot, ttop, c_loops.data(),
                                               (u32)n_loops, bot_ent, top_ent, user_color, user_tag);
        for (int c = 0; c < 3; c++) {
            br_clear(&zero3[c]);
            br_clear(&ex3[c]);
            br_clear(&ey3[c]);
            br_clear(&ez3[c]);
            br_clear(&tbot[c]);
            br_clear(&ttop[c]);
        }
        if (rc == BREP_OK && local_sh.n_faces > 0) {
            if (frame.is_identity && frame.nf.deg == 1u) {
                world_sh = local_sh;
                ok = true;
            }
            else {
                u64 trc = brep_shell_transform_field(&world_sh, &local_sh, &frame.nf, frame.rot, &frame.origin);
                brep_shell_free(&local_sh);
                ok = (trc == BREP_OK && world_sh.n_faces > 0);
                if (!ok)
                    brep_shell_free(&world_sh);
            }
        }
        else {
            brep_shell_free(&local_sh);
        }
    }

    br_clear(&rz0);
    br_clear(&rz1);
    return ok;
}

/* Extract the source BrepShell for GroupReplicate (SINGLE / BODY / RANGE), failing cleanly if any source is OCC */
bool extract_replicate_source_shell(const Document &doc, GroupReplicate &group, BrepCtx &ctx, BrepShell &src_out,
                                    std::string &fallback_reason)
{
    if (group.m_sources == GroupReplicate::Sources::SINGLE || group.m_sources == GroupReplicate::Sources::BODY) {
        const auto *source_group = dynamic_cast<const IGroupSolidModel *>(&doc.get_group(group.m_source_group));
        if (!source_group) {
            fallback_reason = "no source solid model group";
            return false;
        }
        if (group.m_sources == GroupReplicate::Sources::SINGLE)
            group.m_operation = source_group->get_operation();

        const auto *src_v = dynamic_cast<const SolidModelVerified *>(source_group->get_solid_model());
        if (!src_v || !src_v->has_valid_solid()) {
            fallback_reason = "source solid is SolidModelOcc or empty";
            return false;
        }
        const bool use_single = (group.m_sources == GroupReplicate::Sources::SINGLE && src_v->m_has_shell
                                 && src_v->m_shell.n_faces > 0);
        if (!use_single && !src_v->m_deferred_occ_ops.empty()) {
            fallback_reason = "replicate source carries deferred OCCT ops";
            return false;
        }
        const BrepShell *pick = use_single ? &src_v->m_shell : &src_v->m_shell_acc;
        u64 rc = brep_common::copy_shell_identity(&src_out, pick);
        if (rc != BREP_OK || src_out.n_faces == 0) {
            brep_shell_free(&src_out);
            fallback_reason = "source shell copy failed";
            return false;
        }
        return true;
    }

    /* GroupReplicate::Sources::RANGE */
    bool has = false;
    BrepShell acc{};
    for (const auto *sg : group.get_source_groups_sorted(doc)) {
        const auto *sgs = dynamic_cast<const IGroupSolidModel *>(sg);
        if (!sgs)
            continue;
        const auto *sm = sgs->get_solid_model();
        if (!sm)
            continue;
        const auto *sv = dynamic_cast<const SolidModelVerified *>(sm);
        if (!sv) {
            if (has)
                brep_shell_free(&acc);
            fallback_reason = "range contains SolidModelOcc";
            return false;
        }
        if (!sv->m_deferred_occ_ops.empty() && !sv->m_has_shell) {
            if (has)
                brep_shell_free(&acc);
            fallback_reason = "range contains deferred OCCT ops";
            return false;
        }
        if (!sv->m_has_shell || sv->m_shell.n_faces == 0)
            continue;
        if (!has) {
            if (brep_common::copy_shell_identity(&acc, &sv->m_shell) != BREP_OK) {
                brep_shell_free(&acc);
                fallback_reason = "range source copy failed";
                return false;
            }
            has = true;
        }
        else {
            BrepShell nxt{};
            BrepBoolWitness wit{};
            brep_witness_init(&wit);
            u64 op = verified_detail::op_to_brep(sgs->get_operation());
            u64 rc = brep_boolean_exec(&ctx, &nxt, &wit, &acc, &sv->m_shell, op);
            BrepCertReport rep{};
            u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt, &acc, &sv->m_shell)
                                      : BREP_ERR_CERT_FAIL;
            brep_witness_free(&wit);
            brep_shell_free(&acc);
            if (rc != BREP_OK || crc != BREP_OK) {
                brep_shell_free(&nxt);
                fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "range source boolean failed";
                return false;
            }
            acc = nxt;
        }
    }
    if (!has || acc.n_faces == 0) {
        if (has)
            brep_shell_free(&acc);
        fallback_reason = "empty range source";
        return false;
    }
    src_out = acc;
    return true;
}

} // namespace

namespace verified_detail {

ResolvedPredecessor resolve_predecessor_non_cascading(const Document &doc, const Group &group,
                                                      IGroupSolidModel::Operation cur_op, const BrepShell &feature_sh,
                                                      BrepCtx &ctx, std::string &fallback_reason)
{
    ResolvedPredecessor res{};
    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    if (!last_solid) {
        res.kind = PredKind::NONE;
        return res;
    }

    auto all_deferred_commutable_and_disjoint = [&](const std::vector<SolidModelVerified::DeferredOccOp> &dops) {
        if (!is_commutable_op(cur_op))
            return false;
        for (const auto &dop : dops) {
            if (!is_commutable_op(dop.op) || dop.shape.IsNull()
                || !SolidModelVerified::shell_occ_bbox_disjoint(feature_sh, dop.shape, 1e-4)) {
                return false;
            }
        }
        return true;
    };

    if (const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid)) {
        if (last_v->m_deferred_occ_ops.empty()) {
            res.kind = PredKind::VERIFIED_DIRECT;
            res.verified_trunk = last_v;
            return res;
        }
        /* Predecessor already carries deferred OCCT ops: MUST verify cur_op in {UNION, DIFFERENCE}
         * AND strict disjointness of feature_sh against EVERY existing deferred op! */
        if (all_deferred_commutable_and_disjoint(last_v->m_deferred_occ_ops)) {
            res.kind = PredKind::COMMUTED_DISJOINT;
            res.verified_trunk = last_v;
            res.deferred_ops = last_v->m_deferred_occ_ops;
            res.skipped_occ_count = (uint32_t)res.deferred_ops.size();
            return res;
        }
        std::string reingest_reason;
        const TopoDS_Shape &occ_acc = last_v->get_occ_shape_acc();
        if (!occ_acc.IsNull()
            && SolidModelVerified::try_reingest_occ_shape(occ_acc, ctx, res.reingested_shell, reingest_reason)) {
            res.kind = PredKind::REINGESTED_OCC;
            res.has_reingested_shell = true;
            return res;
        }
        res.kind = PredKind::BLOCKED;
        fallback_reason = !is_commutable_op(cur_op)
                                  ? ("non-commutable INTERSECTION with deferred OCCT ops (" + reingest_reason + ")")
                                  : ("feature overlaps deferred OCCT op (" + reingest_reason + ")");
        return res;
    }

    const auto *this_body = &group.find_body(doc).body;

    /* Collect all prior solid-model groups in the same body in chronological order */
    std::vector<const IGroupSolidModel *> body_solids;
    for (const auto *gr : doc.get_groups_sorted()) {
        if (gr->m_uuid == group.m_uuid)
            break;
        if (const auto *gs = dynamic_cast<const IGroupSolidModel *>(gr)) {
            if (gs->get_solid_model() && gs->get_solid_model()->has_valid_solid()
                && &gr->find_body(doc).body == this_body) {
                body_solids.push_back(gs);
            }
        }
    }

    /* Locate the most recent SolidModelVerified trunk V_k before the trailing SolidModelOcc suffix */
    int last_v_idx = -1;
    for (int i = (int)body_solids.size() - 1; i >= 0; i--) {
        if (dynamic_cast<const SolidModelVerified *>(body_solids[i]->get_solid_model())) {
            last_v_idx = i;
            break;
        }
    }

    /* Tier 2: Disjoint-Boolean Commutation past intervening localized SolidModelOcc features!
     * Strictly restricted to {UNION, DIFFERENCE} for BOTH cur_op and every deferred/intervening op! */
    if (last_v_idx >= 0 && is_commutable_op(cur_op)) {
        const auto *trunk_v = dynamic_cast<const SolidModelVerified *>(body_solids[last_v_idx]->get_solid_model());
        bool all_disjoint = all_deferred_commutable_and_disjoint(trunk_v->m_deferred_occ_ops);
        std::vector<SolidModelVerified::DeferredOccOp> defs = trunk_v->m_deferred_occ_ops;
        uint32_t new_occ_cnt = 0;
        for (size_t i = (size_t)last_v_idx + 1; all_disjoint && i < body_solids.size(); i++) {
            const auto *sm = body_solids[i]->get_solid_model();
            const auto op_i = body_solids[i]->get_operation();
            const TopoDS_Shape &delta_sh = sm->get_occ_shape();
            if (!is_commutable_op(op_i) || delta_sh.IsNull()
                || !SolidModelVerified::shell_occ_bbox_disjoint(feature_sh, delta_sh, 1e-4)) {
                all_disjoint = false;
                break;
            }
            defs.push_back({delta_sh, op_i});
            new_occ_cnt++;
        }
        if (all_disjoint && new_occ_cnt > 0) {
            res.kind = PredKind::COMMUTED_DISJOINT;
            res.verified_trunk = trunk_v;
            res.skipped_occ_count = (uint32_t)defs.size();
            res.deferred_ops = std::move(defs);
            return res;
        }
    }

    /* Tier 3: Exact Analytical Face Re-Ingestion from last_solid->get_occ_shape_acc()! */
    std::string reingest_reason;
    const TopoDS_Shape &occ_acc = last_solid->get_occ_shape_acc();
    if (!occ_acc.IsNull()
        && SolidModelVerified::try_reingest_occ_shape(occ_acc, ctx, res.reingested_shell, reingest_reason)) {
        res.kind = PredKind::REINGESTED_OCC;
        res.has_reingested_shell = true;
        return res;
    }

    res.kind = PredKind::BLOCKED;
    fallback_reason = !is_commutable_op(cur_op)
                              ? ("non-commutable INTERSECTION past SolidModelOcc (" + reingest_reason
                                 + "; feature m_shell individually x64-certified)")
                              : ("overlapping non-analytical SolidModelOcc predecessor (" + reingest_reason
                                 + "; feature m_shell individually x64-certified)");
    return res;
}

std::shared_ptr<SolidModelVerified> finalize_feature_model(
        const Document &doc, const Group &group, IGroupSolidModel::Operation op, BrepShell &feature_sh, BrepCtx &ctx,
        std::chrono::steady_clock::time_point t0, bool used_multiloop, bool used_shared_frame,
        std::string &fallback_reason)
{
    /* Tier 1: ALWAYS x64-certify the current feature's own m_shell first, even if an upstream
     * feature fell back to SolidModelOcc! */
    if (!verify_shell_sheets_x64(ctx, feature_sh)) {
        brep_shell_free(&feature_sh);
        fallback_reason = "feature shell x64 sheet topology check failed";
        return nullptr;
    }

    /* Tier 2/3: Non-cascading predecessor resolution (also audits existing deferred OCCT ops!) */
    ResolvedPredecessor pred = resolve_predecessor_non_cascading(doc, group, op, feature_sh, ctx, fallback_reason);
    if (pred.kind == PredKind::BLOCKED) {
        brep_shell_free(&feature_sh);
        return nullptr;
    }

    const BrepShell *base_acc = nullptr;
    if ((pred.kind == PredKind::VERIFIED_DIRECT || pred.kind == PredKind::COMMUTED_DISJOINT) && pred.verified_trunk) {
        base_acc = &pred.verified_trunk->m_shell_acc;
    }
    else if (pred.kind == PredKind::REINGESTED_OCC && pred.has_reingested_shell) {
        base_acc = &pred.reingested_shell;
    }

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell = feature_sh;
    mod->m_has_shell = true;
    mod->m_stats.used_multiloop_extrude = used_multiloop;
    mod->m_stats.used_shared_face_frame = used_shared_frame;
    mod->m_stats.isolated_from_occ = (pred.kind == PredKind::COMMUTED_DISJOINT);
    mod->m_stats.commuted_occ_count = pred.skipped_occ_count;
    mod->m_stats.reingested_from_occ = (pred.kind == PredKind::REINGESTED_OCC);
    mod->m_deferred_occ_ops = std::move(pred.deferred_ops);

    if (!base_acc) {
        brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
        auto tc0 = std::chrono::steady_clock::now();
        bool topo_ok = verify_shell_sheets_x64(ctx, mod->m_shell_acc);
        auto tc1 = std::chrono::steady_clock::now();
        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.x64_sheet_topo_ok = topo_ok;
        mod->m_stats.cert_rc = topo_ok ? (int)BREP_OK : (int)BREP_ERR_CERT_FAIL;
        if (!topo_ok) {
            fallback_reason = "x64 sheet topology check failed";
            return nullptr;
        }
    }
    else {
        BrepBoolWitness wit{};
        brep_witness_init(&wit);
        u64 op_code = op_to_brep(op);
        u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, base_acc, &mod->m_shell, op_code);
        mod->m_has_acc = true;

        BrepCertReport rep{};
        auto tc0 = std::chrono::steady_clock::now();
        u64 crc = (rc == BREP_OK)
                          ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, base_acc, &mod->m_shell)
                          : BREP_ERR_CERT_FAIL;
        auto tc1 = std::chrono::steady_clock::now();

        mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
        mod->m_stats.cert_rc = (int)crc;
        mod->m_stats.wit_kind = (int)wit.kind;
        mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);
        brep_witness_free(&wit);

        if (rc != BREP_OK || crc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
            fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified boolean cert failed";
            return nullptr;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->finish(doc, group, ctx);

    if (!mod->m_stats.deferred_replay_ok) {
        fallback_reason = "deferred OCCT replay failed";
        return nullptr;
    }
    if (!mod->m_stats.x64_watertight_ok || (mod->m_deferred_occ_ops.empty() && mod->m_stats.naked_edges != 0)) {
        fallback_reason = "exported mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> try_create_extrude_profile(
        const Document &doc, GroupExtrude &group, const SolidModelVerified *last_v, const glm::dvec3 &wu,
        const glm::dvec3 &wv, const glm::dvec3 &wn, const glm::dvec3 &wrkpl_origin, double off_u, double off_v,
        double z0, double z1, const paths::Paths &paths, u32 grp_tag, u64 bot_ent, u64 top_ent, u32 user_color,
        std::chrono::steady_clock::time_point t0, std::string &fallback_reason)
{
    std::vector<ProfLoop2D> loops;
    auto map_uv = [off_u, off_v](const glm::dvec2 &p) { return p + glm::dvec2(off_u, off_v); };
    if (!extract_prof_loops(paths, grp_tag, map_uv, false, loops, fallback_reason))
        return nullptr;

    /* Even-Odd nesting depth + immediate enclosing parent */
    for (size_t i = 0; i < loops.size(); i++) {
        glm::dvec2 sample = prof_loop_sample_pt(loops[i]);
        int d = 0;
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && point_in_prof_loop(sample, loops[j]))
                d++;
        }
        loops[i].depth = d;
    }
    for (size_t i = 0; i < loops.size(); i++) {
        if (loops[i].depth == 0)
            continue;
        glm::dvec2 sample = prof_loop_sample_pt(loops[i]);
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && loops[j].depth == loops[i].depth - 1 && point_in_prof_loop(sample, loops[j])) {
                loops[i].parent = (int)j;
                break;
            }
        }
    }

    struct Island {
        size_t outer_idx = 0;
        std::vector<const ProfLoop2D *> holes;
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
            fallback_reason = "orphan hole loop in arc profile";
            return nullptr;
        }
    }
    if (islands.empty()) {
        fallback_reason = "no outer contour in arc profile";
        return nullptr;
    }

    ExactFrameNf frame{};
    if (!build_exact_frame_or_shared(last_v ? &last_v->m_shell_acc : nullptr, wrkpl_origin, wu, wv, wn, frame)) {
        fallback_reason = "non-rigid workplane frame for arc profile";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell feature_sh{};
    bool has_feature = false;
    bool used_multiloop = false;

    for (const auto &ig : islands) {
        if (!ig.holes.empty())
            used_multiloop = true;

        BrepShell island_sh{};
        if (!build_island_extrude_profile(loops[ig.outer_idx], ig.holes, frame, z0, z1, bot_ent, top_ent, user_color,
                                          grp_tag, island_sh)) {
            if (has_feature)
                brep_shell_free(&feature_sh);
            fallback_reason = "arc profile extrusion failed";
            return nullptr;
        }

        if (!has_feature) {
            feature_sh = island_sh;
            has_feature = true;
        }
        else {
            BrepShell next_sh{};
            BrepBoolWitness wit{};
            brep_witness_init(&wit);
            u64 rc = brep_boolean_exec(&ctx, &next_sh, &wit, &feature_sh, &island_sh, BREP_OP_UNION);
            BrepCertReport rep{};
            u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &next_sh, &feature_sh, &island_sh)
                                      : BREP_ERR_CERT_FAIL;
            brep_witness_free(&wit);
            brep_shell_free(&feature_sh);
            brep_shell_free(&island_sh);
            if (rc != BREP_OK || crc != BREP_OK) {
                brep_shell_free(&next_sh);
                fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "arc multi-island union failed";
                return nullptr;
            }
            feature_sh = next_sh;
        }
    }

    return finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, used_multiloop,
                                  frame.is_shared_face, fallback_reason);
}

std::shared_ptr<SolidModelVerified> try_create_circular_sweep_profile(
        const Document &doc, GroupCircularSweep &group, double start_deg, double sweep_deg, bool is_full_360,
        std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid);
    /* Non-cascading fallback isolation (Fix #3): never abort early when last_solid is SolidModelOcc;
     * always build & x64-certify feature m_shell and let finalize_feature_model resolve disjoint
     * commutation or analytical TopoDS_Shape re-ingestion! */

    if (!is_full_360 && std::abs(sweep_deg) < 1e-6) {
        fallback_reason = "zero revolve angle";
        return nullptr;
    }
    if (!is_full_360 && std::abs(sweep_deg) >= 360.0 - 1e-5) {
        is_full_360 = true;
        sweep_deg = 360.0;
    }

    const glm::dvec3 axis_origin = doc.get_point(group.m_origin);
    auto odir = group.get_direction(doc);
    if (!odir || glm::length(*odir) < 1e-9) {
        fallback_reason = "no revolve axis";
        return nullptr;
    }
    glm::dvec3 axis_dir = glm::normalize(*odir);

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());

    if (std::abs(glm::dot(axis_dir, wn)) > 1e-6 || std::abs(glm::dot(axis_origin - wrkpl.m_origin, wn)) > 1e-5) {
        fallback_reason = "revolve axis not in sketch workplane";
        return nullptr;
    }

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) {
        fallback_reason = "empty revolve sketch";
        return nullptr;
    }

    /* Handle negative sweep angle by flipping axis_dir (keeps positive CCW sweep around axis_dir) */
    if (!is_full_360 && sweep_deg < 0.0) {
        axis_dir = -axis_dir;
        sweep_deg = -sweep_deg;
        start_deg = -start_deg;
    }

    /* Orthonormal revolution basis (r_dir, t_dir, axis_dir) with r_dir x t_dir == +axis_dir */
    glm::dvec3 r_dir = glm::normalize(glm::cross(wn, axis_dir));
    glm::dvec3 t_dir = glm::normalize(glm::cross(axis_dir, r_dir));

    /* Check orientation sign of (wu, wv) -> (r_dir, axis_dir) projection */
    double det_rz = glm::dot(wu, r_dir) * glm::dot(wv, axis_dir) - glm::dot(wu, axis_dir) * glm::dot(wv, r_dir);
    bool flips_orient = (det_rz < 0.0);

    auto project_rz = [&](const glm::dvec2 &p2) -> glm::dvec2 {
        glm::dvec3 p3 = wrkpl.transform(p2) - axis_origin;
        return {glm::dot(p3, r_dir), glm::dot(p3, axis_dir)};
    };

    const u32 grp_tag = uuid_tag32(group.m_uuid);
    std::vector<ProfLoop2D> loops;
    if (!extract_prof_loops(paths, grp_tag, project_rz, flips_orient, loops, fallback_reason))
        return nullptr;

    /* Determine radial half-plane sign; flip r_dir (and t_dir) if all points lie on r <= 0 */
    double rmin = std::numeric_limits<double>::infinity();
    double rmax = -std::numeric_limits<double>::infinity();
    for (const auto &lp : loops) {
        if (lp.is_circle) {
            rmin = std::min(rmin, lp.center.x - lp.radius);
            rmax = std::max(rmax, lp.center.x + lp.radius);
        }
        else {
            for (const auto &p : lp.sample_poly) {
                rmin = std::min(rmin, p.x);
                rmax = std::max(rmax, p.x);
            }
        }
    }
    if (rmax <= 1e-6 && rmin < -1e-6) {
        r_dir = -r_dir;
        t_dir = -t_dir;
        flips_orient = !flips_orient;
        if (!extract_prof_loops(paths, grp_tag, project_rz, flips_orient, loops, fallback_reason))
            return nullptr;
    }
    else if (rmin < -1e-5 && rmax > 1e-5) {
        fallback_reason = "revolve profile crosses axis";
        return nullptr;
    }

    /* Even-Odd nesting for outer + inner hole loops in (r, z) */
    for (size_t i = 0; i < loops.size(); i++) {
        glm::dvec2 sample = prof_loop_sample_pt(loops[i]);
        int d = 0;
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && point_in_prof_loop(sample, loops[j]))
                d++;
        }
        loops[i].depth = d;
    }
    for (size_t i = 0; i < loops.size(); i++) {
        if (loops[i].depth == 0)
            continue;
        glm::dvec2 sample = prof_loop_sample_pt(loops[i]);
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && loops[j].depth == loops[i].depth - 1 && point_in_prof_loop(sample, loops[j])) {
                loops[i].parent = (int)j;
                break;
            }
        }
    }

    /* Apply optional start_deg offset to (r_dir, t_dir) around axis_dir */
    if (!is_full_360 && std::abs(start_deg) > 1e-7) {
        const double rad = glm::radians(start_deg);
        const double c = std::cos(rad);
        const double s = std::sin(rad);
        glm::dvec3 r_rot = c * r_dir + s * t_dir;
        glm::dvec3 t_rot = -s * r_dir + c * t_dir;
        r_dir = glm::normalize(r_rot);
        t_dir = glm::normalize(t_rot);
    }

    BrepRevolveAngle ang{};
    brep_revolve_angle_init(&ang);
    if (is_full_360) {
        ang.kind = BREP_REVOLVE_FULL_360;
    }
    else if (!brep_revolve_angle_from_deg(&ang, sweep_deg, kSnapMaxDen, kSnapTol)) {
        brep_revolve_angle_clear(&ang);
        fallback_reason = "invalid revolve angle";
        return nullptr;
    }

    const u64 start_cap_ent = uuid_ent64(group.m_uuid, 0x57A87001ULL);
    const u64 end_cap_ent = uuid_ent64(group.m_uuid, 0xE11DCA02ULL);
    auto body_info = group.find_body(doc).body;
    const Color body_col = body_info.m_color
                                   ? *body_info.m_color
                                   : Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    const u32 user_color = pack_argb32(body_col);

    /* Build local canonical Z-revolve frame, then transform to world (sharing parent face frame if coplanar!) */
    BrepBigRat zero3[3]{}, ex3[3]{}, ey3[3]{}, ez3[3]{};
    for (int c = 0; c < 3; c++) {
        br_init(&zero3[c]);
        br_init(&ex3[c]);
        br_init(&ey3[c]);
        br_init(&ez3[c]);
        br_set_i64(&zero3[c], 0, 1);
        br_set_i64(&ex3[c], (c == 0) ? 1 : 0, 1);
        br_set_i64(&ey3[c], (c == 1) ? 1 : 0, 1);
        br_set_i64(&ez3[c], (c == 2) ? 1 : 0, 1);
    }

    struct Island {
        size_t outer_idx = 0;
        std::vector<const ProfLoop2D *> holes;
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
            for (int c = 0; c < 3; c++) {
                br_clear(&zero3[c]);
                br_clear(&ex3[c]);
                br_clear(&ey3[c]);
                br_clear(&ez3[c]);
            }
            brep_revolve_angle_clear(&ang);
            fallback_reason = "orphan hole in revolve profile";
            return nullptr;
        }
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell local_sh{};
    bool has_local = false;
    bool build_ok = !islands.empty();

    for (const auto &ig : islands) {
        if (!build_ok)
            break;
        const size_t n_loops = 1 + ig.holes.size();
        std::vector<OwnedProfLoop> owned(n_loops);
        if (!populate_owned_prof_loop(loops[ig.outer_idx], false, owned[0])) {
            build_ok = false;
            break;
        }
        for (size_t h = 0; h < ig.holes.size(); h++) {
            if (!populate_owned_prof_loop(*ig.holes[h], true, owned[1 + h])) {
                build_ok = false;
                break;
            }
        }
        if (!build_ok)
            break;

        std::vector<BrepProfLoop2D> c_loops(n_loops);
        for (size_t i = 0; i < n_loops; i++)
            c_loops[i] = owned[i].cloop;

        BrepShell part{};
        u64 rc = brep_make_revolve_profile_rat(&part, zero3, ex3, ey3, ez3, c_loops.data(), (u32)n_loops, &ang,
                                               start_cap_ent, end_cap_ent, user_color, grp_tag);
        if (rc != BREP_OK || part.n_faces == 0) {
            brep_shell_free(&part);
            build_ok = false;
            break;
        }
        if (!has_local) {
            local_sh = part;
            has_local = true;
        }
        else {
            BrepShell next_sh{};
            BrepBoolWitness wit{};
            brep_witness_init(&wit);
            u64 brc = brep_boolean_exec(&ctx, &next_sh, &wit, &local_sh, &part, BREP_OP_UNION);
            BrepCertReport rep{};
            u64 crc = (brc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &next_sh, &local_sh, &part)
                                       : BREP_ERR_CERT_FAIL;
            brep_witness_free(&wit);
            brep_shell_free(&local_sh);
            brep_shell_free(&part);
            if (brc != BREP_OK || crc != BREP_OK) {
                brep_shell_free(&next_sh);
                build_ok = false;
                break;
            }
            local_sh = next_sh;
        }
    }

    for (int c = 0; c < 3; c++) {
        br_clear(&zero3[c]);
        br_clear(&ex3[c]);
        br_clear(&ey3[c]);
        br_clear(&ez3[c]);
    }
    brep_revolve_angle_clear(&ang);

    if (!build_ok || !has_local) {
        if (has_local)
            brep_shell_free(&local_sh);
        fallback_reason = "general revolve profile build failed";
        return nullptr;
    }

    /* World transform (sharing coplanar parent face frame if available) */
    ExactFrameNf frame{};
    bool frame_ok = false;
    bool used_shared = false;
    if (last_v) {
        ExactFrameNf wrk_shared{};
        if (try_build_shared_face_frame(last_v->m_shell_acc, axis_origin, axis_dir, r_dir, t_dir, wrk_shared)) {
            const u32 d = brep_common::field_deg(&wrk_shared.nf);
            nf_copy_field(&frame.nf, &wrk_shared.nf);
            frame.has_nf = true;
            frame.is_shared_face = true;
            frame.shared_face_id = wrk_shared.shared_face_id;
            for (int r = 0; r < 3; r++) {
                for (int c = 0; c < 3; c++)
                    nfe_init(&frame.rot[r][c], d);
                nfe_copy(&frame.rot[r][0], &wrk_shared.rot[r][1]);
                nfe_copy(&frame.rot[r][1], &wrk_shared.rot[r][2]);
                nfe_copy(&frame.rot[r][2], &wrk_shared.rot[r][0]);
            }
            nfe_init(&frame.origin.x, d);
            nfe_init(&frame.origin.y, d);
            nfe_init(&frame.origin.z, d);
            nfe_copy(&frame.origin.x, &wrk_shared.origin.x);
            nfe_copy(&frame.origin.y, &wrk_shared.origin.y);
            nfe_copy(&frame.origin.z, &wrk_shared.origin.z);
            frame_ok = true;
            used_shared = true;
        }
        else if (try_build_shared_face_frame(last_v->m_shell_acc, axis_origin, r_dir, t_dir, axis_dir, frame)) {
            frame_ok = true;
            used_shared = true;
        }
    }
    if (!frame_ok)
        frame_ok = build_exact_rigid_frame_q(r_dir, t_dir, axis_dir, axis_origin, frame);
    if (!frame_ok) {
        brep_shell_free(&local_sh);
        fallback_reason = "revolve world frame build failed";
        return nullptr;
    }

    BrepShell world_sh{};
    u64 trc = (frame.is_identity && frame.nf.deg == 1u)
                      ? brep_common::copy_shell_identity(&world_sh, &local_sh)
                      : brep_shell_transform_field(&world_sh, &local_sh, &frame.nf, frame.rot, &frame.origin);
    brep_shell_free(&local_sh);
    if (trc != BREP_OK || world_sh.n_faces == 0) {
        brep_shell_free(&world_sh);
        fallback_reason = "revolve world transform failed";
        return nullptr;
    }

    return finalize_feature_model(doc, group, group.get_operation(), world_sh, ctx, t0, loops.size() > 1,
                                  used_shared, fallback_reason);
}

} // namespace verified_detail

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_revolve(
        const Document &doc, GroupRevolve &group, std::string &fallback_reason)
{
    double start_deg = 0.0;
    double sweep_deg = group.m_angle;
    if (group.m_mode == GroupRevolve::Mode::OFFSET || group.m_mode == GroupRevolve::Mode::OFFSET_SYMMETRIC) {
        const double mul = group.get_side_mul(GroupRevolve::Side::BOTTOM);
        start_deg = group.m_angle * mul;
        sweep_deg = group.m_angle - start_deg;
    }
    return verified_detail::try_create_circular_sweep_profile(doc, group, start_deg, sweep_deg, false, fallback_reason);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_linear_array(
        const Document &doc, GroupLinearArray &group, std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    const unsigned int count = group.m_count;
    if (count == 0u) {
        fallback_reason = "zero linear array count";
        return nullptr;
    }

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    (void)last_solid;
    /* Non-cascading fallback isolation (Fix #3): never abort early when last_solid is SolidModelOcc;
     * always build & x64-certify feature m_shell and let finalize_feature_model resolve disjoint
     * commutation or analytical TopoDS_Shape re-ingestion! */

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell src_sh{};
    if (!extract_replicate_source_shell(doc, group, ctx, src_sh, fallback_reason))
        return nullptr;

    const glm::dvec3 off0 = group.get_shift3(doc, 0);
    const glm::dvec3 step_d = (count > 1u) ? (group.get_shift3(doc, 1) - off0) : glm::dvec3(0.0, 0.0, 0.0);

    /* Apply initial instance-0 offset (if Offset::ONE or Offset::PARAM is non-zero) */
    if (glm::length(off0) > 1e-12) {
        const u32 d = brep_common::field_deg(&src_sh.nf);
        BrepNfElem rot[3][3]{};
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++) {
                nfe_init(&rot[r][c], d);
                nfe_set_i64(&rot[r][c], d, (r == c) ? 1 : 0, 1);
            }
        BrepVec3Nf tr{};
        brep_common::init_coord_nfe(&tr.x, d, off0.x);
        brep_common::init_coord_nfe(&tr.y, d, off0.y);
        brep_common::init_coord_nfe(&tr.z, d, off0.z);

        BrepShell shifted{};
        u64 trc = brep_shell_transform_field(&shifted, &src_sh, &src_sh.nf, rot, &tr);
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++)
                nfe_clear(&rot[r][c]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
        brep_shell_free(&src_sh);
        if (trc != BREP_OK || shifted.n_faces == 0) {
            brep_shell_free(&shifted);
            fallback_reason = "linear array offset transform failed";
            return nullptr;
        }
        src_sh = shifted;
    }

    BrepBigRat step_r[3]{};
    brep_common::init_coord_rat(&step_r[0], step_d.x);
    brep_common::init_coord_rat(&step_r[1], step_d.y);
    brep_common::init_coord_rat(&step_r[2], step_d.z);

    BrepShell feature_sh{};
    u64 rc = brep_make_linear_array_rat(&ctx, &feature_sh, &src_sh, (u32)count, step_r, BREP_ARRAY_AUTO_UNION);
    for (int c = 0; c < 3; c++)
        br_clear(&step_r[c]);
    brep_shell_free(&src_sh);

    if (rc != BREP_OK || feature_sh.n_faces == 0) {
        brep_shell_free(&feature_sh);
        fallback_reason = "verified linear array build failed";
        return nullptr;
    }

    return verified_detail::finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, false, false,
                                                   fallback_reason);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_polar_array(
        const Document &doc, GroupPolarArray &group, std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    if (!group.m_active_wrkpl) {
        fallback_reason = "polar array has no workplane";
        return nullptr;
    }
    const unsigned int count = group.m_count;
    if (count == 0u) {
        fallback_reason = "zero polar array count";
        return nullptr;
    }

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid);
    /* Non-cascading fallback isolation (Fix #3): never abort early when last_solid is SolidModelOcc;
     * always build & x64-certify feature m_shell and let finalize_feature_model resolve disjoint
     * commutation or analytical TopoDS_Shape re-ingestion! */

    /* Snap offset_angle/360 and delta_angle/360 to exact small-denominator rationals (den <= 96),
     * reducing num_out modulo q to guarantee 0 <= num_out < q <= 96 (prevents i32 overflow). */
    auto snap_turn_frac = [](double deg, i64 &num_out, i64 &den_out) -> bool {
        const double turns = deg / 360.0;
        for (i64 q = 1; q <= 96; q++) {
            const double p_d = std::round(turns * (double)q);
            if (std::abs(turns - p_d / (double)q) < kSnapTol && std::abs(p_d) < 1e9) {
                const i64 p = (i64)std::llround(p_d);
                num_out = ((p % q) + q) % q;
                den_out = q;
                return true;
            }
        }
        return false;
    };

    const double off_deg = group.get_angle(0);
    const double delta_deg = (count > 1u) ? (group.get_angle(1) - off_deg) : 0.0;
    i64 off_n = 0, off_d = 1, stp_n = 0, stp_d = 1;
    if (!snap_turn_frac(off_deg, off_n, off_d) || !snap_turn_frac(delta_deg, stp_n, stp_d)) {
        fallback_reason = "polar array angle not a supported cyclotomic fraction";
        return nullptr;
    }

    auto gcd64 = [](i64 a, i64 b) {
        a = std::abs(a);
        b = std::abs(b);
        while (b != 0) {
            i64 t = a % b;
            a = b;
            b = t;
        }
        return a ? a : 1;
    };
    const i64 lcm_d = (off_d / gcd64(off_d, stp_d)) * stp_d;
    if (lcm_d <= 0 || lcm_d > 96) {
        fallback_reason = "polar array combined cyclotomic denominator > 96";
        return nullptr;
    }
    const i32 off_num = (i32)(off_n * (lcm_d / off_d));
    const i32 stp_num = (i32)(stp_n * (lcm_d / stp_d));
    const u32 angle_den = (u32)lcm_d;

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    const glm::dvec3 center = wrkpl.transform(group.m_center);

    verified_detail::ExactFrameNf frame{};
    if (!verified_detail::build_exact_frame_or_shared(last_v ? &last_v->m_shell_acc : nullptr, center, wu, wv, wn,
                                                      frame)) {
        fallback_reason = "non-rigid polar array workplane frame";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell src_sh{};
    if (!extract_replicate_source_shell(doc, group, ctx, src_sh, fallback_reason))
        return nullptr;

    BrepShell feature_sh{};
    u64 rc = BREP_ERR_UNSUPPORTED;
    if (frame.has_rat_frame) {
        rc = brep_make_polar_array_rat(&ctx, &feature_sh, &src_sh, frame.rat_origin, frame.rat_n, (u32)count, off_num,
                                       stp_num, angle_den, BREP_ARRAY_AUTO_UNION);
    }
    else {
        /* Shared non-Q parent face frame: lift source into join(src_sh.nf, frame.nf) and explicitly
         * embed BOTH `frame.origin` and unit axis `frame.rot[*][2]` from `&frame.nf` into `&lifted.nf`! */
        BrepShell lifted{};
        u64 lrc = brep_common::lift_shell_to_field(&lifted, &src_sh, &frame.nf);
        if (lrc == BREP_OK) {
            const u32 d = brep_common::field_deg(&lifted.nf);
            BrepVec3Nf ax_orig{}, ax_unit{};
            nfe_init(&ax_orig.x, d);
            nfe_init(&ax_orig.y, d);
            nfe_init(&ax_orig.z, d);
            nfe_init(&ax_unit.x, d);
            nfe_init(&ax_unit.y, d);
            nfe_init(&ax_unit.z, d);
            const bool emb_ok = nfe_embed_field(&ax_orig.x, &lifted.nf, &frame.origin.x, &frame.nf)
                                && nfe_embed_field(&ax_orig.y, &lifted.nf, &frame.origin.y, &frame.nf)
                                && nfe_embed_field(&ax_orig.z, &lifted.nf, &frame.origin.z, &frame.nf)
                                && nfe_embed_field(&ax_unit.x, &lifted.nf, &frame.rot[0][2], &frame.nf)
                                && nfe_embed_field(&ax_unit.y, &lifted.nf, &frame.rot[1][2], &frame.nf)
                                && nfe_embed_field(&ax_unit.z, &lifted.nf, &frame.rot[2][2], &frame.nf);
            if (emb_ok) {
                rc = brep_make_polar_array_nf(&ctx, &feature_sh, &lifted, &ax_orig, &ax_unit, (u32)count, off_num,
                                              stp_num, angle_den, BREP_ARRAY_AUTO_UNION);
            }
            else {
                rc = BREP_ERR_UNSUPPORTED;
            }
            nfe_clear(&ax_orig.x);
            nfe_clear(&ax_orig.y);
            nfe_clear(&ax_orig.z);
            nfe_clear(&ax_unit.x);
            nfe_clear(&ax_unit.y);
            nfe_clear(&ax_unit.z);
        }
        brep_shell_free(&lifted);
    }
    brep_shell_free(&src_sh);

    if (rc != BREP_OK || feature_sh.n_faces == 0) {
        brep_shell_free(&feature_sh);
        fallback_reason = (rc == BREP_ERR_UNSUPPORTED) ? "polar array algebraic degree > 16 or incompatible field"
                                                       : "verified polar array build failed";
        return nullptr;
    }

    return verified_detail::finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, false,
                                                   frame.is_shared_face, fallback_reason);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_mirror(
        const Document &doc, GroupMirrorHV &group, std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    if (!group.m_active_wrkpl) {
        fallback_reason = "mirror group has no workplane";
        return nullptr;
    }

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    (void)last_solid;
    /* Non-cascading fallback isolation (Fix #3): never abort early when last_solid is SolidModelOcc;
     * always build & x64-certify feature m_shell and let finalize_feature_model resolve disjoint
     * commutation or analytical TopoDS_Shape re-ingestion! */

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_active_wrkpl);
    glm::dvec3 vn = glm::rotate(wrkpl.m_normal, group.get_n_vector());
    const double max_abs = std::max({std::abs(vn.x), std::abs(vn.y), std::abs(vn.z)});
    if (max_abs < 1e-9) {
        fallback_reason = "degenerate mirror plane normal";
        return nullptr;
    }
    /* Scale normal by 1/max_abs so 45-deg normals like (1/sqrt2, 1/sqrt2, 0) snap to EXACT (1, 1, 0) in Q! */
    vn /= max_abs;

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell src_sh{};
    if (!extract_replicate_source_shell(doc, group, ctx, src_sh, fallback_reason))
        return nullptr;

    BrepBigRat pt_r[3]{}, n_r[3]{};
    brep_common::init_coord_rat(&pt_r[0], wrkpl.m_origin.x);
    brep_common::init_coord_rat(&pt_r[1], wrkpl.m_origin.y);
    brep_common::init_coord_rat(&pt_r[2], wrkpl.m_origin.z);
    brep_common::init_coord_rat(&n_r[0], vn.x);
    brep_common::init_coord_rat(&n_r[1], vn.y);
    brep_common::init_coord_rat(&n_r[2], vn.z);

    BrepShell feature_sh{};
    u64 rc = brep_make_mirror_plane_rat(&ctx, &feature_sh, &src_sh, pt_r, n_r, group.m_include_source,
                                        BREP_ARRAY_AUTO_UNION);
    for (int c = 0; c < 3; c++) {
        br_clear(&pt_r[c]);
        br_clear(&n_r[c]);
    }
    brep_shell_free(&src_sh);

    if (rc != BREP_OK || feature_sh.n_faces == 0) {
        brep_shell_free(&feature_sh);
        fallback_reason = "verified mirror plane build failed";
        return nullptr;
    }

    return verified_detail::finalize_feature_model(doc, group, group.get_operation(), feature_sh, ctx, t0, false, false,
                                                   fallback_reason);
}

} // namespace dune3d
