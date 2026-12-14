/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Feature builders (`try_create_extrude`, `try_create_lathe`, `try_create_boolean`)
 * and standalone constructors for Dune 3D's `SolidModelVerified`:
 *   - Direct single-shot multi-loop `brep_make_extrude_general_rat` wiring
 *     (outer loop + immediately enclosed polygon & circle holes + provenance tags)
 *   - Shared face-workplane exact algebraic frames over arbitrary `BrepNumField`
 *   - Live 5-part `brep_cert_check` certification & verified x86-64 telemetry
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
#include "document/group/group_solid_model_operation.hpp"
#include "preferences/preferences.hpp"
#include "util/paths.hpp"

#include <glm/gtc/quaternion.hpp>
#include <glm/gtx/quaternion.hpp>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <vector>

namespace dune3d {

namespace {

/* ---- 2D Contour Extraction & Even-Odd Nesting for GroupExtrude ---- */

struct Loop2D {
    bool is_circle = false;
    glm::dvec2 center{0, 0};
    double radius = 0.0;
    u64 circle_entity = 0ULL;
    std::vector<glm::dvec2> pts;      /* CCW simple polygon when !is_circle */
    std::vector<u64> edge_entities;   /* edge_entities[i] corresponds to segment pts[i] -> pts[(i+1)%n] */
    int depth = 0;
    int parent = -1;
};

double poly_signed_area(const std::vector<glm::dvec2> &pts)
{
    double a = 0.0;
    size_t n = pts.size();
    for (size_t i = 0; i < n; i++) {
        const auto &p = pts[i];
        const auto &q = pts[(i + 1) % n];
        a += p.x * q.y - q.x * p.y;
    }
    return 0.5 * a;
}

bool segs_proper_intersect(const glm::dvec2 &a, const glm::dvec2 &b, const glm::dvec2 &c, const glm::dvec2 &d)
{
    auto cross2 = [](const glm::dvec2 &u, const glm::dvec2 &v) { return u.x * v.y - u.y * v.x; };
    double d1 = cross2(d - c, a - c);
    double d2 = cross2(d - c, b - c);
    double d3 = cross2(b - a, c - a);
    double d4 = cross2(b - a, d - a);
    const double eps = 1e-9;
    return ((d1 > eps && d2 < -eps) || (d1 < -eps && d2 > eps))
           && ((d3 > eps && d4 < -eps) || (d3 < -eps && d4 > eps));
}

bool poly_is_self_intersecting(const std::vector<glm::dvec2> &pts)
{
    size_t n = pts.size();
    if (n < 4)
        return false;
    for (size_t i = 0; i < n; i++) {
        size_t i2 = (i + 1) % n;
        for (size_t j = i + 2; j < n; j++) {
            if (i == 0 && j == n - 1)
                continue;
            size_t j2 = (j + 1) % n;
            if (segs_proper_intersect(pts[i], pts[i2], pts[j], pts[j2]))
                return true;
        }
    }
    return false;
}

bool point_in_poly2d(const glm::dvec2 &p, const std::vector<glm::dvec2> &pts)
{
    bool inside = false;
    size_t n = pts.size();
    for (size_t i = 0, j = n - 1; i < n; j = i++) {
        const auto &pi = pts[i];
        const auto &pj = pts[j];
        if (((pi.y > p.y) != (pj.y > p.y)) && (p.x < (pj.x - pi.x) * (p.y - pi.y) / (pj.y - pi.y) + pi.x))
            inside = !inside;
    }
    return inside;
}

bool point_in_loop2d(const glm::dvec2 &p, const Loop2D &lp)
{
    if (lp.is_circle)
        return glm::length(p - lp.center) < lp.radius - 1e-7;
    return point_in_poly2d(p, lp.pts);
}

glm::dvec2 loop_sample_point(const Loop2D &lp)
{
    if (lp.is_circle)
        return lp.center + glm::dvec2(lp.radius, 0.0);
    return lp.pts.front();
}

bool is_axis_aligned_rect(const std::vector<glm::dvec2> &pts, double &x0, double &y0, double &x1, double &y1)
{
    if (pts.size() != 4)
        return false;
    x0 = x1 = pts[0].x;
    y0 = y1 = pts[0].y;
    for (const auto &p : pts) {
        x0 = std::min(x0, p.x);
        x1 = std::max(x1, p.x);
        y0 = std::min(y0, p.y);
        y1 = std::max(y1, p.y);
    }
    if (x1 - x0 < 1e-9 || y1 - y0 < 1e-9)
        return false;
    const double eps = 1e-9;
    for (size_t i = 0; i < 4; i++) {
        const auto &a = pts[i];
        const auto &b = pts[(i + 1) % 4];
        bool horiz = std::abs(a.y - b.y) < eps;
        bool vert = std::abs(a.x - b.x) < eps;
        if (!horiz && !vert)
            return false;
    }
    return true;
}

/* RAII container holding owned BrepBigRat buffers for one multi-loop `brep_make_extrude_general_rat` call */
struct OwnedExtrudeLoop {
    bool is_circle = false;
    bool is_hole = false;
    std::vector<BrepBigRat> u;
    std::vector<BrepBigRat> v;
    std::vector<u64> edge_ent;
    BrepBigRat cu{}, cv{}, radius{};
    u64 circle_ent = 0ULL;

    ~OwnedExtrudeLoop()
    {
        for (auto &r : u)
            br_clear(&r);
        for (auto &r : v)
            br_clear(&r);
        if (is_circle) {
            br_clear(&cu);
            br_clear(&cv);
            br_clear(&radius);
        }
    }
};

void populate_owned_loop(const Loop2D &src, bool is_hole, OwnedExtrudeLoop &dst)
{
    dst.is_circle = src.is_circle;
    dst.is_hole = is_hole;
    if (src.is_circle) {
        brep_common::init_coord_rat(&dst.cu, src.center.x);
        brep_common::init_coord_rat(&dst.cv, src.center.y);
        brep_common::init_coord_rat(&dst.radius, src.radius);
        dst.circle_ent = src.circle_entity;
        return;
    }
    const size_t n = src.pts.size();
    dst.u.resize(n);
    dst.v.resize(n);
    dst.edge_ent.resize(n);
    /* src.pts is CCW; holes are stored CW with exact edge-entity sync */
    for (size_t k = 0; k < n; k++) {
        const size_t pidx = is_hole ? (n - 1 - k) : k;
        const size_t eidx = is_hole ? ((n - 2 - k + n) % n) : k;
        brep_common::init_coord_rat(&dst.u[k], src.pts[pidx].x);
        brep_common::init_coord_rat(&dst.v[k], src.pts[pidx].y);
        dst.edge_ent[k] = (eidx < src.edge_entities.size()) ? src.edge_entities[eidx] : 0ULL;
    }
}

/* Construct one multi-loop region (outer CCW loop + all immediately enclosed odd-depth holes,
 * mixing polygons and/or full circles) in ONE direct call to `brep_make_extrude_general_rat`! */
bool build_island_extrude_general(const Loop2D &outer, const std::vector<const Loop2D *> &holes,
                                  const verified_detail::ExactFrameNf &frame, double z0, double z1, u64 bot_ent,
                                  u64 top_ent, u32 user_color, u32 user_tag, BrepShell &world_sh)
{
    if (z1 <= z0 + 1e-9)
        return false;

    const size_t n_loops = 1 + holes.size();
    std::vector<OwnedExtrudeLoop> owned(n_loops);
    populate_owned_loop(outer, false, owned[0]);
    for (size_t h = 0; h < holes.size(); h++)
        populate_owned_loop(*holes[h], true, owned[1 + h]);

    std::vector<BrepExtrudeLoop2D> c_loops(n_loops);
    for (size_t i = 0; i < n_loops; i++) {
        BrepExtrudeLoop2D &cl = c_loops[i];
        cl = BrepExtrudeLoop2D{};
        cl.is_hole = owned[i].is_hole;
        if (owned[i].is_circle) {
            cl.kind = BREP_EXTRUDE_LOOP_CIRCLE;
            cl.cu = owned[i].cu;
            cl.cv = owned[i].cv;
            cl.radius = owned[i].radius;
            cl.circle_face_entity = owned[i].circle_ent;
        }
        else {
            cl.kind = BREP_EXTRUDE_LOOP_POLY;
            cl.n_verts = (u32)owned[i].u.size();
            cl.u = owned[i].u.data();
            cl.v = owned[i].v.data();
            cl.edge_face_entity = owned[i].edge_ent.data();
        }
    }

    BrepBigRat rz0{}, rz1{};
    brep_common::init_coord_rat(&rz0, z0);
    brep_common::init_coord_rat(&rz1, z1);

    bool ok = false;
    if (frame.has_rat_frame) {
        /* Direct world-space single-shot multi-loop extrusion over Q! */
        BrepBigRat tbot[3]{}, ttop[3]{};
        for (int c = 0; c < 3; c++) {
            br_init(&tbot[c]);
            br_init(&ttop[c]);
            br_mul(&tbot[c], &rz0, &frame.rat_n[c]);
            br_mul(&ttop[c], &rz1, &frame.rat_n[c]);
        }
        u64 rc = brep_make_extrude_general_rat(&world_sh, frame.rat_origin, frame.rat_u, frame.rat_v, frame.rat_n, tbot,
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
        /* Shared algebraic parent face frame (Q, Q(sqrt(2)), Q(sqrt(3)), Q(sqrt(d)), or PRIMITIVE):
         * build multi-loop prism in ONE direct call to `brep_make_extrude_general_rat` in local frame,
         * then lift/transform ONCE into exact `frame.nf` via `brep_shell_transform_field`! */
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
        u64 rc = brep_make_extrude_general_rat(&local_sh, zero3, ex3, ey3, ez3, tbot, ttop, c_loops.data(),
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

} // namespace

SolidModelVerified::SolidModelVerified() = default;

SolidModelVerified::~SolidModelVerified()
{
    if (m_has_shell)
        brep_shell_free(&m_shell);
    if (m_has_acc)
        brep_shell_free(&m_shell_acc);
}

uint64_t SolidModelVerified::total_verified_x64_calls()
{
    return verified_detail::g_total_verified_x64_calls.load();
}

void SolidModelVerified::reset_total_verified_x64_calls()
{
    verified_detail::g_total_verified_x64_calls.store(0);
}

/* ============================================================================
 * Live Dune 3D Document Feature Builders
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_extrude(
        const Document &doc, GroupExtrude &group, const glm::dvec3 &offset, const glm::dvec3 &dvec,
        std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    if (glm::length(dvec) < 1e-6) {
        fallback_reason = "zero length extrusion vector";
        return nullptr;
    }

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid);
    /* Non-cascading fallback isolation (Fix #3): proceed to build & certify feature m_shell even when
     * last_solid is SolidModelOcc, then commute past disjoint OCC deltas or re-ingest analytical shapes! */

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wu = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(1, 0, 0)));
    const glm::dvec3 wv = glm::normalize(glm::rotate(wrkpl.m_normal, glm::dvec3(0, 1, 0)));
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());

    const glm::dvec3 ddir = glm::normalize(dvec);
    if (std::abs(glm::dot(ddir, wn)) < 1.0 - 1e-6) {
        fallback_reason = "oblique extrusion vector";
        return nullptr;
    }

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) {
        fallback_reason = "no closed sketch paths";
        return nullptr;
    }

    const double off_u = glm::dot(offset, wu);
    const double off_v = glm::dot(offset, wv);
    const double off_z = glm::dot(offset, wn);
    const double dz = glm::dot(dvec, wn);
    const double z0 = std::min(off_z, off_z + dz);
    const double z1 = std::max(off_z, off_z + dz);
    if (z1 - z0 < 1e-6) {
        fallback_reason = "degenerate axial span";
        return nullptr;
    }

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    const u64 bot_ent = verified_detail::uuid_ent64(group.m_uuid, 0xB0700001ULL);
    const u64 top_ent = verified_detail::uuid_ent64(group.m_uuid, 0x70900002ULL);
    auto body_info = group.find_body(doc).body;
    const Color body_col = body_info.m_color
                                   ? *body_info.m_color
                                   : Preferences::get().canvas.appearance.get_color(ColorP::SOLID_MODEL);
    const u32 user_color = verified_detail::pack_argb32(body_col);

    /* If any sketch path contains an EntityArc2D (without Beziers), delegate directly to the
     * exact mixed line+arc profile extruder (`brep_make_extrude_profile_rat`)! */
    bool has_arc2d = false;
    bool has_bezier2d = false;
    for (const auto &path : paths.paths) {
        for (const auto &[n, e] : path) {
            if (e.entity.of_type(Entity::Type::ARC_2D))
                has_arc2d = true;
            else if (e.entity.of_type(Entity::Type::BEZIER_2D))
                has_bezier2d = true;
        }
    }
    if (has_bezier2d) {
        fallback_reason = "curved bezier contour";
        return nullptr;
    }
    if (has_arc2d) {
        return verified_detail::try_create_extrude_profile(doc, group, last_v, wu, wv, wn, wrkpl.m_origin, off_u,
                                                           off_v, z0, z1, paths, grp_tag, bot_ent, top_ent, user_color,
                                                           t0, fallback_reason);
    }

    std::vector<Loop2D> loops;
    for (const auto &path : paths.paths) {
        if (path.size() == 1) {
            const auto &edge = path.front().second;
            if (auto circle = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
                glm::dvec2 c = edge.transform(circle->m_center) + glm::dvec2(off_u, off_v);
                glm::dvec2 cp = edge.transform(circle->m_center + glm::dvec2(circle->m_radius, 0.0))
                                + glm::dvec2(off_u, off_v);
                double r = glm::length(cp - c);
                if (r < 1e-6) {
                    fallback_reason = "degenerate circle radius";
                    return nullptr;
                }
                Loop2D lp;
                lp.is_circle = true;
                lp.center = c;
                lp.radius = r;
                lp.circle_entity = verified_detail::uuid_ent64(circle->m_uuid, (u64)grp_tag);
                loops.push_back(std::move(lp));
                continue;
            }
            continue;
        }

        if (path.size() < 3) {
            for (const auto &[n, e] : path) {
                if (e.entity.of_type(Entity::Type::ARC_2D, Entity::Type::BEZIER_2D)) {
                    fallback_reason = "curved arc/bezier contour";
                    return nullptr;
                }
            }
            continue;
        }

        Loop2D lp;
        lp.is_circle = false;
        for (size_t i = 0; i < path.size(); i++) {
            const auto &[node, edge] = path.at(i);
            if (edge.entity.of_type(Entity::Type::ARC_2D, Entity::Type::BEZIER_2D)) {
                fallback_reason = "curved arc/bezier contour";
                return nullptr;
            }
            if (!edge.entity.of_type(Entity::Type::LINE_2D)) {
                fallback_reason = "unsupported 2D entity in contour";
                return nullptr;
            }
            unsigned int pt = node.get_pt_for_edge(edge);
            glm::dvec2 p = paths::Paths::get_pt(edge.entity, pt, edge.transform_fn) + glm::dvec2(off_u, off_v);
            if (lp.pts.empty() || glm::length(p - lp.pts.back()) > 1e-7) {
                lp.pts.push_back(p);
                lp.edge_entities.push_back(verified_detail::uuid_ent64(edge.entity.m_uuid, (u64)grp_tag));
            }
        }
        if (lp.pts.size() >= 2 && glm::length(lp.pts.front() - lp.pts.back()) <= 1e-7) {
            lp.pts.pop_back();
            lp.edge_entities.pop_back();
        }
        if (lp.pts.size() < 3)
            continue;
        double area = poly_signed_area(lp.pts);
        if (std::abs(area) < 1e-9) {
            fallback_reason = "degenerate zero-area polygon";
            return nullptr;
        }
        if (area < 0.0) {
            const size_t n = lp.pts.size();
            std::vector<glm::dvec2> rpts(n);
            std::vector<u64> redges(n);
            for (size_t k = 0; k < n; k++) {
                rpts[k] = lp.pts[n - 1 - k];
                redges[k] = lp.edge_entities[(n - 2 - k + n) % n];
            }
            lp.pts = std::move(rpts);
            lp.edge_entities = std::move(redges);
        }
        if (poly_is_self_intersecting(lp.pts)) {
            fallback_reason = "self-intersecting polygon";
            return nullptr;
        }
        loops.push_back(std::move(lp));
    }

    if (loops.empty()) {
        fallback_reason = "no valid closed loops";
        return nullptr;
    }

    /* Even-Odd nesting depth + immediate enclosing parent loop */
    for (size_t i = 0; i < loops.size(); i++) {
        glm::dvec2 sample = loop_sample_point(loops[i]);
        int d = 0;
        for (size_t j = 0; j < loops.size(); j++) {
            if (i == j)
                continue;
            if (point_in_loop2d(sample, loops[j]))
                d++;
        }
        loops[i].depth = d;
    }
    for (size_t i = 0; i < loops.size(); i++) {
        if (loops[i].depth == 0)
            continue;
        glm::dvec2 sample = loop_sample_point(loops[i]);
        for (size_t j = 0; j < loops.size(); j++) {
            if (i != j && loops[j].depth == loops[i].depth - 1 && point_in_loop2d(sample, loops[j])) {
                loops[i].parent = (int)j;
                break;
            }
        }
    }

    /* Group each even-depth outer loop with its immediately enclosed odd-depth hole loops */
    struct IslandGroup {
        size_t outer_idx = 0;
        std::vector<const Loop2D *> holes;
    };
    std::vector<IslandGroup> islands;
    for (size_t i = 0; i < loops.size(); i++) {
        if ((loops[i].depth % 2) == 0) {
            IslandGroup ig{};
            ig.outer_idx = i;
            for (size_t h = 0; h < loops.size(); h++) {
                if ((loops[h].depth % 2) == 1 && loops[h].parent == (int)i)
                    ig.holes.push_back(&loops[h]);
            }
            islands.push_back(std::move(ig));
        }
        else if (loops[i].parent < 0) {
            fallback_reason = "orphan hole loop";
            return nullptr;
        }
    }
    if (islands.empty()) {
        fallback_reason = "no outer contour loops";
        return nullptr;
    }

    /* Upgrade 4: Share exact algebraic plane & offset with coplanar parent face if present! */
    verified_detail::ExactFrameNf frame{};
    if (!verified_detail::build_exact_frame_or_shared(last_v ? &last_v->m_shell_acc : nullptr, wrkpl.m_origin, wu, wv,
                                                      wn, frame)) {
        fallback_reason = "non-rigid workplane frame";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    BrepShell feature_sh{};
    bool has_feature = false;
    bool used_multiloop = false;

    /* Upgrade 3: Single-shot multi-loop `brep_make_extrude_general_rat` per island! */
    for (const auto &ig : islands) {
        if (!ig.holes.empty())
            used_multiloop = true;

        BrepShell island_sh{};
        if (!build_island_extrude_general(loops[ig.outer_idx], ig.holes, frame, z0, z1, bot_ent, top_ent, user_color,
                                          grp_tag, island_sh)) {
            if (has_feature)
                brep_shell_free(&feature_sh);
            fallback_reason = "multi-loop extrude prism construction failed";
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
                fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "multi-island boolean union failed";
                return nullptr;
            }
            feature_sh = next_sh;
        }
    }

    if (!has_feature) {
        fallback_reason = "empty feature shell";
        return nullptr;
    }

    /* Tier 1: ALWAYS x64-certify feature_sh individually first! */
    if (!verified_detail::verify_shell_sheets_x64(ctx, feature_sh)) {
        brep_shell_free(&feature_sh);
        fallback_reason = "extrude feature m_shell x64 topology check failed";
        return nullptr;
    }

    verified_detail::ResolvedPredecessor pred{};
    const BrepShell *base_acc = nullptr;
    if (last_v) {
        base_acc = &last_v->m_shell_acc;
        pred.deferred_ops = last_v->m_deferred_occ_ops;
    }
    else {
        pred = verified_detail::resolve_predecessor_non_cascading(doc, group, feature_sh, ctx, fallback_reason);
        if (pred.blocked_by_overlapping_occ) {
            brep_shell_free(&feature_sh);
            return nullptr;
        }
        if (pred.commuted_disjoint && pred.verified_trunk)
            base_acc = &pred.verified_trunk->m_shell_acc;
        else if (pred.reingested_occ && pred.has_reingested_shell)
            base_acc = &pred.reingested_shell;
    }

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell = feature_sh;
    mod->m_has_shell = true;
    mod->m_stats.used_multiloop_extrude = used_multiloop;
    mod->m_stats.used_shared_face_frame = frame.is_shared_face;
    mod->m_stats.isolated_from_occ = pred.commuted_disjoint;
    mod->m_stats.commuted_occ_count = pred.skipped_occ_count;
    mod->m_stats.reingested_from_occ = pred.reingested_occ;
    mod->m_deferred_occ_ops = std::move(pred.deferred_ops);

    /* Combine with previous solid model in the same body */
    if (!base_acc) {
        brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
        auto tc0 = std::chrono::steady_clock::now();
        bool topo_ok = verified_detail::verify_shell_sheets_x64(ctx, mod->m_shell_acc);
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
        u64 op_code = verified_detail::op_to_brep(group.get_operation());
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

    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "exported mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_lathe(
        const Document &doc, GroupLathe &group, std::string &fallback_reason)
{
    auto t0 = std::chrono::steady_clock::now();

    const auto *last_solid = SolidModel::get_last_solid_model(doc, group);
    const auto *last_v = dynamic_cast<const SolidModelVerified *>(last_solid);
    /* Non-cascading fallback isolation (Fix #3): proceed to build & certify feature m_shell even when
     * last_solid is SolidModelOcc, then commute past disjoint OCC deltas or re-ingest analytical shapes! */

    const glm::dvec3 axis_origin = doc.get_point(group.m_origin);
    auto odir = group.get_direction(doc);
    if (!odir || glm::length(*odir) < 1e-9) {
        fallback_reason = "no lathe axis";
        return nullptr;
    }
    const glm::dvec3 axis_dir = glm::normalize(*odir);

    const auto &wrkpl = doc.get_entity<EntityWorkplane>(group.m_wrkpl);
    const glm::dvec3 wn = glm::normalize(wrkpl.get_normal_vector());
    if (std::abs(glm::dot(axis_dir, wn)) > 1e-6 || std::abs(glm::dot(axis_origin - wrkpl.m_origin, wn)) > 1e-5) {
        fallback_reason = "lathe axis not in sketch workplane";
        return nullptr;
    }

    auto paths = paths::Paths::from_document(doc, group.m_wrkpl, group.m_source_group);
    if (paths.paths.empty()) {
        fallback_reason = "empty lathe sketch";
        return nullptr;
    }
    if (paths.paths.size() > 1) {
        return verified_detail::try_create_circular_sweep_profile(doc, group, 0.0, 360.0, true, fallback_reason);
    }
    const auto &path = paths.paths.front();

    /* Orthonormal revolution basis (r_dir, t_dir, axis_dir) centered at axis_origin */
    glm::dvec3 r_dir = glm::normalize(glm::cross(wn, axis_dir));
    glm::dvec3 t_dir = glm::normalize(glm::cross(axis_dir, r_dir));

    auto to_rz = [&](const glm::dvec2 &p2) -> glm::dvec2 {
        glm::dvec3 p3 = wrkpl.transform(p2) - axis_origin;
        return {glm::dot(p3, r_dir), glm::dot(p3, axis_dir)};
    };

    const u32 grp_tag = verified_detail::uuid_tag32(group.m_uuid);
    u64 profile_salt = verified_detail::uuid_ent64(group.m_uuid, 0x1A74E000ULL);

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);
    BrepShell local_sh{};
    bool built_local = false;

    /* Case 1: Circle profile -> Exact Stereographic Torus */
    if (path.size() == 1) {
        const auto &edge = path.front().second;
        if (auto circle = dynamic_cast<const EntityCircle2D *>(&edge.entity)) {
            profile_salt = verified_detail::uuid_ent64(circle->m_uuid, (u64)grp_tag);
            glm::dvec2 c_rz = to_rz(edge.transform(circle->m_center));
            if (c_rz.x < 0.0) {
                r_dir = -r_dir;
                t_dir = -t_dir;
                c_rz.x = -c_rz.x;
            }
            double r_min = circle->m_radius;
            double R_maj = c_rz.x;
            if (R_maj <= r_min + 1e-6 || r_min < 1e-6) {
                fallback_reason = "self-intersecting torus profile";
                return nullptr;
            }
            BrepNfElem nR{}, nr{};
            brep_common::init_coord_nfe(&nR, 1, R_maj);
            brep_common::init_coord_nfe(&nr, 1, r_min);
            BrepShell tor{};
            u64 rc = brep_make_torus_nf(&tor, BREP_NF_Q, nR, nr);
            nfe_clear(&nR);
            nfe_clear(&nr);
            if (rc != BREP_OK) {
                brep_shell_free(&tor);
                fallback_reason = "torus build failed";
                return nullptr;
            }
            if (std::abs(c_rz.y) > 1e-12) {
                verified_detail::ExactFrameNf shift{};
                verified_detail::build_exact_rigid_frame_q({1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {0, 0, c_rz.y}, shift);
                rc = brep_shell_transform_field(&local_sh, &tor, &shift.nf, shift.rot, &shift.origin);
                brep_shell_free(&tor);
                built_local = (rc == BREP_OK);
            }
            else {
                local_sh = tor;
                built_local = true;
            }
        }
    }
    /* Case 2: Semicircle (1 Arc2D + 1 Line2D on axis) -> Exact Stereographic Sphere */
    else if (path.size() == 2) {
        const EntityArc2D *arc = nullptr;
        const EntityLine2D *line = nullptr;
        for (const auto &[node, edge] : path) {
            if (auto a = dynamic_cast<const EntityArc2D *>(&edge.entity))
                arc = a;
            else if (auto l = dynamic_cast<const EntityLine2D *>(&edge.entity))
                line = l;
        }
        if (arc && line) {
            profile_salt = verified_detail::uuid_ent64(arc->m_uuid, (u64)grp_tag);
            glm::dvec2 c_rz = to_rz(arc->m_center);
            glm::dvec2 p1_rz = to_rz(line->m_p1);
            glm::dvec2 p2_rz = to_rz(line->m_p2);
            double R = arc->get_radius();
            if (std::abs(c_rz.x) < 1e-6 && std::abs(p1_rz.x) < 1e-6 && std::abs(p2_rz.x) < 1e-6 && R > 1e-6) {
                BrepNfElem n0{}, ncz{}, nR{};
                nfe_init(&n0, 1);
                nfe_set_i64(&n0, 1, 0, 1);
                brep_common::init_coord_nfe(&ncz, 1, c_rz.y);
                brep_common::init_coord_nfe(&nR, 1, R);
                u64 rc = brep_make_sphere_nf(&local_sh, BREP_NF_Q, n0, n0, ncz, nR);
                nfe_clear(&n0);
                nfe_clear(&ncz);
                nfe_clear(&nR);
                built_local = (rc == BREP_OK);
            }
        }
    }
    /* Case 3/4: Line2D Polygon -> Exact Cylinder / Hollow Cylinder / Cone */
    else if (path.size() >= 3) {
        bool all_lines = true;
        std::vector<glm::dvec2> rz_pts;
        for (const auto &[node, edge] : path) {
            if (!edge.entity.of_type(Entity::Type::LINE_2D)) {
                all_lines = false;
                break;
            }
            profile_salt = brep_common::mix64(profile_salt, verified_detail::uuid_ent64(edge.entity.m_uuid));
            unsigned int pt = node.get_pt_for_edge(edge);
            glm::dvec2 p2 = paths::Paths::get_pt(edge.entity, pt, edge.transform_fn);
            rz_pts.push_back(to_rz(p2));
        }
        if (all_lines && !rz_pts.empty()) {
            double rmin = rz_pts[0].x, rmax = rz_pts[0].x;
            for (const auto &p : rz_pts) {
                rmin = std::min(rmin, p.x);
                rmax = std::max(rmax, p.x);
            }
            if (rmax <= 1e-7 && rmin < -1e-7) {
                r_dir = -r_dir;
                t_dir = -t_dir;
                for (auto &p : rz_pts)
                    p.x = -p.x;
            }
            bool all_nonneg = std::all_of(rz_pts.begin(), rz_pts.end(), [](const auto &p) { return p.x >= -1e-7; });
            if (all_nonneg) {
                double r0, z0, r1, z1;
                if (is_axis_aligned_rect(rz_pts, r0, z0, r1, z1)) {
                    BrepNfElem n0{}, nz0{}, nz1{}, nr1{}, c1{}, s0{};
                    nfe_init(&n0, 1);
                    nfe_set_i64(&n0, 1, 0, 1);
                    brep_common::init_coord_nfe(&nz0, 1, z0);
                    brep_common::init_coord_nfe(&nz1, 1, z1);
                    brep_common::init_coord_nfe(&nr1, 1, r1);
                    nfe_init(&c1, 1);
                    nfe_init(&s0, 1);
                    nfe_set_i64(&c1, 1, 1, 1);
                    nfe_set_i64(&s0, 1, 0, 1);
                    if (r0 < 1e-6) {
                        u64 rc = brep_make_cyl_z_nf(&local_sh, BREP_NF_Q, n0, n0, nz0, nz1, nr1, c1, s0);
                        built_local = (rc == BREP_OK);
                    }
                    else {
                        BrepShell outer_cyl{}, inner_cyl{};
                        double pad = std::max(1.0, 0.25 * (z1 - z0));
                        BrepNfElem nz0p{}, nz1p{}, nr0{};
                        brep_common::init_coord_nfe(&nz0p, 1, z0 - pad);
                        brep_common::init_coord_nfe(&nz1p, 1, z1 + pad);
                        brep_common::init_coord_nfe(&nr0, 1, r0);
                        u64 rc1 = brep_make_cyl_z_nf(&outer_cyl, BREP_NF_Q, n0, n0, nz0, nz1, nr1, c1, s0);
                        u64 rc2 = brep_make_cyl_z_nf(&inner_cyl, BREP_NF_Q, n0, n0, nz0p, nz1p, nr0, c1, s0);
                        nfe_clear(&nz0p);
                        nfe_clear(&nz1p);
                        nfe_clear(&nr0);
                        if (rc1 == BREP_OK && rc2 == BREP_OK) {
                            brep_common::tag_shell_faces(outer_cyl, grp_tag, profile_salt ^ 1ULL, true);
                            brep_common::tag_shell_faces(inner_cyl, grp_tag, profile_salt ^ 2ULL, true);
                            BrepBoolWitness wit{};
                            brep_witness_init(&wit);
                            u64 rc = brep_boolean_exec(&ctx, &local_sh, &wit, &outer_cyl, &inner_cyl,
                                                       BREP_OP_DIFFERENCE);
                            BrepCertReport rep{};
                            u64 crc = (rc == BREP_OK)
                                              ? brep_cert_check(&ctx, &rep, &wit, &local_sh, &outer_cyl, &inner_cyl)
                                              : BREP_ERR_CERT_FAIL;
                            brep_witness_free(&wit);
                            built_local = (rc == BREP_OK && crc == BREP_OK);
                            if (!built_local)
                                brep_shell_free(&local_sh);
                        }
                        brep_shell_free(&outer_cyl);
                        brep_shell_free(&inner_cyl);
                    }
                    nfe_clear(&n0);
                    nfe_clear(&nz0);
                    nfe_clear(&nz1);
                    nfe_clear(&nr1);
                    nfe_clear(&c1);
                    nfe_clear(&s0);
                }
                else if (rz_pts.size() == 3) {
                    std::vector<glm::dvec2> on_axis, off_axis;
                    for (const auto &p : rz_pts) {
                        if (std::abs(p.x) < 1e-6)
                            on_axis.push_back(p);
                        else
                            off_axis.push_back(p);
                    }
                    if (on_axis.size() == 2 && off_axis.size() == 1) {
                        const auto &p_rad = off_axis[0];
                        double z_base = 0.0, z_apex = 0.0;
                        bool right_tri = false;
                        if (std::abs(on_axis[0].y - p_rad.y) < 1e-6) {
                            z_base = on_axis[0].y;
                            z_apex = on_axis[1].y;
                            right_tri = true;
                        }
                        else if (std::abs(on_axis[1].y - p_rad.y) < 1e-6) {
                            z_base = on_axis[1].y;
                            z_apex = on_axis[0].y;
                            right_tri = true;
                        }
                        if (right_tri && std::abs(z_apex - z_base) > 1e-6 && p_rad.x > 1e-6) {
                            BrepNfElem n0{}, nzb{}, nza{}, nrb{};
                            nfe_init(&n0, 1);
                            nfe_set_i64(&n0, 1, 0, 1);
                            brep_common::init_coord_nfe(&nzb, 1, z_base);
                            brep_common::init_coord_nfe(&nza, 1, z_apex);
                            brep_common::init_coord_nfe(&nrb, 1, p_rad.x);
                            u64 rc = brep_make_cone_z_nf(&local_sh, BREP_NF_Q, n0, n0, nzb, nza, nrb);
                            nfe_clear(&n0);
                            nfe_clear(&nzb);
                            nfe_clear(&nza);
                            nfe_clear(&nrb);
                            built_local = (rc == BREP_OK);
                        }
                    }
                }
            }
        }
    }

    if (!built_local) {
        brep_shell_free(&local_sh);
        /* Delegate general stepped polygons, frusta, countersinks, capsules, and arc-grooved profiles
         * to `brep_make_revolve_profile_rat`! */
        return verified_detail::try_create_circular_sweep_profile(doc, group, 0.0, 360.0, true, fallback_reason);
    }

    brep_common::tag_shell_faces(local_sh, grp_tag, profile_salt, false);

    /* Upgrade 4: Share exact algebraic frame if sketch workplane or axis cap plane matches parent face */
    verified_detail::ExactFrameNf frame{};
    bool frame_ok = false;
    bool used_shared_frame = false;

    if (last_v) {
        verified_detail::ExactFrameNf wrk_shared{};
        /* Check sketch workplane coplanarity (normal = t_dir, axes = (axis_dir, r_dir, t_dir)) */
        if (verified_detail::try_build_shared_face_frame(last_v->m_shell_acc, axis_origin, axis_dir, r_dir, t_dir,
                                                         wrk_shared)) {
            const u32 d = brep_common::field_deg(&wrk_shared.nf);
            nf_copy_field(&frame.nf, &wrk_shared.nf);
            frame.has_nf = true;
            frame.is_shared_face = true;
            frame.shared_face_id = wrk_shared.shared_face_id;
            /* Permute columns (axis_dir, r_dir, t_dir) -> (r_dir, t_dir, axis_dir) for local lathe Z=axis */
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
            used_shared_frame = true;
        }
        else if (verified_detail::try_build_shared_face_frame(last_v->m_shell_acc, axis_origin, r_dir, t_dir, axis_dir,
                                                              frame)) {
            frame_ok = true;
            used_shared_frame = true;
        }
    }
    if (!frame_ok) {
        frame_ok = verified_detail::build_exact_rigid_frame_q(r_dir, t_dir, axis_dir, axis_origin, frame);
    }
    if (!frame_ok) {
        brep_shell_free(&local_sh);
        fallback_reason = "lathe frame transform failed";
        return nullptr;
    }

    BrepShell world_sh{};
    u64 trc = (frame.is_identity && frame.nf.deg == 1u)
                      ? brep_common::copy_shell_identity(&world_sh, &local_sh)
                      : brep_shell_transform_field(&world_sh, &local_sh, &frame.nf, frame.rot, &frame.origin);
    brep_shell_free(&local_sh);
    if (trc != BREP_OK || world_sh.n_faces == 0) {
        brep_shell_free(&world_sh);
        fallback_reason = "lathe world transform failed";
        return nullptr;
    }

    if (!verified_detail::verify_shell_sheets_x64(ctx, world_sh)) {
        brep_shell_free(&world_sh);
        fallback_reason = "lathe feature m_shell x64 topology check failed";
        return nullptr;
    }

    verified_detail::ResolvedPredecessor pred{};
    const BrepShell *base_acc = nullptr;
    if (last_v) {
        base_acc = &last_v->m_shell_acc;
        pred.deferred_ops = last_v->m_deferred_occ_ops;
    }
    else {
        pred = verified_detail::resolve_predecessor_non_cascading(doc, group, world_sh, ctx, fallback_reason);
        if (pred.blocked_by_overlapping_occ) {
            brep_shell_free(&world_sh);
            return nullptr;
        }
        if (pred.commuted_disjoint && pred.verified_trunk)
            base_acc = &pred.verified_trunk->m_shell_acc;
        else if (pred.reingested_occ && pred.has_reingested_shell)
            base_acc = &pred.reingested_shell;
    }

    auto mod = std::make_shared<SolidModelVerified>();
    mod->m_shell = world_sh;
    mod->m_has_shell = true;
    mod->m_stats.used_shared_face_frame = used_shared_frame;
    mod->m_stats.isolated_from_occ = pred.commuted_disjoint;
    mod->m_stats.commuted_occ_count = pred.skipped_occ_count;
    mod->m_stats.reingested_from_occ = pred.reingested_occ;
    mod->m_deferred_occ_ops = std::move(pred.deferred_ops);

    if (!base_acc) {
        brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
        auto tc0 = std::chrono::steady_clock::now();
        bool topo_ok = verified_detail::verify_shell_sheets_x64(ctx, mod->m_shell_acc);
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
        u64 op_code = verified_detail::op_to_brep(group.get_operation());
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
            fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified lathe boolean failed";
            return nullptr;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->finish(doc, group, ctx);

    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "lathe mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::try_create_boolean(
        const Document &doc, GroupSolidModelOperation &group, const SolidModelVerified &arg,
        const SolidModelVerified &tool, std::string &fallback_reason)
{
    if (!arg.m_has_acc || !tool.m_has_acc) {
        fallback_reason = "missing verified shell";
        return nullptr;
    }

    BrepCtx ctx{};
    brep_ctx_init(&ctx, 0);

    auto mod = std::make_shared<SolidModelVerified>();
    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = verified_detail::op_to_brep(group.m_operation);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();
    mod->m_has_acc = true;

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
                      ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &arg.m_shell_acc, &tool.m_shell_acc)
                      : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;
    mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
        fallback_reason = rep.fail_reason[0] ? rep.fail_reason : "verified boolean op failed";
        return nullptr;
    }

    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;

    mod->finish(doc, group, ctx);
    if (!mod->m_stats.x64_watertight_ok || mod->m_stats.naked_edges != 0) {
        fallback_reason = "boolean mesh watertightness check failed";
        return nullptr;
    }
    return mod;
}

/* ============================================================================
 * Standalone Exact Primitive & Boolean Builders (Arbitrary BrepNumField Safe)
 * ============================================================================ */

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box(
        double x0, double y0, double z0, double x1, double y1, double z1, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    brep_make_box_f64_exact(&mod->m_shell, x0, y0, z0, x1, y1, z1);
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0xB0C50001ULL, true);
    mod->m_has_shell = true;
    if (nf != BREP_NF_Q) {
        BrepNumField dst_nf{};
        nf_init_field(&dst_nf, nf);
        brep_common::lift_shell_to_field(&mod->m_shell_acc, &mod->m_shell, &dst_nf);
        nf_clear_field(&dst_nf);
    }
    else {
        brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    }
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box_field(
        const BrepNumField &nf, const BrepNfElem &x0, const BrepNfElem &y0, const BrepNfElem &z0, const BrepNfElem &x1,
        const BrepNfElem &y1, const BrepNfElem &z1, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    u64 rc = brep_make_box_nf(&mod->m_shell, &nf, &x0, &y0, &z0, &x1, &y1, &z1);
    if (rc != BREP_OK) {
        brep_shell_free(&mod->m_shell);
        return nullptr;
    }
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0xB0C50002ULL, true);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_cylinder(
        double cx, double cy, double z0, double z1, double r, int axis, double tilt_rad, BrepNfKind nf,
        uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
    brep_common::init_coord_nfe(&ncx, deg, cx);
    brep_common::init_coord_nfe(&ncy, deg, cy);
    brep_common::init_coord_nfe(&nz0, deg, z0);
    brep_common::init_coord_nfe(&nz1, deg, z1);
    brep_common::init_coord_nfe(&nr, deg, r);
    nfe_init(&c1, deg);
    nfe_init(&s0, deg);
    nfe_set_i64(&c1, deg, 1, 1);
    nfe_set_i64(&s0, deg, 0, 1);

    BrepShell cyl{};
    brep_make_cyl_z_nf(&cyl, nf, ncx, ncy, nz0, nz1, nr, c1, s0);
    brep_common::tag_shell_faces(cyl, feature_tag, 0xC1100001ULL, true);

    if (axis == 2 && tilt_rad == 0.0) {
        brep_common::copy_shell_identity(&mod->m_shell, &cyl);
    }
    else {
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        if (axis == 0) {
            nfe_set_i64(&rot[0][2], deg, 1, 1);
            nfe_set_i64(&rot[1][1], deg, 1, 1);
            nfe_set_i64(&rot[2][0], deg, -1, 1);
        }
        else {
            BrepBigRat t{};
            br_init(&t);
            br_set_double_exact(&t, std::tan(tilt_rad * 0.5));
            BrepNfElem ct{}, st{};
            nfe_init(&ct, deg);
            nfe_init(&st, deg);
            brep_cayley_angle_trig(nf, &t, &ct, &st);
            nfe_set_i64(&rot[0][0], deg, 1, 1);
            nfe_copy(&rot[1][1], &ct);
            nfe_neg(&rot[1][2], &st);
            nfe_copy(&rot[2][1], &st);
            nfe_copy(&rot[2][2], &ct);
            br_clear(&t);
            nfe_clear(&ct);
            nfe_clear(&st);
        }
        BrepVec3Nf tr{};
        nfe_init(&tr.x, deg);
        nfe_init(&tr.y, deg);
        nfe_init(&tr.z, deg);
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_transform_field(&mod->m_shell, &cyl, &dst_nf, rot, &tr);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&cyl);
    nf_clear_field(&dst_nf);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&nz0);
    nfe_clear(&nz1);
    nfe_clear(&nr);
    nfe_clear(&c1);
    nfe_clear(&s0);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_sphere(
        double cx, double cy, double cz, double r, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem ncx{}, ncy{}, ncz{}, nr{};
    brep_common::init_coord_nfe(&ncx, deg, cx);
    brep_common::init_coord_nfe(&ncy, deg, cy);
    brep_common::init_coord_nfe(&ncz, deg, cz);
    brep_common::init_coord_nfe(&nr, deg, r);

    brep_make_sphere_nf(&mod->m_shell, nf, ncx, ncy, ncz, nr);
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0x594E0001ULL, true);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    nf_clear_field(&dst_nf);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&ncz);
    nfe_clear(&nr);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_torus(
        double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem nR{}, nr{};
    brep_common::init_coord_nfe(&nR, deg, R_maj);
    brep_common::init_coord_nfe(&nr, deg, r_min);

    BrepShell tor{};
    brep_make_torus_nf(&tor, nf, nR, nr);
    brep_common::tag_shell_faces(tor, feature_tag, 0x70800001ULL, true);

    BrepNfElem rot[3][3] = {};
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++) {
            nfe_init(&rot[a][b], deg);
            nfe_set_i64(&rot[a][b], deg, (a == b) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    brep_common::init_coord_nfe(&tr.x, deg, cx);
    brep_common::init_coord_nfe(&tr.y, deg, cy);
    brep_common::init_coord_nfe(&tr.z, deg, cz);

    brep_shell_transform_field(&mod->m_shell, &tor, &dst_nf, rot, &tr);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&tor);
    nf_clear_field(&dst_nf);
    nfe_clear(&nR);
    nfe_clear(&nr);
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            nfe_clear(&rot[a][b]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_boolean(
        IGroupSolidModel::Operation op, const SolidModelVerified &arg, const SolidModelVerified &tool, BrepCtx &ctx)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = verified_detail::op_to_brep(op);
    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();
    mod->m_has_acc = true;

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
                      ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &arg.m_shell_acc, &tool.m_shell_acc)
                      : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;
    mod->m_stats.x64_sheet_topo_ok = (crc == BREP_OK);

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK)
        return nullptr;

    mod->triangulate_and_find_edges(ctx);
    return mod;
}

} // namespace dune3d
