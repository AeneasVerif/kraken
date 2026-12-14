/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Internal declarations shared across the modularized `verified_brep/`
 * translation units (`solid_model_verified.cpp`, `solid_model_verified_topo.cpp`,
 * `solid_model_verified_occ.cpp`).
 */
#pragma once

#include "brep_adapter_common.hpp"
#include "solid_model_verified.hpp"
#include "util/uuid.hpp"

#include <glm/glm.hpp>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace dune3d {
namespace paths {
class Paths;
}
class GroupCircularSweep;
} // namespace dune3d

namespace dune3d::verified_detail {

extern std::atomic<uint64_t> g_total_verified_x64_calls;

/* Exact algebraic rigid frame `(rot, origin)` in SO(3, nf), optionally also carrying
 * exact rational vectors when `nf == Q` so `brep_make_extrude_general_rat` can run in one shot. */
struct ExactFrameNf {
    BrepNumField nf{};
    BrepNfElem rot[3][3]{}; /* columns: (u, v, n) in SO(3, nf) */
    BrepVec3Nf origin{};
    bool has_nf = false;

    /* Valid iff `has_rat_frame` is true (always orthonormal in SO(3, Q)) */
    bool has_rat_frame = false;
    BrepBigRat rat_origin[3]{};
    BrepBigRat rat_u[3]{};
    BrepBigRat rat_v[3]{};
    BrepBigRat rat_n[3]{};

    bool is_identity = false;
    bool is_shared_face = false;
    u32 shared_face_id = UINT32_MAX;

    ExactFrameNf() = default;
    ~ExactFrameNf()
    {
        clear();
    }
    ExactFrameNf(const ExactFrameNf &) = delete;
    ExactFrameNf &operator=(const ExactFrameNf &) = delete;

    void clear();
};

u64 op_to_brep(IGroupSolidModel::Operation op);
u32 uuid_tag32(const UUID &uu);
u64 uuid_ent64(const UUID &uu, u64 salt = 0ULL);
u32 pack_argb32(const Color &c);

glm::dvec3 nfv3_to_dvec3(const BrepNumField &nf, const BrepVec3Nf &v);
glm::dvec3 expected_outward_normal(const BrepNumField &nf, const BrepSurf &s, i32 face_orient, const glm::dvec3 &p);

/* Build an exact rational rigid frame in SO(3, Q) matching `(wu, wv, wn, origin)`. */
bool build_exact_rigid_frame_q(const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
                               const glm::dvec3 &origin, ExactFrameNf &out);

/* If `(wrkpl_origin, wu, wv, wn)` is coplanar (|dot| > 1-1e-6, dist < 1e-5) with an existing
 * planar face of `parent_sh`, extract an exact SO(3, K) frame sharing that exact algebraic plane
 * and exact plane offset (`0` coplanar epsilon gap in `brep_boolean_exec`). */
bool try_build_shared_face_frame(const BrepShell &parent_sh, const glm::dvec3 &wrkpl_origin, const glm::dvec3 &wu,
                                 const glm::dvec3 &wv, const glm::dvec3 &wn, ExactFrameNf &out);

/* Try `try_build_shared_face_frame` if `parent_sh != nullptr`, else fall back to `build_exact_rigid_frame_q`. */
bool build_exact_frame_or_shared(const BrepShell *parent_sh, const glm::dvec3 &origin, const glm::dvec3 &wu,
                                 const glm::dvec3 &wv, const glm::dvec3 &wn, ExactFrameNf &out);

/* Verify 2-manifold sheet topology via live kernel-verified x86-64 `leanqbe_brep_check_sheet_topo`. */
bool verify_shell_sheets_x64(BrepCtx &ctx, const BrepShell &sh);

/* Non-cascading predecessor resolution (Fix #3):
 * Breaks sticky `SolidModelOcc` poisoning across independent downstream features by:
 *   1. Always building & certifying the current feature's own `m_shell`
 *   2. Commuting disjoint {UNION, DIFFERENCE} downstream Booleans directly onto the last
 *      verified trunk `V_k` when every deferred & intervening `SolidModelOcc` op is also in
 *      {UNION, DIFFERENCE} and has strictly disjoint conservative 3D AABB
 *   3. Falling back to exact analytical `TopoDS_Shape -> BrepShell` re-ingestion when
 *      an overlapping `SolidModelOcc` is a valid single solid of exact convex planar faces
 *      or a right circular cylinder. */
enum class PredKind {
    NONE,
    VERIFIED_DIRECT,
    COMMUTED_DISJOINT,
    REINGESTED_OCC,
    BLOCKED,
};

inline bool is_commutable_op(IGroupSolidModel::Operation op)
{
    return op == IGroupSolidModel::Operation::UNION || op == IGroupSolidModel::Operation::DIFFERENCE;
}

struct ResolvedPredecessor {
    PredKind kind = PredKind::NONE;
    const SolidModelVerified *verified_trunk = nullptr;
    uint32_t skipped_occ_count = 0;
    BrepShell reingested_shell{};
    bool has_reingested_shell = false;
    std::vector<SolidModelVerified::DeferredOccOp> deferred_ops;

    ResolvedPredecessor() = default;
    ~ResolvedPredecessor()
    {
        clear_reingested();
    }

    ResolvedPredecessor(const ResolvedPredecessor &) = delete;
    ResolvedPredecessor &operator=(const ResolvedPredecessor &) = delete;

    ResolvedPredecessor(ResolvedPredecessor &&other) noexcept
        : kind(other.kind),
          verified_trunk(other.verified_trunk),
          skipped_occ_count(other.skipped_occ_count),
          reingested_shell(other.reingested_shell),
          has_reingested_shell(other.has_reingested_shell),
          deferred_ops(std::move(other.deferred_ops))
    {
        other.kind = PredKind::NONE;
        other.verified_trunk = nullptr;
        other.skipped_occ_count = 0;
        other.has_reingested_shell = false;
        std::memset(&other.reingested_shell, 0, sizeof(other.reingested_shell));
    }

    ResolvedPredecessor &operator=(ResolvedPredecessor &&other) noexcept
    {
        if (this != &other) {
            clear_reingested();
            kind = other.kind;
            verified_trunk = other.verified_trunk;
            skipped_occ_count = other.skipped_occ_count;
            reingested_shell = other.reingested_shell;
            has_reingested_shell = other.has_reingested_shell;
            deferred_ops = std::move(other.deferred_ops);
            other.kind = PredKind::NONE;
            other.verified_trunk = nullptr;
            other.skipped_occ_count = 0;
            other.has_reingested_shell = false;
            std::memset(&other.reingested_shell, 0, sizeof(other.reingested_shell));
        }
        return *this;
    }

    void clear_reingested() noexcept
    {
        if (has_reingested_shell) {
            brep_shell_free(&reingested_shell);
            has_reingested_shell = false;
            std::memset(&reingested_shell, 0, sizeof(reingested_shell));
        }
    }
};

ResolvedPredecessor resolve_predecessor_non_cascading(const Document &doc, const Group &group,
                                                      IGroupSolidModel::Operation cur_op,
                                                      const BrepShell &feature_sh, BrepCtx &ctx,
                                                      std::string &fallback_reason);

/* Shared Tier 1/2/3 feature finalizer: certifies `feature_sh`, resolves predecessor non-cascadingly,
 * executes certified Boolean onto `base_acc`, propagates deferred OCCT ops, and verifies output! */
std::shared_ptr<SolidModelVerified> finalize_feature_model(
        const Document &doc, const Group &group, IGroupSolidModel::Operation op, BrepShell &feature_sh, BrepCtx &ctx,
        std::chrono::steady_clock::time_point t0, bool used_multiloop, bool used_shared_frame,
        std::string &fallback_reason);

/* Populate Dune 3D viewport `m_faces`, `m_edges`, and volume directly from a combined OCCT shape
 * when Tier 2 `m_deferred_occ_ops` is non-empty (ensures viewport/STL/volume fidelity!). */
bool populate_faces_and_edges_from_occ(const TopoDS_Shape &shape, const Color &color, face::Faces &out_faces,
                                       std::map<unsigned int, std::vector<glm::dvec3>> &out_edges,
                                       double &out_volume);

/* Exact profile builders backed by `brep_profiles.{h,c}` (implemented in `solid_model_verified_profiles.cpp`). */
std::shared_ptr<SolidModelVerified> try_create_extrude_profile(
        const Document &doc, GroupExtrude &group, const SolidModelVerified *last_v, const glm::dvec3 &wu,
        const glm::dvec3 &wv, const glm::dvec3 &wn, const glm::dvec3 &wrkpl_origin, double off_u, double off_v,
        double z0, double z1, const paths::Paths &paths, u32 grp_tag, u64 bot_ent, u64 top_ent, u32 user_color,
        std::chrono::steady_clock::time_point t0, std::string &fallback_reason);

std::shared_ptr<SolidModelVerified> try_create_circular_sweep_profile(
        const Document &doc, GroupCircularSweep &group, double start_deg, double sweep_deg, bool is_full_360,
        std::string &fallback_reason);

} // namespace dune3d::verified_detail
