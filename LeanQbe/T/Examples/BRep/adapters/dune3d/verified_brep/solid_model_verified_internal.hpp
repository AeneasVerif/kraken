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
#include <memory>
#include <string>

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
 *   2. Commuting disjoint downstream Booleans directly onto the last verified trunk `V_k`
 *      when every intervening `SolidModelOcc` delta has strictly disjoint 3D AABB
 *   3. Falling back to exact analytical `TopoDS_Shape -> BrepShell` re-ingestion when
 *      an overlapping `SolidModelOcc` consists purely of exact analytical faces. */
struct ResolvedPredecessor {
    const SolidModelVerified *verified_trunk = nullptr;
    bool had_occ_predecessor = false;
    bool commuted_disjoint = false;
    bool reingested_occ = false;
    bool blocked_by_overlapping_occ = false;
    uint32_t skipped_occ_count = 0;
    BrepShell reingested_shell{};
    bool has_reingested_shell = false;
    std::vector<SolidModelVerified::DeferredOccOp> deferred_ops;

    ~ResolvedPredecessor()
    {
        if (has_reingested_shell)
            brep_shell_free(&reingested_shell);
    }
};

ResolvedPredecessor resolve_predecessor_non_cascading(const Document &doc, const Group &group,
                                                      const BrepShell &feature_sh, BrepCtx &ctx,
                                                      std::string &fallback_reason);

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
