/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * SolidModelVerified: Live Dune 3D SolidModel backend powered by the
 * exact algebraic proof-carrying B-Rep kernel (`brep_exact_core`) and
 * kernel-verified x86-64 machine code (`verified_brep_pure_gpr_full_x64.o`
 * + `verified_brep_exact_rat_x64.o`).
 *
 * Inherits directly from `dune3d::SolidModel` and provides a lazy exact
 * analytical `TopoDS_Shape` interop bridge (`get_occ_shape()`,
 * `get_occ_shape_acc()`) so downstream OCCT-only features (`GroupFillet`,
 * `GroupChamfer`, `GroupLoft`, `GroupPipe`, `GroupReplicate`, HLR projection,
 * multi-body STEP) work seamlessly without any `SolidModelOcc` downcast crashes.
 */
#pragma once

#include "document/solid_model/solid_model.hpp"
#include "document/group/igroup_solid_model.hpp"
#include "util/color.hpp"
#include <TopoDS_Shape.hxx>

#include <cstdint>
#include <filesystem>
#include <memory>
#include <string>
#include <vector>

extern "C" {
#include "brep_exact_core.h"
}

namespace dune3d {

struct VerifiedBuildStats {
    int cert_rc = -1;
    int wit_kind = 0;
    double elapsed_ms = 0.0;
    double cert_ms = 0.0;
    double volume = 0.0;
    double exact_volume = 0.0;
    uint32_t n_faces = 0;
    uint32_t n_sheets = 0;
    uint32_t n_tris = 0;
    uint32_t n_edges = 0;
    int naked_edges = 0;
    bool x64_watertight_ok = false;
    bool x64_sheet_topo_ok = false;
    bool toponame_sorted_ok = false;
    bool toponame_bsearch_ok = false;
    bool used_multiloop_extrude = false;
    bool used_shared_face_frame = false;
    bool isolated_from_occ = false;
    bool reingested_from_occ = false;
    bool deferred_replay_ok = true;
    uint32_t commuted_occ_count = 0;
    uint64_t verified_x64_calls = 0;
    BrepX64CallStats x64_stats{};
};

class SolidModelVerified : public SolidModel {
public:
    BrepShell m_shell{};
    BrepShell m_shell_acc{};
    bool m_has_shell = false;
    bool m_has_acc = false;
    Color m_color{0.75, 0.78, 0.82};
    VerifiedBuildStats m_stats{};
    std::string m_status_string;
    std::vector<BrepX64TopoName> m_edge_toponames;

    SolidModelVerified();
    ~SolidModelVerified() override;

    SolidModelVerified(const SolidModelVerified &) = delete;
    SolidModelVerified &operator=(const SolidModelVerified &) = delete;

    /* SolidModel interface */
    void export_stl(const std::filesystem::path &path) const override;
    void export_step(const std::filesystem::path &path) const override;
    void add_to_step_exporter(STEPExporter &exporter, const char *name) const override;

    bool has_valid_solid() const override
    {
        return m_has_acc && m_shell_acc.n_faces > 0 && (m_deferred_occ_ops.empty() || m_stats.deferred_replay_ok);
    }
    bool is_verified_brep() const override
    {
        return true;
    }
    std::string verified_status_string() const override
    {
        return m_status_string;
    }
    const TopoDS_Shape &get_occ_shape() const override;
    const TopoDS_Shape &get_occ_shape_acc() const override;

    /* Live Dune 3D document feature builders (return nullptr + fallback_reason when unsupported) */
    static std::shared_ptr<SolidModelVerified> try_create_extrude(
            const Document &doc, GroupExtrude &group, const glm::dvec3 &offset, const glm::dvec3 &dvec,
            std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_lathe(
            const Document &doc, GroupLathe &group, std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_revolve(
            const Document &doc, GroupRevolve &group, std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_linear_array(
            const Document &doc, GroupLinearArray &group, std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_polar_array(
            const Document &doc, GroupPolarArray &group, std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_mirror(
            const Document &doc, GroupMirrorHV &group, std::string &fallback_reason);

    static std::shared_ptr<SolidModelVerified> try_create_boolean(
            const Document &doc, GroupSolidModelOperation &group, const SolidModelVerified &arg,
            const SolidModelVerified &tool, std::string &fallback_reason);

    /* Standalone exact primitive & Boolean builders (arbitrary BrepNumField compatible!) */
    static std::shared_ptr<SolidModelVerified> create_extrude_box(
            double x0, double y0, double z0, double x1, double y1, double z1, BrepNfKind nf = BREP_NF_Q,
            uint32_t feature_tag = 1u);

    static std::shared_ptr<SolidModelVerified> create_extrude_box_field(
            const BrepNumField &nf, const BrepNfElem &x0, const BrepNfElem &y0, const BrepNfElem &z0,
            const BrepNfElem &x1, const BrepNfElem &y1, const BrepNfElem &z1, uint32_t feature_tag = 1u);

    static std::shared_ptr<SolidModelVerified> create_extrude_cylinder(
            double cx, double cy, double z0, double z1, double r, int axis = 2, double tilt_rad = 0.0,
            BrepNfKind nf = BREP_NF_Q, uint32_t feature_tag = 3u);

    static std::shared_ptr<SolidModelVerified> create_revolve_sphere(
            double cx, double cy, double cz, double r, BrepNfKind nf = BREP_NF_Q, uint32_t feature_tag = 4u);

    static std::shared_ptr<SolidModelVerified> create_revolve_torus(
            double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf = BREP_NF_Q,
            uint32_t feature_tag = 5u);

    static std::shared_ptr<SolidModelVerified> create_boolean(
            IGroupSolidModel::Operation op, const SolidModelVerified &arg, const SolidModelVerified &tool, BrepCtx &ctx);

    /* Lazy exact analytical BrepShell -> OCCT TopoDS_Shape converter */
    static TopoDS_Shape brep_shell_to_occ(const BrepShell &sh);

    /* Non-cascading fallback isolation helpers (Fix #3):
     *   1. Conservative analytical 3D AABB disjointness checks (BrepShell vs TopoDS_Shape & Shape vs Shape)
     *   2. Exact analytical TopoDS_Shape -> certified BrepShell re-ingestion (convex polyhedra / right cylinders) */
    static bool shell_occ_bbox_disjoint(const BrepShell &sh, const TopoDS_Shape &occ_shape, double margin = 1e-4);
    static bool occ_shapes_bbox_disjoint(const TopoDS_Shape &a, const TopoDS_Shape &b, double margin = 1e-4);
    static bool try_reingest_occ_shape(const TopoDS_Shape &shape, BrepCtx &ctx, BrepShell &out_shell,
                                       std::string &reason);

    /* Deferred localized OCCT deltas carried across commuted disjoint verified features */
    struct DeferredOccOp {
        TopoDS_Shape shape;
        IGroupSolidModel::Operation op = IGroupSolidModel::Operation::UNION;
    };
    std::vector<DeferredOccOp> m_deferred_occ_ops;

    /* Populate Dune 3D `m_faces`, TopoName-stabilized `m_edges`, metrics, and status string */
    void triangulate_and_find_edges(BrepCtx &ctx);
    void finish(const Document &doc, const Group &group, BrepCtx &ctx);

    /* Process-wide live verified x86-64 telemetry */
    static uint64_t total_verified_x64_calls();
    static void reset_total_verified_x64_calls();

private:
    mutable TopoDS_Shape m_occ_shape;
    mutable TopoDS_Shape m_occ_shape_acc;
    mutable bool m_occ_shape_built = false;
    mutable bool m_occ_shape_acc_built = false;
};

} // namespace dune3d
