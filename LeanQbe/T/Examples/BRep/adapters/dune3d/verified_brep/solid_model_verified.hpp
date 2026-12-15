/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * SolidModelVerified: Sole, 100% OpenCASCADE-free Dune 3D SolidModel backend
 * powered by LeanQbe's exact algebraic B-Rep kernel (`brep_exact_core`,
 * `brep_profiles`, `brep_minkowski`, `brep_hlr`, `brep_freeform`) and live
 * kernel-verified SysV x86-64 machine-code checkers (`NativeBRepPureGprFull`,
 * `NativeBRepExactRat`, `NativeBRepBezierCert`).
 */
#pragma once

#include "document/solid_model/solid_model.hpp"
#include "document/group/igroup_solid_model.hpp"
#include "util/color.hpp"

#include <cstdint>
#include <filesystem>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

extern "C" {
#include "brep_exact_core.h"
#include "brep_freeform.h"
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
    bool bezier_cert_ok = false;
    uint32_t n_bezier_checks = 0;
    bool toponame_sorted_ok = false;
    bool toponame_bsearch_ok = false;
    bool used_multiloop_extrude = false;
    bool used_shared_face_frame = false;
    bool used_freeform_solid = false;
    uint64_t verified_x64_calls = 0;
    BrepX64CallStats x64_stats{};
};

class SolidModelVerified : public SolidModel {
public:
    BrepShell m_shell{};
    BrepShell m_shell_acc{};
    BrepFreeformSolid m_freeform{};
    bool m_has_shell = false;
    bool m_has_acc = false;
    bool m_has_freeform = false;
    Color m_color{0.75, 0.78, 0.82};
    VerifiedBuildStats m_stats{};
    std::string m_status_string;
    std::vector<BrepX64TopoName> m_edge_toponames;
    std::unordered_map<unsigned int, u32> m_edge_key_to_gcurve;

    SolidModelVerified();
    ~SolidModelVerified() override;

    SolidModelVerified(const SolidModelVerified &) = delete;
    SolidModelVerified &operator=(const SolidModelVerified &) = delete;

    /* SolidModel interface (100% zero-OCCT) */
    void export_stl(const std::filesystem::path &path) const override;
    void export_step(const std::filesystem::path &path) const override;
    void add_to_step_exporter(STEPExporter &exporter, const char *name) const override;

    bool has_valid_solid() const override
    {
        return (m_has_acc && m_shell_acc.n_faces > 0) || (m_has_freeform && m_freeform.n_faces > 0);
    }
    bool is_verified_brep() const override
    {
        return true;
    }
    std::string verified_status_string() const override
    {
        return m_status_string;
    }

    /* Live Dune 3D document feature builders (100% OCCT-free; fail closed with diagnostic reason) */
    static std::shared_ptr<SolidModelVerified> try_create_extrude(
            const Document &doc, GroupExtrude &group, const glm::dvec3 &offset, const glm::dvec3 &dvec,
            std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_lathe(
            const Document &doc, GroupLathe &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_revolve(
            const Document &doc, GroupRevolve &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_linear_array(
            const Document &doc, GroupLinearArray &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_polar_array(
            const Document &doc, GroupPolarArray &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_mirror(
            const Document &doc, GroupMirrorHV &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_boolean(
            const Document &doc, GroupSolidModelOperation &group, const SolidModelVerified &arg,
            const SolidModelVerified &tool, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_chamfer(
            const Document &doc, GroupChamfer &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_fillet(
            const Document &doc, GroupFillet &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_pipe(
            const Document &doc, GroupPipe &group, std::string &error_reason);

    static std::shared_ptr<SolidModelVerified> try_create_loft(
            const Document &doc, GroupLoft &group, std::string &error_reason);

    /* Standalone exact primitive & Boolean builders (arbitrary BrepNumField compatible) */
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

    /* Populate Dune 3D `m_faces`, TopoName-stabilized `m_edges`, metrics, and status string */
    void triangulate_and_find_edges(BrepCtx &ctx);
    void triangulate_and_find_edges_freeform(BrepCtx &ctx, const BrepFfReport &rep);
    void finish(const Document &doc, const Group &group, BrepCtx &ctx);
    void finish_freeform(const Document &doc, const Group &group, BrepCtx &ctx, const BrepFfReport &rep);

    /* Process-wide live verified x86-64 telemetry */
    static uint64_t total_verified_x64_calls();
    static void reset_total_verified_x64_calls();
};

} // namespace dune3d
