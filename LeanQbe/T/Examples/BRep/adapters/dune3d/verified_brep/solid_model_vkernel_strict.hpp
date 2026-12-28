/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * SolidModelStrictVerified: Stage V1b/V5c/V5d 100% Verified-Only Dune 3D SolidModel
 * backend (`-DBREP_STRICT_VERIFIED_ONLY`, 0 OCCT, 0 unverified C11 B-Rep).
 */
#pragma once

#include "document/group/igroup_solid_model.hpp"
#include "document/solid_model/solid_model.hpp"
#include "util/color.hpp"
#include "vkernel_strict_host.hpp"

#include <cstdint>
#include <filesystem>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace dune3d {

struct StrictBuildStats {
    bool     wf_ok = false, dcel2d_ok = false;
    double   elapsed_ms = 0.0, volume = 0.0;
    uint32_t n_faces = 0, n_shells = 0, n_tris = 0, n_edges = 0;
    int64_t  scale_den = 1;
    uint64_t verified_x64_calls = 0;
};

class SolidModelStrictVerified : public SolidModel {
public:
    vkstrict::StrictShell         m_shell{}, m_shell_acc{};
    vkstrict::StrictFilletShell   m_fillet_acc{};
    vkstrict::StrictAnalyticSolid m_analytic{}, m_analytic_acc{};
    vkstrict::StrictFreeformSolid m_freeform{};
    bool                          m_has_shell = false, m_has_acc = false, m_has_fillet = false;
    bool                          m_has_analytic = false, m_has_analytic_acc = false;
    bool                          m_has_freeform = false;
    Color                         m_color{0.75, 0.78, 0.82};
    StrictBuildStats              m_stats{};
    std::string                   m_status_string;
    std::unordered_map<unsigned int, std::pair<uint64_t, uint64_t>> m_edge_faces;

    SolidModelStrictVerified() = default;
    ~SolidModelStrictVerified() override = default;
    SolidModelStrictVerified(const SolidModelStrictVerified &) = delete;
    SolidModelStrictVerified &operator=(const SolidModelStrictVerified &) = delete;

    void export_stl(const std::filesystem::path &path) const override;
    void export_step(const std::filesystem::path &path) const override;
    void export_step_ap242(const std::filesystem::path &path) const;
    void add_to_step_exporter(STEPExporter &exporter, const char *name) const override;
    bool has_valid_solid() const override {
        return (m_has_acc && m_shell_acc.valid())
            || (m_has_fillet && m_fillet_acc.valid())
            || (m_has_analytic_acc && m_analytic_acc.valid())
            || (m_has_freeform && m_freeform.valid());
    }
    bool is_verified_brep() const override { return true; }
    std::string verified_status_string() const override { return m_status_string; }

    static bool preview_sketch_faces(const Document &doc, const GroupSketch &group, face::Faces &out_faces,
                                     uint64_t &out_loops_checked, std::string &error_reason);
    static bool project_models_hlr(std::vector<const SolidModel *> models, const glm::dvec3 &origin,
                                   const glm::dquat &normal, vkstrict::HlrResult &out, std::string &error_reason);
    static uint64_t total_verified_x64_calls() { return vkstrict::total_x64_calls(); }
    static void reset_total_verified_x64_calls() { vkstrict::reset_x64_calls(); }

    void build_display_mesh_and_edges();
    void build_fillet_display_mesh_and_edges();
    void build_analytic_display_mesh_and_edges();
    void build_freeform_display_mesh_and_edges();
    void finish(const Document &doc, const Group &group, uint64_t calls_before);
};

} // namespace dune3d
