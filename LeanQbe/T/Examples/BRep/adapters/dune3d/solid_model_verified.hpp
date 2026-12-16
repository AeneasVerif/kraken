/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * SolidModelVerified (Standalone Headless Adapter):
 * Drop-in Dune 3D SolidModel backend powered by the exact algebraic
 * proof-carrying B-Rep kernel (`brep_exact_core`), replacing OpenCASCADE
 * Booleans and Clipper2 Even-Odd sketch nesting.
 *
 * Uses Dune 3D's actual `dune3d::face::Faces` representation from
 * `$DUNE3D_DIR/src/canvas/face.hpp`.
 */
#pragma once

#include "canvas/face.hpp"
#include <array>
#include <cstdint>
#include <filesystem>
#include <map>
#include <memory>
#include <string>
#include <vector>

extern "C" {
#include "brep_exact_core.h"
#include "brep_profiles.h"
}

namespace dune3d {

struct DVec3 {
    double x = 0.0, y = 0.0, z = 0.0;
};

enum class SolidOp {
    UNION = 0,
    INTERSECTION = 1,
    DIFFERENCE = 2,
};

struct VerifiedBuildStats {
    int cert_rc = -1;
    int wit_kind = 0;
    double elapsed_ms = 0.0;
    double cert_ms = 0.0;
    double volume = 0.0;
    uint32_t n_faces = 0;
    uint32_t n_sheets = 0;
    uint32_t n_tris = 0;
    uint32_t n_edges = 0;
    int naked_edges = 0;
    int mt_piercings = 0;
    bool x64_watertight_ok = false;
    bool toponame_sorted_ok = false;
    bool toponame_bsearch_ok = false;
};

/*
 * Matches Dune 3D's `SolidModel` base surface (`m_faces`, `m_edges`, `export_stl`)
 * without requiring OpenCASCADE (`TopoDS_Shape`) or GTK/GLM system packages.
 */
class SolidModelBase {
public:
    face::Faces m_faces;
    std::map<unsigned int, std::vector<DVec3>> m_edges;

    virtual void export_stl(const std::filesystem::path &path) const = 0;
    virtual ~SolidModelBase() = default;
};

/*
 * Exact proof-carrying drop-in replacement for `SolidModelOcc`.
 * Bridges all 6 `dynamic_cast<const SolidModelOcc*>` sites via a unified
 * `m_shell_acc` exact algebraic B-Rep shell (`BrepShell`) + live 5-part
 * `brep_cert_check` certification on every Boolean & sweep operation.
 */
class SolidModelVerified : public SolidModelBase {
public:
    BrepShell m_shell{};
    BrepShell m_shell_acc{};
    bool m_has_shell = false;
    bool m_has_acc = false;
    VerifiedBuildStats m_stats{};
    std::vector<BrepX64TopoName> m_edge_toponames;

    SolidModelVerified();
    ~SolidModelVerified() override;

    SolidModelVerified(const SolidModelVerified &) = delete;
    SolidModelVerified &operator=(const SolidModelVerified &) = delete;

    /* Feature builders mirroring Dune 3D's GroupExtrude / GroupLathe / GroupSolidModelOperation */
    static std::shared_ptr<SolidModelVerified> create_extrude_box(
            double x0, double y0, double z0, double x1, double y1, double z1, BrepNfKind nf = BREP_NF_Q,
            uint32_t feature_tag = 1u);

    static std::shared_ptr<SolidModelVerified> create_extrude_box_field(
            const BrepNumField &nf, const BrepNfElem &x0, const BrepNfElem &y0, const BrepNfElem &z0,
            const BrepNfElem &x1, const BrepNfElem &y1, const BrepNfElem &z1, uint32_t feature_tag = 1u);

    static std::shared_ptr<SolidModelVerified> create_extrude_rotated_box(
            double cx, double cy, double z0, double z1, double half_w, int angle_deg, BrepNfKind nf,
            uint32_t feature_tag = 2u);

    static std::shared_ptr<SolidModelVerified> create_extrude_cylinder(
            double cx, double cy, double z0, double z1, double r, int axis = 2, double tilt_rad = 0.0,
            BrepNfKind nf = BREP_NF_Q, uint32_t feature_tag = 3u);

    static std::shared_ptr<SolidModelVerified> create_extrude_cylinder_field(
            const BrepNumField &nf, const BrepNfElem &cx, const BrepNfElem &cy, const BrepNfElem &z0,
            const BrepNfElem &z1, const BrepNfElem &r, uint32_t feature_tag = 3u);

    static std::shared_ptr<SolidModelVerified> create_revolve_sphere(
            double cx, double cy, double cz, double r, BrepNfKind nf = BREP_NF_Q, uint32_t feature_tag = 4u);

    static std::shared_ptr<SolidModelVerified> create_revolve_torus(
            double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf = BREP_NF_Q,
            uint32_t feature_tag = 5u);

    static std::shared_ptr<SolidModelVerified> create_revolve_cylinder(
            double cx, double cy, double z0, double z1, double r, int axis = 0, BrepNfKind nf = BREP_NF_Q,
            uint32_t feature_tag = 6u);

    static std::shared_ptr<SolidModelVerified> create_disjoint_grid(
            int nx, int ny, double pitch, double size, uint32_t feature_tag = 7u);

    /* Exact `brep_profiles` feature builders (Arc2D Extrude, General Lathe/Revolve, LinearArray, Mirror) */
    static std::shared_ptr<SolidModelVerified> create_extrude_profile(
            const BrepProfLoop2D *loops, u32 n_loops, double z0, double z1, BrepCtx &ctx, uint32_t feature_tag = 8u);

    static std::shared_ptr<SolidModelVerified> create_revolve_profile(
            const BrepProfLoop2D *loops, u32 n_loops, double sweep_deg, BrepCtx &ctx, uint32_t feature_tag = 9u);

    static std::shared_ptr<SolidModelVerified> create_linear_array(
            const SolidModelVerified &src, uint32_t count, double dx, double dy, double dz, BrepCtx &ctx,
            uint64_t flags = BREP_ARRAY_AUTO_UNION);

    static std::shared_ptr<SolidModelVerified> create_polar_array(
            const SolidModelVerified &src, double px, double py, double pz, double ax, double ay, double az,
            uint32_t count, int32_t offset_num, int32_t step_num, uint32_t angle_den, BrepCtx &ctx,
            uint64_t flags = BREP_ARRAY_AUTO_UNION);

    static std::shared_ptr<SolidModelVerified> create_mirror_plane(
            const SolidModelVerified &src, double px, double py, double pz, double nx, double ny, double nz,
            bool include_original, BrepCtx &ctx, uint64_t flags = BREP_ARRAY_AUTO_UNION);

    /* Exact proof-carrying Boolean (`SolidModel::create(doc, GroupSolidModelOperation&)`) */
    static std::shared_ptr<SolidModelVerified> create_boolean(
            SolidOp op, const SolidModelVerified &arg, const SolidModelVerified &tool, BrepCtx &ctx);

    /* Exact STL binary export & ISO 10303-214/242 AP214 Ed.3 / AP242 verified STEP export */
    void export_stl(const std::filesystem::path &path) const override;
    bool export_step(const std::filesystem::path &path, const char *part_name = "SolidModelVerified") const;
    bool export_step_ap242(const std::filesystem::path &path, const char *part_name = "SolidModelVerified") const;

    /* Populate Dune 3D `m_faces`, TopoName-stabilized `m_edges`, and watertightness metrics */
    void triangulate_and_find_edges(BrepCtx &ctx);
};

} // namespace dune3d
