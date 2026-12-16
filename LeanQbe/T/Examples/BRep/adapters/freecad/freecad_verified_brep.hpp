#pragma once
/*
 * FreeCAD Part::TopoShape / PartDesign Exact Algebraic B-Rep & Stage-3 TNP Adapter
 *
 * Host-independent C++20 bridge exposing FreeCAD's exact Boolean operations
 * (`fuse`, `common`, `cut`) plus deterministic algebraic `BrepTopoName` element
 * maps (`ElementMap` equivalent) that eliminate Topological Naming Problem (TNP)
 * index drift across parametric sketch/feature edits.
 */
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <vector>

extern "C" {
#include "brep_exact_core.h"
}

namespace freecad_verified {

/*
 * Stage 3 Deterministic Algebraic Topological Name (`BrepTopoName`):
 * Uniquely identifies a face or edge by its exact algebraic provenance
 * `(creator_feature_id, surf_kind, origin_face_tag, algebraic_cell_rank)`
 * rather than fragile array indices!
 */
struct BrepTopoName {
    uint32_t creator_feature = 0;
    uint32_t tool_feature = 0;
    uint32_t surf_kind = 0;
    uint32_t origin_face = 0;
    uint32_t cell_rank = 0; /* deterministic rank among split sub-faces of same parent */
    int32_t  orient = 1;

    std::string to_element_name() const;
    bool operator==(const BrepTopoName &o) const;
    bool operator<(const BrepTopoName &o) const;
};

struct VerifiedTopoShape {
    BrepShell shell{};
    bool valid = false;
    uint32_t feature_id = 0;
    int last_cert_rc = -1;
    int last_lineage_rc = -1;
    int last_sorted_rc = -1;
    double last_bool_ms = 0.0;
    double last_cert_ms = 0.0;
    double volume = 0.0;

    /* FreeCAD-style ElementMap: stable `BrepTopoName` -> current face index in `shell` */
    std::vector<BrepTopoName> face_names;
    std::vector<BrepX64TopoName> x64_shell_names;   /* shell-indexed (entity_idx == i) */
    std::vector<BrepX64TopoName> x64_sorted_map;    /* TopoKey-sorted ElementMap (x64 certified!) */
    std::map<std::string, uint32_t> element_map;

    VerifiedTopoShape() = default;
    ~VerifiedTopoShape();
    VerifiedTopoShape(const VerifiedTopoShape &) = delete;
    VerifiedTopoShape &operator=(const VerifiedTopoShape &) = delete;

    static std::shared_ptr<VerifiedTopoShape> make_box(
        uint32_t feature_id, double x0, double y0, double z0,
        double x1, double y1, double z1);

    static std::shared_ptr<VerifiedTopoShape> make_box_rat(
        uint32_t feature_id,
        i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
        i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d);

    static std::shared_ptr<VerifiedTopoShape> make_extruded_poly(
        uint32_t feature_id, const i64 *xs, const i64 *ys, u32 n_verts, i64 z0, i64 z1);

    static std::shared_ptr<VerifiedTopoShape> make_assembled(
        uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b);

    static std::shared_ptr<VerifiedTopoShape> transform_z(
        uint32_t feature_id, const VerifiedTopoShape &in, BrepNfKind dst_nf, i32 deg_mul_15);

    static std::shared_ptr<VerifiedTopoShape> make_cylinder(
        uint32_t feature_id, double cx, double cy, double z0, double z1, double r);

    static std::shared_ptr<VerifiedTopoShape> make_sphere(
        uint32_t feature_id, double cx, double cy, double cz, double r);

    /* FreeCAD `TopoShape::fuse`, `common`, `cut` with live 5-part `brep_cert_check` + TNP map! */
    static std::shared_ptr<VerifiedTopoShape> fuse(
        uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx);
    static std::shared_ptr<VerifiedTopoShape> common(
        uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx);
    static std::shared_ptr<VerifiedTopoShape> cut(
        uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx);

    /* Resolve a persistent FreeCAD ElementName (e.g. "F1:P:4#0") -> face index, or -1 if gone */
    int32_t resolve_element(const std::string &elem_name) const;

    /* Resolve via kernel-verified x86-64 O(log n) toponame_bsearch on x64_sorted_map! */
    int32_t resolve_element_x64(const BrepX64TopoName &key, BrepCtx *ctx = nullptr) const;

    /* Live verified STEP v2 export (AP214 Ed.3 / AP242) + on-disk NativeBRepStepVerify --strict */
    bool export_step(const std::string &path, bool ap242 = false, BrepCtx *ctx = nullptr) const;
    static bool verify_step_file_x64(const std::string &path, BrepStepVerifyReport *rep,
                                     bool strict = true, BrepCtx *ctx = nullptr);
};

} // namespace freecad_verified
