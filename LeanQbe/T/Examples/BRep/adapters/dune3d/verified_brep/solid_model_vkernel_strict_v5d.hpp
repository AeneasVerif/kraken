/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5d Internal Declarations for Curved Analytic CAD Dispatch in
 * `SolidModelStrictVerified` (`-DBREP_STRICT_VERIFIED_ONLY`).
 */
#pragma once

#include "solid_model_vkernel_strict.hpp"

#include "document/group/igroup_solid_model.hpp"
#include "util/paths.hpp"

#include <chrono>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace dune3d {

class GroupChamfer;
class GroupCircularSweep;
class GroupExtrude;
class GroupFillet;
class GroupLinearArray;
class GroupLoft;
class GroupMirrorHV;
class GroupPipe;
class GroupPolarArray;
class GroupSolidModelOperation;

namespace v5d_detail {

inline uint64_t op_to_vkab(IGroupSolidModel::Operation op) {
    return (op == IGroupSolidModel::Operation::INTERSECTION) ? BREP_VKAB_OP_INTER
         : (op == IGroupSolidModel::Operation::DIFFERENCE)   ? BREP_VKAB_OP_DIFF
                                                             : BREP_VKAB_OP_UNION;
}

/* Scan paths for curved analytic entities (`CIRCLE_2D`, `ARC_2D`) vs unsupported `BEZIER_2D`. */
void scan_paths_entity_kinds(const paths::Paths &paths, bool &has_curved, bool &has_bezier);

/* Build and finalize a `SolidModelStrictVerified` holding an analytic solid. */
std::shared_ptr<SolidModelStrictVerified> make_finished_analytic_model(
        const Document &doc, const Group &group,
        vkstrict::StrictAnalyticSolid &&feat, vkstrict::StrictAnalyticSolid &&acc,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

/* Finalize an analytic feature against the body's predecessor solid (if any). */
std::shared_ptr<SolidModelStrictVerified> finalize_strict_analytic_model(
        const Document &doc, const Group &group, IGroupSolidModel::Operation op,
        vkstrict::StrictAnalyticSolid &&feat,
        std::chrono::steady_clock::time_point t0, uint64_t calls0, std::string &err);

/* Curved analytic `GroupExtrude` (circles, arcs, mixed contours, circular holes). */
std::shared_ptr<const SolidModel> create_analytic_extrude(
        const Document &doc, GroupExtrude &group, const paths::Paths &paths,
        const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
        const glm::dvec3 &origin, double off_u, double off_v, double z0_d, double z1_d,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

/* Curved analytic `GroupLathe` (360) and `GroupRevolve` (partial) over lines, arcs, circles. */
std::shared_ptr<const SolidModel> create_analytic_circular_sweep(
        const Document &doc, GroupCircularSweep &group,
        double start_deg, double sweep_deg, bool full_360);

/* Curved analytic `GroupSolidModelOperation` (UNION / INTERSECTION / DIFFERENCE). */
std::shared_ptr<const SolidModel> create_analytic_boolean_op(
        const Document &doc, GroupSolidModelOperation &group,
        const SolidModelStrictVerified &arg, const SolidModelStrictVerified &tool,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

/* Curved analytic arrays & mirrors via live `NativeBRepVKernelAnalyticXform` (`vkax`). */
std::shared_ptr<const SolidModel> create_analytic_linear_array(
        const Document &doc, GroupLinearArray &group,
        const vkstrict::StrictAnalyticSolid &src,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

std::shared_ptr<const SolidModel> create_analytic_polar_array(
        const Document &doc, GroupPolarArray &group,
        const vkstrict::StrictAnalyticSolid &src,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

std::shared_ptr<const SolidModel> create_analytic_mirror_hv(
        const Document &doc, GroupMirrorHV &group,
        const vkstrict::StrictAnalyticSolid &src,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

/* Curved & countersink `GroupChamfer` + general/toroidal `GroupFillet` (`VKernelFillet` v2). */
std::shared_ptr<const SolidModel> create_analytic_chamfer(
        const Document &doc, GroupChamfer &group,
        const vkstrict::StrictAnalyticSolid &src,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

std::shared_ptr<const SolidModel> create_analytic_fillet(
        const Document &doc, GroupFillet &group,
        const vkstrict::StrictAnalyticSolid &src,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

/* Verified Freeform NURBS `EntityBezier2D` Extrude, `GroupLoft`, & `GroupPipe` (`FreeformProd`). */
std::shared_ptr<const SolidModel> create_freeform_bezier_extrude(
        const Document &doc, GroupExtrude &group, const paths::Paths &paths,
        const glm::dvec3 &wu, const glm::dvec3 &wv, const glm::dvec3 &wn,
        const glm::dvec3 &origin, double off_u, double off_v, double z0_d, double z1_d,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

std::shared_ptr<const SolidModel> create_freeform_loft(
        const Document &doc, GroupLoft &group,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

std::shared_ptr<const SolidModel> create_freeform_pipe(
        const Document &doc, GroupPipe &group,
        std::chrono::steady_clock::time_point t0, uint64_t calls0);

} // namespace v5d_detail
} // namespace dune3d
