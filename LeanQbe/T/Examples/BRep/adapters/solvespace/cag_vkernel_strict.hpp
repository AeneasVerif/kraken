/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Clean-room Stage V5d-2 Strict Verified-Only SolveSpace Adapter API
 * (`cag_vkernel_strict.hpp`):
 * Links EXCLUSIVELY against kernel-verified SysV x86-64 `libvbrep.a` +
 * `verified_slvs2_krawczyk_x64.o` (ZERO `brep_exact_core.c`, ZERO `cag_bridge.cpp`,
 * ZERO unverified `src/srf/` Booleans/NURBS).
 */
#ifndef SOLVESPACE_CAG_VKERNEL_STRICT_HPP
#define SOLVESPACE_CAG_VKERNEL_STRICT_HPP

#include "solvespace.h"
#include "vkernel_strict_analytic.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace SolveSpace {

struct CagStrictShell {
    enum class Kind : uint32_t {
        EMPTY = 0,
        POLY,
        ANALYTIC,
        FILLET
    };

    Kind                              kind = Kind::EMPTY;
    slvs_vkstrict::StrictPolyShell    poly;
    slvs_vkstrict::StrictAnalyticSolid analytic;
    slvs_vkstrict::StrictFilletShell  fillet;
    /* Per-face SolveSpace pickable hEntity IDs for POLY faces (ANALYTIC stores them in face_meta). */
    std::vector<uint32_t>             poly_face_entities;
    uint32_t                          color_rgba = 0xFF80A0C0u;

    bool initialized() const {
        if (kind == Kind::POLY)     return poly.valid();
        if (kind == Kind::ANALYTIC) return analytic.valid();
        if (kind == Kind::FILLET)   return fillet.valid();
        return false;
    }

    uint32_t num_faces() const {
        if (kind == Kind::POLY)     return static_cast<uint32_t>(poly.hdr.n_faces);
        if (kind == Kind::ANALYTIC) return static_cast<uint32_t>(analytic.faces.size());
        if (kind == Kind::FILLET)   return static_cast<uint32_t>(fillet.cnt.n_faces);
        return 0u;
    }

    double volume() const {
        if (kind == Kind::POLY)     return slvs_vkstrict::poly_shell_signed_volume(poly);
        if (kind == Kind::ANALYTIC) return analytic.exact_volume;
        if (kind == Kind::FILLET)   return slvs_vkstrict::fillet_shell_exact_volume(fillet);
        return 0.0;
    }

    void Clear() {
        kind = Kind::EMPTY;
        poly = {};
        analytic.clear();
        fillet = {};
        poly_face_entities.clear();
    }
};

/* Verified Extrude (single/multi-loop planar -> VKernelPoly+ProfileProd; circular/arc -> StepExportV3). */
std::shared_ptr<CagStrictShell> CagStrictExtrude(
    const SBezierLoopSetSet &sblss, Vector tbot, Vector ttop,
    Group *g, Sketch *sketch, std::string *status_out);

/* Verified Lathe / Revolve (quadric/torus -> exact analytic; planar -> ProfileProd+VKernelPoly). */
std::shared_ptr<CagStrictShell> CagStrictLatheRevolve(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef,
    Group *g, Sketch *sketch, std::string *status_out);

/* Verified Helix gate (zero-pitch -> Revolve; zero-angle -> Extrude; nonzero pitch+angle -> FAIL_CLOSED). */
std::shared_ptr<CagStrictShell> CagStrictHelix(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef, double dists, double distf,
    Group *g, Sketch *sketch, std::string *status_out);

/* Verified Linear (TRANSLATE) & Cyclotomic Polar (ROTATE) Step-and-Repeat via XformProd + VKernelAlg. */
std::shared_ptr<CagStrictShell> CagStrictStepRepeat(
    const CagStrictShell &src, Group *g, Sketch *sketch, std::string *status_out);

/* Verified Polyhedral & Curved Analytic Boolean (UNION, DIFFERENCE, INTERSECTION, ASSEMBLE). */
std::shared_ptr<CagStrictShell> CagStrictBoolean(
    const CagStrictShell &a, const CagStrictShell &b,
    Group::CombineAs how, std::string *status_out);

/* Export CagStrictShell to watertight SolveSpace SMesh with per-face picking provenance. */
bool CagStrictExportToSMesh(const CagStrictShell &sh, SMesh *sm, std::string *err_out = nullptr);

/* Export CagStrictShell to AP214 Ed.3 / AP242 STEP via verified StepExport v2/v3 + StepVerify --strict. */
bool CagStrictExportToStep(const CagStrictShell &sh, const char *path,
                           bool ap242 = false, std::string *err_out = nullptr);

/* Verified Exact 2D HLR projection + SVG export via VKernelHlr. */
bool CagStrictExportHlrSvg(const CagStrictShell &sh, Vector cam_u, Vector cam_v, Vector cam_d,
                           const char *svg_path, bool include_hidden = true,
                           std::string *err_out = nullptr);

/* Verified Exact Analytic Filleted / Rounded Box via VKernelFillet. */
std::shared_ptr<CagStrictShell> CagStrictMakeFilletedBox(
    double x0, double y0, double z0, double x1, double y1, double z1,
    double radius, uint64_t mode, RgbaColor color, std::string *status_out);

/* Remap pickable face entities on a CagStrictShell copy for Step-and-Repeat / group remapping. */
void CagStrictRemapFaces(CagStrictShell &sh, Group *g, int remap);

/* Telemetry: total live verified x86-64 calls since process start or last reset. */
uint64_t CagStrictTotalX64Calls();
void CagStrictResetX64Calls();

} // namespace SolveSpace

#endif /* SOLVESPACE_CAG_VKERNEL_STRICT_HPP */
