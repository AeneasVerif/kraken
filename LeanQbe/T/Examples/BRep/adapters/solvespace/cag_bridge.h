// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Clean-room SolveSpace <-> LeanQbe Verified Exact B-Rep Bridge API.

#ifndef SOLVESPACE_CAG_BRIDGE_H
#define SOLVESPACE_CAG_BRIDGE_H

#include "solvespace.h"
#include "brep_exact_core.h"
#include <cstring>
#include <memory>
#include <string>

namespace SolveSpace {

// RAII wrapper around BrepShell
struct CagShell {
    BrepShell sh;
    bool initialized;

    CagShell() : initialized(false) { memset(&sh, 0, sizeof(sh)); }
    ~CagShell() { Clear(); }
    CagShell(const CagShell &) = delete;
    CagShell &operator=(const CagShell &) = delete;
    CagShell(CagShell &&o) noexcept : sh(o.sh), initialized(o.initialized) {
        memset(&o.sh, 0, sizeof(o.sh));
        o.initialized = false;
    }
    CagShell &operator=(CagShell &&o) noexcept {
        if (this != &o) {
            Clear();
            sh = o.sh;
            initialized = o.initialized;
            memset(&o.sh, 0, sizeof(o.sh));
            o.initialized = false;
        }
        return *this;
    }
    void Clear() {
        if (initialized) {
            brep_shell_free(&sh);
            initialized = false;
        }
    }
};

// Thread-local BrepCtx for OpenMP safety
BrepCtx &CagThreadLocalCtx();

// Track 2 drop-in extension hooks (nullable; return nullptr to fall back cleanly)
using CagExtrudeArcHookFn = std::shared_ptr<CagShell>(*)(
    const SBezierLoopSet &sbls, Vector tbot, Vector ttop, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason);
using CagLatheRevolveHookFn = std::shared_ptr<CagShell>(*)(
    const SBezierLoopSet &sbls, Vector pt, Vector axis,
    double angles, double anglef, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason);
using CagStepRepeatHookFn = std::shared_ptr<CagShell>(*)(
    const CagShell &src, Group *g, Sketch *sketch, std::string *reason);
using CagHelixCheckHookFn = std::shared_ptr<CagShell>(*)(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef, double dists, double distf, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason);

struct CagExtensionHooks {
    CagExtrudeArcHookFn   extrude_arc   = nullptr;
    CagLatheRevolveHookFn lathe_revolve = nullptr;
    CagStepRepeatHookFn   step_repeat   = nullptr;
    CagHelixCheckHookFn   helix_check   = nullptr;
};

CagExtensionHooks &CagGetExtensionHooks();

// Interactive SolveSpace sketch-to-exact-BRep extrusion builder:
// Supports line segments, full circles, and arbitrary inner holes (polygons and/or circles),
// arbitrary 3D workplane orientations (exact axis-aligned, reused coplanar planes, or exact SO(3,Q)),
// optional bounded-denominator continued-fraction sketch-ingest rational snap, and face provenance metadata.
std::shared_ptr<CagShell> CagMakeExtrudeFromLoopSet(
    const SBezierLoopSet &sbls, Vector tbot, Vector ttop, Group *g,
    bool snap_rational = true, Sketch *sketch = nullptr,
    const BrepShell *prev_shell = nullptr, std::string *fallback_reason = nullptr);

// Helper: execute exact regularized Boolean + live 5-part brep_cert_check, returning certified shell & status string
std::shared_ptr<CagShell> CagBooleanExecAndCertify(
    const BrepShell *shA, const BrepShell *shB, Group::CombineAs how,
    std::string *status_out, BrepCertReport *report_out = nullptr);

// Mode A: Exact Algebraic Construction Tree Constructors (zero trig drift!)
CagShell CagMakeBox(i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1);
CagShell CagMakeBoxRat(i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
                       i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d);
CagShell CagMakeBoxExactF64(double x0, double y0, double z0, double x1, double y1, double z1);
CagShell CagMakeExtrudedPolyZ(const i64 *xs, const i64 *ys, u32 n_verts, i64 z0, i64 z1);
CagShell CagMakeCylinderZ(BrepNfKind nf_kind, i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i32 phase_deg_mul_15);
CagShell CagMakeCylinderZNf(BrepNfKind nf_kind, const BrepNfElem &cx, const BrepNfElem &cy,
                            i64 z0, i64 z1, const BrepNfElem &r, i32 phase_deg_mul_15);
CagShell CagMakeCylinderZCayley(i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i64 cayley_num, i64 cayley_den);
CagShell CagMakeSphere(i64 cx, i64 cy, i64 cz, i64 r);
CagShell CagMakeSphereRat(i64 cxn, i64 cxd, i64 cyn, i64 cyd, i64 czn, i64 czd, i64 rn, i64 rd);
CagShell CagMakeTorus(i64 R, i64 r);
CagShell CagMakeCone(i64 cx, i64 cy, i64 z_base, i64 z_apex, i64 r_base);
CagShell CagMakeHyperboloid(i64 cx, i64 cy, i64 z0, i64 z1, i64 r0,
                            i64 slope_num, i64 slope_den, i64 r_bot, i64 r_top);

// Exact rigid transforms & assembly over Q(theta)
CagShell CagTransformAxisAngle(const CagShell &in, BrepNfKind dst_nf,
                               int axis_idx, i32 deg_mul_15,
                               i64 tx, i64 ty, i64 tz);
CagShell CagTransformCayleyZ(const CagShell &in, i64 cayley_num, i64 cayley_den);
CagShell CagTransformCayleyX(const CagShell &in, i64 cayley_num, i64 cayley_den);
CagShell CagAssemble(const CagShell &a, const CagShell &b);
CagShell CagMakeDisjointArray(int nx, int ny, i64 xoff);

// Mode B: Live SolveSpace SShell Ingestion with verified x86-64 2-ULP Fingerprint Guard
bool CagImportFromSShell(SShell *ss, CagShell *out, int *n_recognized_quadrics = nullptr, BrepCtx *ctx = nullptr);

// Export BrepShell directly to SolveSpace SMesh (watertight + live verified x86-64 check_mesh_watertight
// + full BrepFace user_face_entity & user_color propagation for mouse face-picking!)
u64 CagExportToSMesh(BrepCtx *ctx, const BrepShell *sh, SMesh *sm,
                     u32 curve_segs = 16u, double *signed_vol_out = nullptr,
                     bool *x64_watertight_out = nullptr);

// Export BrepShell back to SolveSpace SShell (enforces >= 2-arc rule + live verified x86-64 check_export_loops
// + full BrepFace user_face_entity & user_color propagation!)
bool CagExportToSShell(const BrepShell *sh, SShell *out, int *n_closed_loops_split = nullptr, BrepCtx *ctx = nullptr);

// Export BrepShell to live verified STEP AP214 Ed.3 / AP242 (`NativeBRepStepExport` v2 +
// `NativeBRepStepVerify --strict`, zero epsilon vertex merging!) & verify round-trip
bool CagExportToStep(const BrepShell *sh, const char *path);
bool CagExportToStepAp242(const BrepShell *sh, const char *path);
bool CagVerifyStepWatertight(const char *path, const BrepShell *ref_sh, BrepStepVerifyReport *rep);
bool CagVerifyStepFileX64(const char *path, BrepStepVerifyReport *rep, bool strict = true);

// Verify Cond-1 closed 2-manifold sheet topology via live kernel-verified x86-64 check_sheet_topo
bool CagVerifyShellSheetsX64(BrepCtx *ctx, const BrepShell *sh);

// Map SolveSpace CombineAs -> BrepOp
u64 CagOpFromSolveSpace(SSurface::CombineAs op);
u64 CagOpFromGroupCombine(Group::CombineAs op);

} // namespace SolveSpace

#endif // SOLVESPACE_CAG_BRIDGE_H
