#ifndef SOLVESPACE_CAG_BRIDGE_H
#define SOLVESPACE_CAG_BRIDGE_H

#include "solvespace.h"
#include "brep_exact_core.h"
#include <cstring>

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

// Export BrepShell directly to SolveSpace SMesh (watertight + live verified x86-64 check_mesh_watertight!)
u64 CagExportToSMesh(BrepCtx *ctx, const BrepShell *sh, SMesh *sm,
                     u32 curve_segs = 16u, double *signed_vol_out = nullptr,
                     bool *x64_watertight_out = nullptr);

// Export BrepShell back to SolveSpace SShell (enforces >= 2-arc rule + live verified x86-64 check_export_loops!)
bool CagExportToSShell(const BrepShell *sh, SShell *out, int *n_closed_loops_split = nullptr, BrepCtx *ctx = nullptr);

// Export BrepShell to exact GeomVert-ID-keyed STEP AP214 (zero epsilon vertex merging!) & verify round-trip
bool CagExportToStep(const BrepShell *sh, const char *path);
bool CagVerifyStepWatertight(const char *path, const BrepShell *ref_sh, BrepStepVerifyReport *rep);

// Map SolveSpace CombineAs -> BrepOp
u64 CagOpFromSolveSpace(SSurface::CombineAs op);

} // namespace SolveSpace

#endif // SOLVESPACE_CAG_BRIDGE_H
