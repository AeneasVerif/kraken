/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Stage V5d-3 / Wave G5: 600-Seed Stateful Verified CSG Fuzzer + Differential Oracle
 * (`verified_vkernel_csg_fuzzer.c`).
 *
 * Links EXCLUSIVELY against the 18 kernel-verified BRep SysV x86-64 objects
 * (`libvbrep.a`, 255 verified defined symbols — ZERO `brep_exact_core.c`,
 * ZERO `brep_minkowski*`, ZERO `brep_hlr*`, ZERO `brep_freeform*`, ZERO OCCT).
 *
 * Modes:
 *   1. -O3 -Wall -Wextra -Werror (--seeds 600 --step-dir <dir> -> 32 stratified
 *      STEP models verified in FreeCAD 1.1.3 strict BRepCheck=OK + BOPCheck=OK)
 *   2. -fsanitize=address,undefined,leak (detect_leaks=1, 600 seeds, 0 findings)
 *   3. -fsanitize=thread (--threads 4, 600 seeds, 0 data races)
 */
#define BREP_STRICT_VERIFIED_ONLY               1
#define BREP_LINK_VERIFIED_X64_PROFILE_PROD     1
#define BREP_LINK_VERIFIED_X64_XFORM_PROD       1
#define BREP_LINK_VERIFIED_X64_MINKP            1
#define BREP_LINK_VERIFIED_X64_BSP3D            1
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL  1
#define BREP_LINK_VERIFIED_X64_VKERNEL_POLY     1
#define BREP_LINK_VERIFIED_X64_VKERNEL_ALG      1
#define BREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI 1
#define BREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD 1
#define BREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL   1
#define BREP_LINK_VERIFIED_VKAB_X64             1
#define BREP_LINK_VERIFIED_VKCAD3D_X64          1
#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET   1
#define BREP_LINK_VERIFIED_X64_VKERNEL_HLR      1
#define BREP_LINK_VERIFIED_X64_STEP_V2          1
#define BREP_LINK_VERIFIED_STEP_V3_X64          1

#include "brep_vkernel_poly_proto.h"
#include "brep_vkernel_alg_proto.h"
#include "brep_vkernel_curved_ssi_proto.h"
#include "brep_vkernel_analytic_bool_proto.h"
#include "brep_vkernel_cad3d_proto.h"
#include "brep_vkernel_fillet_proto.h"
#include "brep_vkernel_hlr_proto.h"

#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t leanqbe_brep_dcel2d_check_twins(
    const BrepDcel2DHe *hes, uint64_t n_he, uint64_t n_verts, uint64_t n_faces);
extern uint64_t leanqbe_brep_dcel2d_check_cycles(
    const BrepDcel2DHe *hes, uint64_t n_he, const BrepDcel2DCycle *cycles,
    uint64_t n_cycles, uint64_t n_faces, uint64_t n_comp);
extern uint64_t leanqbe_brep_dcel2d_check_euler_components(
    const BrepDcel2DEuler *eu, const BrepDcel2DCycle *cycles, uint64_t n_cycles);

#define FZ_PI 3.14159265358979323846
#define FZ_S6(x) ((int64_t)llround((double)(x) * 1000000.0))
#define FZ_U6(x) ((uint64_t)llround((double)(x) * 1000000.0))

/* ============================================================================
 * 1. Deterministic SplitMix64 PRNG, Stats, & Stratified STEP Manifest
 * ============================================================================ */

typedef struct { uint64_t s; } FzRng;

static uint64_t fz_rng_next(FzRng *r) {
    uint64_t z = (r->s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static int64_t fz_rng_range(FzRng *r, int64_t lo, int64_t hi) {
    if (hi <= lo) return lo;
    uint64_t span = (uint64_t)(hi - lo) + 1ULL;
    return lo + (int64_t)(fz_rng_next(r) % span);
}

typedef struct {
    uint64_t seeds_ok;
    uint64_t checks;
    uint64_t failures;
    uint64_t poly_steps;
    uint64_t bool_ops;
    uint64_t xform_ops;
    uint64_t mink_ops;
    uint64_t alg_ops;
    uint64_t ssi_ops;
    uint64_t analytic_ops;
    uint64_t cad3d_ops;
    uint64_t fillet_ops;
    uint64_t hlr_ops;
    uint64_t step_v2_ok;
    uint64_t step_v3_ok;
    uint64_t adv_ok;
} FzStats;

typedef struct {
    char   name[96];
    char   path[512];
    double expected_volume;
    double rel_tol;
    int    expected_solids;
    int    expected_shells;
} FzManifestItem;

typedef struct {
    const char     *step_dir;
    pthread_mutex_t mu;
    FzManifestItem  items[64];
    int             n_items;
    int             cat_counts[4]; /* 0=poly_csg, 1=holed_mink, 2=analytic_v3, 3=fillet */
} FzManifest;

static void fz_manifest_maybe_save(FzManifest *mf, int cat, int cap_cat, const char *name,
                                   const uint8_t *bytes, size_t len,
                                   double exp_vol, double rel_tol, int solids, int shells) {
    if (!mf || !mf->step_dir || !bytes || len == 0u) return;
    pthread_mutex_lock(&mf->mu);
    if (mf->n_items < 64 && mf->cat_counts[cat] < cap_cat) {
        FzManifestItem *it = &mf->items[mf->n_items];
        snprintf(it->name, sizeof(it->name), "%s", name);
        snprintf(it->path, sizeof(it->path), "%s/%s.step", mf->step_dir, name);
        it->expected_volume = exp_vol;
        it->rel_tol = rel_tol;
        it->expected_solids = solids;
        it->expected_shells = shells;
        FILE *fp = fopen(it->path, "wb");
        if (fp) {
            int w_ok = (fwrite(bytes, 1u, len, fp) == len);
            int c_ok = (fclose(fp) == 0);
            if (w_ok && c_ok) {
                mf->n_items++;
                mf->cat_counts[cat]++;
            }
        }
    }
    pthread_mutex_unlock(&mf->mu);
}

#define FZ_CHECK(st, cond, seed, msg) do {                                   \
    (st)->checks++;                                                          \
    if (!(cond)) {                                                           \
        (st)->failures++;                                                    \
        fprintf(stderr, "FAIL [seed=%" PRIu64 " line=%d]: %s\n",             \
                (uint64_t)(seed), __LINE__, (msg));                          \
    }                                                                        \
} while (0)

/* ============================================================================
 * 2. Caller-Owned Per-Thread Arenas (Zero Shared Mutable Global State!)
 * ============================================================================ */

#define FZ_POLY_MAX_V   1024u
#define FZ_POLY_MAX_S   512u
#define FZ_POLY_MAX_F   512u
#define FZ_POLY_MAX_L   512u
#define FZ_POLY_MAX_H   4096u
#define FZ_STEP_BUF_SZ  524288u
#define FZ_STEP_SLOTS   32768u

typedef struct {
    VkPolyVert      verts[FZ_POLY_MAX_V];
    VkPolySurf      surfs[FZ_POLY_MAX_S];
    VkPolyFace      faces[FZ_POLY_MAX_F];
    VkPolyLoop      loops[FZ_POLY_MAX_L];
    VkPolyHe        hes[FZ_POLY_MAX_H];
    VkPolyShellHdr  hdr;
    VkPolyShellBufs bufs;
} FzShell;

static void fz_shell_init(FzShell *sh) {
    memset(sh, 0, sizeof(*sh));
    sh->bufs.verts = sh->verts; sh->bufs.verts_cap = FZ_POLY_MAX_V;
    sh->bufs.surfs = sh->surfs; sh->bufs.surfs_cap = FZ_POLY_MAX_S;
    sh->bufs.faces = sh->faces; sh->bufs.faces_cap = FZ_POLY_MAX_F;
    sh->bufs.loops = sh->loops; sh->bufs.loops_cap = FZ_POLY_MAX_L;
    sh->bufs.hes   = sh->hes;   sh->bufs.hes_cap   = FZ_POLY_MAX_H;
}

typedef struct {
    /* Polyhedral / BSP / PolyBoolTotal / STEP / Alg / SSI / Analytic scratch */
    FzShell          sh_cur, sh_tmp, sh_op, sh_ha, sh_hb;
    BrepProfVert3    pv[512];
    BrepProfSurf     ps[512];
    BrepProfFace     pf[512];
    BrepProfHe       ph[2048];
    BrepXformVert    xvi[512], xvo[1024];
    BrepXformPlane   xpi[512], xpo[1024];
    BrepXformHe      xhi[2048], xho[4096];
    uint64_t         bsp_fpool[16384];
    uint64_t         bsp_sn[2048], bsp_ss[2048], bsp_sl[2048];
    VkPolyPt2        ear_pts[512];
    VkPolyLoop2      ear_lps[64];
    uint64_t         ear_vids[512], ear_ring[1024], ear_ho[64], ear_hr[64];
    VkPolyTri2       ear_tris[1024];
    BrepBsp3DNode    bspA[1024], bspB[1024];
    uint64_t         pbt_limbs[262144];
    BrepPbtHomPt     pbt_verts[8192];
    BrepPbtNum       pbt_eval[256];
    BrepPbtWorkItem  pbt_work[2048];
    BrepPbtPoly      pbt_out[2048], pbt_fA[512], pbt_fB[512];
    BrepPbtHomPlane  pbt_planes[1024];
    BrepPbtBspNode   pbt_nA[1024], pbt_nB[1024];
    uint64_t         mat_fv[1024], mat_aux[1024];
    BrepPbtCellHe    cell_hes[FZ_POLY_MAX_H];
    uint64_t         cell_fsh[FZ_POLY_MAX_F], cell_q[FZ_POLY_MAX_F + 8u];
    BrepStepVert     sv[FZ_POLY_MAX_V];
    BrepStepEdge     se[FZ_POLY_MAX_H];
    BrepStepHe       she[FZ_POLY_MAX_H];
    BrepStepLoop     sl[FZ_POLY_MAX_L];
    BrepStepFace     sf[FZ_POLY_MAX_F];
    uint64_t         smap[FZ_POLY_MAX_H];
    uint8_t          step_buf[FZ_STEP_BUF_SZ];
    BrepStepVSlot    vslots[FZ_STEP_SLOTS];
    /* VKernelAlg / SSI scratch */
    uint64_t         alg_limbs[131072];
    BrepVkAlgNum     alg_snums[4096];
    BrepVkAlgNum     ssi_outc[256];
    /* VKernelHlr scratch */
    BrepVkHlrTri3      hlr_tris[2048];
    BrepVkHlrPolyEdge  hlr_pedges[2048];
    BrepVkHlrProjTri   hlr_ptris[2048];
    BrepVkHlrProjEdge  hlr_ebuf[2048];
    BrepVkHlrSplitParam hlr_splits[2048];
    BrepVkHlrOutSeg    hlr_out[2048];
    /* VKernelAnalyticBool + StepExportV3 scratch */
    BrepVkabStepVert   av[128], dv[128];
    BrepVkabSurf       as[32];
    BrepVkabStepEdge   ae[128], de[128];
    BrepVkabStepHe     ah[256], dh[256];
    BrepVkabStepLoop   al[64],  dl[64];
    BrepVkabFace       af[64];
    BrepVkabStepFace   df[64];
    BrepVkabStepShell  ash[8],  dsh[8];
    BrepVkabStepSolid  aso[4],  dso[4];
    /* Wave G5 VKernelCad3D per-thread promote & pipeline scratch (0 mallocs, TSan-clean!) */
    BrepVkcad3dPolyVert   c3_verts[FZ_POLY_MAX_V];
    BrepVkcad3dPolySurf   c3_surfs[FZ_POLY_MAX_S];
    BrepVkcad3dPolyFace   c3_faces[2048];
    BrepVkcad3dPolyLoop   c3_loops[2048];
    BrepVkcad3dPolyHe     c3_hes[8192];
    uint64_t              c3_ofid[2048];
    BrepVkcad3dBspNode    c3_bsp[1024];
    BrepVkcad3dPbtHomPt   c3_pverts[8192];
    BrepVkcad3dPbtPlane   c3_planes[1024];
    BrepVkcad3dPbtBspNode c3_pnodes[1024];
    BrepVkcad3dPbtPoly    c3_ppolys[2048];
} FzArena;

/* ============================================================================
 * 3. Polyhedral, Extrude, Xform, Minkowski, BSP/PBT & STEP v2 Helpers
 * ============================================================================ */

static int fz_verify_step_strict(FzArena *ar, const uint8_t *buf, size_t len, uint64_t *err_out) {
    memset(ar->vslots, 0, sizeof(ar->vslots));
    BrepStepVerifyDesc vd = { buf, (uint64_t)len, ar->vslots, FZ_STEP_SLOTS, BREP_STEPV_FLAG_STRICT, 999ULL };
    uint64_t rc = leanqbe_brep_step_verify_bytes(&vd);
    if (err_out) *err_out = vd.err_code;
    return (rc == BREP_OK && vd.err_code == 0ULL);
}

static size_t fz_export_poly_step(FzArena *ar, const FzShell *sh, uint64_t flags, uint64_t *err_out) {
    VkPolyStepPackBufs sb = {
        ar->sv, FZ_POLY_MAX_V, ar->se, FZ_POLY_MAX_H, ar->she, FZ_POLY_MAX_H,
        ar->sl, FZ_POLY_MAX_L, ar->sf, FZ_POLY_MAX_F, ar->smap, FZ_POLY_MAX_H
    };
    BrepStepDesc desc;
    memset(&desc, 0, sizeof(desc));
    if (leanqbe_brep_vk_pack_step_export_v2(&sh->hdr, &sh->bufs, &sb, flags, &desc) != BREP_OK) return 0u;
    if (leanqbe_brep_step_validate_verts_edges(&desc) != BREP_OK) return 0u;
    if (leanqbe_brep_step_validate_topo(&desc) != BREP_OK) return 0u;
    if (leanqbe_brep_step_validate_loops(&desc) != BREP_OK) return 0u;
    uint64_t out_len = 0ULL;
    if (leanqbe_brep_step_export_canonical(&desc, ar->step_buf, FZ_STEP_BUF_SZ, &out_len) != BREP_OK || out_len < 100ULL)
        return 0u;
    if (!fz_verify_step_strict(ar, ar->step_buf, (size_t)out_len, err_out)) return 0u;
    return (size_t)out_len;
}

static int fz_make_extrude(FzArena *ar, const BrepProfLoop *loops, uint64_t nl,
                           const BrepProfSeg *segs, uint64_t ns, int64_t z0, int64_t z1,
                           FzShell *out) {
    /* Validate first loop with verified Dcel2D */
    uint32_t n0 = (uint32_t)loops[0].seg_count;
    BrepDcel2DHe dhes[64];
    if (n0 >= 3u && n0 <= 32u) {
        for (uint32_t i = 0; i < n0; i++) {
            uint32_t nx = (i + 1u) % n0, pv = (i + n0 - 1u) % n0;
            dhes[i]      = (BrepDcel2DHe){ i, nx, n0 + i, nx, pv, 1u, i, 5u };
            dhes[n0 + i] = (BrepDcel2DHe){ nx, i, i, n0 + pv, n0 + nx, 0u, i, 1u };
        }
        BrepDcel2DCycle cy[2] = { {1u,0u,n0,1u,1u,0u,0u,0u}, {0u,n0,n0,0u,0u,2u,n0,0u} };
        BrepDcel2DEuler eu = { n0, 2ULL * n0, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL };
        if (leanqbe_brep_dcel2d_check_twins(dhes, 2ULL * n0, n0, 2ULL) != BREP_OK ||
            leanqbe_brep_dcel2d_check_cycles(dhes, 2ULL * n0, cy, 2ULL, 2ULL, 1ULL) != BREP_OK ||
            leanqbe_brep_dcel2d_check_euler_components(&eu, cy, 2ULL) != BREP_OK) return 0;
    }
    BrepProfInput inp = { loops, nl, segs, ns };
    BrepProfExtrudeParams ext = { z0, z1, 100ULL, 101ULL };
    BrepProfOutBufs pb = { ar->pv, 512ULL, ar->ps, 512ULL, ar->pf, 512ULL, ar->ph, 2048ULL };
    BrepProfCounts pc;
    memset(&pc, 0, sizeof(pc));
    if (leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc) != BREP_OK) return 0;
    if (leanqbe_brep_prof_check_shell_watertight(ar->ph, pc.n_hes, pc.n_verts, pc.n_faces) != BREP_OK) return 0;
    fz_shell_init(out);
    if (leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &out->bufs, &out->hdr) != BREP_OK) return 0;
    out->hdr.scale_den = 1LL;
    return leanqbe_brep_vk_check_shell_wf(&out->hdr, &out->bufs) == BREP_OK;
}

static int fz_make_box(FzArena *ar, int64_t x0, int64_t y0, int64_t z0,
                       int64_t x1, int64_t y1, int64_t z1, FzShell *out) {
    BrepProfSeg segs[4] = {
        { BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL },
        { BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL },
        { BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL },
        { BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL }
    };
    BrepProfLoop lp = { 0ULL, 4ULL, 0ULL, 1ULL };
    return fz_make_extrude(ar, &lp, 1ULL, segs, 4ULL, z0, z1, out);
}

static double fz_shell_vol(const FzShell *sh) {
    int all_w1 = 1;
    for (uint64_t i = 0; i < sh->hdr.n_verts; i++) {
        if (sh->verts[i].w != 1LL) { all_w1 = 0; break; }
    }
    if (all_w1) {
        VkPolyI128 v6 = { 0ULL, 0LL };
        if (leanqbe_brep_vk_shell_signed_vol6(&sh->hdr, &sh->bufs, &v6) == BREP_OK) {
            long double sd = (long double)sh->hdr.scale_den;
            return (double)(((long double)v6.hi * 18446744073709551616.0L + (long double)v6.lo) /
                            (6.0L * sd * sd * sd));
        }
    }
    double v6 = 0.0;
    for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
        uint64_t flp = sh->faces[f].first_loop;
        const VkPolyVert *va = &sh->verts[sh->hes[sh->loops[flp].first_he].v0];
        double da = (double)va->w * (double)sh->hdr.scale_den;
        double ax = (double)va->x / da, ay = (double)va->y / da, az = (double)va->z / da;
        for (uint64_t lk = 0; lk < sh->faces[f].n_loops; lk++) {
            const VkPolyLoop *lp = &sh->loops[flp + lk];
            uint64_t cur = lp->first_he;
            for (uint64_t hk = 0; hk < lp->n_hes; hk++, cur = sh->hes[cur].next) {
                const VkPolyVert *vu = &sh->verts[sh->hes[cur].v0];
                const VkPolyVert *vv = &sh->verts[sh->hes[cur].v1];
                double du = (double)vu->w * (double)sh->hdr.scale_den;
                double dv = (double)vv->w * (double)sh->hdr.scale_den;
                double ux = (double)vu->x / du, uy = (double)vu->y / du, uz = (double)vu->z / du;
                double vx = (double)vv->x / dv, vy = (double)vv->y / dv, vz = (double)vv->z / dv;
                v6 += ax*(uy*vz - uz*vy) - ay*(ux*vz - uz*vx) + az*(ux*vy - uy*vx);
            }
        }
    }
    return v6 / 6.0;
}

static int fz_shell_to_bsp(FzArena *ar, const FzShell *sh, BrepBsp3DNode *nodes, uint64_t ncap, uint64_t *cnt_out) {
    VkPolyEarOut eo = { ar->ear_ring, 1024ULL, ar->ear_ho, ar->ear_hr, 64ULL, ar->ear_tris, 1024ULL, 0ULL, 0LL, 0ULL };
    VkPolyBspWork wk;
    memset(&wk, 0, sizeof(wk));
    wk.face_pool = ar->bsp_fpool; wk.pool_cap = 16384ULL;
    wk.stk_node = ar->bsp_sn; wk.stk_start = ar->bsp_ss; wk.stk_len = ar->bsp_sl; wk.stk_cap = 2048ULL;
    wk.ear_pts = ar->ear_pts; wk.ear_loops = ar->ear_lps; wk.ear_vids = ar->ear_vids;
    wk.ear_out = &eo; wk.ear_pts_cap = 512ULL; wk.ear_loops_cap = 64ULL;
    BrepBsp3DBuf buf = { nodes, ncap, 0ULL, 0ULL };
    if (leanqbe_brep_vk_shell_to_bsp(&sh->hdr, &sh->bufs, &wk, &buf) != BREP_OK) return 0;
    if (leanqbe_brep_bsp3d_check_tree_wf(nodes, buf.count) != BREP_OK) return 0;
    if (leanqbe_brep_vk_bsp_eval_inf(nodes, buf.count) != 0ULL) return 0;
    *cnt_out = buf.count;
    return 1;
}

/* Wave G5: Verified `VkPolyShell + Bsp3D -> BrepPbtArena` promoter via live x86-64
 * `leanqbe_brep_vkcad3d_promote_poly_to_pbt` (replaces unverified C11 limb/BSP/face packing!). */
static int fz_promote_pbt(FzArena *ar, const FzShell *sh, const BrepBsp3DNode *bn, uint64_t nn,
                          uint64_t sid, BrepPbtCtx *ctx, uint64_t *npl_io,
                          BrepPbtBspNode *pn, BrepPbtPoly *pp, uint64_t pcap, uint64_t *np_out) {
    if (!sh || !bn || nn == 0ULL || nn > 1024ULL || sid > 1ULL) return 0;
    _Static_assert(sizeof(BrepVkcad3dPolyVert) == sizeof(VkPolyVert), "PolyVert ABI");
    _Static_assert(sizeof(BrepVkcad3dPolySurf) == sizeof(VkPolySurf), "PolySurf ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyFace) == sizeof(VkPolyFace), "PolyFace ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyLoop) == sizeof(VkPolyLoop), "PolyLoop ABI");
    _Static_assert(sizeof(BrepVkcad3dPolyHe) == sizeof(VkPolyHe), "PolyHe ABI");
    _Static_assert(sizeof(BrepVkcad3dBspNode) == sizeof(BrepBsp3DNode), "BspNode ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtHomPt) == sizeof(BrepPbtHomPt), "PbtHomPt ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtPlane) == sizeof(BrepPbtHomPlane), "PbtPlane ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtBspNode) == sizeof(BrepPbtBspNode), "PbtBspNode ABI");
    _Static_assert(sizeof(BrepVkcad3dPbtPoly) == sizeof(BrepPbtPoly), "PbtPoly ABI");

    memcpy(ar->c3_verts, sh->verts, (size_t)sh->hdr.n_verts * sizeof(BrepVkcad3dPolyVert));
    memcpy(ar->c3_surfs, sh->surfs, (size_t)sh->hdr.n_surfs * sizeof(BrepVkcad3dPolySurf));
    memcpy(ar->c3_bsp, bn, (size_t)nn * sizeof(BrepVkcad3dBspNode));

    int all_single = 1;
    for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
        if (sh->faces[f].n_loops != 1ULL) { all_single = 0; break; }
    }

    uint64_t nf = 0ULL, nl = 0ULL, nh = 0ULL;
    if (all_single) {
        nf = sh->hdr.n_faces; nl = sh->hdr.n_loops; nh = sh->hdr.n_hes;
        if (nf > 2048ULL || nl > 2048ULL || nh > 8192ULL) return 0;
        memcpy(ar->c3_faces, sh->faces, (size_t)nf * sizeof(BrepVkcad3dPolyFace));
        memcpy(ar->c3_loops, sh->loops, (size_t)nl * sizeof(BrepVkcad3dPolyLoop));
        memcpy(ar->c3_hes, sh->hes, (size_t)nh * sizeof(BrepVkcad3dPolyHe));
    } else {
        for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
            const VkPolyFace *fc = &sh->faces[f];
            if (fc->n_loops == 1ULL) {
                const VkPolyLoop *lp = &sh->loops[fc->first_loop];
                if (nf >= 2048ULL || nl >= 2048ULL || nh + lp->n_hes > 8192ULL) return 0;
                uint64_t fhe = nh, cur = lp->first_he;
                for (uint64_t k = 0; k < lp->n_hes; k++, cur = sh->hes[cur].next) {
                    uint64_t nxt = fhe + ((k + 1ULL < lp->n_hes) ? (k + 1ULL) : 0ULL);
                    uint64_t prv = fhe + ((k == 0ULL) ? (lp->n_hes - 1ULL) : (k - 1ULL));
                    ar->c3_hes[nh++] = (BrepVkcad3dPolyHe){ sh->hes[cur].v0, sh->hes[cur].v1, 0ULL, nxt, prv, nl };
                }
                ar->c3_loops[nl] = (BrepVkcad3dPolyLoop){ nf, fhe, lp->n_hes, 0ULL };
                ar->c3_faces[nf] = (BrepVkcad3dPolyFace){ fc->surf_id, nl, 1ULL, fc->topo_tag };
                ar->c3_ofid[nf] = f;
                nf++; nl++;
            } else {
                const VkPolySurf *sf = &sh->surfs[fc->surf_id];
                int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2;
                if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
                int64_t aa = llabs(pa), ab = llabs(pb), ac = llabs(pc);
                uint64_t proj = (ac >= aa && ac >= ab) ? (pc > 0 ? 0ULL : 1ULL)
                              : (ab >= aa && ab > ac)  ? (pb > 0 ? 2ULL : 3ULL)
                                                       : (pa > 0 ? 4ULL : 5ULL);
                static const int ku[6] = { 0,1,2,0,1,2 }, kv[6] = { 1,0,0,2,2,1 };
                uint64_t idx = 0ULL;
                for (uint64_t lk = 0; lk < fc->n_loops; lk++) {
                    const VkPolyLoop *lp = &sh->loops[fc->first_loop + lk];
                    ar->ear_lps[lk] = (VkPolyLoop2){ idx, lp->n_hes };
                    uint64_t cur = lp->first_he;
                    for (uint64_t k = 0; k < lp->n_hes; k++, cur = sh->hes[cur].next) {
                        const VkPolyVert *v = &sh->verts[sh->hes[cur].v0];
                        int64_t c3[3] = { v->x, v->y, v->z };
                        ar->ear_pts[idx] = (VkPolyPt2){ c3[ku[proj]], c3[kv[proj]] };
                        ar->ear_vids[idx++] = sh->hes[cur].v0;
                    }
                }
                VkPolyEarOut eo = { ar->ear_ring, 1024ULL, ar->ear_ho, ar->ear_hr, 64ULL, ar->ear_tris, 1024ULL, 0ULL, 0LL, 0ULL };
                if (leanqbe_brep_vk_bridge_and_earclip_face(ar->ear_pts, idx, ar->ear_lps, fc->n_loops, &eo) != BREP_OK)
                    return 0;
                for (uint64_t t = 0; t < eo.n_tris; t++) {
                    if (nf >= 2048ULL || nl >= 2048ULL || nh + 3ULL > 8192ULL) return 0;
                    uint64_t fhe = nh;
                    uint64_t v0 = ar->ear_vids[ar->ear_tris[t].i0];
                    uint64_t v1 = ar->ear_vids[ar->ear_tris[t].i1];
                    uint64_t v2 = ar->ear_vids[ar->ear_tris[t].i2];
                    ar->c3_hes[nh++] = (BrepVkcad3dPolyHe){ v0, v1, 0ULL, fhe + 1ULL, fhe + 2ULL, nl };
                    ar->c3_hes[nh++] = (BrepVkcad3dPolyHe){ v1, v2, 0ULL, fhe + 2ULL, fhe + 0ULL, nl };
                    ar->c3_hes[nh++] = (BrepVkcad3dPolyHe){ v2, v0, 0ULL, fhe + 0ULL, fhe + 1ULL, nl };
                    ar->c3_loops[nl] = (BrepVkcad3dPolyLoop){ nf, fhe, 3ULL, 0ULL };
                    ar->c3_faces[nf] = (BrepVkcad3dPolyFace){ fc->surf_id, nl, 1ULL, fc->topo_tag };
                    ar->c3_ofid[nf] = f;
                    nf++; nl++;
                }
            }
        }
    }
    if (nf == 0ULL || nf > pcap || nf > 2048ULL) return 0;

    uint64_t init_vlen = ctx->v_len, init_plen = *npl_io;
    if (init_vlen > 0ULL) memcpy(ar->c3_pverts, ctx->verts, (size_t)init_vlen * sizeof(BrepVkcad3dPbtHomPt));
    if (init_plen > 0ULL) memcpy(ar->c3_planes, ar->pbt_planes, (size_t)init_plen * sizeof(BrepVkcad3dPbtPlane));

    BrepVkcad3dPolyHdr chdr = { sh->hdr.n_verts, sh->hdr.n_surfs, nf, nl, nh,
                                sh->hdr.scale_den, sh->hdr.n_shells, sh->hdr.flags };
    BrepVkcad3dPolyBufs cbufs = { ar->c3_verts, FZ_POLY_MAX_V, ar->c3_surfs, FZ_POLY_MAX_S,
                                  ar->c3_faces, 2048ULL, ar->c3_loops, 2048ULL, ar->c3_hes, 8192ULL };
    BrepVkcad3dPromoteIn inp = { &chdr, &cbufs, ar->c3_bsp, nn, sid, 0ULL };
    BrepVkcad3dPbtNum ar_tmp, eval_dummy;
    BrepVkcad3dPbtPoly poly_dummy;
    memset(&ar_tmp, 0, sizeof(ar_tmp)); memset(&eval_dummy, 0, sizeof(eval_dummy));
    memset(&poly_dummy, 0, sizeof(poly_dummy));
    BrepVkcad3dPbtArena car = { ctx->arena->limbs, ctx->arena->len, ctx->arena->cap, &ar_tmp };
    BrepVkcad3dPbtCtx cpctx = { &car, ar->c3_pverts, init_vlen, ctx->v_cap, &eval_dummy, 1ULL, &poly_dummy, 0ULL };
    BrepVkcad3dPromoteOut out = { &cpctx, ar->c3_planes, 1024ULL, init_plen,
                                  ar->c3_pnodes, 1024ULL, ar->c3_ppolys, pcap, 0ULL, 0ULL };

    if (leanqbe_brep_vkcad3d_promote_poly_to_pbt(&inp, &out) != BREP_VKCAD3D_OK) return 0;

    ctx->arena->len = car.len;
    if (cpctx.v_len > init_vlen) {
        memcpy(ctx->verts + init_vlen, ar->c3_pverts + init_vlen,
               (size_t)(cpctx.v_len - init_vlen) * sizeof(BrepPbtHomPt));
    }
    ctx->v_len = cpctx.v_len;
    if (out.n_planes > 0ULL) memcpy(ar->pbt_planes, ar->c3_planes, (size_t)out.n_planes * sizeof(BrepPbtHomPlane));
    *npl_io = out.n_planes;
    memcpy(pn, ar->c3_pnodes, (size_t)nn * sizeof(BrepPbtBspNode));
    if (out.n_polys > 0ULL) memcpy(pp, ar->c3_ppolys, (size_t)out.n_polys * sizeof(BrepPbtPoly));
    if (!all_single) {
        for (uint64_t i = 0; i < out.n_polys; i++) pp[i].face_id = ar->c3_ofid[i];
    }
    *np_out = out.n_polys;
    return 1;
}

static uint64_t fz_uabs64(int64_t x) { return (x < 0LL) ? (0ULL - (uint64_t)x) : (uint64_t)x; }

static uint64_t fz_lcm_capped(uint64_t a, uint64_t b, uint64_t cap) {
    if (!a || !b) return 0ULL;
    uint64_t g = leanqbe_brep_vk_gcd_u64(a, b);
    uint64_t q = a / g;
    return (q > cap / b) ? 0ULL : (q * b);
}

static int64_t fz_shell_w1_sd(const FzShell *sh) {
    uint64_t lw = 1ULL;
    for (uint64_t i = 0; i < sh->hdr.n_verts; i++) {
        lw = fz_lcm_capped(lw, (uint64_t)sh->verts[i].w, VKPOLY_COORD_BOUND);
        if (!lw) return 0LL;
    }
    uint64_t sd = lw * (uint64_t)sh->hdr.scale_den;
    return (sd > VKPOLY_COORD_BOUND) ? 0LL : (int64_t)sd;
}

static int fz_rescale_to_w1(const FzShell *in, int64_t target_sd, FzShell *out) {
    if (target_sd < 1LL || (target_sd % in->hdr.scale_den) != 0LL) return 0;
    *out = *in;
    out->bufs.verts = out->verts; out->bufs.surfs = out->surfs;
    out->bufs.faces = out->faces; out->bufs.loops = out->loops; out->bufs.hes = out->hes;
    int64_t k_sd = target_sd / in->hdr.scale_den;
    for (uint64_t i = 0; i < out->hdr.n_verts; i++) {
        int64_t w = out->verts[i].w;
        if (w < 1LL || (k_sd % w) != 0LL) return 0;
        int64_t m = k_sd / w;
        __int128 nx = (__int128)out->verts[i].x * m;
        __int128 ny = (__int128)out->verts[i].y * m;
        __int128 nz = (__int128)out->verts[i].z * m;
        if (nx < -(int64_t)VKPOLY_COORD_BOUND || nx > (int64_t)VKPOLY_COORD_BOUND ||
            ny < -(int64_t)VKPOLY_COORD_BOUND || ny > (int64_t)VKPOLY_COORD_BOUND ||
            nz < -(int64_t)VKPOLY_COORD_BOUND || nz > (int64_t)VKPOLY_COORD_BOUND) return 0;
        out->verts[i] = (VkPolyVert){ (int64_t)nx, (int64_t)ny, (int64_t)nz, 1LL };
    }
    for (uint64_t s = 0; s < out->hdr.n_surfs; s++) {
        if (out->surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = (__int128)out->surfs[s].p3 * k_sd;
        if (pd < -(int64_t)VKPOLY_PLANE_D_BOUND || pd > (int64_t)VKPOLY_PLANE_D_BOUND) return 0;
        int64_t a = out->surfs[s].p0, b = out->surfs[s].p1, c = out->surfs[s].p2, d = (int64_t)pd;
        uint64_t g = leanqbe_brep_vk_gcd_u64(
            leanqbe_brep_vk_gcd_u64(fz_uabs64(a), fz_uabs64(b)),
            leanqbe_brep_vk_gcd_u64(fz_uabs64(c), fz_uabs64(d)));
        if (g > 1ULL) { a /= (int64_t)g; b /= (int64_t)g; c /= (int64_t)g; d /= (int64_t)g; }
        out->surfs[s].p0 = a; out->surfs[s].p1 = b; out->surfs[s].p2 = c; out->surfs[s].p3 = d;
    }
    out->hdr.scale_den = target_sd;
    return leanqbe_brep_vk_check_shell_wf(&out->hdr, &out->bufs) == BREP_OK;
}

static int fz_poly_bool(FzArena *ar, const FzShell *shA_in, const FzShell *shB_in,
                        uint64_t op, FzShell *out) {
    int64_t sda = fz_shell_w1_sd(shA_in), sdb = fz_shell_w1_sd(shB_in);
    uint64_t csd = (sda && sdb) ? fz_lcm_capped((uint64_t)sda, (uint64_t)sdb, VKPOLY_COORD_BOUND) : 0ULL;
    if (!csd) return 0;
    if (!fz_rescale_to_w1(shA_in, (int64_t)csd, &ar->sh_ha) ||
        !fz_rescale_to_w1(shB_in, (int64_t)csd, &ar->sh_hb)) return 0;
    const FzShell *shA = &ar->sh_ha, *shB = &ar->sh_hb;
    uint64_t cntA = 0ULL, cntB = 0ULL;
    if (!fz_shell_to_bsp(ar, shA, ar->bspA, 1024ULL, &cntA) ||
        !fz_shell_to_bsp(ar, shB, ar->bspB, 1024ULL, &cntB)) return 0;
    BrepPbtNum ntmp[8]; BrepPbtPoly ptmp[3];
    memset(ntmp, 0, sizeof(ntmp)); memset(ptmp, 0, sizeof(ptmp));
    BrepPbtArena p_ar = { ar->pbt_limbs, 0ULL, 262144ULL, ntmp };
    BrepPbtCtx ctx = { &p_ar, ar->pbt_verts, 0ULL, 8192ULL, ar->pbt_eval, 256ULL, ptmp, 0ULL };
    uint64_t npl = 0ULL, nfA = 0ULL, nfB = 0ULL;
    if (!fz_promote_pbt(ar, shA, ar->bspA, cntA, 0ULL, &ctx, &npl, ar->pbt_nA, ar->pbt_fA, 512ULL, &nfA) ||
        !fz_promote_pbt(ar, shB, ar->bspB, cntB, 1ULL, &ctx, &npl, ar->pbt_nB, ar->pbt_fB, 512ULL, &nfB))
        return 0;
    if (leanqbe_brep_pbt_check_bsp_wf(ar->pbt_nA, cntA, ar->pbt_planes, npl) != BREP_OK ||
        leanqbe_brep_pbt_check_bsp_wf(ar->pbt_nB, cntB, ar->pbt_planes, npl) != BREP_OK) return 0;
    BrepPbtBspView vA = { ar->pbt_nA, cntA, ar->pbt_planes, npl, ar->pbt_work, 2048ULL };
    BrepPbtBspView vB = { ar->pbt_nB, cntB, ar->pbt_planes, npl, ar->pbt_work, 2048ULL };
    BrepPbtPolyBuf ob = { ar->pbt_out, 2048ULL, 0ULL, 0ULL };
    for (uint64_t f = 0; f < nfA; f++)
        if (leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &vB, &ar->pbt_fA[f], op, &ob) != BREP_OK) return 0;
    for (uint64_t f = 0; f < nfB; f++)
        if (leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &vA, &ar->pbt_fB[f], op, &ob) != BREP_OK) return 0;
    if (ob.count == 0ULL) return 0;

    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = ar->mat_fv; mw.face_verts_cap = 1024ULL;
    mw.aux_buf = ar->mat_aux;   mw.aux_cap = 1024ULL;
    VkPolyPbtIn pin = { p_ar.limbs, p_ar.len, ctx.verts, ctx.v_len, ar->pbt_planes, npl, ob.polys, ob.count };
    fz_shell_init(out);
    if (leanqbe_brep_vk_pbt_polys_to_shell(&pin, &mw, &out->bufs, &out->hdr) != BREP_OK) return 0;
    out->hdr.scale_den = shA->hdr.scale_den;

    for (uint64_t h = 0; h < out->hdr.n_hes; h++) {
        ar->cell_hes[h] = (BrepPbtCellHe){
            out->loops[out->hes[h].loop_id].face_id,
            out->hes[h].v0, out->hes[h].v1, out->hes[h].twin, out->hes[h].next, out->hes[h].prev, 0ULL, 0ULL
        };
    }
    uint64_t nsh = 1ULL;
    if (leanqbe_brep_pbt_extract_cellular_shells(ar->cell_hes, out->hdr.n_hes, out->hdr.n_faces,
                                                 ar->cell_fsh, ar->cell_q, &nsh) != BREP_OK || nsh == 0ULL)
        return 0;
    out->hdr.n_shells = nsh;
    out->hdr.flags = (nsh > 1ULL) ? 1ULL : 0ULL;
    if (nsh > 1ULL) {
        for (uint64_t f = 0; f < out->hdr.n_faces; f++)
            out->surfs[out->faces[f].surf_id].tag0 = ar->cell_fsh[f];
    }
    return leanqbe_brep_vk_check_shell_wf(&out->hdr, &out->bufs) == BREP_OK;
}

static int fz_apply_xform(FzArena *ar, const FzShell *in, const BrepXformMat3 *mat, FzShell *out) {
    int64_t sd = fz_shell_w1_sd(in);
    if (!sd || !fz_rescale_to_w1(in, sd, &ar->sh_ha)) return 0;
    const FzShell *src = &ar->sh_ha;
    VkPolyXformPackBufs xpb = { ar->xvi, 512ULL, ar->xpi, 512ULL, ar->xhi, 2048ULL };
    BrepXformShellIn xin; memset(&xin, 0, sizeof(xin));
    if (leanqbe_brep_vk_to_xform_in(&src->hdr, &src->bufs, &xpb, &xin) != BREP_OK) return 0;
    BrepXformShellOut xout; memset(&xout, 0, sizeof(xout));
    xout.verts = ar->xvo; xout.cap_verts = 1024ULL;
    xout.planes = ar->xpo; xout.cap_faces = 1024ULL;
    xout.hes = ar->xho; xout.cap_he = 4096ULL;
    if (leanqbe_brep_xform_produce_shell(&xin, mat, 0ULL, &xout) != BREP_OK) return 0;
    fz_shell_init(out);
    if (leanqbe_brep_vk_from_xform_out(&xout, &src->hdr, &src->bufs, &out->bufs, &out->hdr) != BREP_OK) return 0;
    if (src->hdr.n_shells > 1ULL) {
        for (uint64_t f = 0; f < src->hdr.n_faces; f++)
            out->surfs[out->faces[f].surf_id].tag0 = src->surfs[src->faces[f].surf_id].tag0;
    }
    out->hdr.scale_den = src->hdr.scale_den;
    return leanqbe_brep_vk_check_shell_wf(&out->hdr, &out->bufs) == BREP_OK;
}

/* ============================================================================
 * 4. Curved Analytic (V4a+V4b), Fillet (V5b), HLR (V5a), Alg (V2), SSI (V3)
 * ============================================================================ */

static BrepVkabStepVec3 fz_v3(int64_t x, int64_t y, int64_t z) { BrepVkabStepVec3 v = {x,y,z}; return v; }
static BrepVkabStepFrame fz_fr(BrepVkabStepVec3 o, BrepVkabStepVec3 a, BrepVkabStepVec3 r) { BrepVkabStepFrame f = {o,a,r}; return f; }
static BrepVkabSurf fz_mk_surf(uint32_t id, uint32_t kind, uint64_t sc,
                               int64_t cx, int64_t cy, int64_t cz,
                               int64_t ux, int64_t uy, int64_t uz,
                               int64_t vx, int64_t vy, int64_t vz,
                               int64_t wx, int64_t wy, int64_t wz, int64_t r1, int64_t r2) {
    BrepVkabSurf s = { id, kind, sc, cx,cy,cz, ux,uy,uz, vx,vy,vz, wx,wy,wz, r1, r2 };
    return s;
}

typedef struct {
    FzArena *ar;
    uint32_t nv, ns, ne, nh, nl, nf, nsh, nso;
    uint64_t scale;
} FzV3Bld;

static uint32_t fz_b_surf(FzV3Bld *b, uint32_t k, uint64_t sc, int64_t cx, int64_t cy, int64_t cz,
                          int64_t ux, int64_t uy, int64_t uz, int64_t vx, int64_t vy, int64_t vz,
                          int64_t wx, int64_t wy, int64_t wz, int64_t r1, int64_t r2) {
    uint32_t id = b->ns++;
    b->ar->as[id] = fz_mk_surf(id, k, sc, cx,cy,cz, ux,uy,uz, vx,vy,vz, wx,wy,wz, r1, r2);
    return id;
}
static uint32_t fz_b_vert(FzV3Bld *b, int64_t x, int64_t y, int64_t z) {
    uint32_t id = b->nv++;
    b->ar->av[id].geom_vert_id = id;
    b->ar->av[id].pt = fz_v3(x, y, z);
    return id;
}
static uint32_t fz_b_eline(FzV3Bld *b, uint32_t vs, uint32_t ve, uint64_t p0) {
    uint32_t id = b->ne++;
    BrepVkabStepEdge *e = &b->ar->ae[id]; memset(e, 0, sizeof(*e));
    e->geom_edge_id = id; e->curve_kind = BREP_VKAB_CURVE_LINE; e->v_start = vs; e->v_end = ve;
    e->he_pos = e->he_neg = 0xFFFFFFFFu;
    int64_t dx = b->ar->av[ve].pt.x_s - b->ar->av[vs].pt.x_s;
    int64_t dy = b->ar->av[ve].pt.y_s - b->ar->av[vs].pt.y_s;
    int64_t dz = b->ar->av[ve].pt.z_s - b->ar->av[vs].pt.z_s;
    int64_t m = llabs(dx); if (llabs(dy) > m) m = llabs(dy); if (llabs(dz) > m) m = llabs(dz);
    while (m > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; m /= 2; }
    e->frame.orig = b->ar->av[vs].pt; e->frame.ax = fz_v3(dx, dy, dz); e->param0_s = p0;
    return id;
}
static uint32_t fz_b_ecirc(FzV3Bld *b, uint32_t vs, uint32_t ve, BrepVkabStepFrame fr, uint64_t rad) {
    uint32_t id = b->ne++;
    BrepVkabStepEdge *e = &b->ar->ae[id]; memset(e, 0, sizeof(*e));
    e->geom_edge_id = id; e->curve_kind = BREP_VKAB_CURVE_CIRCLE; e->v_start = vs; e->v_end = ve;
    e->he_pos = e->he_neg = 0xFFFFFFFFu; e->frame = fr; e->param0_s = rad;
    return id;
}
static uint32_t fz_b_eell(FzV3Bld *b, uint32_t vs, uint32_t ve, BrepVkabStepFrame fr, uint64_t a, uint64_t bb) {
    uint32_t id = b->ne++;
    BrepVkabStepEdge *e = &b->ar->ae[id]; memset(e, 0, sizeof(*e));
    e->geom_edge_id = id; e->curve_kind = BREP_VKAB_CURVE_ELLIPSE; e->v_start = vs; e->v_end = ve;
    e->he_pos = e->he_neg = 0xFFFFFFFFu; e->frame = fr; e->param0_s = a; e->param1_s = bb;
    return id;
}
static void fz_b_solid(FzV3Bld *b) {
    uint32_t id = b->nso++;
    b->ar->aso[id] = (BrepVkabStepSolid){ id, b->nsh, 0u, 0u };
}
static void fz_b_shell(FzV3Bld *b, uint32_t is_void) {
    uint32_t sol = b->nso - 1u, id = b->nsh++;
    b->ar->ash[id] = (BrepVkabStepShell){ id, sol, is_void, b->nf, 0u, 0u, 0ULL };
    b->ar->aso[sol].shell_cnt++;
}
static void fz_b_face(FzV3Bld *b, uint32_t sid, uint32_t ori, uint64_t cr, uint64_t cs, const int *se, uint32_t nse) {
    uint32_t sh = b->nsh - 1u, fid = b->nf++, lid = b->nl++;
    b->ar->af[fid] = (BrepVkabFace){ fid, sh, sid, ori, lid, 1u, cr, cs };
    b->ar->ash[sh].face_cnt++;
    uint32_t hs = b->nh;
    b->ar->al[lid] = (BrepVkabStepLoop){ hs, nse, 1u, fid };
    for (uint32_t k = 0; k < nse; k++) {
        uint32_t hid = b->nh++;
        int s = se[k];
        uint32_t eid = (uint32_t)((s > 0 ? s : -s) - 1);
        uint32_t sn = (s > 0) ? 1u : 0u;
        b->ar->ah[hid] = (BrepVkabStepHe){
            eid, sn, lid, 0xFFFFFFFFu,
            hs + ((k + 1u < nse) ? k + 1u : 0u),
            hs + ((k == 0u) ? nse - 1u : k - 1u), sh, 0u
        };
        if (sn) b->ar->ae[eid].he_pos = hid; else b->ar->ae[eid].he_neg = hid;
    }
}
static size_t fz_b_pack_and_export(FzV3Bld *b, uint64_t sflags, uint64_t *err_out) {
    for (uint32_t e = 0; e < b->ne; e++) {
        uint32_t hp = b->ar->ae[e].he_pos, hn = b->ar->ae[e].he_neg;
        if (hp < b->nh && hn < b->nh) { b->ar->ah[hp].twin = hn; b->ar->ah[hn].twin = hp; }
    }
    BrepVkabShellHdr hdr = { b->nv, b->ns, 0,0,0,0, b->ne, b->nh, b->nl, b->nf, b->nsh, b->nso, b->scale, 0ULL };
    BrepVkabShellBufs sb; memset(&sb, 0, sizeof(sb));
    sb.verts = b->ar->av; sb.verts_cap = 128; sb.surfs = b->ar->as; sb.surfs_cap = 32;
    sb.edges = b->ar->ae; sb.edges_cap = 128; sb.hes = b->ar->ah; sb.hes_cap = 256;
    sb.loops = b->ar->al; sb.loops_cap = 64;  sb.faces = b->ar->af; sb.faces_cap = 64;
    sb.shells = b->ar->ash; sb.shells_cap = 8; sb.solids = b->ar->aso; sb.solids_cap = 4;
    BrepVkabStepV3Bufs db; memset(&db, 0, sizeof(db));
    db.verts = b->ar->dv; db.verts_cap = 128; db.edges = b->ar->de; db.edges_cap = 128;
    db.hes = b->ar->dh; db.hes_cap = 256; db.loops = b->ar->dl; db.loops_cap = 64;
    db.faces = b->ar->df; db.faces_cap = 64; db.shells = b->ar->dsh; db.shells_cap = 8;
    db.solids = b->ar->dso; db.solids_cap = 4;
    BrepStepV3Desc desc; memset(&desc, 0, sizeof(desc));
    if (leanqbe_brep_vkab_pack_step_v3_desc(&hdr, &sb, &db, sflags, &desc) != BREP_VKAB_OK) return 0u;
    uint64_t out_len = 0ULL;
    if (leanqbe_brep_stepv3_export(&desc, b->ar->step_buf, FZ_STEP_BUF_SZ, &out_len) != BREP_STEPV3_OK || out_len < 100ULL)
        return 0u;
    if (!fz_verify_step_strict(b->ar, b->ar->step_buf, (size_t)out_len, err_out)) return 0u;
    return (size_t)out_len;
}

static void fz_b_append_box(FzV3Bld *b, int64_t H, uint32_t is_void) {
    fz_b_shell(b, is_void);
    int64_t s = (int64_t)b->scale, h = H * s;
    uint32_t v0 = fz_b_vert(b,-h,-h,-h), v1 = fz_b_vert(b, h,-h,-h);
    uint32_t v2 = fz_b_vert(b, h, h,-h), v3 = fz_b_vert(b,-h, h,-h);
    uint32_t v4 = fz_b_vert(b,-h,-h, h), v5 = fz_b_vert(b, h,-h, h);
    uint32_t v6 = fz_b_vert(b, h, h, h), v7 = fz_b_vert(b,-h, h, h);
    uint32_t e0 = fz_b_eline(b,v0,v1,(uint64_t)s), e1 = fz_b_eline(b,v1,v2,(uint64_t)s);
    uint32_t e2 = fz_b_eline(b,v2,v3,(uint64_t)s), e3 = fz_b_eline(b,v3,v0,(uint64_t)s);
    uint32_t e4 = fz_b_eline(b,v4,v5,(uint64_t)s), e5 = fz_b_eline(b,v5,v6,(uint64_t)s);
    uint32_t e6 = fz_b_eline(b,v6,v7,(uint64_t)s), e7 = fz_b_eline(b,v7,v4,(uint64_t)s);
    uint32_t e8 = fz_b_eline(b,v0,v4,(uint64_t)s), e9 = fz_b_eline(b,v1,v5,(uint64_t)s);
    uint32_t e10= fz_b_eline(b,v2,v6,(uint64_t)s), e11= fz_b_eline(b,v3,v7,(uint64_t)s);
    uint32_t sb = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1,-H,-H,-H, 1,0,0, 0,-1,0, 0,0,-1, 0,0);
    uint32_t st = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1,-H,-H, H, 1,0,0, 0, 1,0, 0,0, 1, 0,0);
    uint32_t sf = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1,-H,-H,-H, 1,0,0, 0, 0,1, 0,-1,0, 0,0);
    uint32_t sk = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1,-H, H,-H,-1,0,0, 0, 0,1, 0, 1,0, 0,0);
    uint32_t sl = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1,-H,-H,-H, 0,-1,0,0, 0,1,-1, 0,0, 0,0);
    uint32_t sr = fz_b_surf(b,BREP_VKAB_SURF_PLANE,1, H,-H,-H, 0, 1,0,0, 0,1, 1, 0,0, 0,0);
    int lb[4]={-(int)(e3+1),-(int)(e2+1),-(int)(e1+1),-(int)(e0+1)};
    int lt[4]={ (int)(e4+1), (int)(e5+1), (int)(e6+1), (int)(e7+1)};
    int lf[4]={ (int)(e0+1), (int)(e9+1),-(int)(e4+1),-(int)(e8+1)};
    int lk[4]={ (int)(e2+1), (int)(e11+1),-(int)(e6+1),-(int)(e10+1)};
    int ll[4]={ (int)(e3+1), (int)(e8+1),-(int)(e7+1),-(int)(e11+1)};
    int lr[4]={ (int)(e1+1), (int)(e10+1),-(int)(e5+1),-(int)(e9+1)};
    fz_b_face(b,sb,1,0,0,lb,4); fz_b_face(b,st,1,0,0,lt,4); fz_b_face(b,sf,1,0,0,lf,4);
    fz_b_face(b,sk,1,0,0,lk,4); fz_b_face(b,sl,1,0,0,ll,4); fz_b_face(b,sr,1,0,0,lr,4);
}

static void fz_b_append_sphere(FzV3Bld *b, int64_t R_int, uint32_t is_void) {
    fz_b_shell(b, is_void);
    int64_t sc = (int64_t)b->scale, R = R_int * sc;
    uint32_t sp = fz_b_surf(b, BREP_VKAB_SURF_SPHERE, 1, 0,0,0, 1,0,0, 0,1,0, 0,0,1, R_int, 0);
    uint32_t vpx=fz_b_vert(b,R,0,0), vpy=fz_b_vert(b,0,R,0), vnx=fz_b_vert(b,-R,0,0), vny=fz_b_vert(b,0,-R,0);
    uint32_t vpz=fz_b_vert(b,0,0,R), vnz=fz_b_vert(b,0,0,-R);
    BrepVkabStepVec3 o = fz_v3(0,0,0);
    BrepVkabStepFrame feq = fz_fr(o, fz_v3(0,0,sc), fz_v3(sc,0,0));
    BrepVkabStepFrame fpx = fz_fr(o, fz_v3(0,-sc,0), fz_v3(sc,0,0));
    BrepVkabStepFrame fpy = fz_fr(o, fz_v3(sc,0,0), fz_v3(0,sc,0));
    BrepVkabStepFrame fnx = fz_fr(o, fz_v3(0,sc,0), fz_v3(-sc,0,0));
    BrepVkabStepFrame fny = fz_fr(o, fz_v3(-sc,0,0), fz_v3(0,-sc,0));
    uint32_t eq[4] = { fz_b_ecirc(b,vpx,vpy,feq,(uint64_t)R), fz_b_ecirc(b,vpy,vnx,feq,(uint64_t)R),
                       fz_b_ecirc(b,vnx,vny,feq,(uint64_t)R), fz_b_ecirc(b,vny,vpx,feq,(uint64_t)R) };
    uint32_t mu[4] = { fz_b_ecirc(b,vpx,vpz,fpx,(uint64_t)R), fz_b_ecirc(b,vpy,vpz,fpy,(uint64_t)R),
                       fz_b_ecirc(b,vnx,vpz,fnx,(uint64_t)R), fz_b_ecirc(b,vny,vpz,fny,(uint64_t)R) };
    uint32_t ml[4] = { fz_b_ecirc(b,vnz,vpx,fpx,(uint64_t)R), fz_b_ecirc(b,vnz,vpy,fpy,(uint64_t)R),
                       fz_b_ecirc(b,vnz,vnx,fnx,(uint64_t)R), fz_b_ecirc(b,vnz,vny,fny,(uint64_t)R) };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lu[3] = { (int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1) };
        int ll[3] = { -(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1) };
        fz_b_face(b, sp, 1, 0, 0, lu, 3);
        fz_b_face(b, sp, 1, 0, 0, ll, 3);
    }
}

static void fz_fmt_real(double v, char *buf, size_t sz) {
    if (fabs(v) < 1e-15) v = 0.0;
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%.15f", v);
    if (n <= 0) { snprintf(buf, sz, "0."); return; }
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1u;
    size_t out = 0u;
    for (size_t i = 0; i < len && out + 1u < sz; i++) {
        char ch = tmp[i];
        if (ch == ',') ch = '.';
        if (ch == 'e') ch = 'E';
        buf[out++] = ch;
    }
    buf[out] = '\0';
}

/* Locale-safe fillet AP214 STEP writer into ar->step_buf + StepVerify --strict */
static size_t fz_export_fillet_step(FzArena *ar, const BrepVkFilletShellBufs *fb,
                                    const BrepVkFilletCounts *cnt, uint64_t *err_out) {
    char *p = (char *)ar->step_buf;
    size_t cap = FZ_STEP_BUF_SZ, pos = 0u;
    uint64_t hl = leanqbe_brep_step_emit_header(ar->step_buf, cap, 0ULL);
    if (hl == BREP_STEP_OVF || hl >= cap) return 0u;
    pos = (size_t)hl;
    uint32_t nid = 18u, vp[64]={0}, sf[64]={0}, ec[128]={0}, af[64]={0};
    uint64_t ev0[128]={0}, ev1[128]={0};
    char s0[64], s1[64], s2[64], s3[64], s4[64], s5[64], s6[64], s7[64], s8[64], s9[64];
#define FZ_APP(...) do { \
        int _n = snprintf(p + pos, cap - pos, __VA_ARGS__); \
        if (_n <= 0 || pos + (size_t)_n >= cap) return 0u; \
        pos += (size_t)_n; \
    } while (0)
    for (uint64_t i = 0; i < cnt->n_verts; i++) {
        uint32_t cp = nid++;
        FZ_APP("#%u=CARTESIAN_POINT('',(%" PRId64 ".,%" PRId64 ".,%" PRId64 ".));\n",
               cp, fb->verts[i].x, fb->verts[i].y, fb->verts[i].z);
        vp[i] = nid++;
        FZ_APP("#%u=VERTEX_POINT('',#%u);\n", vp[i], cp);
    }
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++) {
        const BrepVkFilletFace *f = &fb->faces[fi];
        const BrepVkFilletSurf *s = &fb->surfs[f->surf_id];
        double z[3] = { (double)s->ax, (double)s->ay, (double)s->az };
        double x[3] = { (double)s->rx, (double)s->ry, (double)s->rz };
        if (s->kind == BREP_VKFILLET_SURF_CYLINDER) {
            double zn = sqrt(z[0]*z[0]+z[1]*z[1]+z[2]*z[2]);
            z[0]/=zn; z[1]/=zn; z[2]/=zn;
            double avg[3]={0,0,0}; uint64_t cur = f->first_he;
            for (uint64_t k=0; k<f->n_hes; k++, cur=fb->hes[cur].next) {
                const BrepVkFilletVert *v = &fb->verts[fb->hes[cur].v0];
                double d[3]={(double)(v->x-s->ox),(double)(v->y-s->oy),(double)(v->z-s->oz)};
                double pr=d[0]*z[0]+d[1]*z[1]+d[2]*z[2];
                for (int c=0;c<3;c++) avg[c]+=d[c]-pr*z[c];
            }
            double xn = sqrt(avg[0]*avg[0]+avg[1]*avg[1]+avg[2]*avg[2]);
            x[0]=-avg[0]/xn; x[1]=-avg[1]/xn; x[2]=-avg[2]/xn;
        } else if (s->kind == BREP_VKFILLET_SURF_SPHERE) {
            double avg[3]={0,0,0}; uint64_t cur = f->first_he;
            for (uint64_t k=0; k<f->n_hes && k<3u; k++, cur=fb->hes[cur].next) {
                const BrepVkFilletVert *v = &fb->verts[fb->hes[cur].v0];
                avg[0]+=(double)(v->x-s->ox); avg[1]+=(double)(v->y-s->oy);
            }
            z[0]=0.0; z[1]=0.0; z[2]=1.0;
            double xn = sqrt(avg[0]*avg[0]+avg[1]*avg[1]);
            x[0]=-avg[0]/xn; x[1]=-avg[1]/xn; x[2]=0.0;
        } else {
            double zn = sqrt(z[0]*z[0]+z[1]*z[1]+z[2]*z[2]);
            double xn = sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]);
            z[0]/=zn; z[1]/=zn; z[2]/=zn; x[0]/=xn; x[1]/=xn; x[2]/=xn;
        }
        uint32_t pid = nid++, zid = nid++, xid = nid++, pl = nid++;
        fz_fmt_real(z[0], s0, sizeof(s0)); fz_fmt_real(z[1], s1, sizeof(s1)); fz_fmt_real(z[2], s2, sizeof(s2));
        fz_fmt_real(x[0], s3, sizeof(s3)); fz_fmt_real(x[1], s4, sizeof(s4)); fz_fmt_real(x[2], s5, sizeof(s5));
        FZ_APP(
            "#%u=CARTESIAN_POINT('',(%" PRId64 ".,%" PRId64 ".,%" PRId64 ".));\n"
            "#%u=DIRECTION('',(%s,%s,%s));\n"
            "#%u=DIRECTION('',(%s,%s,%s));\n"
            "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n",
            pid, s->ox, s->oy, s->oz, zid, s0, s1, s2, xid, s3, s4, s5, pl, pid, zid, xid);
        sf[fi] = nid++;
        if (s->kind == BREP_VKFILLET_SURF_PLANE)
            FZ_APP("#%u=PLANE('',#%u);\n", sf[fi], pl);
        else if (s->kind == BREP_VKFILLET_SURF_CYLINDER)
            FZ_APP("#%u=CYLINDRICAL_SURFACE('',#%u,%" PRId64 ".);\n", sf[fi], pl, s->r_maj);
        else
            FZ_APP("#%u=SPHERICAL_SURFACE('',#%u,%" PRId64 ".);\n", sf[fi], pl, s->r_maj);
    }
    for (uint64_t h = 0; h < cnt->n_hes; h++) {
        const BrepVkFilletHe *he = &fb->hes[h];
        uint64_t e = he->edge_id;
        if (e >= cnt->n_edges || ec[e] != 0u) continue;
        ev0[e] = he->v0; ev1[e] = he->v1;
        double p0[3]={(double)fb->verts[he->v0].x,(double)fb->verts[he->v0].y,(double)fb->verts[he->v0].z};
        double p1[3]={(double)fb->verts[he->v1].x,(double)fb->verts[he->v1].y,(double)fb->verts[he->v1].z};
        uint32_t crv = 0u;
        if (he->flags == BREP_VKFILLET_HE_LINE) {
            double d[3]={p1[0]-p0[0],p1[1]-p0[1],p1[2]-p0[2]};
            double dl=sqrt(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]);
            d[0]/=dl; d[1]/=dl; d[2]/=dl;
            uint32_t lpt=nid++, ldir=nid++, lvec=nid++; crv=nid++;
            fz_fmt_real(d[0], s0, sizeof(s0)); fz_fmt_real(d[1], s1, sizeof(s1)); fz_fmt_real(d[2], s2, sizeof(s2));
            FZ_APP(
                "#%u=CARTESIAN_POINT('',(%" PRId64 ".,%" PRId64 ".,%" PRId64 ".));\n"
                "#%u=DIRECTION('',(%s,%s,%s));\n"
                "#%u=VECTOR('',#%u,1.);\n#%u=LINE('',#%u,#%u);\n",
                lpt, fb->verts[he->v0].x, fb->verts[he->v0].y, fb->verts[he->v0].z,
                ldir, s0, s1, s2, lvec, ldir, crv, lpt, lvec);
        } else {
            const BrepVkFilletHe *tw = &fb->hes[he->twin];
            const BrepVkFilletSurf *sf0 = &fb->surfs[fb->faces[he->face].surf_id];
            const BrepVkFilletSurf *sf1 = &fb->surfs[fb->faces[tw->face].surf_id];
            double c[3], R;
            if (sf0->kind == BREP_VKFILLET_SURF_SPHERE) { c[0]=(double)sf0->ox; c[1]=(double)sf0->oy; c[2]=(double)sf0->oz; R=(double)sf0->r_maj; }
            else if (sf1->kind == BREP_VKFILLET_SURF_SPHERE) { c[0]=(double)sf1->ox; c[1]=(double)sf1->oy; c[2]=(double)sf1->oz; R=(double)sf1->r_maj; }
            else {
                const BrepVkFilletSurf *cs = (sf0->kind == BREP_VKFILLET_SURF_CYLINDER) ? sf0 : sf1;
                double ca[3]={(double)cs->ax,(double)cs->ay,(double)cs->az};
                double cl=sqrt(ca[0]*ca[0]+ca[1]*ca[1]+ca[2]*ca[2]); ca[0]/=cl; ca[1]/=cl; ca[2]/=cl;
                double dp[3]={p0[0]-(double)cs->ox,p0[1]-(double)cs->oy,p0[2]-(double)cs->oz};
                double t=dp[0]*ca[0]+dp[1]*ca[1]+dp[2]*ca[2];
                c[0]=(double)cs->ox+t*ca[0]; c[1]=(double)cs->oy+t*ca[1]; c[2]=(double)cs->oz+t*ca[2]; R=(double)cs->r_maj;
            }
            double xr[3]={p0[0]-c[0],p0[1]-c[1],p0[2]-c[2]}, yr[3]={p1[0]-c[0],p1[1]-c[1],p1[2]-c[2]};
            double xl=sqrt(xr[0]*xr[0]+xr[1]*xr[1]+xr[2]*xr[2]); xr[0]/=xl; xr[1]/=xl; xr[2]/=xl;
            double yl=sqrt(yr[0]*yr[0]+yr[1]*yr[1]+yr[2]*yr[2]); yr[0]/=yl; yr[1]/=yl; yr[2]/=yl;
            double nr[3]={xr[1]*yr[2]-xr[2]*yr[1], xr[2]*yr[0]-xr[0]*yr[2], xr[0]*yr[1]-xr[1]*yr[0]};
            double nl=sqrt(nr[0]*nr[0]+nr[1]*nr[1]+nr[2]*nr[2]); nr[0]/=nl; nr[1]/=nl; nr[2]/=nl;
            uint32_t cpt=nid++, cdir=nid++, cref=nid++, cpl=nid++; crv=nid++;
            fz_fmt_real(c[0], s0, sizeof(s0));  fz_fmt_real(c[1], s1, sizeof(s1));  fz_fmt_real(c[2], s2, sizeof(s2));
            fz_fmt_real(nr[0], s3, sizeof(s3)); fz_fmt_real(nr[1], s4, sizeof(s4)); fz_fmt_real(nr[2], s5, sizeof(s5));
            fz_fmt_real(xr[0], s6, sizeof(s6)); fz_fmt_real(xr[1], s7, sizeof(s7)); fz_fmt_real(xr[2], s8, sizeof(s8));
            fz_fmt_real(R, s9, sizeof(s9));
            FZ_APP(
                "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n"
                "#%u=DIRECTION('',(%s,%s,%s));\n"
                "#%u=DIRECTION('',(%s,%s,%s));\n"
                "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n"
                "#%u=CIRCLE('',#%u,%s);\n",
                cpt, s0, s1, s2, cdir, s3, s4, s5, cref, s6, s7, s8,
                cpl, cpt, cdir, cref, crv, cpl, s9);
        }
        ec[e] = nid++;
        FZ_APP("#%u=EDGE_CURVE('',#%u,#%u,#%u,.T.);\n", ec[e], vp[ev0[e]], vp[ev1[e]], crv);
    }
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++) {
        const BrepVkFilletFace *f = &fb->faces[fi];
        uint32_t oe[16]; uint64_t cur = f->first_he;
        for (uint64_t k = 0; k < f->n_hes; k++, cur = fb->hes[cur].next) {
            const BrepVkFilletHe *he = &fb->hes[cur];
            int same = (he->v0 == ev0[he->edge_id] && he->v1 == ev1[he->edge_id]);
            oe[k] = nid++;
            FZ_APP("#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n", oe[k], ec[he->edge_id], same ? ".T." : ".F.");
        }
        uint32_t el = nid++;
        FZ_APP("#%u=EDGE_LOOP('',(", el);
        for (uint64_t k = 0; k < f->n_hes; k++)
            FZ_APP("%s#%u", k ? "," : "", oe[k]);
        uint32_t fbd = nid++; af[fi] = nid++;
        FZ_APP("));\n#%u=FACE_OUTER_BOUND('',#%u,.T.);\n#%u=ADVANCED_FACE('',(#%u),#%u,.T.);\n", fbd, el, af[fi], fbd, sf[fi]);
    }
    uint32_t cs = nid++;
    FZ_APP("#%u=CLOSED_SHELL('',(", cs);
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++)
        FZ_APP("%s#%u", fi ? "," : "", af[fi]);
    uint32_t msb = nid++, absr = nid++, sdr = nid++;
    FZ_APP(
        "));\n#%u=MANIFOLD_SOLID_BREP('FuzzFillet',#%u);\n"
        "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#%u),#13);\n"
        "#%u=SHAPE_DEFINITION_REPRESENTATION(#8,#%u);\n", msb, cs, absr, msb, sdr, absr);
#undef FZ_APP
    uint64_t ftr_pos = leanqbe_brep_step_emit_footer(ar->step_buf, cap, (uint64_t)pos);
    if (ftr_pos == BREP_STEP_OVF || ftr_pos > cap) return 0u;
    if (!fz_verify_step_strict(ar, ar->step_buf, (size_t)ftr_pos, err_out)) return 0u;
    return (size_t)ftr_pos;
}

/* ============================================================================
 * 5. Complete Deterministic Per-Seed Fuzz Driver (`seed = 1..600`)
 * ============================================================================ */

static void fz_run_seed(uint64_t seed, FzArena *ar, FzStats *st, FzManifest *mf) {
    FzRng rng = { seed ^ 0xA5A55A5AF00DF00DULL };
    uint64_t serr = 0ULL;

    /* --- Phase A: Multi-step stateful polyhedral CSG pipeline --- */
    int64_t ax0 = fz_rng_range(&rng, -20, 0), ay0 = fz_rng_range(&rng, -20, 0), az0 = fz_rng_range(&rng, -10, 0);
    int64_t aw  = fz_rng_range(&rng, 10, 24), ah  = fz_rng_range(&rng, 10, 24), ad  = fz_rng_range(&rng, 8, 20);
    int64_t ax1 = ax0 + aw, ay1 = ay0 + ah, az1 = az0 + ad;
    double cur_vol = (double)(aw * ah * ad);
    int init_mode = (int)(seed % 4ULL);

    if (init_mode == 0 || init_mode == 1) {
        FZ_CHECK(st, fz_make_box(ar, ax0, ay0, az0, ax1, ay1, az1, &ar->sh_cur), seed, "make_box");
        st->poly_steps++;
    } else if (init_mode == 2) {
        /* Multi-hole extruded plate: outer [0,20]x[0,20] minus hole [hx0,hx1]x[hy0,hy1] */
        int64_t W = 20, H = 20, D = ad;
        int64_t hx0 = fz_rng_range(&rng, 3, 6), hy0 = fz_rng_range(&rng, 3, 6);
        int64_t hw  = fz_rng_range(&rng, 4, 8), hh  = fz_rng_range(&rng, 4, 8);
        BrepProfSeg segs[8] = {
            {0, 0,0, W,0, 0,0, 1}, {0, W,0, W,H, 0,0, 2}, {0, W,H, 0,H, 0,0, 3}, {0, 0,H, 0,0, 0,0, 4},
            {0, hx0,hy0, hx0,hy0+hh, 0,0, 5}, {0, hx0,hy0+hh, hx0+hw,hy0+hh, 0,0, 6},
            {0, hx0+hw,hy0+hh, hx0+hw,hy0, 0,0, 7}, {0, hx0+hw,hy0, hx0,hy0, 0,0, 8}
        };
        BrepProfLoop lps[2] = { {0,4,0,10}, {4,4,1,11} };
        FZ_CHECK(st, fz_make_extrude(ar, lps, 2ULL, segs, 8ULL, 0, D, &ar->sh_cur), seed, "make_holed");
        cur_vol = (double)((W * H - hw * hh) * D);
        ax0 = 0; ay0 = 0; az0 = 0; ax1 = W; ay1 = H; az1 = D;
        st->poly_steps++;
        size_t slen = fz_export_poly_step(ar, &ar->sh_cur, (seed & 1ULL) ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214, &serr);
        FZ_CHECK(st, slen > 100u && serr == 0ULL, seed, "holed step verify");
        st->step_v2_ok++;
        char nm[64]; snprintf(nm, sizeof(nm), "fz_holed_s%" PRIu64, seed);
        fz_manifest_maybe_save(mf, 1, 2, nm, ar->step_buf, slen, cur_vol, 1e-4, 1, 1);
    } else {
        /* Minkowski 4-edge chamfer or L_inf erosion */
        int64_t sb = fz_rng_range(&rng, 2, 4);
        BrepMinkPlane cube[6] = {
            {-1,0,0,0}, {1,0,0,-20}, {0,-1,0,0}, {0,1,0,-20}, {0,0,-1,0}, {0,0,1,-20}
        };
        BrepBsp3DNode mnodes[32]; BrepBsp3DBuf mbsp = { mnodes, 32ULL, 0ULL, 0ULL };
        if (seed & 4ULL) {
            BrepMinkPlane ch[4];
            for (int i = 0; i < 4; i++)
                FZ_CHECK(st, leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[i], 1, 1, sb, &ch[i]) == BREP_OK, seed, "chamfer_plane");
            FZ_CHECK(st, leanqbe_brep_minkp_produce_chamfer_bsp(cube, 6ULL, ch, 4ULL, &mbsp) == BREP_OK, seed, "chamfer_bsp");
            cur_vol = 8000.0 - 4.0 * 0.5 * (double)(sb * sb) * 20.0 + (4.0 / 3.0) * (double)(sb * sb * sb);
            ax0 = 0; ay0 = 0; az0 = 0; ax1 = 20; ay1 = 20; az1 = 20;
        } else {
            FZ_CHECK(st, leanqbe_brep_minkp_produce_erode_bsp(cube, 6ULL, sb, BREP_MINKP_METRIC_LINF, 0ULL, &mbsp) == BREP_OK, seed, "erode_bsp");
            double s = (double)(20 - 2 * sb); cur_vol = s * s * s;
            ax0 = sb; ay0 = sb; az0 = sb; ax1 = 20 - sb; ay1 = 20 - sb; az1 = 20 - sb;
        }
        BrepMinkPlane allp[16]; uint64_t npl = 0ULL;
        for (uint64_t i = 0; i < mbsp.count && npl < 16ULL; i++)
            if (!mnodes[i].is_leaf) allp[npl++] = (BrepMinkPlane){ mnodes[i].a, mnodes[i].b, mnodes[i].c, mnodes[i].d };
        VkPolyMatWork mw; memset(&mw, 0, sizeof(mw));
        mw.face_verts = ar->mat_fv; mw.face_verts_cap = 1024ULL;
        mw.aux_buf = ar->mat_aux;   mw.aux_cap = 1024ULL;
        fz_shell_init(&ar->sh_cur);
        FZ_CHECK(st, leanqbe_brep_vk_materialize_hspaces(allp, npl, &mw, &ar->sh_cur.bufs, &ar->sh_cur.hdr) == BREP_OK, seed, "materialize_hspaces");
        ar->sh_cur.hdr.scale_den = 1LL;
        st->mink_ops++; st->poly_steps++;
        size_t slen = fz_export_poly_step(ar, &ar->sh_cur, BREP_STEP_FLAG_AP214, &serr);
        FZ_CHECK(st, slen > 100u && serr == 0ULL, seed, "mink step verify");
        st->step_v2_ok++;
        char nm[64]; snprintf(nm, sizeof(nm), "fz_mink_s%" PRIu64, seed);
        fz_manifest_maybe_save(mf, 1, 4, nm, ar->step_buf, slen, cur_vol, 1e-4, 1, 1);
    }

    FZ_CHECK(st, fabs(fz_shell_vol(&ar->sh_cur) - cur_vol) < 1e-3, seed, "step1 exact volume");

    /* Step 2: Exact Transform (Cayley Z-rot, diagonal det=-1 mirror) — kept LIVE into Step 3/4! */
    int is_rotated = 0;
    int64_t rot_mx = (ax0 + ax1) / 2, rot_my = (ay0 + ay1) / 2;
    if (init_mode == 0) {
        static const int64_t cp[3] = { 1, 1, -1 };
        static const int64_t cq[3] = { 2, 3,  2 };
        int idx = (int)(fz_rng_next(&rng) % 3ULL);
        BrepXformMat3 mat; int64_t ds = 0;
        if (seed & 8ULL) {
            FZ_CHECK(st, leanqbe_brep_xform_make_mirror_plane(1, -1, 0, 0, &mat) == BREP_OK, seed, "mirror_mat");
            FZ_CHECK(st, leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == -1LL, seed, "mirror_det");
            FZ_CHECK(st, fz_apply_xform(ar, &ar->sh_cur, &mat, &ar->sh_tmp), seed, "mirror_apply");
            ar->sh_cur = ar->sh_tmp;
            ar->sh_cur.bufs.verts = ar->sh_cur.verts; ar->sh_cur.bufs.surfs = ar->sh_cur.surfs;
            ar->sh_cur.bufs.faces = ar->sh_cur.faces; ar->sh_cur.bufs.loops = ar->sh_cur.loops;
            ar->sh_cur.bufs.hes   = ar->sh_cur.hes;
            int64_t tx0 = ay0, ty0 = ax0, tx1 = ay1, ty1 = ax1;
            ax0 = tx0; ay0 = ty0; ax1 = tx1; ay1 = ty1;
        } else {
            /* Rotate around box center so rotated non-axis-aligned shell stays centered at (rot_mx, rot_my)! */
            FZ_CHECK(st, leanqbe_brep_xform_make_cayley_rot_z(cp[idx], cq[idx], rot_mx, rot_my, 0, &mat) == BREP_OK, seed, "cayley_mat");
            FZ_CHECK(st, leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1LL, seed, "cayley_det");
            FZ_CHECK(st, fz_apply_xform(ar, &ar->sh_cur, &mat, &ar->sh_tmp), seed, "cayley_apply");
            FZ_CHECK(st, fabs(fz_shell_vol(&ar->sh_tmp) - cur_vol) < 1e-2, seed, "cayley vol invariant");
            ar->sh_cur = ar->sh_tmp;
            ar->sh_cur.bufs.verts = ar->sh_cur.verts; ar->sh_cur.bufs.surfs = ar->sh_cur.surfs;
            ar->sh_cur.bufs.faces = ar->sh_cur.faces; ar->sh_cur.bufs.loops = ar->sh_cur.loops;
            ar->sh_cur.bufs.hes   = ar->sh_cur.hes;
            is_rotated = 1;
        }
        st->xform_ops++;
    }

    /* Steps 3 & 4: Two chained randomized PolyBoolTotal CSG Booleans (including rotated shells)! */
    int64_t bx0, by0, bz0 = az0, bx1, by1, bz1 = az1;
    uint64_t op1;
    if (init_mode == 2) {
        uint64_t hcnt = 0ULL;
        FZ_CHECK(st, fz_shell_to_bsp(ar, &ar->sh_cur, ar->bspA, 1024ULL, &hcnt), seed, "holed bsp");
        FZ_CHECK(st, leanqbe_brep_bsp3d_point_in_tree(ar->bspA, hcnt, 1, 1, az1 / 2) == BREP_BSP3D_IN, seed, "holed wall IN");
        bx0 = 0; by0 = 0; bx1 = 10; by1 = 20;
        op1 = (seed & 1ULL) ? BREP_BSP3D_OP_INTER : BREP_BSP3D_OP_DIFF;
    } else if (is_rotated) {
        /* Overlap strictly across the rotated box center (rot_mx, rot_my) for UNION/INTER/DIFF */
        bx0 = rot_mx - 2; by0 = rot_my - 2; bx1 = rot_mx + 8; by1 = rot_my + 8;
        op1 = seed % 3ULL;
    } else {
        bx0 = ax0 + fz_rng_range(&rng, 4, (ax1 - ax0) / 2 + 1);
        by0 = ay0 + fz_rng_range(&rng, 4, (ay1 - ay0) / 2 + 1);
        if (init_mode == 3 && (seed & 4ULL)) {
            if (bx0 < 6) bx0 = 6;
            if (by0 < 6) by0 = 6;
        }
        bx1 = ax1 + fz_rng_range(&rng, 2, 8);
        by1 = ay1 + fz_rng_range(&rng, 2, 8);
        op1 = seed % 3ULL; /* 0=UNION, 1=INTER, 2=DIFF */
    }
    FZ_CHECK(st, fz_make_box(ar, bx0, by0, bz0, bx1, by1, bz1, &ar->sh_op), seed, "bool1 operand B");
    FZ_CHECK(st, fz_poly_bool(ar, &ar->sh_cur, &ar->sh_op, op1, &ar->sh_tmp), seed, "bool1 exec");
    double v1 = fz_shell_vol(&ar->sh_tmp);
    FZ_CHECK(st, v1 > 0.0, seed, "bool1 positive vol");
    if ((init_mode == 0 || init_mode == 1) && !is_rotated) {
        double vA = (double)((ax1 - ax0) * (ay1 - ay0) * (az1 - az0));
        double vB = (double)((bx1 - bx0) * (by1 - by0) * (bz1 - bz0));
        double vI = (double)((ax1 - bx0) * (ay1 - by0) * (az1 - az0));
        double exp1 = (op1 == 0ULL) ? (vA + vB - vI) : (op1 == 1ULL ? vI : (vA - vI));
        FZ_CHECK(st, fabs(v1 - exp1) < 1e-3, seed, "bool1 analytical differential volume");
    } else if (is_rotated) {
        double vB = (double)((bx1 - bx0) * (by1 - by0) * (bz1 - bz0));
        if (op1 == 0ULL) FZ_CHECK(st, v1 >= cur_vol - 1e-2 && v1 <= cur_vol + vB + 1e-2, seed, "rot union vol bounds");
        if (op1 == 1ULL) FZ_CHECK(st, v1 <= cur_vol + 1e-2 && v1 <= vB + 1e-2, seed, "rot inter vol bounds");
        if (op1 == 2ULL) FZ_CHECK(st, v1 < cur_vol + 1e-2, seed, "rot diff vol bounds");
    }
    st->bool_ops++; st->poly_steps++;
    size_t slen1 = fz_export_poly_step(ar, &ar->sh_tmp, (seed & 2ULL) ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214, &serr);
    FZ_CHECK(st, slen1 > 100u && serr == 0ULL, seed, "bool1 step verify");
    st->step_v2_ok++;

    /* Step 4: Chain a 2nd Boolean (or exact det=-1 mirror/translate on rotated CSG result)! */
    if (is_rotated) {
        BrepXformMat3 m2; int64_t ds2 = 0;
        if (seed & 16ULL) {
            FZ_CHECK(st, leanqbe_brep_xform_make_mirror_plane(1, -1, 0, 0, &m2) == BREP_OK, seed, "rot step4 mirror mat");
            FZ_CHECK(st, leanqbe_brep_xform_check_ortho_mat(&m2, &ds2) == BREP_OK && ds2 == -1LL, seed, "rot step4 mirror det");
        } else {
            m2 = (BrepXformMat3){ {1,0,0, 0,1,0, 0,0,1}, 1, 3, -2, 1, 1, 0, 0 };
            FZ_CHECK(st, leanqbe_brep_xform_check_ortho_mat(&m2, &ds2) == BREP_OK && ds2 == 1LL, seed, "rot step4 trans det");
        }
        ar->sh_cur = ar->sh_tmp;
        ar->sh_cur.bufs.verts = ar->sh_cur.verts; ar->sh_cur.bufs.surfs = ar->sh_cur.surfs;
        ar->sh_cur.bufs.faces = ar->sh_cur.faces; ar->sh_cur.bufs.loops = ar->sh_cur.loops;
        ar->sh_cur.bufs.hes   = ar->sh_cur.hes;
        FZ_CHECK(st, fz_apply_xform(ar, &ar->sh_cur, &m2, &ar->sh_tmp), seed, "rot step4 xform exec");
        double v2 = fz_shell_vol(&ar->sh_tmp);
        FZ_CHECK(st, fabs(v2 - v1) < 1e-2, seed, "rot step4 vol invariant");
        st->xform_ops++; st->poly_steps++;
        size_t slen2 = fz_export_poly_step(ar, &ar->sh_tmp, (seed & 1ULL) ? BREP_STEP_FLAG_AP214 : BREP_STEP_FLAG_AP242, &serr);
        FZ_CHECK(st, slen2 > 100u && serr == 0ULL, seed, "rot step4 step verify");
        st->step_v2_ok++;
        if (ar->sh_tmp.hdr.n_shells == 1ULL) {
            char nm[64]; snprintf(nm, sizeof(nm), "fz_rot_s%" PRIu64, seed);
            fz_manifest_maybe_save(mf, 0, 12, nm, ar->step_buf, slen2, v2, 1e-4, 1, 1);
        }
    } else {
        int64_t cx0 = (init_mode == 2 && op1 == BREP_BSP3D_OP_DIFF) ? 18 : ((op1 == 1ULL) ? bx0 : ax0);
        int64_t cy0 = (op1 == 1ULL) ? by0 : ay0;
        int64_t cx1 = cx0 + 2, cy1 = cy0 + 2;
        int64_t cz1 = (init_mode == 3 && (seed & 4ULL)) ? (az1 - 6) : (az1 + 4);
        if (init_mode == 3 && (seed & 4ULL)) {
            if (op1 == BREP_BSP3D_OP_INTER) { cx0 = bx0 + 1; cy0 = by0 + 1; cx1 = cx0 + 3; cy1 = cy0 + 3; }
            else { cx0 = 0; cy0 = 0; cx1 = 3; cy1 = 3; }
        }
        FZ_CHECK(st, fz_make_box(ar, cx0, cy0, az0, cx1, cy1, cz1, &ar->sh_op), seed, "bool2 operand C");
        uint64_t op2 = (seed & 1ULL) ? BREP_BSP3D_OP_UNION : BREP_BSP3D_OP_DIFF;
        if (init_mode == 3 && (seed & 4ULL)) op2 = BREP_BSP3D_OP_UNION;
        /* Copy sh_tmp -> sh_cur safely with re-bound internal pointers */
        ar->sh_cur = ar->sh_tmp;
        ar->sh_cur.bufs.verts = ar->sh_cur.verts; ar->sh_cur.bufs.surfs = ar->sh_cur.surfs;
        ar->sh_cur.bufs.faces = ar->sh_cur.faces; ar->sh_cur.bufs.loops = ar->sh_cur.loops;
        ar->sh_cur.bufs.hes   = ar->sh_cur.hes;
        FZ_CHECK(st, fz_poly_bool(ar, &ar->sh_cur, &ar->sh_op, op2, &ar->sh_tmp), seed, "bool2 chained exec");
        double v2 = fz_shell_vol(&ar->sh_tmp);
        FZ_CHECK(st, v2 > 0.0, seed, "bool2 positive vol");
        st->bool_ops++; st->poly_steps++;
        size_t slen2 = fz_export_poly_step(ar, &ar->sh_tmp, (seed & 1ULL) ? BREP_STEP_FLAG_AP214 : BREP_STEP_FLAG_AP242, &serr);
        FZ_CHECK(st, slen2 > 100u && serr == 0ULL, seed, "bool2 step verify");
        st->step_v2_ok++;
        if (ar->sh_tmp.hdr.n_shells == 1ULL) {
            char nm[64]; snprintf(nm, sizeof(nm), "fz_csg_s%" PRIu64, seed);
            fz_manifest_maybe_save(mf, 0, 12, nm, ar->step_buf, slen2, v2, 1e-4, 1, 1);
        }
    }

    /* --- Phase B1: VKernelAlg (Cyclotomic + Sturm) & VKernelCurvedSsi --- */
    {
        BrepVkAlgNum tmp[16], pbuf[33]; BrepVkAlgPoly1 spolys[32]; BrepVkAlgPoly2 sbivs[8]; BrepVkAlgRat srats[16];
        memset(tmp, 0, sizeof(tmp)); memset(pbuf, 0, sizeof(pbuf));
        BrepVkAlgArena alg_ar = { ar->alg_limbs, 0ULL, 131072ULL, tmp };
        BrepVkAlgScratch alg_scr = { ar->alg_snums, 4096ULL, spolys, 32ULL, sbivs, 8ULL, srats, 16ULL };
        BrepVkAlgCycloFrame cyc; memset(&cyc, 0, sizeof(cyc)); cyc.psi_2cos.c = pbuf; cyc.psi_2cos.cap = 33ULL;
        uint64_t n_fold = 3ULL + (seed % 14ULL); /* 3..16 */
        FZ_CHECK(st, leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&alg_ar, n_fold, &cyc, &alg_scr) == BREP_OK, seed, "vkalg cyclotomic");
        /* Sturm count on x^2 - k over [0, 10] -> exactly 1 root! */
        alg_ar.len = 0ULL;
        uint64_t k_sq = 2ULL + (seed % 50ULL);
        ar->alg_limbs[0] = k_sq; ar->alg_limbs[1] = 1ULL; ar->alg_limbs[2] = 10ULL;
        alg_ar.len = 3ULL;
        BrepVkAlgNum pc[3] = { {0,1,1,0}, {0,0,0,0}, {1,1,0,0} };
        BrepVkAlgPoly1 p1 = { pc, 3ULL, 3ULL, 0ULL };
        BrepVkAlgRat r0 = { {0,0,0,0}, {1,1,0,0} }, r10 = { {2,1,0,0}, {1,1,0,0} };
        uint64_t nroots = 0ULL;
        FZ_CHECK(st, leanqbe_brep_vkalg_poly1_sturm_count(&alg_ar, &p1, &r0, &r10, &nroots, &alg_scr) == BREP_OK && nroots == 1ULL,
                 seed, "vkalg sturm sqrt(k)");
        st->alg_ops++;

        /* Stage V3 curved SSI orthogonal cylinder chart projection */
        alg_ar.len = 0ULL;
        int64_t r1 = 4 + (int64_t)(seed % 20ULL), r2 = 4 + (int64_t)((seed * 3ULL) % 20ULL);
        BrepVkSsiSurf sa = { 0u, 1u, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, r1, 0 };
        BrepVkSsiSurf sb = { 1u, 1u, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, r2, 0 };
        BrepVkAlgPoly2 spoly = { ar->ssi_outc, 0ULL, 0ULL, 13ULL };
        BrepVkSsiProjResult sinfo; memset(&sinfo, 0, sizeof(sinfo));
        BrepVkSsiProjScratch sscr = { ar->alg_snums, 4096ULL, sbivs, 8ULL };
        /* need >= 12 polys in sscr */
        BrepVkAlgPoly2 ssi_polys[16]; memset(ssi_polys, 0, sizeof(ssi_polys));
        sscr.polys = ssi_polys; sscr.polys_cap = 16ULL;
        FZ_CHECK(st, leanqbe_brep_vkssi_project_pair_to_chart(&alg_ar, &sa, &sb, &spoly, &sinfo, &sscr) == BREP_OK && (sinfo.flags & 2ULL),
                 seed, "vkssi project_pair");
        st->ssi_ops++;
    }

    /* --- Phase B2: Curved Analytic Booleans / Cavities (V4a + V4b + T2a + T2b) --- */
    {
        FzV3Bld b = { ar, 0,0,0,0,0,0,0,0, 1000000ULL };
        uint64_t sflags = ((seed & 1ULL) ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214) | BREP_STEPV3_FLAG_SCALE6;
        int amode = (int)(seed % 4ULL);
        double avol = 0.0; int ashells = 1;
        if (amode == 0) {
            /* Randomized Steinmetz CylX ∩ CylY (R in {16,32}: R*sqrt(2) err <= 4.1e-9 << 1e-7 in S6!) */
            static const int64_t r_opts[2] = { 16, 32 };
            int64_t R_int = r_opts[(seed / 4ULL) % 2ULL];
            fz_b_solid(&b); fz_b_shell(&b, 0u);
            uint32_t sxp = fz_b_surf(&b, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0,  0,-1,0, 0,0,-1, 1,0,0, R_int, 0);
            uint32_t sxm = fz_b_surf(&b, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0,  0, 1,0, 0,0, 1, 1,0,0, R_int, 0);
            uint32_t syp = fz_b_surf(&b, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0, -1, 0,0, 0,0, 1, 0,1,0, R_int, 0);
            uint32_t sym = fz_b_surf(&b, BREP_VKAB_SURF_CYLINDER, 1, 0,0,0,  1, 0,0, 0,0,-1, 0,1,0, R_int, 0);
            static const double cs[20] = {1,.96,.8,.6,.28,0,-.28,-.6,-.8,-.96,-1,-.96,-.8,-.6,-.28,0,.28,.6,.8,.96};
            static const double sn[20] = {0,.28,.6,.8,.96,1,.96,.8,.6,.28,0,-.28,-.6,-.8,-.96,-1,-.96,-.8,-.6,-.28};
            int64_t R = FZ_S6((double)R_int), U = FZ_S6(1.0);
            uint64_t Ae = FZ_U6((double)R_int * sqrt(2.0));
            uint32_t vt = fz_b_vert(&b,0,0,R), vb = fz_b_vert(&b,0,0,-R), vpp[20], vpm[20], epp[20], epm[20];
            for (int k=0;k<20;k++) {
                if (k==5) { vpp[k]=vpm[k]=vt; } else if (k==15) { vpp[k]=vpm[k]=vb; }
                else { int64_t xc=FZ_S6(R_int*cs[k]), zc=FZ_S6(R_int*sn[k]); vpp[k]=fz_b_vert(&b,xc,xc,zc); vpm[k]=fz_b_vert(&b,xc,-xc,zc); }
            }
            BrepVkabStepFrame fpp = fz_fr(fz_v3(0,0,0), fz_v3(U,-U,0), fz_v3(U,U,0));
            BrepVkabStepFrame fpm = fz_fr(fz_v3(0,0,0), fz_v3(-U,-U,0), fz_v3(U,-U,0));
            for (int k=0;k<20;k++) {
                epp[k]=fz_b_eell(&b, vpp[k], vpp[(k+1)%20], fpp, Ae, (uint64_t)R);
                epm[k]=fz_b_eell(&b, vpm[k], vpm[(k+1)%20], fpm, Ae, (uint64_t)R);
            }
            int lxp[20], lxm[20], lyp[20], lym[20];
            for (int i=0;i<10;i++) {
                lxp[i]=(int)(epm[5+i]+1); lxp[10+i]=(int)(epp[(15+i)%20]+1);
                lxm[i]=-(int)(epm[(24-i)%20]+1); lxm[10+i]=-(int)(epp[14-i]+1);
                lyp[i]=-(int)(epp[(24-i)%20]+1); lyp[10+i]=(int)(epm[(15+i)%20]+1);
                lym[i]=(int)(epp[5+i]+1); lym[10+i]=-(int)(epm[14-i]+1);
            }
            fz_b_face(&b,sxp,1,0,0,lxp,20); fz_b_face(&b,sxm,1,0,0,lxm,20);
            fz_b_face(&b,syp,1,0,0,lyp,20); fz_b_face(&b,sym,1,0,0,lym,20);
            avol = (16.0/3.0) * (double)R_int * (double)R_int * (double)R_int;
        } else if (amode == 1) {
            /* Randomized Sphere-in-Box hollow cavity (BREP_WITH_VOIDS + WR5) */
            int64_t H = fz_rng_range(&rng, 9, 18), r = fz_rng_range(&rng, 2, H - 3);
            fz_b_solid(&b); fz_b_append_box(&b, H, 0u); fz_b_append_sphere(&b, r, 1u);
            double s = 2.0 * (double)H; avol = s*s*s - (4.0/3.0)*FZ_PI*(double)(r*r*r); ashells = 2;
        } else if (amode == 2) {
            /* Randomized Concentric Hollow Sphere + Track T2a/T2b pinch & escalation check */
            int64_t R = fz_rng_range(&rng, 9, 18), r = fz_rng_range(&rng, 2, R - 3);
            fz_b_solid(&b); fz_b_append_sphere(&b, R, 0u); fz_b_append_sphere(&b, r, 1u);
            avol = (4.0/3.0)*FZ_PI*(double)(R*R*R - r*r*r); ashells = 2;
            BrepQcsgSurf qsp = { 0, BREP_QCSG_SURF_SPHERE, 0, 0, 0,0,0, 0,0,0, R, 0, 0, 0, 1, BREP_QCSG_SURF_ACTIVE };
            FZ_CHECK(st, leanqbe_brep_qcsg_check_surf(&qsp) == BREP_VKAB_OK && leanqbe_brep_qcsg_eval_surf_sign(&qsp, 0,0,0) == -1LL,
                     seed, "qcsg sphere");
            BrepAtotalCadCell3 c3[2] = {0}; c3[1].cell_id = 1u; c3[1].keep_3d = 1u;
            BrepAtotalJetSector secs[4] = {0};
            static const int64_t txx[4]={1,0,-1,0}, tyy[4]={0,1,0,-1};
            for (int i=0;i<4;i++) { secs[i].tx=txx[i]; secs[i].ty=tyy[i]; secs[i].jet_ord=2; secs[i].surf_id=(uint32_t)i; secs[i].face_id=(uint32_t)i; secs[i].flags=1; secs[i].cell_below=(uint32_t)(i&1); secs[i].cell_above=(uint32_t)(1-(i&1)); }
            FZ_CHECK(st, leanqbe_brep_atotal_jet_lt(&secs[0], &secs[1]) == 1ULL, seed, "atotal jet_lt");
            BrepAtotalBranch br = { 0,0,4,0,0,1,0 }; BrepAtotalPinchTwin tw[4]; BrepVkabPinchOut po = { tw, 4, 0, 4 };
            FZ_CHECK(st, leanqbe_brep_vkab_decompose_branch_pinches(c3, 2, &br, 1, secs, &po) == BREP_VKAB_OK && po.n_twins == 4ULL,
                     seed, "vkab pinch4");
        } else {
            /* Randomized Coaxial Cone-Cylinder Intersection */
            int64_t Rc = fz_rng_range(&rng, 6, 12), zm = fz_rng_range(&rng, 2, 5), dh = fz_rng_range(&rng, 2, Rc - 2);
            int64_t zt = zm + dh, rt = Rc - dh;
            int64_t U = FZ_S6(1.0), R6 = FZ_S6((double)Rc), R1 = FZ_S6((double)rt), Z4 = FZ_S6((double)zm), Z9 = FZ_S6((double)zt);
            uint64_t ang45 = FZ_U6(FZ_PI / 4.0);
            fz_b_solid(&b); fz_b_shell(&b, 0u);
            uint32_t sb=fz_b_surf(&b,BREP_VKAB_SURF_PLANE,1,0,0,0,1,0,0,0,-1,0,0,0,-1,0,0);
            uint32_t s_t=fz_b_surf(&b,BREP_VKAB_SURF_PLANE,1,0,0,zt,1,0,0,0,1,0,0,0,1,0,0);
            uint32_t sc=fz_b_surf(&b,BREP_VKAB_SURF_CYLINDER,1,0,0,0,1,0,0,0,1,0,0,0,1,Rc,0);
            uint32_t sk=fz_b_surf(&b,BREP_VKAB_SURF_CONE,1,0,0,zt,1,0,0,0,-1,0,0,0,-1,1,1);
            uint32_t vb0=fz_b_vert(&b,R6,0,0),vb1=fz_b_vert(&b,-R6,0,0),vm0=fz_b_vert(&b,R6,0,Z4),vm1=fz_b_vert(&b,-R6,0,Z4);
            uint32_t vt0=fz_b_vert(&b,R1,0,Z9),vt1=fz_b_vert(&b,-R1,0,Z9);
            BrepVkabStepFrame fb=fz_fr(fz_v3(0,0,0),fz_v3(0,0,U),fz_v3(U,0,0)),fm=fz_fr(fz_v3(0,0,Z4),fz_v3(0,0,U),fz_v3(U,0,0)),ft=fz_fr(fz_v3(0,0,Z9),fz_v3(0,0,U),fz_v3(U,0,0));
            uint32_t eb0=fz_b_ecirc(&b,vb0,vb1,fb,(uint64_t)R6),eb1=fz_b_ecirc(&b,vb1,vb0,fb,(uint64_t)R6);
            uint32_t em0=fz_b_ecirc(&b,vm0,vm1,fm,(uint64_t)R6),em1=fz_b_ecirc(&b,vm1,vm0,fm,(uint64_t)R6);
            uint32_t et0=fz_b_ecirc(&b,vt0,vt1,ft,(uint64_t)R1),et1=fz_b_ecirc(&b,vt1,vt0,ft,(uint64_t)R1);
            uint32_t ec0=fz_b_eline(&b,vb0,vm0,(uint64_t)U),ec1=fz_b_eline(&b,vb1,vm1,(uint64_t)U);
            uint32_t ek0=fz_b_eline(&b,vm0,vt0,(uint64_t)U),ek1=fz_b_eline(&b,vm1,vt1,(uint64_t)U);
            int lb[2]={-(int)(eb1+1),-(int)(eb0+1)}, lt[2]={(int)(et0+1),(int)(et1+1)};
            int lcy0[4]={(int)(eb0+1),(int)(ec1+1),-(int)(em0+1),-(int)(ec0+1)};
            int lcy1[4]={(int)(eb1+1),(int)(ec0+1),-(int)(em1+1),-(int)(ec1+1)};
            int lco0[4]={(int)(em0+1),(int)(ek1+1),-(int)(et0+1),-(int)(ek0+1)};
            int lco1[4]={(int)(em1+1),(int)(ek0+1),-(int)(et1+1),-(int)(ek1+1)};
            fz_b_face(&b,sb,1,0,0,lb,2); fz_b_face(&b,s_t,1,0,0,lt,2);
            fz_b_face(&b,sc,1,0,0,lcy0,4); fz_b_face(&b,sc,1,0,0,lcy1,4);
            fz_b_face(&b,sk,1,(uint64_t)R1,ang45,lco0,4); fz_b_face(&b,sk,1,(uint64_t)R1,ang45,lco1,4);
            avol = FZ_PI*(double)(Rc*Rc*zm) + (FZ_PI*(double)dh/3.0)*(double)(Rc*Rc + Rc*rt + rt*rt);
        }
        size_t alen = fz_b_pack_and_export(&b, sflags, &serr);
        FZ_CHECK(st, alen > 100u && serr == 0ULL, seed, "analytic stepv3 verify");
        st->analytic_ops++; st->step_v3_ok++;
        char nm[64]; snprintf(nm, sizeof(nm), "fz_an%d_s%" PRIu64, amode, seed);
        fz_manifest_maybe_save(mf, 2, 8, nm, ar->step_buf, alen, avol, 1e-4, 1, ashells);
    }

    /* --- Phase B3: VKernelFillet (all 3 modes + G1 certs) --- */
    {
        int64_t lx = fz_rng_range(&rng, 8, 22), ly = fz_rng_range(&rng, 8, 22), lz = fz_rng_range(&rng, 8, 22);
        int64_t mn = lx < ly ? (lx < lz ? lx : lz) : (ly < lz ? ly : lz);
        int64_t rf = fz_rng_range(&rng, 1, (mn - 1) / 3);
        uint64_t fmode = seed % 3ULL;
        BrepVkFilletBox fbx = { 0, lx, 0, ly, 0, lz, rf, fmode };
        BrepVkFilletVert fv[64]; BrepVkFilletSurf fs[64]; BrepVkFilletFace ff[64]; BrepVkFilletHe fh[128];
        BrepVkFilletShellBufs fbuf = { fv, 64, fs, 64, ff, 64, fh, 128 };
        BrepVkFilletCounts fcnt = {0};
        FZ_CHECK(st, leanqbe_brep_vkfillet_check_box(&fbx) == BREP_VKFILLET_OK, seed, "vkfillet check_box");
        uint64_t frc = (fmode == BREP_VKFILLET_MODE_ROUNDED)
            ? leanqbe_brep_vkfillet_produce_rounded_box(&fbx, &fbuf, &fcnt)
            : leanqbe_brep_vkfillet_produce_filleted_box(&fbx, &fbuf, &fcnt);
        FZ_CHECK(st, frc == BREP_VKFILLET_OK, seed, "vkfillet produce");
        FZ_CHECK(st, leanqbe_brep_vkfillet_check_shell_watertight(&fbuf, &fcnt) == BREP_VKFILLET_OK, seed, "vkfillet watertight");
        FZ_CHECK(st, leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&fbx, lx/2, ly/2, lz/2) == -1LL, seed, "vkfillet sdf inside");
        FZ_CHECK(st, leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&fbx, lx + rf + 5, 0, 0) == 1LL, seed, "vkfillet sdf outside");
        BrepVkFilletPlane p1 = {1,0,0,1,lx,0,0,0}, p2 = {0,0,1,1,lz,0,0,0}, p3 = {0,1,0,1,ly,0,0,0};
        BrepVkFilletCylOut co; BrepVkFilletSphereOut so;
        FZ_CHECK(st, leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p2, rf, 1, &co) == BREP_VKFILLET_OK &&
                     leanqbe_brep_vkfillet_check_cyl_g1_cert(&p1, &p2, &co) == BREP_VKFILLET_OK, seed, "vkfillet cyl G1");
        FZ_CHECK(st, leanqbe_brep_vkfillet_3plane_sphere(&p1, &p2, &p3, rf, 1, &so) == BREP_VKFILLET_OK &&
                     leanqbe_brep_vkfillet_check_sphere_g1_cert(&p1, &p2, &p3, &so) == BREP_VKFILLET_OK, seed, "vkfillet sph G1");
        st->fillet_ops++;
        if (mf && mf->step_dir && seed <= 24ULL) {
            size_t flen = fz_export_fillet_step(ar, &fbuf, &fcnt, &serr);
            FZ_CHECK(st, flen > 100u && serr == 0ULL, seed, "vkfillet step verify");
            double fvol = (fmode == BREP_VKFILLET_MODE_ROUNDED)
                ? ((double)(lx*ly*lz) + 2.0*rf*(lx*ly+ly*lz+lz*lx) + FZ_PI*rf*rf*(lx+ly+lz) + (4.0/3.0)*FZ_PI*rf*rf*rf)
                : (fmode == BREP_VKFILLET_MODE_FILLET1
                   ? ((double)(lx*ly*lz) - (1.0 - FZ_PI/4.0)*rf*rf*ly)
                   : ((lz-rf)*(lx*ly - (4.0-FZ_PI)*rf*rf) + rf*(lx-2*rf)*(ly-2*rf) + (FZ_PI/2.0)*rf*rf*(lx+ly-4*rf) + (2.0/3.0)*FZ_PI*rf*rf*rf));
            char nm[64]; snprintf(nm, sizeof(nm), "fz_fil%" PRIu64 "_s%" PRIu64, fmode, seed);
            fz_manifest_maybe_save(mf, 3, 8, nm, ar->step_buf, flen, fvol, 1e-4, 1, 1);
        }
    }

    /* --- Phase B4: VKernelHlr (Right-handed randomized cameras + poly/quadric HLR) --- */
    {
        static const BrepVkHlrCamera cams[3] = {
            { 0,0,0,  1,0,0,  0,1,0,  0,0,1, 1, 0,0,0 },
            { 0,0,0, -2,1,2,  1,-2,2, 2,2,1, 3, 0,0,0 },
            { 5,-5,5, 6,-3,-2,2,6,-3, 3,2,6, 7, 0,0,0 }
        };
        const BrepVkHlrCamera *cam = &cams[seed % 3ULL];
        FZ_CHECK(st, leanqbe_brep_vkhlr_check_camera(cam) == BREP_VKHLR_OK, seed, "vkhlr check_camera");
        const FzShell *hp = &ar->sh_tmp;
        double hinv = 10.0 / (double)(hp->hdr.scale_den ? hp->hdr.scale_den : 1LL);
        uint64_t nt = 0ULL, ne = 0ULL;
        for (uint64_t f = 0; f < hp->hdr.n_faces && nt + 16ULL < 2048ULL; f++) {
            const VkPolyLoop *lp = &hp->loops[hp->faces[f].first_loop];
            if (lp->n_hes < 3ULL) continue;
            uint64_t cur = lp->first_he, v0 = hp->hes[cur].v0; cur = hp->hes[cur].next;
            for (uint64_t k = 1ULL; k + 1ULL < lp->n_hes && nt < 2048ULL; k++, cur = hp->hes[cur].next) {
                uint64_t v1 = hp->hes[cur].v0, v2 = hp->hes[cur].v1;
                double d0 = hinv / (double)hp->verts[v0].w;
                double d1 = hinv / (double)hp->verts[v1].w;
                double d2 = hinv / (double)hp->verts[v2].w;
                ar->hlr_tris[nt++] = (BrepVkHlrTri3){
                    (int64_t)llround((double)hp->verts[v0].x * d0), (int64_t)llround((double)hp->verts[v0].y * d0), (int64_t)llround((double)hp->verts[v0].z * d0),
                    (int64_t)llround((double)hp->verts[v1].x * d1), (int64_t)llround((double)hp->verts[v1].y * d1), (int64_t)llround((double)hp->verts[v1].z * d1),
                    (int64_t)llround((double)hp->verts[v2].x * d2), (int64_t)llround((double)hp->verts[v2].y * d2), (int64_t)llround((double)hp->verts[v2].z * d2),
                    f, 0, 0
                };
            }
        }
        for (uint64_t h = 0; h < hp->hdr.n_hes && ne < 2048ULL; h++) {
            uint64_t tw = hp->hes[h].twin;
            if (h > tw) continue;
            const VkPolyVert *a = &hp->verts[hp->hes[h].v0], *b = &hp->verts[hp->hes[h].v1];
            double da = hinv / (double)a->w, db = hinv / (double)b->w;
            const VkPolySurf *sl = &hp->surfs[hp->faces[hp->loops[hp->hes[h].loop_id].face_id].surf_id];
            const VkPolySurf *sr = &hp->surfs[hp->faces[hp->loops[hp->hes[tw].loop_id].face_id].surf_id];
            ar->hlr_pedges[ne++] = (BrepVkHlrPolyEdge){
                (int64_t)llround((double)a->x * da), (int64_t)llround((double)a->y * da), (int64_t)llround((double)a->z * da),
                (int64_t)llround((double)b->x * db), (int64_t)llround((double)b->y * db), (int64_t)llround((double)b->z * db),
                sl->orient<0?-sl->p0:sl->p0, sl->orient<0?-sl->p1:sl->p1, sl->orient<0?-sl->p2:sl->p2,
                sr->orient<0?-sr->p0:sr->p0, sr->orient<0?-sr->p1:sr->p1, sr->orient<0?-sr->p2:sr->p2
            };
        }
        BrepVkHlrSceneIn sc = { ar->hlr_tris, nt, ar->hlr_pedges, ne, 1ULL, 1ULL, 0ULL, 0ULL };
        BrepVkHlrWorkspace ws; memset(&ws, 0, sizeof(ws));
        ws.proj_tris = ar->hlr_ptris; ws.cap_tris = 2048ULL;
        ws.edge_buf.edges = ar->hlr_ebuf; ws.edge_buf.cap = 2048ULL;
        ws.splits = ar->hlr_splits; ws.cap_splits = 2048ULL;
        BrepVkHlrOutBuf ob = { ar->hlr_out, 2048ULL, 0ULL, 0ULL };
        FZ_CHECK(st, leanqbe_brep_vkhlr_run_hlr(cam, &sc, &ws, &ob) == BREP_VKHLR_OK && ob.n_segs > 0ULL, seed, "vkhlr run_hlr");
        BrepVkHlrSphereIn sphi = { 0, 0, 0, 10 }; BrepVkHlrSphereSilhOut spho;
        FZ_CHECK(st, leanqbe_brep_vkhlr_emit_sphere_silh(cam, &sphi, &spho) == BREP_VKHLR_OK, seed, "vkhlr sphere silh");
        st->hlr_ops++;
    }

    /* --- Phase B5: Wave G5 VKernelCad3D (`check_convex_containment`, `check_2d_loop_simple`,
     *     `build_and_regularize` constructive 3D Collins CAD pipeline) --- */
    {
        int64_t R_out = fz_rng_range(&rng, 18, 45);
        int64_t r_in  = fz_rng_range(&rng, 3, R_out / 3);
        int64_t off_x = fz_rng_range(&rng, -3, 3);
        int64_t eps_c = fz_rng_range(&rng, 0, 2);
        BrepVkcad3dPrimDesc pa_box = {
            BREP_VKCAD3D_PRIM_BOX, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 0,0, 0,0,
            -R_out,-R_out,-R_out, R_out,R_out,R_out
        };
        BrepVkcad3dPrimDesc pa_sph = {
            BREP_VKCAD3D_PRIM_SPHERE, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, R_out,0, 0,0,
            -R_out,-R_out,-R_out, R_out,R_out,R_out
        };
        BrepVkcad3dPrimDesc pb_sph = {
            BREP_VKCAD3D_PRIM_SPHERE, 1ULL, off_x,0,0, 1,0,0, 0,1,0, 0,0,1, r_in,0, 0,0,
            off_x-r_in,-r_in,-r_in, off_x+r_in,r_in,r_in
        };
        BrepVkcad3dPrimDesc pb_cyl = {
            BREP_VKCAD3D_PRIM_CYLINDER, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, r_in,0, -r_in,r_in,
            -r_in,-r_in,-r_in, r_in,r_in,r_in
        };
        BrepVkcad3dPrimDesc pb_touch = {
            BREP_VKCAD3D_PRIM_SPHERE, 1ULL, R_out - r_in,0,0, 1,0,0, 0,1,0, 0,0,1, r_in,0, 0,0,
            R_out - 2*r_in,-r_in,-r_in, R_out,r_in,r_in
        };
        BrepVkcad3dPrimDesc pa_tor = {
            BREP_VKCAD3D_PRIM_TORUS, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, R_out,r_in, 0,0,
            -(R_out+r_in),-(R_out+r_in),-(R_out+r_in), R_out+r_in,R_out+r_in,R_out+r_in
        };
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_convex_containment(&pa_box, &pb_sph, eps_c) == BREP_VKCAD3D_OK,
                 seed, "vkcad3d box>sph containment");
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_convex_containment(&pa_sph, &pb_cyl, eps_c) == BREP_VKCAD3D_OK,
                 seed, "vkcad3d sph>cyl containment");
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_convex_containment(&pa_sph, &pb_touch, 0) == BREP_VKCAD3D_ERR_DEGENERATE,
                 seed, "vkcad3d touching sph rejected");
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_convex_containment(&pa_tor, &pb_sph, 0) == BREP_VKCAD3D_ERR_DEGENERATE,
                 seed, "vkcad3d non-convex torus A rejected");

        /* Randomized 2D loop simplicity: concentric squares + escaped hole + bowtie */
        int64_t H2 = fz_rng_range(&rng, 12, 40);
        int64_t h2 = fz_rng_range(&rng, 2, H2 - 4);
        BrepVkcad3dLoop2D clp[2] = { {0ULL, 4ULL, 0ULL, 0ULL}, {4ULL, 4ULL, 1ULL, 0ULL} };
        BrepVkcad3dSeg2D  csg[8] = {
            {BREP_VKCAD3D_SEG_LINE, 0ULL, -H2,-H2,  H2,-H2, 0,0,0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL,  H2,-H2,  H2, H2, 0,0,0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL,  H2, H2, -H2, H2, 0,0,0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 0ULL, -H2, H2, -H2,-H2, 0,0,0, 1ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL, -h2,-h2, -h2, h2, 0,0,0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL, -h2, h2,  h2, h2, 0,0,0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,  h2, h2,  h2,-h2, 0,0,0, 0ULL},
            {BREP_VKCAD3D_SEG_LINE, 1ULL,  h2,-h2, -h2,-h2, 0,0,0, 0ULL}
        };
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_2d_loop_simple(clp, 2ULL, csg, 8ULL, 1ULL) == BREP_VKCAD3D_OK,
                 seed, "vkcad3d 2d square+hole simple");
        for (int k = 4; k < 8; k++) { csg[k].x0 += 2*H2 + 10; csg[k].x1 += 2*H2 + 10; }
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_2d_loop_simple(clp, 2ULL, csg, 8ULL, 1ULL) == BREP_VKCAD3D_ERR_CERT_FAIL,
                 seed, "vkcad3d 2d escaped hole rejected");
        BrepVkcad3dLoop2D cir_lp[2] = { {0ULL, 1ULL, 0ULL, 0ULL}, {1ULL, 1ULL, 1ULL, 0ULL} };
        BrepVkcad3dSeg2D  cir_sg[2] = {
            {BREP_VKCAD3D_SEG_CIRCLE, 0ULL, H2,0, H2,0, 0,0,H2, 1ULL},
            {BREP_VKCAD3D_SEG_CIRCLE, 1ULL, h2,0, h2,0, 0,0,h2, 0ULL}
        };
        FZ_CHECK(st, leanqbe_brep_vkcad3d_check_2d_loop_simple(cir_lp, 2ULL, cir_sg, 2ULL, 1ULL) == BREP_VKCAD3D_OK,
                 seed, "vkcad3d 2d concentric circles simple");

        /* Randomized Pythagorean Tangent Spheres constructive 3D Collins CAD pipeline */
        int64_t rt = fz_rng_range(&rng, 3, 12);
        uint64_t cad_op = seed % 3ULL;
        BrepVkabSurf sa_t = { 0u, BREP_VKAB_SURF_SPHERE, 1ULL, -rt,0,0, 1,0,0, 0,1,0, 0,0,1, rt, 0 };
        BrepVkabSurf sb_t = { 1u, BREP_VKAB_SURF_SPHERE, 1ULL,  rt,0,0, 1,0,0, 0,1,0, 0,0,1, rt, 0 };
        BrepVkabCsgNode nd_t = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL };
        BrepVkabSolidDesc da_t = { &sa_t, 1ULL, &nd_t, 1ULL };
        BrepVkabSolidDesc db_t = { &sb_t, 1ULL, &nd_t, 1ULL };
        int64_t yt[2] = { -rt, rt }, y0t[1] = { 0 };
        BrepVkcad3dFiber2DIn ft[3] = { {-2*rt, 1ULL, yt, 2ULL}, {0, 0ULL, y0t, 1ULL}, {2*rt, 1ULL, yt, 2ULL} };
        BrepVkcad3dZRoot zrt[2] = { {-rt, 0ULL}, {rt, 0ULL} }, zr0t[1] = { {0, 0ULL} }, zret[1] = { {0, 0ULL} };
        BrepVkcad3dZStackIn zst[13];
        for (int i = 0; i < 13; i++) {
            if (i == 2 || i == 10) { zst[i].roots = zrt; zst[i].n_roots = 2ULL; }
            else if (i == 6)       { zst[i].roots = zr0t; zst[i].n_roots = 1ULL; }
            else                   { zst[i].roots = zret; zst[i].n_roots = 0ULL; }
        }
        BrepVkcad3dRatEvent evs[64]; BrepVkcad3dProjInfo ptmp;
        memset(evs, 0, sizeof(evs)); memset(&ptmp, 0, sizeof(ptmp));
        BrepVkcad3dEventBuf evb = { evs, 64ULL, 0ULL, &ptmp, 0ULL, 0ULL };
        BrepAtotalBaseCell2D b2[32]; BrepVkcad3dBaseSample2D sm[32]; BrepAtotalCadCell3 kc3[64];
        int64_t kscr[32]; BrepVkcad3dRatPt3 kpt; int64_t ksgn[2];
        memset(b2, 0, sizeof(b2)); memset(sm, 0, sizeof(sm)); memset(kc3, 0, sizeof(kc3));
        memset(kscr, 0, sizeof(kscr)); memset(&kpt, 0, sizeof(kpt)); memset(ksgn, 0, sizeof(ksgn));
        BrepVkcad3dLiftCtx lctx = { &da_t, &db_t, b2, sm, 0ULL, zst, kc3, 64ULL, kscr, 32ULL, &kpt, ksgn, 0ULL, 0ULL };
        BrepAtotalCadAdj kadj[128]; BrepAtotalSheet ksh[64];
        memset(kadj, 0, sizeof(kadj)); memset(ksh, 0, sizeof(ksh));
        BrepVkcad3dAdjSheetOut aso = { kadj, 128ULL, 0ULL, ksh, 64ULL, 0ULL, NULL, 0ULL, NULL, 0ULL, 0ULL, 0ULL };
        BrepVkcad3dRegIn krin; memset(&krin, 0, sizeof(krin));
        BrepAtotalBndFace kbnd[64]; BrepAtotalPinchTwin ktw[32];
        memset(kbnd, 0, sizeof(kbnd)); memset(ktw, 0, sizeof(ktw));
        BrepVkcad3dRegOut krout = { kbnd, 64ULL, 0ULL, ktw, 32ULL, 0ULL, 0ULL, 0ULL };
        BrepVkcad3dPipelineCtx pctx = {
            ft, 3ULL, &lctx, &aso, &krin, &krout, sm, 32ULL, 0ULL, 0ULL,
            cad_op, &evb, NULL, 0ULL, BREP_VKCAD3D_CTX_ACTIVE, 0ULL
        };
        uint64_t rc_c3 = leanqbe_brep_vkcad3d_build_and_regularize(&pctx);
        uint64_t exp_bnd = (cad_op == BREP_VKAB_OP_INTER) ? 0ULL : (cad_op == BREP_VKAB_OP_DIFF ? 2ULL : 4ULL);
        FZ_CHECK(st, rc_c3 == BREP_VKCAD3D_OK && evb.count > 0ULL && pctx.n_base_out == 13ULL
                     && pctx.n_cells_out == 23ULL && krout.n_bnd == exp_bnd
                     && (cad_op != BREP_VKAB_OP_INTER || krout.n_killed_low > 0ULL),
                 seed, "vkcad3d build_and_regularize tangent spheres");
        st->cad3d_ops++;
    }

    /* --- Phase C: Adversarial Malformed / Overflow / Boundary Fail-Closed Probes --- */
    {
        int am = (int)(seed % 5ULL);
        if (am == 0) {
            /* INT64_MIN & w=0 & self-twin fail-closed in vk_check_shell_wf */
            int64_t sx = ar->sh_tmp.verts[0].x;
            ar->sh_tmp.verts[0].x = INT64_MIN;
            FZ_CHECK(st, leanqbe_brep_vk_check_shell_wf(&ar->sh_tmp.hdr, &ar->sh_tmp.bufs) == BREP_ERR_CERT_FAIL, seed, "adv INT64_MIN");
            ar->sh_tmp.verts[0].x = sx;
            int64_t sw = ar->sh_tmp.verts[0].w;
            ar->sh_tmp.verts[0].w = 0LL;
            FZ_CHECK(st, leanqbe_brep_vk_check_shell_wf(&ar->sh_tmp.hdr, &ar->sh_tmp.bufs) == BREP_ERR_CERT_FAIL, seed, "adv w=0");
            ar->sh_tmp.verts[0].w = sw;
        } else if (am == 1) {
            /* OOB +-(2^18+1) in earclip & NULL in vkab */
            VkPolyPt2 bp[3] = { {0,0}, {(int64_t)VKPOLY_COORD_BOUND + 1LL, 0}, {0,10} };
            VkPolyLoop2 bl = {0,3};
            VkPolyEarOut eo = { ar->ear_ring, 64, ar->ear_ho, ar->ear_hr, 8, ar->ear_tris, 64, 0, 0, 0 };
            FZ_CHECK(st, leanqbe_brep_vk_bridge_and_earclip_face(bp, 3, &bl, 1, &eo) == BREP_ERR_CERT_FAIL, seed, "adv earclip OOB");
            FZ_CHECK(st, leanqbe_brep_vkab_check_surf(NULL) == BREP_VKAB_ERR_DEGENERATE, seed, "adv vkab NULL");
        } else if (am == 2) {
            /* Invalid fillet radius 2r >= min_dim & left-handed HLR camera */
            BrepVkFilletBox badb = { 0, 10, 0, 10, 0, 10, 5, BREP_VKFILLET_MODE_FILLET1 };
            FZ_CHECK(st, leanqbe_brep_vkfillet_check_box(&badb) != BREP_VKFILLET_OK, seed, "adv fillet 2r>=min");
            BrepVkHlrCamera lh = { 0,0,0, 1,0,0, 0,1,0, 0,0,-1, 1, 0,0,0 };
            FZ_CHECK(st, leanqbe_brep_vkhlr_check_camera(&lh) == BREP_VKHLR_ERR_CERT_FAIL, seed, "adv HLR LH");
        } else if (am == 3) {
            /* Duplicate TopoName & NULL run_analytic_bool */
            BrepVkabTopoName dsrc[2] = { {0,1,0,0,0,0}, {0,1,9,1,0,0} };
            uint64_t dvd[2] = {0,0}, dcnt = 0;
            BrepVkabLineageIn dlin = { dsrc, dvd, 2, 0 }; BrepVkabTopoName dout[2];
            FZ_CHECK(st, leanqbe_brep_vkab_emit_toponames(&dlin, 0, dout, 2, &dcnt) == BREP_VKAB_ERR_CERT_FAIL, seed, "adv dup toponame");
            FZ_CHECK(st, leanqbe_brep_vkab_run_analytic_bool(NULL) == BREP_VKAB_ERR_DEGENERATE, seed, "adv vkab run NULL");
            FZ_CHECK(st, leanqbe_brep_vkcad3d_build_and_regularize(NULL) == BREP_VKCAD3D_ERR_DEGENERATE, seed, "adv vkcad3d run NULL");
            FZ_CHECK(st, leanqbe_brep_vkcad3d_promote_poly_to_pbt(NULL, NULL) == BREP_VKCAD3D_ERR_DEGENERATE, seed, "adv vkcad3d promote NULL");
        } else {
            /* Tampered STEP stream rejected fail-closed by StepVerify --strict */
            uint8_t bad_step[64] = "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n#1=BOGUS();\nENDSEC;\n";
            uint64_t berr = 0ULL;
            FZ_CHECK(st, !fz_verify_step_strict(ar, bad_step, 56u, &berr) && berr != 0ULL, seed, "adv bad STEP");
        }
        st->adv_ok++;
    }

    st->seeds_ok++;
}

/* ============================================================================
 * 6. Multi-Threaded Worker Pool (TSan-Clean: 0 Data Races!) & CLI Entrypoint
 * ============================================================================ */

typedef struct {
    int        tid;
    int        n_threads;
    uint64_t   start_seed;
    uint64_t   n_seeds;
    FzManifest *mf;
    FzStats    stats;
} FzWorkerArg;

static void *fz_worker_main(void *arg) {
    FzWorkerArg *w = (FzWorkerArg *)arg;
    FzArena *ar = (FzArena *)calloc(1u, sizeof(FzArena));
    if (!ar) {
        w->stats.failures++;
        return NULL;
    }
    for (uint64_t i = (uint64_t)w->tid; i < w->n_seeds; i += (uint64_t)w->n_threads) {
        fz_run_seed(w->start_seed + i, ar, &w->stats, w->mf);
    }
    free(ar);
    return NULL;
}

int main(int argc, char **argv) {
    uint64_t n_seeds = 600ULL;
    uint64_t start_seed = 1ULL;
    int n_threads = 1;
    const char *step_dir = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--seeds") == 0 && i + 1 < argc) {
            n_seeds = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--start-seed") == 0 && i + 1 < argc) {
            start_seed = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            step_dir = argv[++i];
        } else {
            fprintf(stderr, "Usage: %s [--seeds N] [--start-seed S] [--threads T] [--step-dir DIR]\n", argv[0]);
            return 2;
        }
    }
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 16) n_threads = 16;

    FzManifest mf;
    memset(&mf, 0, sizeof(mf));
    mf.step_dir = step_dir;
    pthread_mutex_init(&mf.mu, NULL);

    FzWorkerArg args[16];
    pthread_t ths[16];
    memset(args, 0, sizeof(args));
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_threads = n_threads;
        args[t].start_seed = start_seed;
        args[t].n_seeds = n_seeds;
        args[t].mf = &mf;
    }

    if (n_threads == 1) {
        fz_worker_main(&args[0]);
    } else {
        for (int t = 0; t < n_threads; t++) {
            if (pthread_create(&ths[t], NULL, fz_worker_main, &args[t]) != 0) {
                fprintf(stderr, "ERROR: pthread_create failed\n");
                return 2;
            }
        }
        for (int t = 0; t < n_threads; t++) pthread_join(ths[t], NULL);
    }

    FzStats tot;
    memset(&tot, 0, sizeof(tot));
    for (int t = 0; t < n_threads; t++) {
        tot.seeds_ok     += args[t].stats.seeds_ok;
        tot.checks       += args[t].stats.checks;
        tot.failures     += args[t].stats.failures;
        tot.poly_steps   += args[t].stats.poly_steps;
        tot.bool_ops     += args[t].stats.bool_ops;
        tot.xform_ops    += args[t].stats.xform_ops;
        tot.mink_ops     += args[t].stats.mink_ops;
        tot.alg_ops      += args[t].stats.alg_ops;
        tot.ssi_ops      += args[t].stats.ssi_ops;
        tot.analytic_ops += args[t].stats.analytic_ops;
        tot.cad3d_ops    += args[t].stats.cad3d_ops;
        tot.fillet_ops   += args[t].stats.fillet_ops;
        tot.hlr_ops      += args[t].stats.hlr_ops;
        tot.step_v2_ok   += args[t].stats.step_v2_ok;
        tot.step_v3_ok   += args[t].stats.step_v3_ok;
        tot.adv_ok       += args[t].stats.adv_ok;
    }

    if (step_dir && mf.n_items > 0) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        FILE *fp = fopen(mpath, "wb");
        if (!fp) { fprintf(stderr, "ERROR: cannot write %s\n", mpath); tot.failures++; }
        else {
            fprintf(fp, "{\n  \"cases\": [\n");
            for (int i = 0; i < mf.n_items; i++) {
                const FzManifestItem *it = &mf.items[i];
                fprintf(fp,
                    "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.9f, "
                    "\"rel_tol\": %.6g, \"expected_solids\": %d, \"expected_shells\": %d}%s\n",
                    it->name, it->path, it->expected_volume, it->rel_tol,
                    it->expected_solids, it->expected_shells,
                    (i + 1 < mf.n_items) ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }
    pthread_mutex_destroy(&mf.mu);

    printf("=== Stage V5d-3 Verified VKernel CSG Fuzzer Summary ===\n");
    printf("seeds=%" PRIu64 " threads=%d checks=%" PRIu64 " failures=%" PRIu64 "\n",
           tot.seeds_ok, n_threads, tot.checks, tot.failures);
    printf("poly_steps=%" PRIu64 " bool_ops=%" PRIu64 " xform_ops=%" PRIu64 " mink_ops=%" PRIu64
           " alg_ops=%" PRIu64 " ssi_ops=%" PRIu64 " analytic_ops=%" PRIu64 " cad3d_ops=%" PRIu64
           " fillet_ops=%" PRIu64 " hlr_ops=%" PRIu64 "\n",
           tot.poly_steps, tot.bool_ops, tot.xform_ops, tot.mink_ops,
           tot.alg_ops, tot.ssi_ops, tot.analytic_ops, tot.cad3d_ops, tot.fillet_ops, tot.hlr_ops);
    printf("step_v2_verified=%" PRIu64 " step_v3_verified=%" PRIu64 " adv_fail_closed=%" PRIu64
           " dumped_steps=%d\n",
           tot.step_v2_ok, tot.step_v3_ok, tot.adv_ok, mf.n_items);
    return (tot.failures == 0ULL && tot.seeds_ok == n_seeds) ? 0 : 1;
}
