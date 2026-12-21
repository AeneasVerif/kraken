/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Strict Verified-Only (`-DBREP_STRICT_VERIFIED_ONLY`) ctypes shared library
 * bridge (`libpybrep_strict.so`) for `pybrep_query` & CAD Studio.
 *
 * Links EXCLUSIVELY against the 18 kernel-verified SysV x86-64 objects
 * (`libvbrep_full.a`: 17 BRep verified `.o`s + `verified_slvs2_krawczyk_x64.o`,
 * 245 verified defined symbols, 0 `brep_exact_core.c`, 0 `brep_minkowski*`,
 * 0 `brep_hlr*`, 0 `brep_freeform*`, 0 `verified_brep_bezier_cert_x64.o`, 0 OCCT).
 */
#ifndef BREP_STRICT_VERIFIED_ONLY
#define BREP_STRICT_VERIFIED_ONLY 1
#endif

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
#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET   1
#define BREP_LINK_VERIFIED_X64_VKERNEL_HLR      1
#define BREP_LINK_VERIFIED_X64_STEP_V2          1
#define BREP_LINK_VERIFIED_STEP_V3_X64          1

#include "brep_vkernel_poly_proto.h"
#include "brep_vkernel_alg_proto.h"
#include "brep_vkernel_curved_ssi_proto.h"
#include "brep_vkernel_analytic_bool_proto.h"
#include "brep_vkernel_fillet_proto.h"
#include "brep_vkernel_hlr_proto.h"

#include <limits.h>
#include <math.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define PYBS_API __attribute__((visibility("default")))
#else
#define PYBS_API
#endif

/* Direct verified DCEL2D + SLVS2 Krawczyk extern declarations (strong linkage). */
extern uint64_t leanqbe_brep_dcel2d_check_twins(
    const BrepDcel2DHe *hes, uint64_t n_he, uint64_t n_verts, uint64_t n_faces);
extern uint64_t leanqbe_brep_dcel2d_check_cycles(
    const BrepDcel2DHe *hes, uint64_t n_he, const BrepDcel2DCycle *cycles,
    uint64_t n_cycles, uint64_t n_faces, uint64_t n_comp);
extern uint64_t leanqbe_brep_dcel2d_check_euler_components(
    const BrepDcel2DEuler *eu, const BrepDcel2DCycle *cycles, uint64_t n_cycles);

typedef struct {
    int64_t  mid_m;
    uint32_t rad_m;
    int32_t  exp;
} PybsFb64;
_Static_assert(sizeof(PybsFb64) == 16, "PybsFb64 must be 16 bytes");

extern uint64_t leanqbe_slvs2_expected_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
    uint64_t n_nodes, uint64_t n_consts, uint64_t n_guards);
extern uint64_t leanqbe_slvs2_scratch_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs, uint64_t n_nodes);
extern uint64_t leanqbe_slvs2_check_krawczyk_iv64(
    const uint8_t *in_buf, uint64_t in_len,
    uint8_t *scr_buf, uint64_t scr_len,
    uint8_t *out_buf, uint64_t out_len);
extern void leanqbe_slvs2_ball_sin_cos(
    PybsFb64 *s_out, PybsFb64 *c_out, const PybsFb64 *x, PybsFb64 *work);
extern void leanqbe_slvs2_ball_asin(PybsFb64 *res, const PybsFb64 *a, PybsFb64 *work);
extern void leanqbe_slvs2_ball_acos(PybsFb64 *res, const PybsFb64 *a, PybsFb64 *work);

/* ============================================================================
 * 1. Atomic Per-Family Verified Call Counters & Public POD ABI Structs
 * ============================================================================ */

enum {
    PYBS_FAM_PROFILE_PROD = 0,
    PYBS_FAM_XFORM_PROD,
    PYBS_FAM_MINKOWSKI_PROD,
    PYBS_FAM_BSP3D,
    PYBS_FAM_POLY_BOOL_TOTAL,
    PYBS_FAM_DCEL2D,
    PYBS_FAM_VKERNEL_POLY,
    PYBS_FAM_VKERNEL_ALG,
    PYBS_FAM_VKERNEL_CURVED_SSI,
    PYBS_FAM_QUADRIC_CSG_PROD,
    PYBS_FAM_ANALYTIC_TOTAL,
    PYBS_FAM_VKERNEL_ANALYTIC_BOOL,
    PYBS_FAM_VKERNEL_FILLET,
    PYBS_FAM_VKERNEL_HLR,
    PYBS_FAM_STEP_EXPORT,
    PYBS_FAM_STEP_EXPORT_V3,
    PYBS_FAM_STEP_VERIFY,
    PYBS_FAM_SLVS2_KRAWCZYK,
    PYBS_FAM_COUNT
};

static _Atomic uint64_t g_pybs_calls[PYBS_FAM_COUNT];

static inline void s_bump(int fam) {
    atomic_fetch_add_explicit(&g_pybs_calls[fam], 1ULL, memory_order_relaxed);
}

static void s_set_err(char *buf, size_t sz, const char *msg) {
    if (!buf || sz == 0u) return;
    if (!msg) { buf[0] = '\0'; return; }
    size_t len = strlen(msg);
    if (len >= sz) len = sz - 1u;
    memcpy(buf, msg, len);
    buf[len] = '\0';
}

static inline uint64_t s_uabs64(int64_t x) {
    return (x < 0LL) ? (0ULL - (uint64_t)x) : (uint64_t)x;
}

static uint64_t s_gcd_u64(uint64_t a, uint64_t b) {
    s_bump(PYBS_FAM_VKERNEL_POLY);
    return leanqbe_brep_vk_gcd_u64(a, b);
}

static uint64_t s_lcm_capped(uint64_t a, uint64_t b, uint64_t cap) {
    if (!a || !b) return 0ULL;
    uint64_t g = s_gcd_u64(a, b);
    uint64_t q = a / g;
    return (q > cap / b) ? 0ULL : (q * b);
}

static void s_gcd_reduce4(int64_t *a, int64_t *b, int64_t *c, int64_t *d) {
    uint64_t g = s_gcd_u64(s_gcd_u64(s_uabs64(*a), s_uabs64(*b)),
                           s_gcd_u64(s_uabs64(*c), s_uabs64(*d)));
    if (g > 1ULL) {
        *a /= (int64_t)g; *b /= (int64_t)g; *c /= (int64_t)g; *d /= (int64_t)g;
    }
}

typedef struct {
    uint64_t total_calls;
    uint64_t per_family[PYBS_FAM_COUNT];
} PybsStats;

typedef struct {
    uint32_t kind;
    uint32_t watertight_ok;
    uint32_t n_verts;
    uint32_t n_edges;
    uint32_t n_faces;
    uint32_t n_loops;
    uint32_t n_hes;
    uint32_t n_shells;
    int32_t  euler_chi;
    int32_t  genus;
    int64_t  scale_den;
    double   exact_vol;
    double   bbox[6];
} PybsShellStats;

typedef struct {
    double   *positions;
    double   *normals;
    uint32_t *face_ids;
    uint32_t  n_tris;
    int32_t   watertight_ok;
} PybsMeshBuf;

typedef struct {
    int32_t  ok;
    int32_t  used_step_v3;
    uint32_t x64_verified;
    uint32_t is_ap242;
    uint64_t byte_len;
    uint64_t x64_err_code;
    char     fail_reason[256];
} PybsStepOut;

typedef struct {
    uint64_t n;
    uint64_t minpoly_deg;
    double   cos_lo;
    double   cos_hi;
    double   sin_lo;
    double   sin_hi;
    double   cos_val;
    double   sin_val;
} PybsCycloOut;

typedef struct {
    double   u0, v0, u1, v1;
    uint32_t visible;
    uint32_t edge_kind;
    uint64_t src_edge_id;
} PybsHlrSeg;

/* ============================================================================
 * 2. Internal Shell Representation (Polyhedral, Fillet, Curved Analytic)
 * ============================================================================ */

#define PYBS_KIND_POLY     1u
#define PYBS_KIND_FILLET   2u
#define PYBS_KIND_ANALYTIC 3u

typedef struct {
    VkPolyShellHdr hdr;
    VkPolyVert    *verts; uint64_t verts_cap;
    VkPolySurf    *surfs; uint64_t surfs_cap;
    VkPolyFace    *faces; uint64_t faces_cap;
    VkPolyLoop    *loops; uint64_t loops_cap;
    VkPolyHe      *hes;   uint64_t hes_cap;
} PybsPolyShell;

typedef struct {
    BrepVkFilletBox    box;
    BrepVkFilletCounts cnt;
    BrepVkFilletVert   verts[64];
    BrepVkFilletSurf   surfs[64];
    BrepVkFilletFace   faces[64];
    BrepVkFilletHe     hes[128];
    int64_t            scale_den;
} PybsFilletShell;

#include "pybrep_bridge_strict_analytic.inc"
#include "pybrep_bridge_strict_step.inc"

typedef struct {
    uint32_t kind;
    union {
        PybsPolyShell     poly;
        PybsFilletShell   fillet;
        PybsAnalyticShell analytic;
    } u;
} PybsShell;

static void s_poly_free_arrays(PybsPolyShell *p) {
    free(p->verts); free(p->surfs); free(p->faces); free(p->loops); free(p->hes);
    memset(p, 0, sizeof(*p));
}

static int s_poly_alloc(PybsPolyShell *p, uint64_t nv, uint64_t ns, uint64_t nf,
                        uint64_t nl, uint64_t nh) {
    s_poly_free_arrays(p);
    if (nv < 16ULL) nv = 16ULL;
    if (ns < 16ULL) ns = 16ULL;
    if (nf < 16ULL) nf = 16ULL;
    if (nl < 16ULL) nl = 16ULL;
    if (nh < 64ULL) nh = 64ULL;
    p->verts = (VkPolyVert *)calloc((size_t)nv, sizeof(VkPolyVert));
    p->surfs = (VkPolySurf *)calloc((size_t)ns, sizeof(VkPolySurf));
    p->faces = (VkPolyFace *)calloc((size_t)nf, sizeof(VkPolyFace));
    p->loops = (VkPolyLoop *)calloc((size_t)nl, sizeof(VkPolyLoop));
    p->hes   = (VkPolyHe *)calloc((size_t)nh, sizeof(VkPolyHe));
    if (!p->verts || !p->surfs || !p->faces || !p->loops || !p->hes) {
        s_poly_free_arrays(p);
        return 0;
    }
    p->verts_cap = nv; p->surfs_cap = ns; p->faces_cap = nf; p->loops_cap = nl; p->hes_cap = nh;
    return 1;
}

static VkPolyShellBufs s_poly_bufs(const PybsPolyShell *p) {
    VkPolyShellBufs b = {
        p->verts, p->verts_cap, p->surfs, p->surfs_cap,
        p->faces, p->faces_cap, p->loops, p->loops_cap,
        p->hes,   p->hes_cap
    };
    return b;
}

static int s_poly_check_wf(const PybsPolyShell *p) {
    if (!p || p->hdr.n_faces == 0ULL || p->hdr.n_verts == 0ULL || p->hdr.n_hes == 0ULL) return 0;
    VkPolyShellBufs b = s_poly_bufs(p);
    s_bump(PYBS_FAM_VKERNEL_POLY);
    return leanqbe_brep_vk_check_shell_wf(&p->hdr, &b) == BREP_OK;
}

static double s_poly_signed_vol(const PybsPolyShell *p) {
    if (!p || p->hdr.n_faces == 0ULL) return 0.0;
    int all_w1 = 1;
    for (uint64_t i = 0; i < p->hdr.n_verts && all_w1; i++) {
        if (p->verts[i].w != 1LL || s_uabs64(p->verts[i].x) > VKPOLY_COORD_BOUND ||
            s_uabs64(p->verts[i].y) > VKPOLY_COORD_BOUND ||
            s_uabs64(p->verts[i].z) > VKPOLY_COORD_BOUND) all_w1 = 0;
    }
    if (all_w1) {
        VkPolyShellBufs b = s_poly_bufs(p);
        VkPolyI128 v6 = { 0ULL, 0LL };
        s_bump(PYBS_FAM_VKERNEL_POLY);
        if (leanqbe_brep_vk_shell_signed_vol6(&p->hdr, &b, &v6) == BREP_OK) {
            long double sd = (long double)p->hdr.scale_den;
            return (double)(((long double)v6.hi * 18446744073709551616.0L + (long double)v6.lo) /
                            (6.0L * sd * sd * sd));
        }
    }
    double v6 = 0.0;
    for (uint64_t f = 0; f < p->hdr.n_faces; f++) {
        uint64_t flp = p->faces[f].first_loop;
        const VkPolyVert *va = &p->verts[p->hes[p->loops[flp].first_he].v0];
        double da = (double)va->w * (double)p->hdr.scale_den;
        double ax = (double)va->x / da, ay = (double)va->y / da, az = (double)va->z / da;
        for (uint64_t lk = 0; lk < p->faces[f].n_loops; lk++) {
            const VkPolyLoop *lp = &p->loops[flp + lk];
            uint64_t cur = lp->first_he;
            for (uint64_t hk = 0; hk < lp->n_hes; hk++, cur = p->hes[cur].next) {
                const VkPolyVert *vu = &p->verts[p->hes[cur].v0];
                const VkPolyVert *vv = &p->verts[p->hes[cur].v1];
                double du = (double)vu->w * (double)p->hdr.scale_den;
                double dv = (double)vv->w * (double)p->hdr.scale_den;
                double ux = (double)vu->x / du, uy = (double)vu->y / du, uz = (double)vu->z / du;
                double vx = (double)vv->x / dv, vy = (double)vv->y / dv, vz = (double)vv->z / dv;
                v6 += ax*(uy*vz - uz*vy) - ay*(ux*vz - uz*vx) + az*(ux*vy - uy*vx);
            }
        }
    }
    return v6 / 6.0;
}

static int s_validate_loop_dcel2d(uint64_t n_pts) {
    if (n_pts < 3ULL || n_pts > 4096ULL) return 0;
    uint32_t n = (uint32_t)n_pts;
    BrepDcel2DHe *hes = (BrepDcel2DHe *)calloc((size_t)(2u * n), sizeof(BrepDcel2DHe));
    if (!hes) return 0;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nxt = (i + 1u) % n, prv = (i + n - 1u) % n;
        hes[i]     = (BrepDcel2DHe){ i, nxt, n + i, nxt, prv, 1u, i, 5u };
        hes[n + i] = (BrepDcel2DHe){ nxt, i, i, n + prv, n + nxt, 0u, i, 1u };
    }
    BrepDcel2DCycle cycs[2] = {
        { 1u, 0u, n, 1u, 1u, 0u, 0u, 0u },
        { 0u, n,  n, 0u, 0u, 2u, n,  0u }
    };
    BrepDcel2DEuler eu = { n_pts, 2ULL * n_pts, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL };
    s_bump(PYBS_FAM_DCEL2D); s_bump(PYBS_FAM_DCEL2D); s_bump(PYBS_FAM_DCEL2D);
    int ok = (leanqbe_brep_dcel2d_check_twins(hes, 2ULL * n_pts, n_pts, 2ULL) == BREP_OK) &&
             (leanqbe_brep_dcel2d_check_cycles(hes, 2ULL * n_pts, cycs, 2ULL, 2ULL, 1ULL) == BREP_OK) &&
             (leanqbe_brep_dcel2d_check_euler_components(&eu, cycs, 2ULL) == BREP_OK);
    free(hes);
    return ok;
}

static int s_produce_extrude_poly(const BrepProfLoop *loops, uint64_t n_loops,
                                  const BrepProfSeg *segs, uint64_t n_segs,
                                  int64_t z0, int64_t z1, int64_t scale_den,
                                  PybsPolyShell *out) {
    if (!loops || !segs || n_loops == 0ULL || n_segs < 3ULL || scale_den < 1LL || z0 >= z1) return 0;
    for (uint64_t l = 0; l < n_loops; l++) {
        if (!s_validate_loop_dcel2d(loops[l].seg_count)) return 0;
    }
    BrepProfInput inp = { loops, n_loops, segs, n_segs };
    BrepProfExtrudeParams ext = { z0, z1, 100ULL, 101ULL };
    uint64_t vcap = 2ULL * n_segs + 32ULL, scap = n_segs + 32ULL, hcap = 6ULL * n_segs + 64ULL;
    BrepProfVert3 *pv = NULL; BrepProfSurf *ps = NULL; BrepProfFace *pf = NULL; BrepProfHe *ph = NULL;
    BrepProfCounts pc;
    memset(&pc, 0, sizeof(pc));
    uint64_t rc = BREP_ERR_CAPACITY;
    for (int att = 0; att < 5; att++, vcap *= 2ULL, scap *= 2ULL, hcap *= 2ULL) {
        free(pv); free(ps); free(pf); free(ph);
        pv = (BrepProfVert3 *)calloc((size_t)vcap, sizeof(BrepProfVert3));
        ps = (BrepProfSurf *)calloc((size_t)scap, sizeof(BrepProfSurf));
        pf = (BrepProfFace *)calloc((size_t)scap, sizeof(BrepProfFace));
        ph = (BrepProfHe *)calloc((size_t)hcap, sizeof(BrepProfHe));
        if (!pv || !ps || !pf || !ph) { rc = BREP_ERR_OOM; break; }
        BrepProfOutBufs pb = { pv, vcap, ps, scap, pf, scap, ph, hcap };
        s_bump(PYBS_FAM_PROFILE_PROD);
        rc = leanqbe_brep_prof_produce_extrude(&inp, &ext, &pb, &pc);
        if (rc == BREP_OK || rc != BREP_ERR_CAPACITY) break;
    }
    int ok = 0;
    if (rc == BREP_OK) {
        s_bump(PYBS_FAM_PROFILE_PROD);
        if (leanqbe_brep_prof_check_shell_watertight(ph, pc.n_hes, pc.n_verts, pc.n_faces) == BREP_OK) {
            BrepProfOutBufs pb = { pv, vcap, ps, scap, pf, scap, ph, hcap };
            uint64_t nv = pc.n_verts + 16ULL, ns = pc.n_surfs + 16ULL;
            uint64_t nl = 2ULL * n_loops + n_segs + 32ULL, nh = pc.n_hes + 64ULL;
            for (int att = 0; att < 5; att++, nv *= 2ULL, ns *= 2ULL, nl *= 2ULL, nh *= 2ULL) {
                if (!s_poly_alloc(out, nv, ns, ns, nl, nh)) break;
                VkPolyShellBufs ob = s_poly_bufs(out);
                s_bump(PYBS_FAM_VKERNEL_POLY);
                uint64_t krc = leanqbe_brep_vk_from_profile_prod(&inp, &pb, &pc, &ob, &out->hdr);
                if (krc == BREP_OK) {
                    out->hdr.scale_den = scale_den;
                    ok = s_poly_check_wf(out);
                    break;
                }
                if (krc != BREP_ERR_CAPACITY) break;
            }
        }
    }
    free(pv); free(ps); free(pf); free(ph);
    if (!ok) s_poly_free_arrays(out);
    return ok;
}

static int s_rescale_poly_to_w1(const PybsPolyShell *in, int64_t target_sd, PybsPolyShell *out) {
    if (!in || target_sd < 1LL || target_sd > (int64_t)VKPOLY_COORD_BOUND ||
        (target_sd % in->hdr.scale_den) != 0LL) return 0;
    if (!s_poly_alloc(out, in->hdr.n_verts, in->hdr.n_surfs, in->hdr.n_faces,
                      in->hdr.n_loops, in->hdr.n_hes)) return 0;
    out->hdr = in->hdr;
    memcpy(out->verts, in->verts, (size_t)in->hdr.n_verts * sizeof(VkPolyVert));
    memcpy(out->surfs, in->surfs, (size_t)in->hdr.n_surfs * sizeof(VkPolySurf));
    memcpy(out->faces, in->faces, (size_t)in->hdr.n_faces * sizeof(VkPolyFace));
    memcpy(out->loops, in->loops, (size_t)in->hdr.n_loops * sizeof(VkPolyLoop));
    memcpy(out->hes,   in->hes,   (size_t)in->hdr.n_hes   * sizeof(VkPolyHe));
    int64_t k_sd = target_sd / in->hdr.scale_den;
    for (uint64_t i = 0; i < out->hdr.n_verts; i++) {
        int64_t w = out->verts[i].w;
        if (w < 1LL || (k_sd % w) != 0LL) { s_poly_free_arrays(out); return 0; }
        int64_t m = k_sd / w;
        __int128 nx = (__int128)out->verts[i].x * m;
        __int128 ny = (__int128)out->verts[i].y * m;
        __int128 nz = (__int128)out->verts[i].z * m;
        if (nx < -(int64_t)VKPOLY_COORD_BOUND || nx > (int64_t)VKPOLY_COORD_BOUND ||
            ny < -(int64_t)VKPOLY_COORD_BOUND || ny > (int64_t)VKPOLY_COORD_BOUND ||
            nz < -(int64_t)VKPOLY_COORD_BOUND || nz > (int64_t)VKPOLY_COORD_BOUND) {
            s_poly_free_arrays(out); return 0;
        }
        out->verts[i] = (VkPolyVert){ (int64_t)nx, (int64_t)ny, (int64_t)nz, 1LL };
    }
    for (uint64_t s = 0; s < out->hdr.n_surfs; s++) {
        if (out->surfs[s].kind != VKPOLY_SURF_PLANE) continue;
        __int128 pd = (__int128)out->surfs[s].p3 * k_sd;
        if (pd < -(int64_t)VKPOLY_PLANE_D_BOUND || pd > (int64_t)VKPOLY_PLANE_D_BOUND) {
            s_poly_free_arrays(out); return 0;
        }
        int64_t a = out->surfs[s].p0, b = out->surfs[s].p1, c = out->surfs[s].p2, d = (int64_t)pd;
        s_gcd_reduce4(&a, &b, &c, &d);
        out->surfs[s].p0 = a; out->surfs[s].p1 = b; out->surfs[s].p2 = c; out->surfs[s].p3 = d;
    }
    out->hdr.scale_den = target_sd;
    if (!s_poly_check_wf(out)) { s_poly_free_arrays(out); return 0; }
    return 1;
}

static int64_t s_poly_w1_sd(const PybsPolyShell *p) {
    uint64_t lw = 1ULL;
    for (uint64_t i = 0; i < p->hdr.n_verts; i++) {
        lw = s_lcm_capped(lw, (uint64_t)p->verts[i].w, VKPOLY_COORD_BOUND);
        if (!lw) return 0LL;
    }
    uint64_t sd = lw * (uint64_t)p->hdr.scale_den;
    return (sd > VKPOLY_COORD_BOUND) ? 0LL : (int64_t)sd;
}

static int s_poly_to_bsp(const PybsPolyShell *p, BrepBsp3DNode **out_nodes, uint64_t *out_cnt) {
    *out_nodes = NULL; *out_cnt = 0ULL;
    uint64_t ncap = p->hdr.n_faces * 8ULL + 64ULL;
    uint64_t pcap = p->hdr.n_faces * 32ULL + 512ULL;
    for (int att = 0; att < 4; att++, ncap *= 2ULL, pcap *= 2ULL) {
        BrepBsp3DNode *nodes = (BrepBsp3DNode *)calloc((size_t)ncap, sizeof(BrepBsp3DNode));
        uint64_t *fpool = (uint64_t *)calloc((size_t)pcap, sizeof(uint64_t));
        uint64_t *sn = (uint64_t *)calloc(512u, sizeof(uint64_t));
        uint64_t *ss = (uint64_t *)calloc(512u, sizeof(uint64_t));
        uint64_t *sl = (uint64_t *)calloc(512u, sizeof(uint64_t));
        VkPolyPt2   *ep = (VkPolyPt2 *)calloc(1024u, sizeof(VkPolyPt2));
        VkPolyLoop2 *el = (VkPolyLoop2 *)calloc(64u, sizeof(VkPolyLoop2));
        uint64_t    *ev = (uint64_t *)calloc(1024u, sizeof(uint64_t));
        uint64_t    *er = (uint64_t *)calloc(2048u, sizeof(uint64_t));
        uint64_t    *ho = (uint64_t *)calloc(64u, sizeof(uint64_t));
        uint64_t    *hr = (uint64_t *)calloc(64u, sizeof(uint64_t));
        VkPolyTri2  *et = (VkPolyTri2 *)calloc(2048u, sizeof(VkPolyTri2));
        if (!nodes || !fpool || !sn || !ss || !sl || !ep || !el || !ev || !er || !ho || !hr || !et) {
            free(nodes); free(fpool); free(sn); free(ss); free(sl);
            free(ep); free(el); free(ev); free(er); free(ho); free(hr); free(et);
            return 0;
        }
        VkPolyEarOut eo = { er, 2048ULL, ho, hr, 64ULL, et, 2048ULL, 0ULL, 0LL, 0ULL };
        VkPolyBspWork wk;
        memset(&wk, 0, sizeof(wk));
        wk.face_pool = fpool; wk.pool_cap = pcap;
        wk.stk_node = sn; wk.stk_start = ss; wk.stk_len = sl; wk.stk_cap = 512ULL;
        wk.ear_pts = ep; wk.ear_loops = el; wk.ear_vids = ev; wk.ear_out = &eo;
        wk.ear_pts_cap = 1024ULL; wk.ear_loops_cap = 64ULL;
        BrepBsp3DBuf bbuf = { nodes, ncap, 0ULL, 0ULL };
        VkPolyShellBufs pb = s_poly_bufs(p);
        s_bump(PYBS_FAM_VKERNEL_POLY);
        uint64_t rc = leanqbe_brep_vk_shell_to_bsp(&p->hdr, &pb, &wk, &bbuf);
        free(fpool); free(sn); free(ss); free(sl);
        free(ep); free(el); free(ev); free(er); free(ho); free(hr); free(et);
        if (rc == BREP_OK) {
            s_bump(PYBS_FAM_BSP3D);
            if (leanqbe_brep_bsp3d_check_tree_wf(nodes, bbuf.count) == BREP_OK) {
                *out_nodes = nodes;
                *out_cnt = bbuf.count;
                return 1;
            }
            free(nodes);
            return 0;
        }
        free(nodes);
        if (rc != BREP_ERR_CAPACITY) return 0;
    }
    return 0;
}

static BrepPbtNum s_pbt_push_i64(BrepPbtArena *a, int64_t v) {
    BrepPbtNum r = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return r;
    uint64_t mag = s_uabs64(v);
    r.neg = (v < 0LL) ? 1ULL : 0ULL;
    r.off = a->len;
    a->limbs[a->len++] = mag & 0xFFFFFFFFULL;
    r.len = 1ULL;
    if ((mag >> 32) != 0ULL) {
        a->limbs[a->len++] = (mag >> 32) & 0xFFFFFFFFULL;
        r.len = 2ULL;
    }
    return r;
}

static int s_promote_shell_pbt(const PybsPolyShell *sh, const BrepBsp3DNode *bnodes,
                               uint64_t n_nodes, uint64_t solid_id, BrepPbtCtx *ctx,
                               BrepPbtHomPlane *planes, uint64_t *n_planes_io, uint64_t pl_cap,
                               BrepPbtBspNode *pbt_nodes, BrepPbtPoly *pbt_polys,
                               uint64_t poly_cap, uint64_t *n_polys_out) {
    BrepPbtArena *ar = ctx->arena;
    for (uint64_t i = 0; i < n_nodes; i++) {
        if (bnodes[i].is_leaf == 1ULL) {
            pbt_nodes[i] = (BrepPbtBspNode){ 1ULL, bnodes[i].solid, 0ULL, 0ULL, 0ULL, 0, 0, 0 };
        } else {
            if (*n_planes_io >= pl_cap || ar->len + 16ULL >= ar->cap) return 0;
            uint64_t pid = (*n_planes_io)++;
            planes[pid].a = s_pbt_push_i64(ar, bnodes[i].a);
            planes[pid].b = s_pbt_push_i64(ar, bnodes[i].b);
            planes[pid].c = s_pbt_push_i64(ar, bnodes[i].c);
            planes[pid].d = s_pbt_push_i64(ar, bnodes[i].d);
            pbt_nodes[i] = (BrepPbtBspNode){
                0ULL, 0ULL, pid, bnodes[i].child_neg, bnodes[i].child_pos, 0, 0, 0
            };
        }
    }
    uint64_t np = 0ULL;
    for (uint64_t f = 0; f < sh->hdr.n_faces; f++) {
        const VkPolySurf *sf = &sh->surfs[sh->faces[f].surf_id];
        int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2, pd = sf->p3;
        if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; pd = -pd; }
        uint64_t pid = *n_planes_io;
        for (uint64_t i = 0; i < n_nodes; i++) {
            if (bnodes[i].is_leaf == 0ULL && bnodes[i].a == pa && bnodes[i].b == pb &&
                bnodes[i].c == pc && bnodes[i].d == pd) {
                pid = pbt_nodes[i].plane_id;
                break;
            }
        }
        if (pid == *n_planes_io) {
            if (*n_planes_io >= pl_cap || ar->len + 16ULL >= ar->cap) return 0;
            planes[pid].a = s_pbt_push_i64(ar, pa);
            planes[pid].b = s_pbt_push_i64(ar, pb);
            planes[pid].c = s_pbt_push_i64(ar, pc);
            planes[pid].d = s_pbt_push_i64(ar, pd);
            (*n_planes_io)++;
        }
        if (sh->faces[f].n_loops == 1ULL) {
            const VkPolyLoop *lp = &sh->loops[sh->faces[f].first_loop];
            if (np >= poly_cap || ctx->v_len + lp->n_hes >= ctx->v_cap ||
                ar->len + 8ULL * lp->n_hes >= ar->cap) return 0;
            uint64_t vs = ctx->v_len;
            uint64_t cur = lp->first_he;
            for (uint64_t k = 0; k < lp->n_hes; k++) {
                const VkPolyVert *v = &sh->verts[sh->hes[cur].v0];
                ctx->verts[ctx->v_len].x = s_pbt_push_i64(ar, v->x);
                ctx->verts[ctx->v_len].y = s_pbt_push_i64(ar, v->y);
                ctx->verts[ctx->v_len].z = s_pbt_push_i64(ar, v->z);
                ctx->verts[ctx->v_len].w = s_pbt_push_i64(ar, v->w);
                ctx->v_len++;
                cur = sh->hes[cur].next;
            }
            pbt_polys[np++] = (BrepPbtPoly){ pid, vs, lp->n_hes, solid_id, f, 0ULL, 0ULL, 0ULL };
        } else {
            /* Multi-loop holed face -> verified Eberly bridge+earclip into convex triangles */
            uint64_t tot_pts = 0ULL;
            for (uint64_t lk = 0; lk < sh->faces[f].n_loops; lk++)
                tot_pts += sh->loops[sh->faces[f].first_loop + lk].n_hes;
            if (tot_pts > 512ULL || sh->faces[f].n_loops > 32ULL) return 0;
            VkPolyPt2 pts2[512]; VkPolyLoop2 lps2[32]; uint64_t vmap[512];
            uint64_t ring[1024], ho[32], hr[32]; VkPolyTri2 tris[1024];
            uint64_t idx = 0ULL;
            int64_t aa = (pa < 0 ? -pa : pa), ab = (pb < 0 ? -pb : pb), ac = (pc < 0 ? -pc : pc);
            uint64_t proj = (ac >= aa && ac >= ab) ? (pc > 0 ? 0ULL : 1ULL)
                          : (ab >= aa && ab > ac)  ? (pb > 0 ? 2ULL : 3ULL)
                                                   : (pa > 0 ? 4ULL : 5ULL);
            static const int ku[6] = { 0, 1, 2, 0, 1, 2 }, kv[6] = { 1, 0, 0, 2, 2, 1 };
            for (uint64_t lk = 0; lk < sh->faces[f].n_loops; lk++) {
                const VkPolyLoop *lp = &sh->loops[sh->faces[f].first_loop + lk];
                lps2[lk] = (VkPolyLoop2){ idx, lp->n_hes };
                uint64_t cur = lp->first_he;
                for (uint64_t k = 0; k < lp->n_hes; k++, cur = sh->hes[cur].next) {
                    const VkPolyVert *v = &sh->verts[sh->hes[cur].v0];
                    int64_t c3[3] = { v->x, v->y, v->z };
                    pts2[idx] = (VkPolyPt2){ c3[ku[proj]], c3[kv[proj]] };
                    vmap[idx++] = sh->hes[cur].v0;
                }
            }
            VkPolyEarOut eo = { ring, 1024ULL, ho, hr, 32ULL, tris, 1024ULL, 0ULL, 0LL, 0ULL };
            s_bump(PYBS_FAM_VKERNEL_POLY);
            if (leanqbe_brep_vk_bridge_and_earclip_face(pts2, idx, lps2, sh->faces[f].n_loops, &eo) != BREP_OK)
                return 0;
            for (uint64_t t = 0; t < eo.n_tris; t++) {
                if (np >= poly_cap || ctx->v_len + 3ULL >= ctx->v_cap || ar->len + 24ULL >= ar->cap) return 0;
                uint64_t vs = ctx->v_len;
                uint64_t tvs[3] = { vmap[tris[t].i0], vmap[tris[t].i1], vmap[tris[t].i2] };
                for (int c = 0; c < 3; c++) {
                    const VkPolyVert *v = &sh->verts[tvs[c]];
                    ctx->verts[ctx->v_len].x = s_pbt_push_i64(ar, v->x);
                    ctx->verts[ctx->v_len].y = s_pbt_push_i64(ar, v->y);
                    ctx->verts[ctx->v_len].z = s_pbt_push_i64(ar, v->z);
                    ctx->verts[ctx->v_len].w = s_pbt_push_i64(ar, v->w);
                    ctx->v_len++;
                }
                pbt_polys[np++] = (BrepPbtPoly){ pid, vs, 3ULL, solid_id, f, 0ULL, 0ULL, 0ULL };
            }
        }
    }
    *n_polys_out = np;
    return 1;
}

static int s_run_poly_xform(const PybsPolyShell *in, const BrepXformMat3 *mat,
                            int is_linear_arr, int64_t dx, int64_t dy, int64_t dz,
                            uint64_t n_copies, PybsPolyShell *out) {
    uint64_t nv = in->hdr.n_verts, nf = in->hdr.n_faces, nh = in->hdr.n_hes;
    uint64_t mul = is_linear_arr ? n_copies : 1ULL;
    if (mul == 0ULL || mul > BREP_XFORM_MAX_COPIES) return 0;

    BrepXformVert  *xvi = (BrepXformVert *)calloc((size_t)nv + 4u, sizeof(BrepXformVert));
    BrepXformPlane *xpi = (BrepXformPlane *)calloc((size_t)nf + 4u, sizeof(BrepXformPlane));
    BrepXformHe    *xhi = (BrepXformHe *)calloc((size_t)nh + 4u, sizeof(BrepXformHe));
    BrepXformVert  *xvo = (BrepXformVert *)calloc((size_t)(nv * mul) + 16u, sizeof(BrepXformVert));
    BrepXformPlane *xpo = (BrepXformPlane *)calloc((size_t)(nf * mul) + 16u, sizeof(BrepXformPlane));
    BrepXformHe    *xho = (BrepXformHe *)calloc((size_t)(nh * mul) + 16u, sizeof(BrepXformHe));
    int ok = 0;
    if (xvi && xpi && xhi && xvo && xpo && xho) {
        VkPolyShellBufs ib = s_poly_bufs(in);
        VkPolyXformPackBufs xpb = { xvi, nv + 4ULL, xpi, nf + 4ULL, xhi, nh + 4ULL };
        BrepXformShellIn xin;
        memset(&xin, 0, sizeof(xin));
        s_bump(PYBS_FAM_VKERNEL_POLY);
        if (leanqbe_brep_vk_to_xform_in(&in->hdr, &ib, &xpb, &xin) == BREP_OK) {
            BrepXformShellOut xout;
            memset(&xout, 0, sizeof(xout));
            xout.verts = xvo;  xout.cap_verts = nv * mul + 16ULL;
            xout.planes = xpo; xout.cap_faces = nf * mul + 16ULL;
            xout.hes = xho;    xout.cap_he    = nh * mul + 16ULL;
            s_bump(PYBS_FAM_XFORM_PROD);
            uint64_t rc = is_linear_arr
                ? leanqbe_brep_xform_produce_linear_array(&xin, dx, dy, dz, n_copies, &xout)
                : leanqbe_brep_xform_produce_shell(&xin, mat, 0ULL, &xout);
            if (rc == BREP_OK &&
                s_poly_alloc(out, xout.n_verts + 16ULL, xout.n_faces + 16ULL, xout.n_faces + 16ULL,
                             in->hdr.n_loops * mul + 16ULL, xout.n_he + 32ULL)) {
                VkPolyShellBufs ob = s_poly_bufs(out);
                s_bump(PYBS_FAM_VKERNEL_POLY);
                if (leanqbe_brep_vk_from_xform_out(&xout, &in->hdr, &ib, &ob, &out->hdr) == BREP_OK) {
                    out->hdr.scale_den = in->hdr.scale_den;
                    ok = s_poly_check_wf(out);
                }
            }
        }
    }
    free(xvi); free(xpi); free(xhi); free(xvo); free(xpo); free(xho);
    if (!ok) s_poly_free_arrays(out);
    return ok;
}

/* ============================================================================
 * 3. Exported Capabilities, Stats, Fail-Closed Freeform Guard, & Lifecycle
 * ============================================================================ */

PYBS_API uint32_t pybs_capabilities(void) {
    /* Bit 0..17 correspond to all 18 verified x86-64 objects + bit 31 = STRICT_VERIFIED_ONLY */
    return 0x8003FFFFu;
}

PYBS_API int32_t pybs_is_strict_verified_only(void) {
    return 1;
}

PYBS_API void pybs_stats(PybsStats *out) {
    if (!out) return;
    memset(out, 0, sizeof(*out));
    uint64_t tot = 0ULL;
    for (int i = 0; i < PYBS_FAM_COUNT; i++) {
        uint64_t c = atomic_load_explicit(&g_pybs_calls[i], memory_order_relaxed);
        out->per_family[i] = c;
        tot += c;
    }
    out->total_calls = tot;
}

PYBS_API void pybs_stats_reset(void) {
    for (int i = 0; i < PYBS_FAM_COUNT; i++) {
        atomic_store_explicit(&g_pybs_calls[i], 0ULL, memory_order_relaxed);
    }
}

PYBS_API int32_t pybs_reject_freeform(const char *op_name, char *err_buf, size_t err_sz) {
    char msg[256];
    snprintf(msg, sizeof(msg),
             "STRICT_VERIFIED_ONLY: unverified freeform operation '%s' rejected fail-closed",
             op_name ? op_name : "unknown");
    s_set_err(err_buf, err_sz, msg);
    return 0;
}

PYBS_API void pybs_shell_free(void *ptr) {
    if (!ptr) return;
    PybsShell *sh = (PybsShell *)ptr;
    if (sh->kind == PYBS_KIND_POLY) s_poly_free_arrays(&sh->u.poly);
    free(sh);
}

PYBS_API uint32_t pybs_shell_kind(const void *ptr) {
    if (!ptr) return 0u;
    return ((const PybsShell *)ptr)->kind;
}

PYBS_API void *pybs_shell_clone(const void *ptr) {
    if (!ptr) return NULL;
    const PybsShell *src = (const PybsShell *)ptr;
    PybsShell *dst = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!dst) return NULL;
    dst->kind = src->kind;
    if (src->kind == PYBS_KIND_POLY) {
        const PybsPolyShell *sp = &src->u.poly;
        if (!s_poly_alloc(&dst->u.poly, sp->hdr.n_verts, sp->hdr.n_surfs, sp->hdr.n_faces,
                          sp->hdr.n_loops, sp->hdr.n_hes)) {
            free(dst); return NULL;
        }
        dst->u.poly.hdr = sp->hdr;
        memcpy(dst->u.poly.verts, sp->verts, (size_t)sp->hdr.n_verts * sizeof(VkPolyVert));
        memcpy(dst->u.poly.surfs, sp->surfs, (size_t)sp->hdr.n_surfs * sizeof(VkPolySurf));
        memcpy(dst->u.poly.faces, sp->faces, (size_t)sp->hdr.n_faces * sizeof(VkPolyFace));
        memcpy(dst->u.poly.loops, sp->loops, (size_t)sp->hdr.n_loops * sizeof(VkPolyLoop));
        memcpy(dst->u.poly.hes,   sp->hes,   (size_t)sp->hdr.n_hes   * sizeof(VkPolyHe));
    } else if (src->kind == PYBS_KIND_FILLET) {
        dst->u.fillet = src->u.fillet;
    } else if (src->kind == PYBS_KIND_ANALYTIC) {
        dst->u.analytic = src->u.analytic;
    } else {
        free(dst); return NULL;
    }
    return dst;
}

/* ============================================================================
 * 4. Primitives, Holed Extrusions, Minkowski Chamfer/Erode (VKernelPoly)
 * ============================================================================ */

static int s_scale_rat_i64(int64_t n, int64_t d, int64_t sd, int64_t *out) {
    if (d <= 0LL || sd < 1LL) return 0;
    __int128 num = (__int128)n * (__int128)sd;
    if ((num % d) != 0) return 0;
    __int128 q = num / d;
    if (q < -(int64_t)VKPOLY_COORD_BOUND || q > (int64_t)VKPOLY_COORD_BOUND) return 0;
    *out = (int64_t)q;
    return 1;
}

PYBS_API void *pybs_make_box_rat(int64_t x0n, int64_t x0d, int64_t y0n, int64_t y0d,
                                 int64_t z0n, int64_t z0d, int64_t x1n, int64_t x1d,
                                 int64_t y1n, int64_t y1d, int64_t z1n, int64_t z1d) {
    int64_t ds[6] = { x0d, y0d, z0d, x1d, y1d, z1d };
    uint64_t sd = 1ULL;
    for (int i = 0; i < 6; i++) {
        if (ds[i] <= 0LL) return NULL;
        sd = s_lcm_capped(sd, (uint64_t)ds[i], VKPOLY_COORD_BOUND);
        if (!sd) return NULL;
    }
    int64_t x0, y0, z0, x1, y1, z1;
    if (!s_scale_rat_i64(x0n, x0d, (int64_t)sd, &x0) ||
        !s_scale_rat_i64(y0n, y0d, (int64_t)sd, &y0) ||
        !s_scale_rat_i64(z0n, z0d, (int64_t)sd, &z0) ||
        !s_scale_rat_i64(x1n, x1d, (int64_t)sd, &x1) ||
        !s_scale_rat_i64(y1n, y1d, (int64_t)sd, &y1) ||
        !s_scale_rat_i64(z1n, z1d, (int64_t)sd, &z1) ||
        x0 >= x1 || y0 >= y1 || z0 >= z1) return NULL;

    BrepProfSeg segs[4] = {
        { BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL },
        { BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL },
        { BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL },
        { BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL }
    };
    BrepProfLoop lp = { 0ULL, 4ULL, 0ULL, 1ULL };
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_POLY;
    if (!s_produce_extrude_poly(&lp, 1ULL, segs, 4ULL, z0, z1, (int64_t)sd, &sh->u.poly)) {
        free(sh); return NULL;
    }
    return sh;
}

PYBS_API void *pybs_make_extruded_poly_z_rat(const int64_t *xn, const int64_t *xd,
                                             const int64_t *yn, const int64_t *yd,
                                             uint32_t n_verts,
                                             int64_t z0n, int64_t z0d,
                                             int64_t z1n, int64_t z1d) {
    if (!xn || !xd || !yn || !yd || n_verts < 3u || n_verts > 1024u || z0d <= 0LL || z1d <= 0LL)
        return NULL;
    uint64_t sd = s_lcm_capped((uint64_t)z0d, (uint64_t)z1d, VKPOLY_COORD_BOUND);
    if (!sd) return NULL;
    for (uint32_t i = 0u; i < n_verts; i++) {
        if (xd[i] <= 0LL || yd[i] <= 0LL) return NULL;
        sd = s_lcm_capped(sd, (uint64_t)xd[i], VKPOLY_COORD_BOUND);
        sd = s_lcm_capped(sd, (uint64_t)yd[i], VKPOLY_COORD_BOUND);
        if (!sd) return NULL;
    }
    int64_t z0 = 0, z1 = 0;
    if (!s_scale_rat_i64(z0n, z0d, (int64_t)sd, &z0) ||
        !s_scale_rat_i64(z1n, z1d, (int64_t)sd, &z1) || z0 >= z1) return NULL;

    int64_t *px = (int64_t *)calloc(n_verts, sizeof(int64_t));
    int64_t *py = (int64_t *)calloc(n_verts, sizeof(int64_t));
    BrepProfSeg *segs = (BrepProfSeg *)calloc(n_verts, sizeof(BrepProfSeg));
    if (!px || !py || !segs) { free(px); free(py); free(segs); return NULL; }
    for (uint32_t i = 0u; i < n_verts; i++) {
        if (!s_scale_rat_i64(xn[i], xd[i], (int64_t)sd, &px[i]) ||
            !s_scale_rat_i64(yn[i], yd[i], (int64_t)sd, &py[i])) {
            free(px); free(py); free(segs); return NULL;
        }
    }
    for (uint32_t i = 0u; i < n_verts; i++) {
        uint32_t j = (i + 1u) % n_verts;
        segs[i] = (BrepProfSeg){ BREP_PPROD_SEG_LINE, px[i], py[i], px[j], py[j], 0, 0, (uint64_t)(i + 1u) };
    }
    BrepProfLoop lp = { 0ULL, (uint64_t)n_verts, 0ULL, 1ULL };
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (sh) {
        sh->kind = PYBS_KIND_POLY;
        if (!s_produce_extrude_poly(&lp, 1ULL, segs, (uint64_t)n_verts, z0, z1, (int64_t)sd, &sh->u.poly)) {
            free(sh); sh = NULL;
        }
    }
    free(px); free(py); free(segs);
    return sh;
}

PYBS_API void *pybs_make_extruded_holed_poly_i64(const int64_t *xs, const int64_t *ys,
                                                 const uint32_t *loop_starts,
                                                 const uint32_t *loop_lens,
                                                 const uint32_t *loop_is_hole,
                                                 uint32_t n_loops,
                                                 int64_t z0, int64_t z1, int64_t scale_den) {
    if (!xs || !ys || !loop_starts || !loop_lens || !loop_is_hole ||
        n_loops == 0u || n_loops > 32u || z0 >= z1 || scale_den < 1LL) return NULL;
    uint32_t total = 0u;
    for (uint32_t l = 0u; l < n_loops; l++) {
        if (loop_lens[l] < 3u || loop_lens[l] > 1024u) return NULL;
        total += loop_lens[l];
    }
    BrepProfLoop *loops = (BrepProfLoop *)calloc(n_loops, sizeof(BrepProfLoop));
    BrepProfSeg  *segs  = (BrepProfSeg *)calloc(total, sizeof(BrepProfSeg));
    if (!loops || !segs) { free(loops); free(segs); return NULL; }
    uint32_t cur = 0u;
    for (uint32_t l = 0u; l < n_loops; l++) {
        uint32_t st = loop_starts[l], len = loop_lens[l];
        loops[l] = (BrepProfLoop){ cur, len, loop_is_hole[l] ? 1ULL : 0ULL, (uint64_t)(l + 1u) };
        for (uint32_t k = 0u; k < len; k++) {
            uint32_t i0 = st + k, i1 = st + ((k + 1u) % len);
            segs[cur++] = (BrepProfSeg){
                BREP_PPROD_SEG_LINE, xs[i0], ys[i0], xs[i1], ys[i1], 0, 0, (uint64_t)cur
            };
        }
    }
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (sh) {
        sh->kind = PYBS_KIND_POLY;
        if (!s_produce_extrude_poly(loops, n_loops, segs, total, z0, z1, scale_den, &sh->u.poly)) {
            free(sh); sh = NULL;
        }
    }
    free(loops); free(segs);
    return sh;
}

PYBS_API void *pybs_make_chamfered_box_i64(int64_t x0, int64_t y0, int64_t z0,
                                           int64_t x1, int64_t y1, int64_t z1,
                                           int64_t setback, uint32_t top_edge_mask,
                                           int64_t scale_den) {
    if (x0 >= x1 || y0 >= y1 || z0 >= z1 || setback <= 0LL || scale_den < 1LL) return NULL;
    BrepMinkPlane cube[6] = {
        { -1, 0, 0,  x0 }, { 1, 0, 0, -x1 },
        {  0,-1, 0,  y0 }, { 0, 1, 0, -y1 },
        {  0, 0,-1,  z0 }, { 0, 0, 1, -z1 }
    };
    BrepMinkPlane ch[4];
    uint64_t nch = 0ULL;
    uint32_t mask = (top_edge_mask & 0xFu) ? (top_edge_mask & 0xFu) : 0xFu;
    for (int i = 0; i < 4; i++) {
        if (!(mask & (1u << i))) continue;
        s_bump(PYBS_FAM_MINKOWSKI_PROD);
        if (leanqbe_brep_minkp_make_edge_chamfer_plane(&cube[5], &cube[i], 1, 1, setback, &ch[nch]) != BREP_OK)
            return NULL;
        nch++;
    }
    BrepBsp3DNode nodes[32];
    BrepBsp3DBuf bsp = { nodes, 32ULL, 0ULL, 0ULL };
    s_bump(PYBS_FAM_MINKOWSKI_PROD);
    if (leanqbe_brep_minkp_produce_chamfer_bsp(cube, 6ULL, ch, nch, &bsp) != BREP_OK) return NULL;
    BrepMinkPlane all_pl[16];
    uint64_t npl = 0ULL;
    for (uint64_t i = 0; i < bsp.count && npl < 16ULL; i++) {
        if (nodes[i].is_leaf == 0ULL)
            all_pl[npl++] = (BrepMinkPlane){ nodes[i].a, nodes[i].b, nodes[i].c, nodes[i].d };
    }
    uint64_t fv[256], aux[256];
    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = fv; mw.face_verts_cap = 256ULL;
    mw.aux_buf = aux;   mw.aux_cap = 256ULL;

    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_POLY;
    if (!s_poly_alloc(&sh->u.poly, 128ULL, 64ULL, 64ULL, 64ULL, 256ULL)) { free(sh); return NULL; }
    VkPolyShellBufs ob = s_poly_bufs(&sh->u.poly);
    s_bump(PYBS_FAM_VKERNEL_POLY);
    if (leanqbe_brep_vk_materialize_hspaces(all_pl, npl, &mw, &ob, &sh->u.poly.hdr) != BREP_OK) {
        pybs_shell_free(sh); return NULL;
    }
    sh->u.poly.hdr.scale_den = scale_den;
    if (!s_poly_check_wf(&sh->u.poly)) { pybs_shell_free(sh); return NULL; }
    return sh;
}

PYBS_API void *pybs_make_eroded_box_i64(int64_t x0, int64_t y0, int64_t z0,
                                        int64_t x1, int64_t y1, int64_t z1,
                                        int64_t radius, int64_t scale_den) {
    if (x0 >= x1 || y0 >= y1 || z0 >= z1 || radius <= 0LL || scale_den < 1LL) return NULL;
    BrepMinkPlane cube[6] = {
        { -1, 0, 0,  x0 }, { 1, 0, 0, -x1 },
        {  0,-1, 0,  y0 }, { 0, 1, 0, -y1 },
        {  0, 0,-1,  z0 }, { 0, 0, 1, -z1 }
    };
    BrepBsp3DNode nodes[16];
    BrepBsp3DBuf bsp = { nodes, 16ULL, 0ULL, 0ULL };
    s_bump(PYBS_FAM_MINKOWSKI_PROD);
    if (leanqbe_brep_minkp_produce_erode_bsp(cube, 6ULL, radius, BREP_MINKP_METRIC_LINF, 0ULL, &bsp) != BREP_OK)
        return NULL;
    BrepMinkPlane er[6];
    uint64_t npl = 0ULL;
    for (uint64_t i = 0; i < bsp.count && npl < 6ULL; i++) {
        if (nodes[i].is_leaf == 0ULL)
            er[npl++] = (BrepMinkPlane){ nodes[i].a, nodes[i].b, nodes[i].c, nodes[i].d };
    }
    uint64_t fv[128], aux[128];
    VkPolyMatWork mw;
    memset(&mw, 0, sizeof(mw));
    mw.face_verts = fv; mw.face_verts_cap = 128ULL;
    mw.aux_buf = aux;   mw.aux_cap = 128ULL;

    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_POLY;
    if (!s_poly_alloc(&sh->u.poly, 64ULL, 32ULL, 32ULL, 32ULL, 128ULL)) { free(sh); return NULL; }
    VkPolyShellBufs ob = s_poly_bufs(&sh->u.poly);
    s_bump(PYBS_FAM_VKERNEL_POLY);
    if (leanqbe_brep_vk_materialize_hspaces(er, npl, &mw, &ob, &sh->u.poly.hdr) != BREP_OK) {
        pybs_shell_free(sh); return NULL;
    }
    sh->u.poly.hdr.scale_den = scale_den;
    if (!s_poly_check_wf(&sh->u.poly)) { pybs_shell_free(sh); return NULL; }
    return sh;
}

/* ============================================================================
 * 5. Exact Transforms & Cyclotomic Polar Frames (XformProd + VKernelAlg)
 * ============================================================================ */

PYBS_API void *pybs_translate_rat(const void *ptr,
                                  int64_t dxn, int64_t dxd,
                                  int64_t dyn, int64_t dyd,
                                  int64_t dzn, int64_t dzd) {
    if (!ptr || dxd <= 0LL || dyd <= 0LL || dzd <= 0LL) return NULL;
    const PybsShell *src = (const PybsShell *)ptr;
    if (src->kind != PYBS_KIND_POLY) return NULL;
    int64_t sd0 = s_poly_w1_sd(&src->u.poly);
    if (!sd0) return NULL;
    uint64_t sd = (uint64_t)sd0;
    sd = s_lcm_capped(sd, (uint64_t)dxd, VKPOLY_COORD_BOUND);
    sd = s_lcm_capped(sd, (uint64_t)dyd, VKPOLY_COORD_BOUND);
    sd = s_lcm_capped(sd, (uint64_t)dzd, VKPOLY_COORD_BOUND);
    if (!sd) return NULL;
    int64_t tx = 0, ty = 0, tz = 0;
    if (!s_scale_rat_i64(dxn, dxd, (int64_t)sd, &tx) ||
        !s_scale_rat_i64(dyn, dyd, (int64_t)sd, &ty) ||
        !s_scale_rat_i64(dzn, dzd, (int64_t)sd, &tz)) return NULL;

    PybsPolyShell norm = {0};
    if (!s_rescale_poly_to_w1(&src->u.poly, (int64_t)sd, &norm)) return NULL;
    BrepXformMat3 mat = { {1,0,0, 0,1,0, 0,0,1}, 1, tx, ty, tz, 1, 0, 0 };
    int64_t ds = 0;
    s_bump(PYBS_FAM_XFORM_PROD);
    if (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) != BREP_OK || ds != 1LL) {
        s_poly_free_arrays(&norm); return NULL;
    }
    PybsShell *out = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!out) { s_poly_free_arrays(&norm); return NULL; }
    out->kind = PYBS_KIND_POLY;
    int ok = s_run_poly_xform(&norm, &mat, 0, 0, 0, 0, 1ULL, &out->u.poly);
    s_poly_free_arrays(&norm);
    if (!ok) { free(out); return NULL; }
    return out;
}

PYBS_API void *pybs_rotate_z_cayley(const void *ptr, int64_t p, int64_t q,
                                    int64_t cx, int64_t cy, int64_t cz) {
    if (!ptr) return NULL;
    const PybsShell *src = (const PybsShell *)ptr;
    if (src->kind != PYBS_KIND_POLY) return NULL;
    BrepXformMat3 mat;
    memset(&mat, 0, sizeof(mat));
    s_bump(PYBS_FAM_XFORM_PROD);
    if (leanqbe_brep_xform_make_cayley_rot_z(p, q, cx, cy, cz, &mat) != BREP_OK) return NULL;
    int64_t ds = 0;
    s_bump(PYBS_FAM_XFORM_PROD);
    if (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) != BREP_OK || ds != 1LL) return NULL;
    PybsShell *out = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!out) return NULL;
    out->kind = PYBS_KIND_POLY;
    if (!s_run_poly_xform(&src->u.poly, &mat, 0, 0, 0, 0, 1ULL, &out->u.poly)) {
        free(out); return NULL;
    }
    return out;
}

PYBS_API void *pybs_mirror_plane(const void *ptr, int64_t nx, int64_t ny, int64_t nz, int64_t d) {
    if (!ptr) return NULL;
    const PybsShell *src = (const PybsShell *)ptr;
    if (src->kind != PYBS_KIND_POLY) return NULL;
    BrepXformMat3 mat;
    memset(&mat, 0, sizeof(mat));
    s_bump(PYBS_FAM_XFORM_PROD);
    if (leanqbe_brep_xform_make_mirror_plane(nx, ny, nz, d, &mat) != BREP_OK) return NULL;
    int64_t ds = 0;
    s_bump(PYBS_FAM_XFORM_PROD);
    if (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) != BREP_OK || ds != -1LL) return NULL;
    PybsShell *out = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!out) return NULL;
    out->kind = PYBS_KIND_POLY;
    if (!s_run_poly_xform(&src->u.poly, &mat, 0, 0, 0, 0, 1ULL, &out->u.poly)) {
        free(out); return NULL;
    }
    return out;
}

PYBS_API void *pybs_linear_array(const void *ptr, int64_t dx, int64_t dy, int64_t dz, uint64_t count) {
    if (!ptr || count < 1ULL || count > 64ULL) return NULL;
    const PybsShell *src = (const PybsShell *)ptr;
    if (src->kind != PYBS_KIND_POLY) return NULL;
    PybsShell *out = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!out) return NULL;
    out->kind = PYBS_KIND_POLY;
    if (!s_run_poly_xform(&src->u.poly, NULL, 1, dx, dy, dz, count, &out->u.poly)) {
        free(out); return NULL;
    }
    return out;
}

static double s_vkalg_num_f64(const BrepVkAlgArena *a, const BrepVkAlgNum *n) {
    double acc = 0.0, base = 1.0;
    for (uint64_t i = 0; i < n->len; i++) {
        acc += (double)a->limbs[n->off + i] * base;
        base *= 4294967296.0;
    }
    return n->neg ? -acc : acc;
}

static double s_vkalg_rat_f64(const BrepVkAlgArena *a, const BrepVkAlgRat *r) {
    return s_vkalg_num_f64(a, &r->num) / s_vkalg_num_f64(a, &r->den);
}

PYBS_API int32_t pybs_cyclotomic_frame(uint64_t n, PybsCycloOut *out) {
    if (!out || n < 3ULL || n > BREP_VKALG_MAX_CYC_N) return 0;
    memset(out, 0, sizeof(*out));
    size_t lcap = 131072u;
    for (int att = 0; att < 3; att++, lcap *= 4u) {
        uint64_t *limbs = (uint64_t *)calloc(lcap, sizeof(uint64_t));
        BrepVkAlgNum *snums = (BrepVkAlgNum *)calloc(4096u, sizeof(BrepVkAlgNum));
        if (!limbs || !snums) { free(limbs); free(snums); return 0; }
        BrepVkAlgNum tmp[16], pbuf[33];
        BrepVkAlgPoly1 spolys[32];
        BrepVkAlgPoly2 sbivs[8];
        BrepVkAlgRat srats[16];
        memset(tmp, 0, sizeof(tmp)); memset(pbuf, 0, sizeof(pbuf));
        BrepVkAlgArena arena = { limbs, 0ULL, (uint64_t)lcap, tmp };
        BrepVkAlgScratch scr = { snums, 4096ULL, spolys, 32ULL, sbivs, 8ULL, srats, 16ULL };
        BrepVkAlgCycloFrame fr;
        memset(&fr, 0, sizeof(fr));
        fr.psi_2cos.c = pbuf; fr.psi_2cos.cap = 33ULL;

        s_bump(PYBS_FAM_VKERNEL_ALG);
        uint64_t rc = leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&arena, n, &fr, &scr);
        if (rc == BREP_ERR_CAPACITY) { free(limbs); free(snums); continue; }
        if (rc != BREP_OK || fr.psi_2cos.len < 2ULL) { free(limbs); free(snums); return 0; }

        BrepVkAlgReal a2c;
        memset(&a2c, 0, sizeof(a2c));
        a2c.poly = fr.psi_2cos;
        s_bump(PYBS_FAM_VKERNEL_ALG); s_bump(PYBS_FAM_VKERNEL_ALG);
        uint64_t rcl = leanqbe_brep_vkalg_bi_add_sub(&arena, &fr.cos_lo.num, &fr.cos_lo.num, 0ULL, &a2c.lo.num);
        a2c.lo.den = fr.cos_lo.den;
        uint64_t rch = leanqbe_brep_vkalg_bi_add_sub(&arena, &fr.cos_hi.num, &fr.cos_hi.num, 0ULL, &a2c.hi.num);
        a2c.hi.den = fr.cos_hi.den;
        if (rcl == BREP_ERR_CAPACITY || rch == BREP_ERR_CAPACITY) { free(limbs); free(snums); continue; }
        if (rcl != BREP_OK || rch != BREP_OK) { free(limbs); free(snums); return 0; }

        s_bump(PYBS_FAM_VKERNEL_ALG);
        uint64_t rcr = leanqbe_brep_vkalg_algreal_refine(&arena, &a2c, 20ULL, &scr);
        if (rcr == BREP_ERR_CAPACITY) { free(limbs); free(snums); continue; }
        if (rcr != BREP_OK) { free(limbs); free(snums); return 0; }

        double clo = 0.5 * s_vkalg_rat_f64(&arena, &a2c.lo);
        double chi = 0.5 * s_vkalg_rat_f64(&arena, &a2c.hi);
        double slo = s_vkalg_rat_f64(&arena, &fr.sin_lo);
        double shi = s_vkalg_rat_f64(&arena, &fr.sin_hi);
        free(limbs); free(snums);
        double cval = 0.5 * (clo + chi);
        if (cval > 1.0) cval = 1.0;
        if (cval < -1.0) cval = -1.0;
        double s2 = 1.0 - cval * cval;
        double sval = sqrt(s2 > 0.0 ? s2 : 0.0);
        out->n = n; out->minpoly_deg = fr.psi_2cos.len - 1ULL;
        out->cos_lo = clo; out->cos_hi = chi;
        out->sin_lo = slo; out->sin_hi = shi;
        out->cos_val = cval; out->sin_val = sval;
        return 1;
    }
    return 0;
}

static BrepVkAlgNum s_alg_push_i64(BrepVkAlgArena *a, int64_t v) {
    BrepVkAlgNum r = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return r;
    uint64_t m = s_uabs64(v);
    r.neg = (v < 0LL) ? 1ULL : 0ULL;
    r.off = a->len;
    a->limbs[a->len++] = m & 0xFFFFFFFFULL;
    r.len = 1ULL;
    if (m >> 32) { a->limbs[a->len++] = (m >> 32) & 0xFFFFFFFFULL; r.len = 2ULL; }
    return r;
}

PYBS_API int32_t pybs_sturm_count_i64(const int64_t *coeffs, uint32_t len,
                                      int64_t lo_n, int64_t lo_d,
                                      int64_t hi_n, int64_t hi_d,
                                      uint64_t *count_out) {
    if (!coeffs || !count_out || len < 2u || len > 33u || lo_d <= 0LL || hi_d <= 0LL) return 0;
    uint64_t *limbs = (uint64_t *)calloc(65536u, sizeof(uint64_t));
    BrepVkAlgNum *snums = (BrepVkAlgNum *)calloc(4096u, sizeof(BrepVkAlgNum));
    if (!limbs || !snums) { free(limbs); free(snums); return 0; }
    BrepVkAlgNum tmp[16], pc[33];
    BrepVkAlgPoly1 spolys[32]; BrepVkAlgPoly2 sbivs[8]; BrepVkAlgRat srats[16];
    memset(tmp, 0, sizeof(tmp)); memset(pc, 0, sizeof(pc));
    BrepVkAlgArena arena = { limbs, 0ULL, 65536ULL, tmp };
    BrepVkAlgScratch scr = { snums, 4096ULL, spolys, 32ULL, sbivs, 8ULL, srats, 16ULL };
    for (uint32_t i = 0u; i < len; i++) pc[i] = s_alg_push_i64(&arena, coeffs[i]);
    BrepVkAlgPoly1 p = { pc, len, 33ULL, 0ULL };
    BrepVkAlgRat rlo = { s_alg_push_i64(&arena, lo_n), s_alg_push_i64(&arena, lo_d) };
    BrepVkAlgRat rhi = { s_alg_push_i64(&arena, hi_n), s_alg_push_i64(&arena, hi_d) };
    s_bump(PYBS_FAM_VKERNEL_ALG);
    uint64_t rc = leanqbe_brep_vkalg_poly1_sturm_count(&arena, &p, &rlo, &rhi, count_out, &scr);
    free(limbs); free(snums);
    return (rc == BREP_OK) ? 1 : 0;
}

/* ============================================================================
 * 6. Polyhedral Booleans (VKernelPoly + Bsp3D + PolyBoolTotal)
 * ============================================================================ */

PYBS_API void *pybs_boolean_op(const void *a_in, const void *b_in, uint64_t py_op,
                               int32_t *cert_ok_out, char *err_buf, size_t err_sz) {
    if (cert_ok_out) *cert_ok_out = 0;
    s_set_err(err_buf, err_sz, "");
    if (!a_in || !b_in) { s_set_err(err_buf, err_sz, "null shell operand"); return NULL; }
    /* Map pybrep_query op codes (1=UNION, 2=INTER, 3=DIFF) -> Bsp3D/PBT (0=UNION, 1=INTER, 2=DIFF) */
    uint64_t op;
    if (py_op == 1ULL) op = BREP_BSP3D_OP_UNION;
    else if (py_op == 2ULL) op = BREP_BSP3D_OP_INTER;
    else if (py_op == 3ULL) op = BREP_BSP3D_OP_DIFF;
    else { s_set_err(err_buf, err_sz, "invalid boolean op code"); return NULL; }

    const PybsShell *sa = (const PybsShell *)a_in;
    const PybsShell *sb = (const PybsShell *)b_in;
    if (sa->kind != PYBS_KIND_POLY || sb->kind != PYBS_KIND_POLY) {
        s_set_err(err_buf, err_sz,
                  "STRICT_VERIFIED_ONLY: general curved-to-poly arbitrary Boolean requires analytic preset");
        return NULL;
    }

    int64_t sda = s_poly_w1_sd(&sa->u.poly), sdb = s_poly_w1_sd(&sb->u.poly);
    if (!sda || !sdb) { s_set_err(err_buf, err_sz, "operand coordinate scale exceeds exact bound"); return NULL; }
    uint64_t sd = s_lcm_capped((uint64_t)sda, (uint64_t)sdb, VKPOLY_COORD_BOUND);
    if (!sd) { s_set_err(err_buf, err_sz, "combined scale_den exceeds 2^18 bound"); return NULL; }

    PybsPolyShell na = {0}, nb = {0};
    if (!s_rescale_poly_to_w1(&sa->u.poly, (int64_t)sd, &na) ||
        !s_rescale_poly_to_w1(&sb->u.poly, (int64_t)sd, &nb)) {
        s_poly_free_arrays(&na); s_poly_free_arrays(&nb);
        s_set_err(err_buf, err_sz, "rescaling operands to common exact grid failed");
        return NULL;
    }

    BrepBsp3DNode *nodesA = NULL, *nodesB = NULL;
    uint64_t cntA = 0ULL, cntB = 0ULL;
    if (!s_poly_to_bsp(&na, &nodesA, &cntA) || !s_poly_to_bsp(&nb, &nodesB, &cntB)) {
        free(nodesA); free(nodesB); s_poly_free_arrays(&na); s_poly_free_arrays(&nb);
        s_set_err(err_buf, err_sz, "vk_shell_to_bsp failed");
        return NULL;
    }

    uint64_t *limbs = (uint64_t *)calloc(262144u, sizeof(uint64_t));
    BrepPbtHomPt *verts = (BrepPbtHomPt *)calloc(8192u, sizeof(BrepPbtHomPt));
    BrepPbtNum *ebuf = (BrepPbtNum *)calloc(256u, sizeof(BrepPbtNum));
    BrepPbtWorkItem *witems = (BrepPbtWorkItem *)calloc(1024u, sizeof(BrepPbtWorkItem));
    BrepPbtPoly *out_polys = (BrepPbtPoly *)calloc(1024u, sizeof(BrepPbtPoly));
    BrepPbtHomPlane *all_pl = (BrepPbtHomPlane *)calloc(512u, sizeof(BrepPbtHomPlane));
    BrepPbtBspNode *pbtA = (BrepPbtBspNode *)calloc((size_t)cntA + 4u, sizeof(BrepPbtBspNode));
    BrepPbtBspNode *pbtB = (BrepPbtBspNode *)calloc((size_t)cntB + 4u, sizeof(BrepPbtBspNode));
    uint64_t fA_cap = na.hdr.n_faces * 8ULL + 64ULL;
    uint64_t fB_cap = nb.hdr.n_faces * 8ULL + 64ULL;
    BrepPbtPoly *fA = (BrepPbtPoly *)calloc((size_t)fA_cap, sizeof(BrepPbtPoly));
    BrepPbtPoly *fB = (BrepPbtPoly *)calloc((size_t)fB_cap, sizeof(BrepPbtPoly));
    uint64_t *fv = (uint64_t *)calloc(1024u, sizeof(uint64_t));
    uint64_t *aux = (uint64_t *)calloc(1024u, sizeof(uint64_t));
    PybsShell *res = NULL;

    if (limbs && verts && ebuf && witems && out_polys && all_pl && pbtA && pbtB && fA && fB && fv && aux) {
        BrepPbtNum tmp[8];
        BrepPbtPoly ptmp[3];
        memset(tmp, 0, sizeof(tmp)); memset(ptmp, 0, sizeof(ptmp));
        BrepPbtArena arena = { limbs, 0ULL, 262144ULL, tmp };
        BrepPbtCtx ctx = { &arena, verts, 0ULL, 8192ULL, ebuf, 256ULL, ptmp, 0ULL };
        uint64_t npl = 0ULL, nfA = 0ULL, nfB = 0ULL;
        int ok = s_promote_shell_pbt(&na, nodesA, cntA, 0ULL, &ctx, all_pl, &npl, 512ULL, pbtA, fA, fA_cap, &nfA) &&
                 s_promote_shell_pbt(&nb, nodesB, cntB, 1ULL, &ctx, all_pl, &npl, 512ULL, pbtB, fB, fB_cap, &nfB);
        if (ok) {
            s_bump(PYBS_FAM_POLY_BOOL_TOTAL); s_bump(PYBS_FAM_POLY_BOOL_TOTAL);
            ok = (leanqbe_brep_pbt_check_bsp_wf(pbtA, cntA, all_pl, npl) == BREP_OK) &&
                 (leanqbe_brep_pbt_check_bsp_wf(pbtB, cntB, all_pl, npl) == BREP_OK);
        }
        BrepPbtBspView vA = { pbtA, cntA, all_pl, npl, witems, 1024ULL };
        BrepPbtBspView vB = { pbtB, cntB, all_pl, npl, witems, 1024ULL };
        BrepPbtPolyBuf obuf = { out_polys, 1024ULL, 0ULL, 0ULL };
        for (uint64_t f = 0; ok && f < nfA; f++) {
            s_bump(PYBS_FAM_POLY_BOOL_TOTAL);
            if (leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &vB, &fA[f], op, &obuf) != BREP_OK) ok = 0;
        }
        for (uint64_t f = 0; ok && f < nfB; f++) {
            s_bump(PYBS_FAM_POLY_BOOL_TOTAL);
            if (leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &vA, &fB[f], op, &obuf) != BREP_OK) ok = 0;
        }
        if (ok && obuf.count > 0ULL) {
            VkPolyMatWork mw;
            memset(&mw, 0, sizeof(mw));
            mw.face_verts = fv; mw.face_verts_cap = 1024ULL;
            mw.aux_buf = aux;   mw.aux_cap = 1024ULL;
            VkPolyPbtIn pin = { arena.limbs, arena.len, ctx.verts, ctx.v_len, all_pl, npl, obuf.polys, obuf.count };
            res = (PybsShell *)calloc(1u, sizeof(PybsShell));
            if (res) {
                res->kind = PYBS_KIND_POLY;
                if (s_poly_alloc(&res->u.poly, 1024ULL, 512ULL, 512ULL, 512ULL, 4096ULL)) {
                    VkPolyShellBufs sb_out = s_poly_bufs(&res->u.poly);
                    s_bump(PYBS_FAM_VKERNEL_POLY);
                    if (leanqbe_brep_vk_pbt_polys_to_shell(&pin, &mw, &sb_out, &res->u.poly.hdr) == BREP_OK) {
                        res->u.poly.hdr.scale_den = (int64_t)sd;
                        PybsPolyShell *rp = &res->u.poly;
                        BrepPbtCellHe *ches = (BrepPbtCellHe *)calloc((size_t)rp->hdr.n_hes + 1u, sizeof(BrepPbtCellHe));
                        uint64_t *fsh = (uint64_t *)calloc((size_t)rp->hdr.n_faces + 1u, sizeof(uint64_t));
                        uint64_t *qq  = (uint64_t *)calloc((size_t)rp->hdr.n_faces + 8u, sizeof(uint64_t));
                        uint64_t nsh = 1ULL;
                        if (ches && fsh && qq) {
                            for (uint64_t h = 0; h < rp->hdr.n_hes; h++) {
                                ches[h] = (BrepPbtCellHe){
                                    rp->loops[rp->hes[h].loop_id].face_id,
                                    rp->hes[h].v0, rp->hes[h].v1, rp->hes[h].twin,
                                    rp->hes[h].next, rp->hes[h].prev, 0ULL, 0ULL
                                };
                            }
                            s_bump(PYBS_FAM_POLY_BOOL_TOTAL);
                            if (leanqbe_brep_pbt_extract_cellular_shells(
                                    ches, rp->hdr.n_hes, rp->hdr.n_faces, fsh, qq, &nsh) == BREP_OK && nsh >= 1ULL) {
                                rp->hdr.n_shells = nsh;
                                rp->hdr.flags = (nsh > 1ULL) ? 1ULL : 0ULL;
                                if (nsh > 1ULL) {
                                    for (uint64_t fi = 0; fi < rp->hdr.n_faces; fi++)
                                        rp->surfs[rp->faces[fi].surf_id].tag0 = fsh[fi];
                                }
                            }
                        }
                        free(ches); free(fsh); free(qq);
                        if (s_poly_check_wf(&res->u.poly)) {
                            if (cert_ok_out) *cert_ok_out = 1;
                        } else {
                            pybs_shell_free(res); res = NULL;
                            s_set_err(err_buf, err_sz, "Boolean output failed vk_check_shell_wf");
                        }
                    } else {
                        pybs_shell_free(res); res = NULL;
                        s_set_err(err_buf, err_sz, "vk_pbt_polys_to_shell rejected result");
                    }
                } else {
                    free(res); res = NULL;
                }
            }
        } else if (!res) {
            s_set_err(err_buf, err_sz, ok ? "Boolean result is empty (zero volume)" : "PolyBoolTotal filter failed");
        }
    } else {
        s_set_err(err_buf, err_sz, "out of memory in strict polyhedral Boolean");
    }

    free(limbs); free(verts); free(ebuf); free(witems); free(out_polys); free(all_pl);
    free(pbtA); free(pbtB); free(fA); free(fB); free(fv); free(aux);
    free(nodesA); free(nodesB); s_poly_free_arrays(&na); s_poly_free_arrays(&nb);
    return res;
}

/* ============================================================================
 * 7. Curved Analytic Solids, Presets, SSI, Escalation & Pinches (V3/V4a/T2)
 * ============================================================================ */

static int s_verify_analytic_shell(const PybsAnalyticShell *a) {
    BrepVkabShellHdr hdr;
    BrepVkabShellBufs bufs;
    s_a_make_hdr_bufs(a, &hdr, &bufs);
    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
    return leanqbe_brep_vkab_check_shell_watertight(&hdr, &bufs) == BREP_VKAB_OK;
}

PYBS_API void *pybs_make_sphere_analytic(int64_t cx, int64_t cy, int64_t cz, int64_t r) {
    static const double kPi = 3.14159265358979323846;
    if (r < 1LL || r > 4000LL || s_uabs64(cx) > 4000ULL || s_uabs64(cy) > 4000ULL || s_uabs64(cz) > 4000ULL)
        return NULL;
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_ANALYTIC;
    PybsAnalyticShell *a = &sh->u.analytic;
    a->coord_scale = 1000000ULL;
    s_a_begin_solid(a);
    s_a_append_sphere(a, cx, cy, cz, r, 0u);
    s_a_finish_twins(a);
    a->csg_surfs[0] = a->surfs[0]; a->csg_n_surfs = 1ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0,0,0,0 };
    a->csg_n_nodes = 1ULL;
    a->exact_vol = (4.0 / 3.0) * kPi * (double)r * (double)r * (double)r;
    a->bbox[0] = (double)(cx - r); a->bbox[1] = (double)(cy - r); a->bbox[2] = (double)(cz - r);
    a->bbox[3] = (double)(cx + r); a->bbox[4] = (double)(cy + r); a->bbox[5] = (double)(cz + r);
    a->euler_chi = 2; a->genus = 0;
    if (!s_verify_analytic_shell(a)) { free(sh); return NULL; }
    return sh;
}

PYBS_API void *pybs_make_cyl_z_analytic(int64_t cx, int64_t cy, int64_t z0, int64_t z1, int64_t r) {
    static const double kPi = 3.14159265358979323846;
    if (r < 1LL || z0 >= z1 || r > 4000LL || s_uabs64(cx) > 4000ULL ||
        s_uabs64(cy) > 4000ULL || s_uabs64(z0) > 4000ULL || s_uabs64(z1) > 4000ULL) return NULL;
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_ANALYTIC;
    PybsAnalyticShell *a = &sh->u.analytic;
    a->coord_scale = 1000000ULL;
    s_a_begin_solid(a);
    s_a_append_cyl_z(a, cx, cy, z0, z1, r);
    s_a_finish_twins(a);
    a->csg_surfs[0] = a->surfs[2]; a->csg_n_surfs = 1ULL;
    a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, 0LL, z1 - z0, 0ULL, 0ULL };
    a->csg_n_nodes = 1ULL;
    a->exact_vol = kPi * (double)r * (double)r * (double)(z1 - z0);
    a->bbox[0] = (double)(cx - r); a->bbox[1] = (double)(cy - r); a->bbox[2] = (double)z0;
    a->bbox[3] = (double)(cx + r); a->bbox[4] = (double)(cy + r); a->bbox[5] = (double)z1;
    a->euler_chi = 2; a->genus = 0;
    if (!s_verify_analytic_shell(a)) { free(sh); return NULL; }
    return sh;
}

PYBS_API void *pybs_make_analytic_preset(uint32_t preset_id, int64_t p0, int64_t p1, int64_t p2,
                                         char *err_buf, size_t err_sz) {
    static const double kPi = 3.14159265358979323846;
    s_set_err(err_buf, err_sz, "");
    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_ANALYTIC;
    PybsAnalyticShell *a = &sh->u.analytic;
    int ok = 0;
    if (preset_id == 1u) {
        int64_t R = (p0 > 0LL) ? p0 : 16LL;
        ok = s_a_build_steinmetz(a, R);
    } else if (preset_id == 2u) {
        int64_t H = (p0 > 0LL) ? p0 : 10LL;
        int64_t r = (p1 > 0LL) ? p1 : 5LL;
        if (r >= H || H > 4000LL) { s_set_err(err_buf, err_sz, "cavity radius must be < box half-extent"); free(sh); return NULL; }
        a->coord_scale = 1000000ULL; a->preset_tag = 2u; a->p0 = H; a->p1 = r;
        s_a_begin_solid(a);
        s_a_append_box(a, -H, -H, -H, H, H, H, 0u);
        s_a_append_sphere(a, 0, 0, 0, r, 1u);
        s_a_finish_twins(a);
        /* Build 13-node CSG DAG (Box - Sphere) */
        for (int i = 0; i < 7; i++) a->csg_surfs[i] = a->surfs[i];
        a->csg_n_surfs = 7ULL;
        for (int i = 0; i < 6; i++) a->csg_nodes[i] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, (uint64_t)i, 0,0,0,0,0,0 };
        a->csg_nodes[6]  = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 0, 1, 0,0,0,0,0 };
        a->csg_nodes[7]  = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 6, 2, 0,0,0,0,0 };
        a->csg_nodes[8]  = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 7, 3, 0,0,0,0,0 };
        a->csg_nodes[9]  = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 8, 4, 0,0,0,0,0 };
        a->csg_nodes[10] = (BrepVkabCsgNode){ BREP_VKAB_CSG_INTER, 9, 5, 0,0,0,0,0 };
        a->csg_nodes[11] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF,  6, 0, 0,0,0,0,0 };
        a->csg_nodes[12] = (BrepVkabCsgNode){ BREP_VKAB_CSG_DIFF, 10, 11, 0,0,0,0,0 };
        a->csg_n_nodes = 13ULL;
        double side = 2.0 * (double)H;
        a->exact_vol = side*side*side - (4.0/3.0)*kPi*(double)r*(double)r*(double)r;
        a->bbox[0] = -(double)H; a->bbox[1] = -(double)H; a->bbox[2] = -(double)H;
        a->bbox[3] =  (double)H; a->bbox[4] =  (double)H; a->bbox[5] =  (double)H;
        a->euler_chi = 4; a->genus = 0;
        ok = 1;
    } else if (preset_id == 3u) {
        int64_t R = (p0 > 0LL) ? p0 : 10LL;
        int64_t r = (p1 > 0LL) ? p1 : 5LL;
        if (r >= R || R > 4000LL) { s_set_err(err_buf, err_sz, "inner radius must be < outer radius"); free(sh); return NULL; }
        a->coord_scale = 1000000ULL; a->preset_tag = 3u; a->p0 = R; a->p1 = r;
        s_a_begin_solid(a);
        s_a_append_sphere(a, 0, 0, 0, R, 0u);
        s_a_append_sphere(a, 0, 0, 0, r, 1u);
        s_a_finish_twins(a);
        a->csg_surfs[0] = a->surfs[0]; a->csg_surfs[1] = a->surfs[1]; a->csg_n_surfs = 2ULL;
        a->csg_nodes[0] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 0,0,0,0,0,0,0 };
        a->csg_nodes[1] = (BrepVkabCsgNode){ BREP_VKAB_CSG_LEAF, 1,0,0,0,0,0,0 };
        a->csg_nodes[2] = (BrepVkabCsgNode){ BREP_VKAB_CSG_DIFF, 0,1,0,0,0,0,0 };
        a->csg_n_nodes = 3ULL;
        a->exact_vol = (4.0/3.0)*kPi*((double)R*(double)R*(double)R - (double)r*(double)r*(double)r);
        a->bbox[0] = -(double)R; a->bbox[1] = -(double)R; a->bbox[2] = -(double)R;
        a->bbox[3] =  (double)R; a->bbox[4] =  (double)R; a->bbox[5] =  (double)R;
        a->euler_chi = 4; a->genus = 0;
        ok = 1;
    } else if (preset_id == 4u) {
        ok = s_a_build_torus_sphere_diff(a);
    } else if (preset_id == 5u) {
        ok = s_a_build_cone_cyl_inter(a, p0 > 0LL ? p0 : 6LL, p1 > 0LL ? p1 : 4LL, p2 > 0LL ? p2 : 9LL);
    } else if (preset_id == 6u) {
        ok = s_a_build_oblique_ellipse(a);
    } else {
        s_set_err(err_buf, err_sz, "unknown analytic preset id (supported: 1..6)");
    }
    if (!ok || !s_verify_analytic_shell(a)) {
        if (!err_buf || !err_buf[0]) s_set_err(err_buf, err_sz, "analytic preset failed watertight check");
        free(sh); return NULL;
    }
    return sh;
}

PYBS_API int32_t pybs_vkssi_project_cyl_pair(int64_t r1, int64_t r2,
                                             uint64_t *deg_u_out, uint64_t *deg_v_out,
                                             uint64_t *flags_out) {
    if (r1 < 1LL || r2 < 1LL || r1 > 4096LL || r2 > 4096LL) return 0;
    uint64_t *limbs = (uint64_t *)calloc(65536u, sizeof(uint64_t));
    BrepVkAlgNum *snums = (BrepVkAlgNum *)calloc(4096u, sizeof(BrepVkAlgNum));
    BrepVkAlgNum *outc  = (BrepVkAlgNum *)calloc(256u, sizeof(BrepVkAlgNum));
    if (!limbs || !snums || !outc) { free(limbs); free(snums); free(outc); return 0; }
    BrepVkAlgNum tmp[64]; BrepVkAlgPoly2 spolys[32];
    memset(tmp, 0, sizeof(tmp)); memset(spolys, 0, sizeof(spolys));
    BrepVkAlgArena arena = { limbs, 0ULL, 65536ULL, tmp };
    BrepVkSsiSurf sa = { 0u, 1u, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, r1, 0 };
    BrepVkSsiSurf sb = { 1u, 1u, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, r2, 0 };
    BrepVkAlgPoly2 poly = { outc, 0ULL, 0ULL, 13ULL };
    BrepVkSsiProjResult info; memset(&info, 0, sizeof(info));
    BrepVkSsiProjScratch scr = { snums, 4096ULL, spolys, 32ULL };
    s_bump(PYBS_FAM_VKERNEL_CURVED_SSI);
    uint64_t rc = leanqbe_brep_vkssi_project_pair_to_chart(&arena, &sa, &sb, &poly, &info, &scr);
    free(limbs); free(snums); free(outc);
    if (rc != BREP_OK) return 0;
    if (deg_u_out) *deg_u_out = info.deg_u;
    if (deg_v_out) *deg_v_out = info.deg_v;
    if (flags_out) *flags_out = info.flags;
    return 1;
}

PYBS_API int32_t pybs_vkab_check_pinch_and_escalation(uint32_t k_sheets,
                                                      uint64_t *esc_mask_out,
                                                      uint64_t *n_twins_out) {
    if (k_sheets != 2u && k_sheets != 3u) return 0;
    BrepQcsgSurf qsp = {
        0ULL, BREP_QCSG_SURF_SPHERE, 0ULL, 0ULL, 0,0,0, 0,0,0, 10, 0, 0, 0, 1ULL, BREP_QCSG_SURF_ACTIVE
    };
    s_bump(PYBS_FAM_QUADRIC_CSG_PROD); s_bump(PYBS_FAM_QUADRIC_CSG_PROD);
    if (leanqbe_brep_qcsg_check_surf(&qsp) != BREP_VKAB_OK ||
        leanqbe_brep_qcsg_eval_surf_sign(&qsp, 0, 0, 0) != -1LL) return 0;

    BrepVkabSsiBranchIn br_tan = { 0ULL, 2ULL, BREP_VKAB_BR_ACTIVE | BREP_VKAB_BR_TANGENT, 2ULL * k_sheets };
    uint64_t mask = 0ULL;
    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
    if (leanqbe_brep_vkab_detect_escalation(&br_tan, 1ULL, NULL, 0ULL, &mask) != BREP_VKAB_OK) return 0;

    BrepAtotalCadCell3 cells[2];
    memset(cells, 0, sizeof(cells));
    cells[0].cell_id = 0u; cells[0].keep_3d = 0u;
    cells[1].cell_id = 1u; cells[1].keep_3d = 1u;

    BrepAtotalJetSector secs[6];
    memset(secs, 0, sizeof(secs));
    static const int64_t tx6[6] = { 1, 1, 0,-1,-1, 0 };
    static const int64_t ty6[6] = { 0, 1, 1, 0,-1,-1 };
    uint32_t nsec = 2u * k_sheets;
    for (uint32_t i = 0u; i < nsec; i++) {
        secs[i].tx = tx6[i]; secs[i].ty = ty6[i]; secs[i].jet_ord = 2u;
        secs[i].surf_id = i; secs[i].face_id = i; secs[i].flags = 1u;
        secs[i].cell_below = (i & 1u); secs[i].cell_above = 1u - (i & 1u);
    }
    s_bump(PYBS_FAM_ANALYTIC_TOTAL);
    (void)leanqbe_brep_atotal_jet_lt(&secs[0], &secs[1]);

    BrepAtotalBranch br = { 0u, 0u, nsec, 0u, 0u, 1u, 0ULL };
    BrepAtotalPinchTwin twins[6];
    BrepVkabPinchOut po = { twins, 6ULL, 0ULL, nsec };
    s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
    if (leanqbe_brep_vkab_decompose_branch_pinches(cells, 2ULL, &br, 1ULL, secs, &po) != BREP_VKAB_OK)
        return 0;
    if (esc_mask_out) *esc_mask_out = mask;
    if (n_twins_out) *n_twins_out = po.n_twins;
    return 1;
}

/* ============================================================================
 * 8. Exact Rolling-Ball Fillets & Rounding (VKernelFillet)
 * ============================================================================ */

static double s_fillet_exact_vol(const PybsFilletShell *f) {
    static const double kPi = 3.14159265358979323846;
    double inv = 1.0 / (double)f->scale_den;
    double Lx = (double)(f->box.x1 - f->box.x0) * inv;
    double Ly = (double)(f->box.y1 - f->box.y0) * inv;
    double Lz = (double)(f->box.z1 - f->box.z0) * inv;
    double R  = (double)f->box.r * inv;
    if (f->box.mode == BREP_VKFILLET_MODE_ROUNDED) {
        return Lx*Ly*Lz + 2.0*R*(Lx*Ly + Ly*Lz + Lz*Lx) + kPi*R*R*(Lx + Ly + Lz) + (4.0/3.0)*kPi*R*R*R;
    }
    if (f->box.mode == BREP_VKFILLET_MODE_FILLET1) {
        return Lx*Ly*Lz - (1.0 - kPi / 4.0) * R * R * Ly;
    }
    if (f->box.mode == BREP_VKFILLET_MODE_FILLET4TOP) {
        return (Lz - R) * (Lx*Ly - (4.0 - kPi)*R*R) + R*(Lx - 2.0*R)*(Ly - 2.0*R)
             + (kPi / 2.0)*R*R*(Lx + Ly - 4.0*R) + (2.0/3.0)*kPi*R*R*R;
    }
    return 0.0;
}

PYBS_API void *pybs_make_filleted_box(int64_t x0, int64_t y0, int64_t z0,
                                      int64_t x1, int64_t y1, int64_t z1,
                                      int64_t r, uint64_t mode, int64_t scale_den) {
    if (scale_den < 1LL) return NULL;
    BrepVkFilletBox bx = { x0, x1, y0, y1, z0, z1, r, mode };
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    if (leanqbe_brep_vkfillet_check_box(&bx) != BREP_VKFILLET_OK) return NULL;

    PybsShell *sh = (PybsShell *)calloc(1u, sizeof(PybsShell));
    if (!sh) return NULL;
    sh->kind = PYBS_KIND_FILLET;
    PybsFilletShell *f = &sh->u.fillet;
    f->box = bx;
    f->scale_den = scale_den;
    BrepVkFilletShellBufs fb = { f->verts, 64ULL, f->surfs, 64ULL, f->faces, 64ULL, f->hes, 128ULL };
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    uint64_t rc = (mode == BREP_VKFILLET_MODE_ROUNDED)
        ? leanqbe_brep_vkfillet_produce_rounded_box(&bx, &fb, &f->cnt)
        : leanqbe_brep_vkfillet_produce_filleted_box(&bx, &fb, &f->cnt);
    if (rc != BREP_VKFILLET_OK) { free(sh); return NULL; }
    s_bump(PYBS_FAM_VKERNEL_FILLET);
    if (leanqbe_brep_vkfillet_check_shell_watertight(&fb, &f->cnt) != BREP_VKFILLET_OK) {
        free(sh); return NULL;
    }
    if (mode == BREP_VKFILLET_MODE_ROUNDED) {
        for (uint64_t i = 0; i < f->cnt.n_verts; i++) {
            s_bump(PYBS_FAM_VKERNEL_FILLET);
            if (leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&bx, f->verts[i].x, f->verts[i].y, f->verts[i].z) != 0LL) {
                free(sh); return NULL;
            }
        }
    }
    return sh;
}

/* ============================================================================
 * 9. Stats, Point-in-Solid, Triangulation, Exact 2D HLR, STEP Export & Verify
 * ============================================================================ */

PYBS_API int32_t pybs_shell_stats(const void *ptr, PybsShellStats *out) {
    if (!ptr || !out) return 0;
    memset(out, 0, sizeof(*out));
    const PybsShell *sh = (const PybsShell *)ptr;
    out->kind = sh->kind;
    if (sh->kind == PYBS_KIND_POLY) {
        const PybsPolyShell *p = &sh->u.poly;
        out->watertight_ok = s_poly_check_wf(p) ? 1u : 0u;
        out->n_verts = (uint32_t)p->hdr.n_verts;
        out->n_edges = (uint32_t)(p->hdr.n_hes / 2ULL);
        out->n_faces = (uint32_t)p->hdr.n_faces;
        out->n_loops = (uint32_t)p->hdr.n_loops;
        out->n_hes   = (uint32_t)p->hdr.n_hes;
        out->n_shells = (uint32_t)(p->hdr.n_shells ? p->hdr.n_shells : 1ULL);
        int32_t chi = (int32_t)out->n_verts - (int32_t)out->n_edges + (int32_t)out->n_faces;
        out->euler_chi = chi;
        out->genus = (out->n_shells == 1u) ? ((2 - chi) / 2) : 0;
        out->scale_den = p->hdr.scale_den;
        out->exact_vol = s_poly_signed_vol(p);
        for (uint64_t i = 0; i < p->hdr.n_verts; i++) {
            double den = (double)p->verts[i].w * (double)p->hdr.scale_den;
            double x = (double)p->verts[i].x / den, y = (double)p->verts[i].y / den, z = (double)p->verts[i].z / den;
            if (i == 0ULL) {
                out->bbox[0] = out->bbox[3] = x; out->bbox[1] = out->bbox[4] = y; out->bbox[2] = out->bbox[5] = z;
            } else {
                if (x < out->bbox[0]) out->bbox[0] = x;
                if (y < out->bbox[1]) out->bbox[1] = y;
                if (z < out->bbox[2]) out->bbox[2] = z;
                if (x > out->bbox[3]) out->bbox[3] = x;
                if (y > out->bbox[4]) out->bbox[4] = y;
                if (z > out->bbox[5]) out->bbox[5] = z;
            }
        }
        return 1;
    }
    if (sh->kind == PYBS_KIND_FILLET) {
        const PybsFilletShell *f = &sh->u.fillet;
        double inv = 1.0 / (double)f->scale_den;
        double pad = (f->box.mode == BREP_VKFILLET_MODE_ROUNDED) ? ((double)f->box.r * inv) : 0.0;
        out->watertight_ok = 1u;
        out->n_verts = (uint32_t)f->cnt.n_verts;
        out->n_edges = (uint32_t)f->cnt.n_edges;
        out->n_faces = (uint32_t)f->cnt.n_faces;
        out->n_loops = (uint32_t)f->cnt.n_faces;
        out->n_hes   = (uint32_t)f->cnt.n_hes;
        out->n_shells = 1u;
        out->euler_chi = (int32_t)f->cnt.euler;
        out->genus = 0;
        out->scale_den = f->scale_den;
        out->exact_vol = s_fillet_exact_vol(f);
        out->bbox[0] = (double)f->box.x0 * inv - pad; out->bbox[1] = (double)f->box.y0 * inv - pad;
        out->bbox[2] = (double)f->box.z0 * inv - pad; out->bbox[3] = (double)f->box.x1 * inv + pad;
        out->bbox[4] = (double)f->box.y1 * inv + pad; out->bbox[5] = (double)f->box.z1 * inv + pad;
        return 1;
    }
    if (sh->kind == PYBS_KIND_ANALYTIC) {
        const PybsAnalyticShell *a = &sh->u.analytic;
        out->watertight_ok = s_verify_analytic_shell(a) ? 1u : 0u;
        out->n_verts = a->n_verts; out->n_edges = a->n_edges; out->n_faces = a->n_faces;
        out->n_loops = a->n_loops; out->n_hes = a->n_hes; out->n_shells = a->n_shells;
        out->euler_chi = a->euler_chi; out->genus = a->genus;
        out->scale_den = (int64_t)a->coord_scale;
        out->exact_vol = a->exact_vol;
        memcpy(out->bbox, a->bbox, sizeof(out->bbox));
        return 1;
    }
    return 0;
}

PYBS_API int32_t pybs_point_in_solid_rat(const void *ptr,
                                         int64_t xn, int64_t xd,
                                         int64_t yn, int64_t yd,
                                         int64_t zn, int64_t zd) {
    if (!ptr || xd <= 0LL || yd <= 0LL || zd <= 0LL) return -1;
    const PybsShell *sh = (const PybsShell *)ptr;
    if (sh->kind == PYBS_KIND_POLY) {
        int64_t sd0 = s_poly_w1_sd(&sh->u.poly);
        if (!sd0) return -1;
        uint64_t sd = s_lcm_capped((uint64_t)sd0, (uint64_t)xd, VKPOLY_COORD_BOUND);
        sd = s_lcm_capped(sd, (uint64_t)yd, VKPOLY_COORD_BOUND);
        sd = s_lcm_capped(sd, (uint64_t)zd, VKPOLY_COORD_BOUND);
        if (!sd) return -1;
        int64_t px, py, pz;
        if (!s_scale_rat_i64(xn, xd, (int64_t)sd, &px) ||
            !s_scale_rat_i64(yn, yd, (int64_t)sd, &py) ||
            !s_scale_rat_i64(zn, zd, (int64_t)sd, &pz)) return -1;
        PybsPolyShell norm = {0};
        if (!s_rescale_poly_to_w1(&sh->u.poly, (int64_t)sd, &norm)) return -1;
        BrepBsp3DNode *nodes = NULL; uint64_t n_nodes = 0ULL;
        int ok = s_poly_to_bsp(&norm, &nodes, &n_nodes);
        s_poly_free_arrays(&norm);
        if (!ok) return -1;
        s_bump(PYBS_FAM_BSP3D);
        uint64_t cls = leanqbe_brep_bsp3d_point_in_tree(nodes, n_nodes, px, py, pz);
        free(nodes);
        if (cls == BREP_BSP3D_IN) return 1;
        if (cls == BREP_BSP3D_OUT) return 0;
        if (cls == BREP_BSP3D_ON_BNDRY) return 2;
        return -1;
    }
    if (sh->kind == PYBS_KIND_FILLET) {
        const PybsFilletShell *f = &sh->u.fillet;
        int64_t px, py, pz;
        if (!s_scale_rat_i64(xn, xd, f->scale_den, &px) ||
            !s_scale_rat_i64(yn, yd, f->scale_den, &py) ||
            !s_scale_rat_i64(zn, zd, f->scale_den, &pz)) return -1;
        s_bump(PYBS_FAM_VKERNEL_FILLET);
        int64_t sgn = leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&f->box, px, py, pz);
        if (sgn == -1LL) return 1;
        if (sgn == 0LL) return 2;
        if (sgn == 1LL) return 0;
        return -1;
    }
    if (sh->kind == PYBS_KIND_ANALYTIC) {
        const PybsAnalyticShell *a = &sh->u.analytic;
        if (a->csg_n_nodes == 0ULL || (xn % xd) != 0 || (yn % yd) != 0 || (zn % zd) != 0) return -1;
        BrepVkabSolidDesc sdesc = { a->csg_surfs, a->csg_n_surfs, a->csg_nodes, a->csg_n_nodes };
        BrepVkabPt3 pt = { xn / xd, yn / yd, zn / zd, 0ULL };
        int64_t scr[32];
        uint64_t cls = 99ULL;
        s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
        if (leanqbe_brep_vkab_classify_point_csg(&sdesc, &pt, scr, 32ULL, &cls) != BREP_VKAB_OK) return -1;
        return (int32_t)cls;
    }
    return -1;
}

static uint64_t s_dom_proj(int64_t pa, int64_t pb, int64_t pc) {
    uint64_t aa = s_uabs64(pa), ab = s_uabs64(pb), ac = s_uabs64(pc);
    if (ac >= aa && ac >= ab) return (pc > 0) ? 0ULL : 1ULL;
    if (ab >= aa && ab > ac)  return (pb > 0) ? 2ULL : 3ULL;
    return (pa > 0) ? 4ULL : 5ULL;
}

static void s_proj_uv(const VkPolyVert *v, uint64_t proj, int64_t *u, int64_t *vv) {
    int64_t c[3] = { v->x, v->y, v->z };
    static const int ku[6] = { 0, 1, 2, 0, 1, 2 };
    static const int kv[6] = { 1, 0, 0, 2, 2, 1 };
    *u = c[ku[proj % 6ULL]];
    *vv = c[kv[proj % 6ULL]];
}

PYBS_API int32_t pybs_export_mesh(const void *ptr, uint32_t segs_per_quad, PybsMeshBuf *out) {
    (void)segs_per_quad;
    if (!ptr || !out) return 0;
    memset(out, 0, sizeof(*out));
    const PybsShell *sh = (const PybsShell *)ptr;
    PybsTriAcc acc = { NULL, NULL, NULL, 0u, 0u, 0 };

    if (sh->kind == PYBS_KIND_POLY) {
        const PybsPolyShell *p = &sh->u.poly;
        if (!s_poly_check_wf(p)) return 0;
        for (uint64_t f = 0; f < p->hdr.n_faces; f++) {
            const VkPolyFace *fc = &p->faces[f];
            const VkPolySurf *sf = &p->surfs[fc->surf_id];
            int64_t pa = sf->p0, pb = sf->p1, pc = sf->p2;
            if (sf->orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
            uint64_t proj = s_dom_proj(pa, pb, pc);
            uint64_t tot_pts = 0ULL;
            for (uint64_t li = 0; li < fc->n_loops; li++) tot_pts += p->loops[fc->first_loop + li].n_hes;
            VkPolyPt2   *pts  = (VkPolyPt2 *)calloc((size_t)tot_pts + 4u, sizeof(VkPolyPt2));
            uint64_t    *vids = (uint64_t *)calloc((size_t)tot_pts + 4u, sizeof(uint64_t));
            VkPolyLoop2 *lps  = (VkPolyLoop2 *)calloc((size_t)fc->n_loops + 2u, sizeof(VkPolyLoop2));
            uint64_t rcap = tot_pts + 2ULL * fc->n_loops + 32ULL;
            uint64_t *ring = (uint64_t *)calloc((size_t)rcap, sizeof(uint64_t));
            uint64_t *ho   = (uint64_t *)calloc((size_t)fc->n_loops + 8u, sizeof(uint64_t));
            uint64_t *hr   = (uint64_t *)calloc((size_t)fc->n_loops + 8u, sizeof(uint64_t));
            VkPolyTri2 *tris = (VkPolyTri2 *)calloc((size_t)rcap + 16u, sizeof(VkPolyTri2));
            if (pts && vids && lps && ring && ho && hr && tris) {
                uint64_t idx = 0ULL;
                for (uint64_t li = 0; li < fc->n_loops; li++) {
                    const VkPolyLoop *lp = &p->loops[fc->first_loop + li];
                    lps[li] = (VkPolyLoop2){ idx, lp->n_hes };
                    uint64_t cur = lp->first_he;
                    for (uint64_t hk = 0; hk < lp->n_hes; hk++, cur = p->hes[cur].next) {
                        uint64_t vid = p->hes[cur].v0;
                        vids[idx] = vid;
                        s_proj_uv(&p->verts[vid], proj, &pts[idx].u, &pts[idx].v);
                        idx++;
                    }
                }
                VkPolyEarOut eo = { ring, rcap, ho, hr, fc->n_loops + 8ULL, tris, rcap + 16ULL, 0ULL, 0LL, 0ULL };
                s_bump(PYBS_FAM_VKERNEL_POLY);
                if (leanqbe_brep_vk_bridge_and_earclip_face(pts, idx, lps, fc->n_loops, &eo) == BREP_OK) {
                    for (uint64_t t = 0; t < eo.n_tris; t++) {
                        uint64_t vs[3] = { vids[tris[t].i0], vids[tris[t].i1], vids[tris[t].i2] };
                        double tp[3][3];
                        for (int c = 0; c < 3; c++) {
                            const VkPolyVert *v = &p->verts[vs[c]];
                            double den = (double)v->w * (double)p->hdr.scale_den;
                            tp[c][0] = (double)v->x / den;
                            tp[c][1] = (double)v->y / den;
                            tp[c][2] = (double)v->z / den;
                        }
                        s_tri_push(&acc, tp[0], tp[1], tp[2], (uint32_t)f);
                    }
                }
            }
            free(pts); free(vids); free(lps); free(ring); free(ho); free(hr); free(tris);
        }
    } else if (sh->kind == PYBS_KIND_FILLET) {
        const PybsFilletShell *f = &sh->u.fillet;
        double inv = 1.0 / (double)f->scale_den;
        for (uint64_t fi = 0; fi < f->cnt.n_faces; fi++) {
            const BrepVkFilletFace *fc = &f->faces[fi];
            if (fc->n_hes < 3ULL || fc->n_hes > 16ULL) continue;
            double pts[16][3];
            uint64_t cur = fc->first_he;
            for (uint64_t k = 0; k < fc->n_hes; k++, cur = f->hes[cur].next) {
                const BrepVkFilletVert *v = &f->verts[f->hes[cur].v0];
                pts[k][0] = (double)v->x * inv; pts[k][1] = (double)v->y * inv; pts[k][2] = (double)v->z * inv;
            }
            for (uint64_t k = 1ULL; k + 1ULL < fc->n_hes; k++) {
                s_tri_push(&acc, pts[0], pts[k], pts[k + 1ULL], (uint32_t)fi);
            }
        }
    } else if (sh->kind == PYBS_KIND_ANALYTIC) {
        const PybsAnalyticShell *a = &sh->u.analytic;
        if (!s_verify_analytic_shell(a)) return 0;
        s_tri_push_bbox_box(&acc, a->bbox, 0u);
    } else {
        return 0;
    }

    if (acc.oom || acc.len == 0u) {
        free(acc.pos); free(acc.nrm); free(acc.fid);
        return 0;
    }
    out->positions = acc.pos;
    out->normals = acc.nrm;
    out->face_ids = acc.fid;
    out->n_tris = acc.len;
    out->watertight_ok = 1;
    return 1;
}

PYBS_API void pybs_free_mesh(PybsMeshBuf *buf) {
    if (!buf) return;
    free(buf->positions); free(buf->normals); free(buf->face_ids);
    memset(buf, 0, sizeof(*buf));
}

PYBS_API int32_t pybs_run_hlr_shell(const void *ptr, const int64_t cam_i64[13],
                                    uint64_t include_creases, uint64_t include_hidden,
                                    PybsHlrSeg *out_segs, uint64_t cap_segs,
                                    uint64_t *n_segs_out, uint64_t *n_vis_out) {
    if (!ptr || !cam_i64 || !out_segs || !n_segs_out || !n_vis_out || cap_segs == 0ULL) return 0;
    *n_segs_out = 0ULL; *n_vis_out = 0ULL;
    const PybsShell *sh = (const PybsShell *)ptr;
    if (sh->kind != PYBS_KIND_POLY) return 0;
    const PybsPolyShell *p = &sh->u.poly;
    if (!s_poly_check_wf(p)) return 0;

    BrepVkHlrCamera cam;
    memset(&cam, 0, sizeof(cam));
    cam.ox = cam_i64[0]; cam.oy = cam_i64[1]; cam.oz = cam_i64[2];
    cam.ux = cam_i64[3]; cam.uy = cam_i64[4]; cam.uz = cam_i64[5];
    cam.vx = cam_i64[6]; cam.vy = cam_i64[7]; cam.vz = cam_i64[8];
    cam.dx = cam_i64[9]; cam.dy = cam_i64[10]; cam.dz = cam_i64[11];
    cam.s  = cam_i64[12];
    s_bump(PYBS_FAM_VKERNEL_HLR);
    if (leanqbe_brep_vkhlr_check_camera(&cam) != BREP_VKHLR_OK) return 0;

    /* Extract exact integer triangles & undirected poly edges from w==1 shell */
    BrepVkHlrTri3 *tris = (BrepVkHlrTri3 *)calloc((size_t)p->hdr.n_hes + 16u, sizeof(BrepVkHlrTri3));
    BrepVkHlrPolyEdge *pedges = (BrepVkHlrPolyEdge *)calloc((size_t)(p->hdr.n_hes / 2ULL) + 16u, sizeof(BrepVkHlrPolyEdge));
    BrepVkHlrProjTri *ptris = (BrepVkHlrProjTri *)calloc((size_t)p->hdr.n_hes + 16u, sizeof(BrepVkHlrProjTri));
    BrepVkHlrProjEdge *ebuf = (BrepVkHlrProjEdge *)calloc((size_t)p->hdr.n_hes + 16u, sizeof(BrepVkHlrProjEdge));
    BrepVkHlrSplitParam *splits = (BrepVkHlrSplitParam *)calloc(2048u, sizeof(BrepVkHlrSplitParam));
    BrepVkHlrOutSeg *raw_out = (BrepVkHlrOutSeg *)calloc((size_t)cap_segs, sizeof(BrepVkHlrOutSeg));
    int ok = 0;
    if (tris && pedges && ptris && ebuf && splits && raw_out) {
        uint64_t n_tris = 0ULL, n_edges = 0ULL;
        for (uint64_t f = 0; f < p->hdr.n_faces; f++) {
            const VkPolyLoop *lp = &p->loops[p->faces[f].first_loop];
            if (lp->n_hes < 3ULL) continue;
            uint64_t cur = lp->first_he;
            uint64_t v0 = p->hes[cur].v0; cur = p->hes[cur].next;
            for (uint64_t k = 1ULL; k + 1ULL < lp->n_hes; k++, cur = p->hes[cur].next) {
                uint64_t v1 = p->hes[cur].v0, v2 = p->hes[cur].v1;
                tris[n_tris++] = (BrepVkHlrTri3){
                    p->verts[v0].x, p->verts[v0].y, p->verts[v0].z,
                    p->verts[v1].x, p->verts[v1].y, p->verts[v1].z,
                    p->verts[v2].x, p->verts[v2].y, p->verts[v2].z, f, 0ULL, 0ULL
                };
            }
        }
        for (uint64_t h = 0; h < p->hdr.n_hes; h++) {
            uint64_t tw = p->hes[h].twin;
            if (h > tw) continue;
            const VkPolyVert *a = &p->verts[p->hes[h].v0], *b = &p->verts[p->hes[h].v1];
            const VkPolySurf *sl = &p->surfs[p->faces[p->loops[p->hes[h].loop_id].face_id].surf_id];
            const VkPolySurf *sr = &p->surfs[p->faces[p->loops[p->hes[tw].loop_id].face_id].surf_id];
            int64_t lnx = sl->orient < 0 ? -sl->p0 : sl->p0;
            int64_t lny = sl->orient < 0 ? -sl->p1 : sl->p1;
            int64_t lnz = sl->orient < 0 ? -sl->p2 : sl->p2;
            int64_t rnx = sr->orient < 0 ? -sr->p0 : sr->p0;
            int64_t rny = sr->orient < 0 ? -sr->p1 : sr->p1;
            int64_t rnz = sr->orient < 0 ? -sr->p2 : sr->p2;
            pedges[n_edges++] = (BrepVkHlrPolyEdge){
                a->x, a->y, a->z, b->x, b->y, b->z, lnx, lny, lnz, rnx, rny, rnz
            };
        }
        BrepVkHlrSceneIn sc = { tris, n_tris, pedges, n_edges, include_creases, include_hidden, 0ULL, 0ULL };
        BrepVkHlrWorkspace ws;
        memset(&ws, 0, sizeof(ws));
        ws.proj_tris = ptris; ws.cap_tris = p->hdr.n_hes + 16ULL;
        ws.edge_buf.edges = ebuf; ws.edge_buf.cap = p->hdr.n_hes + 16ULL;
        ws.splits = splits; ws.cap_splits = 2048ULL;
        BrepVkHlrOutBuf ob = { raw_out, cap_segs, 0ULL, 0ULL };
        s_bump(PYBS_FAM_VKERNEL_HLR);
        if (leanqbe_brep_vkhlr_run_hlr(&cam, &sc, &ws, &ob) == BREP_VKHLR_OK) {
            double inv_s = 1.0 / ((double)cam.s * (double)p->hdr.scale_den);
            for (uint64_t i = 0; i < ob.n_segs; i++) {
                double t0 = (double)raw_out[i].p0 / (double)raw_out[i].q0;
                double t1 = (double)raw_out[i].p1 / (double)raw_out[i].q1;
                double du = (double)(raw_out[i].u1 - raw_out[i].u0);
                double dv = (double)(raw_out[i].v1 - raw_out[i].v0);
                out_segs[i].u0 = ((double)raw_out[i].u0 + t0 * du) * inv_s;
                out_segs[i].v0 = ((double)raw_out[i].v0 + t0 * dv) * inv_s;
                out_segs[i].u1 = ((double)raw_out[i].u0 + t1 * du) * inv_s;
                out_segs[i].v1 = ((double)raw_out[i].v0 + t1 * dv) * inv_s;
                out_segs[i].visible = (uint32_t)raw_out[i].vis_flag;
                out_segs[i].edge_kind = (uint32_t)raw_out[i].edge_kind;
                out_segs[i].src_edge_id = raw_out[i].src_edge_id;
            }
            *n_segs_out = ob.n_segs;
            *n_vis_out = ob.n_visible;
            ok = 1;
        }
    }
    free(tris); free(pedges); free(ptris); free(ebuf); free(splits); free(raw_out);
    return ok;
}

static int s_export_step_internal(const PybsShell *sh, int is_ap242,
                                  uint8_t **bytes_out, size_t *len_out, PybsStepOut *rep) {
    *bytes_out = NULL; *len_out = 0u;
    memset(rep, 0, sizeof(*rep));
    rep->is_ap242 = is_ap242 ? 1u : 0u;
    rep->x64_err_code = 999ULL;

    if (sh->kind == PYBS_KIND_POLY) {
        const PybsPolyShell *p = &sh->u.poly;
        uint64_t nv = p->hdr.n_verts + 16ULL, nh = p->hdr.n_hes + 32ULL;
        uint64_t nl = p->hdr.n_loops + 16ULL, nf = p->hdr.n_faces + 16ULL;
        BrepStepVert *sv = (BrepStepVert *)calloc((size_t)nv, sizeof(BrepStepVert));
        BrepStepEdge *se = (BrepStepEdge *)calloc((size_t)nh, sizeof(BrepStepEdge));
        BrepStepHe   *sh_arr = (BrepStepHe *)calloc((size_t)nh, sizeof(BrepStepHe));
        BrepStepLoop *sl = (BrepStepLoop *)calloc((size_t)nl, sizeof(BrepStepLoop));
        BrepStepFace *sf = (BrepStepFace *)calloc((size_t)nf, sizeof(BrepStepFace));
        uint64_t     *smap = (uint64_t *)calloc((size_t)nh, sizeof(uint64_t));
        size_t cap = 524288u;
        uint8_t *buf = (uint8_t *)malloc(cap);
        int ok = 0;
        if (sv && se && sh_arr && sl && sf && smap && buf) {
            VkPolyStepPackBufs sb = { sv, nv, se, nh, sh_arr, nh, sl, nl, sf, nf, smap, nh };
            BrepStepDesc desc;
            memset(&desc, 0, sizeof(desc));
            uint64_t flags = is_ap242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214;
            s_bump(PYBS_FAM_VKERNEL_POLY);
            if (leanqbe_brep_vk_pack_step_export_v2(&p->hdr, &(VkPolyShellBufs){
                    p->verts, p->verts_cap, p->surfs, p->surfs_cap, p->faces, p->faces_cap,
                    p->loops, p->loops_cap, p->hes, p->hes_cap }, &sb, flags, &desc) == BREP_OK) {
                uint64_t out_len = 0ULL;
                s_bump(PYBS_FAM_STEP_EXPORT);
                if (leanqbe_brep_step_export_canonical(&desc, buf, (uint64_t)cap, &out_len) == BREP_OK &&
                    out_len > 0ULL) {
                    if (s_verify_step_bytes_strict(buf, (size_t)out_len, 1, &rep->x64_err_code)) {
                        *bytes_out = buf; *len_out = (size_t)out_len; buf = NULL;
                        rep->ok = 1; rep->x64_verified = 1u; rep->byte_len = out_len;
                        ok = 1;
                    } else {
                        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "StepVerify --strict rejected STEP v2");
                    }
                } else {
                    s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "step_export_canonical failed");
                }
            } else {
                s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "vk_pack_step_export_v2 failed");
            }
        }
        free(sv); free(se); free(sh_arr); free(sl); free(sf); free(smap); free(buf);
        return ok;
    }

    if (sh->kind == PYBS_KIND_FILLET) {
        if (s_export_fillet_step_mem(&sh->u.fillet, is_ap242, bytes_out, len_out,
                                     &rep->x64_err_code, rep->fail_reason, sizeof(rep->fail_reason))) {
            rep->ok = 1; rep->x64_verified = 1u; rep->byte_len = (uint64_t)(*len_out);
            return 1;
        }
        return 0;
    }

    if (sh->kind == PYBS_KIND_ANALYTIC) {
        const PybsAnalyticShell *a = &sh->u.analytic;
        BrepVkabShellHdr hdr;
        BrepVkabShellBufs sbufs;
        s_a_make_hdr_bufs(a, &hdr, &sbufs);

        BrepVkabStepVert   dv[PYBS_A_MAX_VERTS];
        BrepVkabStepEdge   de[PYBS_A_MAX_EDGES];
        BrepVkabStepHe     dh[PYBS_A_MAX_HES];
        BrepVkabStepLoop   dl[PYBS_A_MAX_LOOPS];
        BrepVkabStepFace   df[PYBS_A_MAX_FACES];
        BrepVkabStepShell  ds[PYBS_A_MAX_SHELLS];
        BrepVkabStepSolid  dso[PYBS_A_MAX_SOLIDS];
        BrepVkabStepV3Bufs dbufs;
        memset(&dbufs, 0, sizeof(dbufs));
        dbufs.verts = dv;  dbufs.verts_cap = PYBS_A_MAX_VERTS;
        dbufs.edges = de;  dbufs.edges_cap = PYBS_A_MAX_EDGES;
        dbufs.hes = dh;    dbufs.hes_cap = PYBS_A_MAX_HES;
        dbufs.loops = dl;  dbufs.loops_cap = PYBS_A_MAX_LOOPS;
        dbufs.faces = df;  dbufs.faces_cap = PYBS_A_MAX_FACES;
        dbufs.shells = ds; dbufs.shells_cap = PYBS_A_MAX_SHELLS;
        dbufs.solids = dso; dbufs.solids_cap = PYBS_A_MAX_SOLIDS;

        BrepStepV3Desc desc;
        memset(&desc, 0, sizeof(desc));
        uint64_t sflags = (is_ap242 ? BREP_STEPV3_FLAG_AP242 : BREP_STEPV3_FLAG_AP214) | BREP_STEPV3_FLAG_SCALE6;
        s_bump(PYBS_FAM_VKERNEL_ANALYTIC_BOOL);
        if (leanqbe_brep_vkab_pack_step_v3_desc(&hdr, &sbufs, &dbufs, sflags, &desc) != BREP_VKAB_OK) {
            s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "vkab_pack_step_v3_desc failed");
            return 0;
        }
        size_t cap = 524288u;
        uint8_t *buf = (uint8_t *)malloc(cap);
        if (!buf) return 0;
        uint64_t out_len = 0ULL;
        s_bump(PYBS_FAM_STEP_EXPORT_V3);
        uint64_t rc = leanqbe_brep_stepv3_export(&desc, buf, (uint64_t)cap, &out_len);
        if (rc != BREP_STEPV3_OK || out_len == 0ULL) {
            free(buf);
            s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "stepv3_export failed");
            return 0;
        }
        if (!s_verify_step_bytes_strict(buf, (size_t)out_len, 1, &rep->x64_err_code)) {
            free(buf);
            s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "StepVerify --strict rejected STEP v3");
            return 0;
        }
        *bytes_out = buf; *len_out = (size_t)out_len;
        rep->ok = 1; rep->used_step_v3 = 1; rep->x64_verified = 1u; rep->byte_len = out_len;
        return 1;
    }

    s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "unknown shell kind");
    return 0;
}

PYBS_API int32_t pybs_export_step_bytes(const void *ptr, int32_t is_ap242,
                                        uint8_t *buf, size_t cap, size_t *out_len,
                                        PybsStepOut *rep) {
    if (out_len) *out_len = 0u;
    if (!ptr || !buf || !out_len || !rep) return 0;
    uint8_t *tmp = NULL;
    size_t len = 0u;
    if (!s_export_step_internal((const PybsShell *)ptr, is_ap242, &tmp, &len, rep)) return 0;
    if (len > cap) {
        free(tmp);
        rep->ok = 0;
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "caller STEP buffer too small");
        return 0;
    }
    memcpy(buf, tmp, len);
    free(tmp);
    *out_len = len;
    return 1;
}

PYBS_API int32_t pybs_export_step_ex(const void *ptr, const char *path,
                                     int32_t is_ap242, PybsStepOut *rep) {
    if (!ptr || !path || !rep) return 0;
    uint8_t *tmp = NULL;
    size_t len = 0u;
    if (!s_export_step_internal((const PybsShell *)ptr, is_ap242, &tmp, &len, rep)) return 0;
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        free(tmp);
        rep->ok = 0;
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "failed to open output STEP path");
        return 0;
    }
    int io_ok = (fwrite(tmp, 1u, len, fp) == len) && (fclose(fp) == 0);
    free(tmp);
    if (!io_ok) {
        rep->ok = 0;
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "failed writing output STEP file");
        return 0;
    }
    return 1;
}

PYBS_API int32_t pybs_verify_step_file(const char *path, int32_t strict, PybsStepOut *rep) {
    if (!path || !rep) return 0;
    memset(rep, 0, sizeof(*rep));
    rep->x64_err_code = 999ULL;
    FILE *fp = fopen(path, "rb");
    if (!fp) { s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "cannot open STEP file"); return 0; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 0; }
    long sz = ftell(fp);
    if (sz <= 0 || (uint64_t)sz > BREP_STEPV_MAX_LEN || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return 0; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(fp); return 0; }
    size_t rd = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (rd != (size_t)sz) { free(buf); return 0; }
    int ok = s_verify_step_bytes_strict(buf, rd, strict, &rep->x64_err_code);
    free(buf);
    rep->ok = ok;
    rep->x64_verified = ok ? 1u : 0u;
    rep->byte_len = (uint64_t)rd;
    if (!ok) s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "StepVerify rejected STEP file");
    return ok;
}

/* ============================================================================
 * 10. Verified SLVS2 Krawczyk Certification Entrypoints (`Slvs2Krawczyk`)
 * ============================================================================ */

PYBS_API uint64_t pybs_slvs2_expected_bytes(uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
                                            uint64_t n_nodes, uint64_t n_consts, uint64_t n_guards) {
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    return leanqbe_slvs2_expected_bytes(flags, n_vars, m_eqs, n_nodes, n_consts, n_guards);
}

PYBS_API uint64_t pybs_slvs2_scratch_bytes(uint64_t flags, uint64_t n_vars,
                                           uint64_t m_eqs, uint64_t n_nodes) {
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    return leanqbe_slvs2_scratch_bytes(flags, n_vars, m_eqs, n_nodes);
}

PYBS_API uint64_t pybs_slvs2_check_krawczyk_iv64(const uint8_t *in_buf, uint64_t in_len,
                                                 uint8_t *scr_buf, uint64_t scr_len,
                                                 uint8_t *out_buf, uint64_t out_len) {
    if (!in_buf || !scr_buf || !out_buf) return 0ULL;
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    return leanqbe_slvs2_check_krawczyk_iv64(in_buf, in_len, scr_buf, scr_len, out_buf, out_len);
}

PYBS_API int32_t pybs_slvs2_ball_sin_cos(PybsFb64 *s_out, PybsFb64 *c_out, const PybsFb64 *x) {
    if (!x || (!s_out && !c_out)) return 0;
    PybsFb64 work[24];
    memset(work, 0, sizeof(work));
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    leanqbe_slvs2_ball_sin_cos(s_out, c_out, x, work);
    return 1;
}

PYBS_API int32_t pybs_slvs2_ball_asin(PybsFb64 *res, const PybsFb64 *a) {
    if (!res || !a) return 0;
    PybsFb64 work[24];
    memset(work, 0, sizeof(work));
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    leanqbe_slvs2_ball_asin(res, a, work);
    return 1;
}

PYBS_API int32_t pybs_slvs2_ball_acos(PybsFb64 *res, const PybsFb64 *a) {
    if (!res || !a) return 0;
    PybsFb64 work[24];
    memset(work, 0, sizeof(work));
    s_bump(PYBS_FAM_SLVS2_KRAWCZYK);
    leanqbe_slvs2_ball_acos(res, a, work);
    return 1;
}
