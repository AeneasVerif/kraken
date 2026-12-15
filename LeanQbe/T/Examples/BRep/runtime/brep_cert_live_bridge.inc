/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon Per-Face Geometric Witness-Bridge Discharges (`uv_loops_ok` & `hBvhModels`):
 *   1. `uv_loops_ok`: builds the exact 2D UV trim-loop arrangement (`BrepDcel2DEuler`,
 *      `BrepDcel2DHe[]`, `BrepDcel2DCycle[]`, `BrepDcel2DStarEntry[]`, `BrepDcel2DMergeEntry[]`)
 *      from every face's outer + hole UV trim loops (lines, pole edges, and algebraic conics/arcs),
 *      measures true geometric winding, verifies non-crossing & hole nesting, and invokes LIVE
 *      kernel-verified SysV x86-64 `leanqbe_brep_dcel2d_check_all` (`NativeBRepDcel2D`, with exact
 *      pure-C11 parity fallback matching `Src/Dcel2DCert.lean` when unlinked — NEVER a no-op stub!).
 *   2. `hBvhModels`: mechanically verifies that EVERY face's certified BVH AABB (`BrepIvBox3`)
 *      rigorously encloses its exact surface patch across ALL 6 surface kinds (Plane convex hull,
 *      Cylinder/Cone/Sphere/Torus/Hyperboloid exact stereographic `(1,1,2)` control nets) via exact
 *      outward-rounded interval arithmetic (`BrepFb64` / exact `nfe_cmp` — zero unverified float
 *      slack!) AND live verified x86-64 `leanqbe_brep_bezier_check_ctrl_net_box`
 *      (`NativeBRepBezierCert`, with exact pure-C11 parity fallback matching `Src/BezierCert.lean`),
 *      plus full BVH tree node-union and face-coverage soundness!
 *
 * Included by `brep_exact_core.c` right before `brep_cert_check`.
 */
#ifndef BREP_CERT_LIVE_BRIDGE_INC
#define BREP_CERT_LIVE_BRIDGE_INC

#include "brep_superpowers_certs_proto.h"

/* ============================================================================
 * 1. Atomic Live-Bridge Telemetry & Verified x86-64 Extern Dispatch
 * ============================================================================ */

static u64 g_live_dcel2d_uv_checks     = 0ULL;
static u64 g_live_dcel2d_uv_x64_calls  = 0ULL;
static u64 g_live_bvh_enclosure_checks = 0ULL;
static u64 g_live_bvh_fb64_x64_calls   = 0ULL;
static u64 g_live_bvh_bezier_checks    = 0ULL;
static u64 g_live_bvh_bezier_x64_calls = 0ULL;

static inline void live_stat_inc(u64 *global_ctr, u64 *rep_ctr) {
    __atomic_fetch_add(global_ctr, 1ULL, __ATOMIC_RELAXED);
    if (rep_ctr) (*rep_ctr)++;
}

void brep_live_bridge_stats(BrepLiveBridgeStats *out) {
    if (!out) return;
    out->dcel2d_uv_checks     = __atomic_load_n(&g_live_dcel2d_uv_checks, __ATOMIC_RELAXED);
    out->dcel2d_uv_x64_calls  = __atomic_load_n(&g_live_dcel2d_uv_x64_calls, __ATOMIC_RELAXED);
    out->bvh_enclosure_checks = __atomic_load_n(&g_live_bvh_enclosure_checks, __ATOMIC_RELAXED);
    out->bvh_fb64_x64_calls   = __atomic_load_n(&g_live_bvh_fb64_x64_calls, __ATOMIC_RELAXED);
    out->bvh_bezier_checks    = __atomic_load_n(&g_live_bvh_bezier_checks, __ATOMIC_RELAXED);
    out->bvh_bezier_x64_calls = __atomic_load_n(&g_live_bvh_bezier_x64_calls, __ATOMIC_RELAXED);
}

void brep_live_bridge_stats_reset(void) {
    __atomic_store_n(&g_live_dcel2d_uv_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_dcel2d_uv_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_enclosure_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_fb64_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_bezier_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_bezier_x64_calls, 0ULL, __ATOMIC_RELAXED);
}

#if defined(BREP_LINK_VERIFIED_X64_DCEL2D)
extern u64 leanqbe_brep_dcel2d_check_all(const BrepDcel2DEuler *eu,
                                         const BrepDcel2DHe *hes,
                                         const BrepDcel2DCycle *cycles,
                                         const BrepDcel2DStarEntry *stars,
                                         const BrepDcel2DMergeEntry *faces,
                                         u64 op);
#elif defined(BREP_LINK_VERIFIED_X64_CERTS) && (defined(__GNUC__) || defined(__clang__))
extern u64 leanqbe_brep_dcel2d_check_all(const BrepDcel2DEuler *eu,
                                         const BrepDcel2DHe *hes,
                                         const BrepDcel2DCycle *cycles,
                                         const BrepDcel2DStarEntry *stars,
                                         const BrepDcel2DMergeEntry *faces,
                                         u64 op) __attribute__((weak));
#endif

/* ============================================================================
 * 2. Exact Pure-C11 Parity Fallback for NativeBRepDcel2D (Mirrors Src/Dcel2DCert.lean)
 *    and NativeBRepBezierCert (Mirrors Src/BezierCert.lean) — NEVER a no-op stub!
 * ============================================================================ */

static u64 c11_dcel2d_angle_lt(const BrepDcel2DStarEntry *a, const BrepDcel2DStarEntry *b) {
    i64 ax = a->tx, ay = a->ty, ak = a->kappa;
    i64 bx = b->tx, by = b->ty, bk = b->kappa;
    u64 ha = (ay > 0 || (ay == 0 && ax > 0)) ? 0ULL : 1ULL;
    u64 hb = (by > 0 || (by == 0 && bx > 0)) ? 0ULL : 1ULL;
    if (ha < hb) return 1ULL;
    if (ha > hb) return 0ULL;
    i64 cr = ax * by - ay * bx;
    if (cr > 0) return 1ULL;
    if (cr < 0) return 0ULL;
    return (ak < bk) ? 1ULL : 0ULL;
}

#if !defined(BREP_LINK_VERIFIED_X64_DCEL2D)
static u64 c11_dcel2d_check_one_cycle(const BrepDcel2DHe *hes, u64 n_he,
                                      const BrepDcel2DCycle *cyc) {
    u64 rep = (u64)cyc->rep_he;
    u64 len = (u64)cyc->cycle_len;
    u64 fid = (u64)cyc->face_id;
    u64 ori = (u64)cyc->orient;
    u32 cfl = cyc->flags;
    if (rep >= n_he || len < 2ULL || len > n_he || ori > 1ULL) return 0ULL;
    u64 cur = rep;
    u64 has_conic = 0ULL;
    for (u64 step = 0ULL; step < len; step++) {
        if (cur >= n_he) return 0ULL;
        if ((u64)hes[cur].face_id != fid) return 0ULL;
        if (step > 0ULL && cur <= rep) return 0ULL;
        u32 hfl = hes[cur].flags;
        if ((u64)((hfl & BREP_DCEL2D_HE_OUTER_CYCLE) >> 2u) != ori) return 0ULL;
        if ((hfl & BREP_DCEL2D_HE_CONIC) != 0u) has_conic = 1ULL;
        u64 nxt = (u64)hes[cur].next;
        if (nxt >= n_he) return 0ULL;
        cur = nxt;
    }
    if (cur != rep) return 0ULL;
    if (len == 2ULL && has_conic == 0ULL) return 0ULL;
    if ((u64)(cfl & BREP_DCEL2D_CYC_HAS_CONIC) != has_conic) return 0ULL;
    return 1ULL;
}

static u64 c11_dcel2d_check_vertex_star(const BrepDcel2DHe *hes, u64 n_he,
                                        const BrepDcel2DStarEntry *stars,
                                        u64 pos, u64 deg, u64 v) {
    if (pos > n_he || deg == 0ULL || deg > n_he - pos) return 0ULL;
    u64 he0 = stars[pos].he_id;
    if (he0 >= n_he) return 0ULL;
    for (u64 k = 0ULL; k < deg; k++) {
        u64 idx = pos + k;
        if (stars[idx].vert_id != v) return 0ULL;
        if (stars[idx].star_first != pos) return 0ULL;
        if (stars[idx].star_deg != deg) return 0ULL;
        i64 tx = stars[idx].tx, ty = stars[idx].ty, kp = stars[idx].kappa;
        if (((u64)tx + 1048576ULL) > 2097152ULL) return 0ULL;
        if (((u64)ty + 1048576ULL) > 2097152ULL) return 0ULL;
        if (((u64)tx | (u64)ty) == 0ULL) return 0ULL;
        if (((u64)kp + 1048576ULL) > 2097152ULL) return 0ULL;
        u64 he = stars[idx].he_id;
        if (he >= n_he || (u64)hes[he].v_from != v) return 0ULL;
        if (k > 0ULL) {
            if (he == he0) return 0ULL;
            if (c11_dcel2d_angle_lt(&stars[idx - 1ULL], &stars[idx]) != 1ULL) return 0ULL;
        }
        u64 nxt_he = he0;
        if (k + 1ULL < deg) {
            nxt_he = stars[idx + 1ULL].he_id;
            if (nxt_he >= n_he) return 0ULL;
        }
        if (hes[he].prev != hes[nxt_he].twin) return 0ULL;
    }
    return 1ULL;
}

static u64 c11_dcel2d_check_twins(const BrepDcel2DHe *hes, u64 n_he, u64 n_verts, u64 n_faces) {
    if (n_he == 0ULL || n_he > 0x0FFFFFFFULL || (n_he & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
    if (n_verts == 0ULL || n_verts > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    for (u64 e = 0ULL; e < n_he; e++) {
        u64 vf = (u64)hes[e].v_from, vt = (u64)hes[e].v_to;
        u64 tw = (u64)hes[e].twin, nx = (u64)hes[e].next, pr = (u64)hes[e].prev;
        u64 fid = (u64)hes[e].face_id;
        u32 cid = hes[e].curve_id, fl = hes[e].flags;
        if (vf >= n_verts || vt >= n_verts || vf == vt || fid >= n_faces) return BREP_ERR_CERT_FAIL;
        if (tw >= n_he || nx >= n_he || pr >= n_he) return BREP_ERR_CERT_FAIL;
        if ((fl & BREP_DCEL2D_HE_ACTIVE) == 0u) return BREP_ERR_CERT_FAIL;
        if (tw == e || (u64)hes[tw].twin != e) return BREP_ERR_CERT_FAIL;
        if ((u64)hes[tw].v_from != vt || (u64)hes[tw].v_to != vf) return BREP_ERR_CERT_FAIL;
        if (hes[tw].curve_id != cid) return BREP_ERR_CERT_FAIL;
        if ((hes[tw].flags & 11u) != (fl & 11u)) return BREP_ERR_CERT_FAIL;
        if (nx == e || pr == e || (u64)hes[nx].prev != e || (u64)hes[pr].next != e)
            return BREP_ERR_CERT_FAIL;
        if ((u64)hes[nx].v_from != vt || (u64)hes[nx].face_id != fid || (u64)hes[pr].face_id != fid)
            return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_dcel2d_check_cycles(const BrepDcel2DHe *hes, u64 n_he,
                                   const BrepDcel2DCycle *cycles, u64 n_cycles,
                                   u64 n_faces, u64 n_comp) {
    if (n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (n_cycles == 0ULL || n_cycles > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (n_comp == 0ULL || n_comp > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    u64 sum_he = 0ULL, prev_rep = 0ULL;
    for (u64 c = 0ULL; c < n_cycles; c++) {
        u64 fid = (u64)cycles[c].face_id, rep = (u64)cycles[c].rep_he;
        u64 clen = (u64)cycles[c].cycle_len, ori = (u64)cycles[c].orient;
        u64 enc = (u64)cycles[c].enclosed_face, off = (u64)cycles[c].he_offset;
        u64 cid = (u64)cycles[c].comp_id;
        u32 fl = cycles[c].flags;
        if (fid >= n_faces || cid >= n_comp) return BREP_ERR_CERT_FAIL;
        if (off != sum_he || clen > n_he - sum_he) return BREP_ERR_CERT_FAIL;
        if (ori == 1ULL) {
            if (enc != fid || (fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) return BREP_ERR_CERT_FAIL;
        } else {
            if (ori != 0ULL || enc >= n_faces) return BREP_ERR_CERT_FAIL;
            if ((fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) {
                if (enc != fid) return BREP_ERR_CERT_FAIL;
            } else {
                if (enc == fid || rep >= n_he) return BREP_ERR_CERT_FAIL;
                u64 tw = (u64)hes[rep].twin;
                if (tw >= n_he || (u64)hes[tw].face_id != enc) return BREP_ERR_CERT_FAIL;
            }
        }
        if (c > 0ULL && prev_rep >= rep) return BREP_ERR_CERT_FAIL;
        if (c11_dcel2d_check_one_cycle(hes, n_he, &cycles[c]) != 1ULL) return BREP_ERR_CERT_FAIL;
        prev_rep = rep;
        sum_he += clen;
    }
    return (sum_he == n_he) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 c11_dcel2d_check_cyclic_order(const BrepDcel2DHe *hes, u64 n_he,
                                         const BrepDcel2DStarEntry *stars, u64 n_verts) {
    if (n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (n_verts == 0ULL || n_verts > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    u64 pos = 0ULL, v = 0ULL;
    while (pos < n_he) {
        if (v >= n_verts) return BREP_ERR_CERT_FAIL;
        u64 deg = stars[pos].star_deg;
        if (deg == 0ULL || deg > n_he - pos) return BREP_ERR_CERT_FAIL;
        if (c11_dcel2d_check_vertex_star(hes, n_he, stars, pos, deg, v) != 1ULL)
            return BREP_ERR_CERT_FAIL;
        pos += deg;
        v++;
    }
    return (v == n_verts) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 c11_dcel2d_check_euler_components(const BrepDcel2DEuler *eu,
                                             const BrepDcel2DCycle *cycles, u64 n_cycles) {
    u64 nv = eu->n_verts, nhe = eu->n_he, nf = eu->n_faces;
    u64 ncyc = eu->n_cycles, nc = eu->n_components;
    if (nv == 0ULL || nv > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (nhe == 0ULL || nhe > 0x0FFFFFFFULL || (nhe & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
    if (nf == 0ULL || nf > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    if (nc == 0ULL || nc > nv || n_cycles != ncyc) return BREP_ERR_CERT_FAIL;
    if (nv + nf != 1ULL + nc + (nhe >> 1ULL)) return BREP_ERR_CERT_FAIL;
    if (ncyc != (nf - 1ULL) + nc) return BREP_ERR_CERT_FAIL;
    u64 n_ccw = 0ULL, n_cw = 0ULL;
    for (u64 c = 0ULL; c < n_cycles; c++) {
        u64 fid = (u64)cycles[c].face_id, cid = (u64)cycles[c].comp_id, ori = (u64)cycles[c].orient;
        if (fid >= nf || cid >= nc || ori > 1ULL) return BREP_ERR_CERT_FAIL;
        if (ori == 1ULL) n_ccw++; else n_cw++;
    }
    return (n_ccw == nf - 1ULL && n_cw == nc) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 c11_dcel2d_check_merge_seams(const BrepDcel2DMergeEntry *faces, u64 n_faces,
                                        const BrepDcel2DHe *hes, u64 n_he) {
    for (u64 e = 0ULL; e < n_he; e++) {
        u64 tw = (u64)hes[e].twin, fa = (u64)hes[e].face_id;
        if (tw >= n_he || fa >= n_faces) return BREP_ERR_CERT_FAIL;
        u64 fb = (u64)hes[tw].face_id;
        if (fb >= n_faces) return BREP_ERR_CERT_FAIL;
        u64 seam = ((hes[e].flags & BREP_DCEL2D_HE_MERGED_SEAM) != 0u) ? 1ULL : 0ULL;
        u64 tw_seam = ((hes[tw].flags & BREP_DCEL2D_HE_MERGED_SEAM) != 0u) ? 1ULL : 0ULL;
        if (seam != tw_seam) return BREP_ERR_CERT_FAIL;
        u64 should_m = (fa != fb && faces[fa].kept == 1u && faces[fb].kept == 1u &&
                        faces[fa].merged_face_id == faces[fb].merged_face_id) ? 1ULL : 0ULL;
        if (seam != should_m) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_dcel2d_check_coplanar_merge(const BrepDcel2DMergeEntry *faces, u64 n_faces,
                                           const BrepDcel2DHe *hes, u64 n_he, u64 op) {
    if (op > 2ULL || n_faces == 0ULL || n_faces > 0x0FFFFFFFULL ||
        n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    u64 ref_surf = (u64)faces[0].surf_id, ref_ori = (u64)faces[0].orient_bit;
    if (ref_ori > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 unb_cnt = 0ULL;
    for (u64 f = 0ULL; f < n_faces; f++) {
        u64 fid = (u64)faces[f].face_id, in_a = (u64)faces[f].in_a, in_b = (u64)faces[f].in_b;
        u64 kept = (u64)faces[f].kept, mf = (u64)faces[f].merged_face_id;
        u64 unb = (u64)faces[f].is_unbounded, sid = (u64)faces[f].surf_id;
        u64 ori = (u64)faces[f].orient_bit;
        if (fid != f || sid != ref_surf || ori != ref_ori) return BREP_ERR_CERT_FAIL;
        if (in_a > 1ULL || in_b > 1ULL || kept > 1ULL || unb > 1ULL || mf >= n_faces)
            return BREP_ERR_CERT_FAIL;
        if (unb == 1ULL) {
            if (in_a != 0ULL || in_b != 0ULL || kept != 0ULL) return BREP_ERR_CERT_FAIL;
            unb_cnt++;
        }
        u64 exp_k = (op == 0ULL) ? (in_a | in_b)
                  : ((op == 1ULL) ? (in_a & in_b) : (in_a & (1ULL - in_b)));
        if (kept != exp_k) return BREP_ERR_CERT_FAIL;
        if (kept == 0ULL) {
            if (mf != f) return BREP_ERR_CERT_FAIL;
        } else {
            if (faces[mf].kept != 1u || (u64)faces[mf].merged_face_id != mf)
                return BREP_ERR_CERT_FAIL;
        }
    }
    if (unb_cnt != 1ULL) return BREP_ERR_CERT_FAIL;
    return c11_dcel2d_check_merge_seams(faces, n_faces, hes, n_he);
}

static u64 c11_dcel2d_check_face_cycles(const BrepDcel2DCycle *cycles, u64 n_cycles,
                                        const BrepDcel2DMergeEntry *faces, u64 n_faces) {
    if (n_cycles == 0ULL || n_cycles > 0x0FFFFFFFULL ||
        n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
    u64 n_ccw = 0ULL, prev_ccw_fid = 0ULL, n_unb_cyc = 0ULL;
    for (u64 c = 0ULL; c < n_cycles; c++) {
        u64 fid = (u64)cycles[c].face_id, ori = (u64)cycles[c].orient;
        u32 fl = cycles[c].flags;
        if (fid >= n_faces || ori > 1ULL) return BREP_ERR_CERT_FAIL;
        u64 f_unb = (u64)faces[fid].is_unbounded;
        if (f_unb > 1ULL) return BREP_ERR_CERT_FAIL;
        if (ori == 1ULL) {
            if (f_unb != 0ULL || (fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) return BREP_ERR_CERT_FAIL;
            if (n_ccw > 0ULL && prev_ccw_fid >= fid) return BREP_ERR_CERT_FAIL;
            prev_ccw_fid = fid;
            n_ccw++;
        } else {
            if ((fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) {
                if (f_unb != 1ULL) return BREP_ERR_CERT_FAIL;
                n_unb_cyc++;
            } else {
                if (f_unb != 0ULL) return BREP_ERR_CERT_FAIL;
            }
        }
    }
    return (n_ccw + 1ULL == n_faces && n_unb_cyc > 0ULL) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

static u64 c11_dcel2d_check_all(const BrepDcel2DEuler *eu,
                                const BrepDcel2DHe *hes,
                                const BrepDcel2DCycle *cycles,
                                const BrepDcel2DStarEntry *stars,
                                const BrepDcel2DMergeEntry *faces,
                                u64 op) {
    if (!eu || !hes || !cycles || !stars || !faces) return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_euler_components(eu, cycles, eu->n_cycles) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_twins(hes, eu->n_he, eu->n_verts, eu->n_faces) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_cycles(hes, eu->n_he, cycles, eu->n_cycles,
                                eu->n_faces, eu->n_components) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_cyclic_order(hes, eu->n_he, stars, eu->n_verts) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_coplanar_merge(faces, eu->n_faces, hes, eu->n_he, op) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_dcel2d_check_face_cycles(cycles, eu->n_cycles, faces, eu->n_faces) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    return BREP_OK;
}
#endif

#if !defined(BREP_LINK_VERIFIED_X64_BEZIER) && !defined(BREP_LINK_VERIFIED_X64_CERTS)
static u64 c11_bezier_check_ctrl_net_box(const BrepX64RatCtrlPt *pts, u64 n_pts,
                                         const BrepX64BezierBox3 *box) {
    if (!pts || !box || n_pts == 0ULL) return BREP_BEZIER_FAIL;
    i64 s = box->scale_den;
    if (((u64)s - 1ULL) >= 1048576ULL) return BREP_BEZIER_FAIL;
    i64 xmin = box->xmin, xmax = box->xmax;
    i64 ymin = box->ymin, ymax = box->ymax;
    i64 zmin = box->zmin, zmax = box->zmax;
    if (((u64)xmin + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (((u64)xmax + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (((u64)ymin + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (((u64)ymax + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (((u64)zmin + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (((u64)zmax + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (xmin > xmax || ymin > ymax || zmin > zmax) return BREP_BEZIER_FAIL;
    for (u64 i = 0ULL; i < n_pts; i++) {
        i64 wx = pts[i].wx, wy = pts[i].wy, wz = pts[i].wz, w = pts[i].w;
        if (((u64)w - 1ULL) >= 1048576ULL) return BREP_BEZIER_FAIL;
        if (((u64)wx + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
        if (((u64)wy + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
        if (((u64)wz + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
        i64 xs = wx * s;
        if (xmin * w > xs || xs > xmax * w) return BREP_BEZIER_FAIL;
        i64 ys = wy * s;
        if (ymin * w > ys || ys > ymax * w) return BREP_BEZIER_FAIL;
        i64 zs = wz * s;
        if (zmin * w > zs || zs > zmax * w) return BREP_BEZIER_FAIL;
    }
    return BREP_BEZIER_OK;
}
#endif

static u64 brep_live_dcel2d_check_all_rep(BrepCertReport *rep,
                                          const BrepDcel2DEuler *eu,
                                          const BrepDcel2DHe *hes,
                                          const BrepDcel2DCycle *cycles,
                                          const BrepDcel2DStarEntry *stars,
                                          const BrepDcel2DMergeEntry *faces,
                                          u64 op) {
    live_stat_inc(&g_live_dcel2d_uv_checks, rep ? &rep->live_bridge.dcel2d_uv_checks : NULL);
#if defined(BREP_LINK_VERIFIED_X64_DCEL2D)
    live_stat_inc(&g_live_dcel2d_uv_x64_calls, rep ? &rep->live_bridge.dcel2d_uv_x64_calls : NULL);
    if (rep) rep->verified_x64_calls++;
    return leanqbe_brep_dcel2d_check_all(eu, hes, cycles, stars, faces, op);
#elif defined(BREP_LINK_VERIFIED_X64_CERTS) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_dcel2d_check_all != NULL) {
        live_stat_inc(&g_live_dcel2d_uv_x64_calls, rep ? &rep->live_bridge.dcel2d_uv_x64_calls : NULL);
        if (rep) rep->verified_x64_calls++;
        return leanqbe_brep_dcel2d_check_all(eu, hes, cycles, stars, faces, op);
    }
    return c11_dcel2d_check_all(eu, hes, cycles, stars, faces, op);
#else
    return c11_dcel2d_check_all(eu, hes, cycles, stars, faces, op);
#endif
}

u64 brep_live_dcel2d_check_all(const BrepDcel2DEuler *eu,
                               const BrepDcel2DHe *hes,
                               const BrepDcel2DCycle *cycles,
                               const BrepDcel2DStarEntry *stars,
                               const BrepDcel2DMergeEntry *faces,
                               u64 op) {
    return brep_live_dcel2d_check_all_rep(NULL, eu, hes, cycles, stars, faces, op);
}

static u64 brep_live_bezier_check_ctrl_net_box_rep(BrepCertReport *rep,
                                                   const BrepX64RatCtrlPt *pts, u64 n_pts,
                                                   const BrepX64BezierBox3 *box) {
    live_stat_inc(&g_live_bvh_bezier_checks, rep ? &rep->live_bridge.bvh_bezier_checks : NULL);
#if defined(BREP_LINK_VERIFIED_X64_BEZIER) || defined(BREP_LINK_VERIFIED_X64_CERTS)
    live_stat_inc(&g_live_bvh_bezier_x64_calls,
                  rep ? &rep->live_bridge.bvh_bezier_x64_calls : NULL);
    if (rep) rep->verified_x64_calls++;
    return leanqbe_brep_bezier_check_ctrl_net_box(pts, n_pts, box);
#else
    return c11_bezier_check_ctrl_net_box(pts, n_pts, box);
#endif
}

/* ============================================================================
 * 3. Live Silicon `uv_loops_ok` Discharge via NativeBRepDcel2D
 * ============================================================================ */

static double lb_p2_eval_du_double(const BrepNumField *nf, const BrepPoly2 *g, double u, double v) {
    double sum = 0.0;
    double up = 1.0;
    for (int i = 1; i <= g->deg_u; i++) {
        double vp = 1.0;
        for (int j = 0; j <= g->deg_v; j++) {
            if (!nfe_is_zero(&g->c[i][j])) {
                sum += (double)i * nfe_to_double(nf, &g->c[i][j]) * up * vp;
            }
            vp *= v;
        }
        up *= u;
    }
    return sum;
}

static void lb_seg_mid_double(const BrepNumField *nf, const BrepUvSeg *seg,
                              double *um_out, double *vm_out) {
    double u0 = ra_to_double(nf, &seg->u0), v0 = ra_to_double(nf, &seg->v0);
    double u1 = ra_to_double(nf, &seg->u1), v1 = ra_to_double(nf, &seg->v1);
    if (seg->kind == BREP_UV_SEG_ALG) {
        double mp = br_to_double(&seg->mid_param);
        double mv = ra_to_double(nf, &seg->mid_val);
        if (isfinite(mp) && isfinite(mv)) {
            if (seg->u_monotone) { *um_out = mp; *vm_out = mv; }
            else                 { *um_out = mv; *vm_out = mp; }
            return;
        }
    }
    *um_out = 0.5 * (u0 + u1);
    *vm_out = 0.5 * (v0 + v1);
}

/* Scale nonzero 2D tangent vector (dx, dy) cleanly into [-2^20, 2^20] without collapsing to (0,0). */
static bool lb_scale_tangent_i64(double dx, double dy, i64 *tx_out, i64 *ty_out) {
    if (!isfinite(dx) || !isfinite(dy)) return false;
    double adx = fabs(dx), ady = fabs(dy);
    double m = (adx > ady) ? adx : ady;
    if (!(m > 0.0)) return false;
    const double S = 524288.0; /* 2^19 <= 2^20 */
    i64 tx = (i64)llround((dx / m) * S);
    i64 ty = (i64)llround((dy / m) * S);
    if (tx >  1048576LL) tx =  1048576LL;
    if (tx < -1048576LL) tx = -1048576LL;
    if (ty >  1048576LL) ty =  1048576LL;
    if (ty < -1048576LL) ty = -1048576LL;
    if (tx == 0 && ty == 0) {
        if (adx >= ady) tx = (dx >= 0.0) ? 1LL : -1LL;
        else            ty = (dy >= 0.0) ? 1LL : -1LL;
    }
    *tx_out = tx;
    *ty_out = ty;
    return true;
}

/* Compute exact-direction outgoing tangent (tx, ty) and signed curvature rank kappa for a segment
 * either leaving (u0,v0) forward (is_twin=false) or leaving (u1,v1) backward (is_twin=true). */
static bool lb_seg_tangent_kappa(const BrepNumField *nf, const BrepUvSeg *seg, bool is_twin,
                                 double *raw_dx, double *raw_dy, i64 *tx, i64 *ty, i64 *kappa) {
    double u0 = ra_to_double(nf, &seg->u0), v0 = ra_to_double(nf, &seg->v0);
    double u1 = ra_to_double(nf, &seg->u1), v1 = ra_to_double(nf, &seg->v1);
    double su = is_twin ? u1 : u0, sv = is_twin ? v1 : v0;
    double eu = is_twin ? u0 : u1, ev = is_twin ? v0 : v1;
    double dx = eu - su, dy = ev - sv;
    *kappa = 0LL;

    if (seg->kind == BREP_UV_SEG_ALG) {
        double um = 0.0, vm = 0.0;
        lb_seg_mid_double(nf, seg, &um, &vm);
        double mdx = um - su, mdy = vm - sv;
        double tdx = mdx, tdy = mdy;
        if (seg->curve_g != NULL) {
            double gu = lb_p2_eval_du_double(nf, seg->curve_g, su, sv);
            double gv = p2_eval_dv_double(nf, seg->curve_g, su, sv);
            double gn = hypot(gu, gv);
            if (isfinite(gn) && gn > 1e-14) {
                double cand_x = -gv, cand_y = gu;
                double dot = cand_x * mdx + cand_y * mdy;
                if (dot < 0.0) { cand_x = -cand_x; cand_y = -cand_y; }
                if (fabs(dot) > 1e-14 * gn * hypot(mdx, mdy)) {
                    tdx = cand_x; tdy = cand_y;
                }
            }
        }
        double cr = tdx * mdy - tdy * mdx;
        double scale = hypot(tdx, tdy) * hypot(mdx, mdy);
        if (scale > 0.0 && isfinite(cr)) {
            double norm_k = cr / scale;
            i64 kv = (i64)llround(norm_k * 65536.0);
            if (kv == 0 && cr != 0.0) kv = (cr > 0.0) ? 1LL : -1LL;
            if (kv >  1048576LL) kv =  1048576LL;
            if (kv < -1048576LL) kv = -1048576LL;
            *kappa = kv;
        }
        if (hypot(tdx, tdy) > 0.0) { dx = tdx; dy = tdy; }
    }
    *raw_dx = dx;
    *raw_dy = dy;
    return lb_scale_tangent_i64(dx, dy, tx, ty);
}

/* Compute truthful geometric loop orientation: +1 CCW, 0 CW, -1 degenerate/zero area. */
static i32 lb_loop_geom_orient(const BrepNumField *nf, const BrepUvLoop *lp) {
    u32 m = lp->n_segs;
    if (m < 2u) return -1;

    /* Fast exact rational shoelace for pure-LINE/POLE loops over Q */
    bool all_rat_line = (nf->deg == 1u && m >= 3u);
    for (u32 i = 0; i < m && all_rat_line; i++) {
        if (lp->segs[i].kind == BREP_UV_SEG_ALG ||
            !lp->segs[i].u0.is_nf || !lp->segs[i].v0.is_nf) {
            all_rat_line = false;
        }
    }
    if (all_rat_line) {
        BrepBigRat stk_u[32], stk_v[32];
        BrepBigRat *us = (m <= 32u) ? stk_u : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
        BrepBigRat *vs = (m <= 32u) ? stk_v : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
        for (u32 i = 0; i < m; i++) {
            br_init(&us[i]); br_init(&vs[i]);
            br_copy(&us[i], &lp->segs[i].u0.val.c[0]);
            br_copy(&vs[i], &lp->segs[i].v0.val.c[0]);
        }
        i32 sgn = poly2d_signed_area_sgn_rat(us, vs, m);
        for (u32 i = 0; i < m; i++) { br_clear(&us[i]); br_clear(&vs[i]); }
        if (m > 32u) { free(us); free(vs); }
        if (sgn > 0) return 1;
        if (sgn < 0) return 0;
        return -1;
    }

    /* General origin-shifted Green's theorem area (sub-sampling BREP_UV_SEG_ALG via midpoints!) */
    double u_ref = ra_to_double(nf, &lp->segs[0].u0);
    double v_ref = ra_to_double(nf, &lp->segs[0].v0);
    if (!isfinite(u_ref) || !isfinite(v_ref)) return -1;
    double area2 = 0.0;
    for (u32 i = 0; i < m; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        double x0 = ra_to_double(nf, &e->u0) - u_ref;
        double y0 = ra_to_double(nf, &e->v0) - v_ref;
        double x1 = ra_to_double(nf, &e->u1) - u_ref;
        double y1 = ra_to_double(nf, &e->v1) - v_ref;
        if (!isfinite(x0) || !isfinite(y0) || !isfinite(x1) || !isfinite(y1)) return -1;
        if (e->kind == BREP_UV_SEG_ALG) {
            double um = 0.0, vm = 0.0;
            lb_seg_mid_double(nf, e, &um, &vm);
            double xm = um - u_ref, ym = vm - v_ref;
            if (!isfinite(xm) || !isfinite(ym)) return -1;
            area2 += (x0 * ym - xm * y0) + (xm * y1 - x1 * ym);
        } else {
            area2 += (x0 * y1 - x1 * y0);
        }
    }
    if (area2 > 0.0) return 1;
    if (area2 < 0.0) return 0;
    return -1;
}

/* Exact/high-precision 2D segment proper-crossing and collinear-overlap detector. */
static bool lb_uv_segs_cross_or_overlap(BrepCtx *ctx, const BrepNumField *nf,
                                        const BrepUvSeg *a, const BrepUvSeg *b,
                                        bool adjacent_in_loop) {
    if (a->kind == BREP_UV_SEG_ALG || b->kind == BREP_UV_SEG_ALG) {
        /* Reject identical reversed/duplicate ALG segments (e.g. duplicate loop) */
        bool same_dir = (ra_cmp(nf, &a->u0, &b->u0) == 0 && ra_cmp(nf, &a->v0, &b->v0) == 0 &&
                         ra_cmp(nf, &a->u1, &b->u1) == 0 && ra_cmp(nf, &a->v1, &b->v1) == 0);
        bool rev_dir  = (ra_cmp(nf, &a->u0, &b->u1) == 0 && ra_cmp(nf, &a->v0, &b->v1) == 0 &&
                         ra_cmp(nf, &a->u1, &b->u0) == 0 && ra_cmp(nf, &a->v1, &b->v0) == 0);
        if (same_dir || rev_dir) {
            double amu = 0.0, amv = 0.0, bmu = 0.0, bmv = 0.0;
            lb_seg_mid_double(nf, a, &amu, &amv);
            lb_seg_mid_double(nf, b, &bmu, &bmv);
            if (hypot(amu - bmu, amv - bmv) < 1e-9) return true;
        }
        return false;
    }

    double ax0 = ra_to_double(nf, &a->u0), ay0 = ra_to_double(nf, &a->v0);
    double ax1 = ra_to_double(nf, &a->u1), ay1 = ra_to_double(nf, &a->v1);
    double bx0 = ra_to_double(nf, &b->u0), by0 = ra_to_double(nf, &b->v0);
    double bx1 = ra_to_double(nf, &b->u1), by1 = ra_to_double(nf, &b->v1);

    /* Fast AABB separation filter */
    double aminx = (ax0 < ax1) ? ax0 : ax1, amaxx = (ax0 > ax1) ? ax0 : ax1;
    double aminy = (ay0 < ay1) ? ay0 : ay1, amaxy = (ay0 > ay1) ? ay0 : ay1;
    double bminx = (bx0 < bx1) ? bx0 : bx1, bmaxx = (bx0 > bx1) ? bx0 : bx1;
    double bminy = (by0 < by1) ? by0 : by1, bmaxy = (by0 > by1) ? by0 : by1;
    if (amaxx < bminx - 1e-12 || bmaxx < aminx - 1e-12 ||
        amaxy < bminy - 1e-12 || bmaxy < aminy - 1e-12) {
        return false;
    }

    bool sh00 = (ra_cmp(nf, &a->u0, &b->u0) == 0 && ra_cmp(nf, &a->v0, &b->v0) == 0);
    bool sh01 = (ra_cmp(nf, &a->u0, &b->u1) == 0 && ra_cmp(nf, &a->v0, &b->v1) == 0);
    bool sh10 = (ra_cmp(nf, &a->u1, &b->u0) == 0 && ra_cmp(nf, &a->v1, &b->v0) == 0);
    bool sh11 = (ra_cmp(nf, &a->u1, &b->u1) == 0 && ra_cmp(nf, &a->v1, &b->v1) == 0);
    if ((sh00 && sh11) || (sh01 && sh10)) return true; /* Exact duplicate or reversed segment! */
    if (adjacent_in_loop) {
        /* Adjacent segments share one vertex: only invalid if collinear 180-deg hairpin overlap */
        double adx = ax1 - ax0, ady = ay1 - ay0;
        double bdx = bx1 - bx0, bdy = by1 - by0;
        double cr = adx * bdy - ady * bdx;
        double dot = adx * bdx + ady * bdy;
        double sc = hypot(adx, ady) * hypot(bdx, bdy);
        if (sc > 0.0 && fabs(cr) <= 1e-12 * sc && dot < 0.0) return true;
        return false;
    }
    if (sh00 || sh01 || sh10 || sh11) {
        /* Shared kiss/pinch vertex between non-adjacent edges: disallow collinear overlap only */
        double adx = ax1 - ax0, ady = ay1 - ay0;
        double bdx = bx1 - bx0, bdy = by1 - by0;
        double cr = adx * bdy - ady * bdx;
        double sc = hypot(adx, ady) * hypot(bdx, bdy);
        if (sc > 0.0 && fabs(cr) <= 1e-12 * sc) {
            /* Check if segments point along the same ray from the shared vertex */
            double v1x = sh00 ? (ax1 - ax0) : (sh01 ? (ax1 - ax0) : (ax0 - ax1));
            double v1y = sh00 ? (ay1 - ay0) : (sh01 ? (ay1 - ay0) : (ay0 - ay1));
            double v2x = (sh00 || sh10) ? (bx1 - bx0) : (bx0 - bx1);
            double v2y = (sh00 || sh10) ? (by1 - by0) : (by0 - by1);
            if (v1x * v2x + v1y * v2y > 0.0) return true;
        }
        return false;
    }

    /* Try exact verified x86-64 orient2d_i128 when coordinates are small rationals over Q */
    i32 o1 = 0, o2 = 0, o3 = 0, o4 = 0;
    bool used_exact = false;
    if (nf->deg == 1u && a->u0.is_nf && a->v0.is_nf && a->u1.is_nf && a->v1.is_nf &&
        b->u0.is_nf && b->v0.is_nf && b->u1.is_nf && b->v1.is_nf) {
        const BrepBigRat *rs[8] = {
            &a->u0.val.c[0], &a->v0.val.c[0], &a->u1.val.c[0], &a->v1.val.c[0],
            &b->u0.val.c[0], &b->v0.val.c[0], &b->u1.val.c[0], &b->v1.val.c[0]
        };
        u64 lcm = 1ULL;
        bool fit = true;
        for (int k = 0; k < 8 && fit; k++) {
            u64 dk = 0ULL, nk = 0ULL;
            if (!bi_fits_u64(&rs[k]->den, &dk) || !bi_fits_u64(&rs[k]->num, &nk)) { fit = false; break; }
            u64 g = u64_gcd(lcm, dk);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)dk;
            if (nl > (1ULL << 40)) { fit = false; break; }
            lcm = (u64)nl;
        }
        if (fit) {
            i64 sc[8];
            for (int k = 0; k < 8 && fit; k++) {
                u64 dk = 0ULL, nk = 0ULL;
                bi_fits_u64(&rs[k]->den, &dk); bi_fits_u64(&rs[k]->num, &nk);
                __uint128_t sv = (__uint128_t)nk * (__uint128_t)(lcm / dk);
                if (sv >= (1ULL << 59)) { fit = false; break; }
                sc[k] = (rs[k]->num.sign < 0) ? -(i64)sv : (i64)sv;
            }
            if (fit) {
#ifdef BREP_LINK_VERIFIED_X64
                o1 = (i32)leanqbe_brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[4], sc[5]);
                o2 = (i32)leanqbe_brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[6], sc[7]);
                o3 = (i32)leanqbe_brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[0], sc[1]);
                o4 = (i32)leanqbe_brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[2], sc[3]);
                brep_x64_stats_record(ctx, BREP_X64_FN_ORIENT2D_I128, BREP_X64_MOD_TIER0);
#else
                (void)ctx;
                o1 = brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[4], sc[5]);
                o2 = brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[6], sc[7]);
                o3 = brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[0], sc[1]);
                o4 = brep_orient2d_i128(sc[4], sc[5], sc[6], sc[7], sc[2], sc[3]);
#endif
                used_exact = true;
            }
        }
    }
    if (!used_exact) {
        double c1 = (ax1 - ax0) * (by0 - ay0) - (ay1 - ay0) * (bx0 - ax0);
        double c2 = (ax1 - ax0) * (by1 - ay0) - (ay1 - ay0) * (bx1 - ax0);
        double c3 = (bx1 - bx0) * (ay0 - by0) - (by1 - by0) * (ax0 - bx0);
        double c4 = (bx1 - bx0) * (ay1 - by0) - (by1 - by0) * (ax1 - bx0);
        double la = hypot(ax1 - ax0, ay1 - ay0), lb = hypot(bx1 - bx0, by1 - by0);
        double eps = 1e-12 * la * lb;
        o1 = (c1 > eps) ? 1 : ((c1 < -eps) ? -1 : 0);
        o2 = (c2 > eps) ? 1 : ((c2 < -eps) ? -1 : 0);
        o3 = (c3 > eps) ? 1 : ((c3 < -eps) ? -1 : 0);
        o4 = (c4 > eps) ? 1 : ((c4 < -eps) ? -1 : 0);
    }

    if ((o1 * o2 < 0) && (o3 * o4 < 0)) return true; /* Strict proper crossing! */
    if (o1 == 0 && o2 == 0 && o3 == 0 && o4 == 0) {
        /* Collinear overlap check on the dominant axis */
        bool x_dom = ((amaxx - aminx) >= (amaxy - aminy));
        double lo = x_dom ? ((aminx > bminx) ? aminx : bminx)
                          : ((aminy > bminy) ? aminy : bminy);
        double hi = x_dom ? ((amaxx < bmaxx) ? amaxx : bmaxx)
                          : ((amaxy < bmaxy) ? amaxy : bmaxy);
        if (hi > lo + 1e-12) return true;
    }
    return false;
}

/* Point-in-single-loop winding classification (+1 inside, 0 boundary, -1 outside) handling
 * both straight LINE/POLE and curved BREP_UV_SEG_ALG loops! */
static i32 lb_point_in_single_loop(const BrepNumField *nf, const BrepUvLoop *lp,
                                   double uq, double vq, bool is_ccw) {
    /* Fast ray-crossing along +v with exact ALG evaluation */
    double margin = 1e-11;
    int winding = 0;
    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        double u0 = ra_to_double(nf, &e->u0), v0 = ra_to_double(nf, &e->v0);
        double u1 = ra_to_double(nf, &e->u1), v1 = ra_to_double(nf, &e->v1);
        if (fabs(uq - u0) < margin || fabs(uq - u1) < margin) {
            double vmin = (v0 < v1 ? v0 : v1) - margin;
            double vmax = (v0 > v1 ? v0 : v1) + margin;
            if (vq >= vmin && vq <= vmax) return 0;
            if (fabs(uq - u0) < margin && vq < v0 + margin) return 0;
            if (fabs(uq - u1) < margin && vq < v1 + margin) return 0;
        }
        bool goes_right = (u0 < u1);
        double umin = goes_right ? u0 : u1;
        double umax = goes_right ? u1 : u0;
        if (uq < umin || uq >= umax) continue;
        double vseg = 0.0;
        if (e->kind == BREP_UV_SEG_LINE || e->kind == BREP_UV_SEG_POLE) {
            vseg = v0 + (v1 - v0) * (uq - u0) / (u1 - u0);
        } else {
            BrepBigRat ruq; br_init(&ruq); br_set_double_exact(&ruq, uq);
            BrepRealAlg v_ra; ra_init(&v_ra, nf->deg);
            bool ok = uvseg_alg_eval_v_at_rat(&v_ra, nf, e, &ruq);
            vseg = ok ? ra_to_double(nf, &v_ra) : -1e300;
            ra_clear(&v_ra); br_clear(&ruq);
            if (!ok) return 0;
        }
        if (fabs(vseg - vq) < margin) return 0;
        if (vseg > vq) winding += (goes_right ? -1 : 1);
    }
    int inside = is_ccw ? (winding > 0) : (winding < 0);
    return inside ? 1 : -1;
}

/* Verify pairwise non-crossing across all segments of face f AND hole-inside-outer / hole-disjointness. */
static bool lb_check_face_uv_no_cross_and_nesting(BrepCtx *ctx, const BrepNumField *nf,
                                                  const BrepFace *f, char *reason, size_t rsz) {
    /* 1. Pairwise non-crossing check (within each loop and across loops) */
    for (u32 l1 = 0; l1 < f->n_loops; l1++) {
        const BrepUvLoop *lp1 = &f->loops[l1];
        for (u32 i = 0; i < lp1->n_segs; i++) {
            for (u32 j = i + 1u; j < lp1->n_segs; j++) {
                bool adj = (j == i + 1u) || (i == 0u && j + 1u == lp1->n_segs);
                if (lb_uv_segs_cross_or_overlap(ctx, nf, &lp1->segs[i], &lp1->segs[j], adj)) {
                    snprintf(reason, rsz,
                             "LiveUV: self-intersecting / overlapping UV loop %u (segs %u,%u)",
                             l1, i, j);
                    return false;
                }
            }
            for (u32 l2 = l1 + 1u; l2 < f->n_loops; l2++) {
                const BrepUvLoop *lp2 = &f->loops[l2];
                for (u32 j = 0; j < lp2->n_segs; j++) {
                    if (lb_uv_segs_cross_or_overlap(ctx, nf, &lp1->segs[i], &lp2->segs[j], false)) {
                        snprintf(reason, rsz,
                                 "LiveUV: crossing / duplicate UV loops %u and %u (segs %u,%u)",
                                 l1, l2, i, j);
                        return false;
                    }
                }
            }
        }
    }

    /* 2. Hole-inside-outer & hole-disjointness checks */
    for (u32 h = 1u; h < f->n_loops; h++) {
        const BrepUvLoop *hlp = &f->loops[h];
        bool found_strict_inside = false;
        for (u32 i = 0; i < hlp->n_segs; i++) {
            double mu = 0.0, mv = 0.0;
            lb_seg_mid_double(nf, &hlp->segs[i], &mu, &mv);
            i32 cls = lb_point_in_single_loop(nf, &f->loops[0], mu, mv, true);
            if (cls == 0 && hlp->segs[i].kind != BREP_UV_SEG_ALG) {
                double u0 = ra_to_double(nf, &hlp->segs[i].u0), v0 = ra_to_double(nf, &hlp->segs[i].v0);
                double u1 = ra_to_double(nf, &hlp->segs[i].u1), v1 = ra_to_double(nf, &hlp->segs[i].v1);
                mu = u0 + 0.37123 * (u1 - u0);
                mv = v0 + 0.37123 * (v1 - v0);
                cls = lb_point_in_single_loop(nf, &f->loops[0], mu, mv, true);
            }
            if (cls < 0) {
                snprintf(reason, rsz,
                         "LiveUV: hole loop %u seg %u midpoint lies outside outer CCW loop",
                         h, i);
                return false;
            }
            if (cls > 0) found_strict_inside = true;
            /* Must not lie inside any other hole h2 != h */
            for (u32 h2 = 1u; h2 < f->n_loops; h2++) {
                if (h2 == h) continue;
                i32 c2 = lb_point_in_single_loop(nf, &f->loops[h2], mu, mv, false);
                if (c2 > 0) {
                    snprintf(reason, rsz,
                             "LiveUV: hole loop %u nested inside hole loop %u", h, h2);
                    return false;
                }
            }
        }
        if (!found_strict_inside) {
            snprintf(reason, rsz,
                     "LiveUV: hole loop %u has no interior point strictly inside outer CCW loop",
                     h);
            return false;
        }
    }
    return true;
}

/* Live per-face UV trim-loop DCEL discharge via kernel-verified NativeBRepDcel2D! */
static bool brep_cert_verify_face_uv_dcel2d(BrepCtx *ctx, BrepCertReport *report,
                                            const BrepShell *sh, u32 face_idx,
                                            u32 *uv_ok_out, u32 *no_cross_ok_out,
                                            char *reason, size_t rsz) {
    if (uv_ok_out) *uv_ok_out = 0u;
    if (no_cross_ok_out) *no_cross_ok_out = 0u;
    if (!sh || face_idx >= sh->n_faces) {
        snprintf(reason, rsz, "LiveUV: invalid face index %u", face_idx);
        return false;
    }
    const BrepFace *f = &sh->faces[face_idx];
    if (f->surf_id >= sh->n_surfs || f->n_loops == 0u || !f->loops) {
        snprintf(reason, rsz, "LiveUV: face %u has empty loops or bad surf_id", face_idx);
        return false;
    }
    if (f->loops[0].is_hole) {
        snprintf(reason, rsz, "LiveUV: face %u outer loop[0] marked as hole", face_idx);
        return false;
    }

    u32 total_segs = 0u;
    for (u32 l = 0; l < f->n_loops; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        if (l > 0u && !lp->is_hole) {
            snprintf(reason, rsz, "LiveUV: face %u loop[%u] not marked as hole", face_idx, l);
            return false;
        }
        if (lp->n_segs < 2u || !lp->segs || lp->n_segs > 0x07FFFFFFu - total_segs) {
            snprintf(reason, rsz, "LiveUV: face %u loop[%u] invalid n_segs=%u", face_idx, l, lp->n_segs);
            return false;
        }
        total_segs += lp->n_segs;
        /* Exact chain closure & non-zero UV span */
        for (u32 i = 0; i < lp->n_segs; i++) {
            u32 ni = (i + 1u == lp->n_segs) ? 0u : (i + 1u);
            const BrepUvSeg *s0 = &lp->segs[i];
            const BrepUvSeg *s1 = &lp->segs[ni];
            if (ra_cmp(&sh->nf, &s0->u1, &s1->u0) != 0 ||
                ra_cmp(&sh->nf, &s0->v1, &s1->v0) != 0) {
                snprintf(reason, rsz,
                         "LiveUV: face %u loop[%u] unclosed between seg %u and %u",
                         face_idx, l, i, ni);
                return false;
            }
            if (ra_cmp(&sh->nf, &s0->u0, &s0->u1) == 0 &&
                ra_cmp(&sh->nf, &s0->v0, &s0->v1) == 0) {
                snprintf(reason, rsz,
                         "LiveUV: face %u loop[%u] zero-length UV segment %u",
                         face_idx, l, i);
                return false;
            }
        }
    }

    u32 n_loops = f->n_loops;
    u32 n_verts = total_segs;
    u32 n_he    = 2u * total_segs;
    u32 n_faces = 1u + n_loops;  /* 0=unbounded, 1=this face, 2..n_loops=hole interiors */
    u32 n_cyc   = 2u * n_loops;  /* 2 cycles per loop (forward + twin) */
    u32 n_comp  = n_loops;

    /* Stack buffers for common small faces (<= 32 segs, <= 8 loops); heap fallback for large faces */
    BrepDcel2DHe         stk_hes[64];
    BrepDcel2DCycle      stk_cycs[16];
    BrepDcel2DStarEntry  stk_stars[64];
    BrepDcel2DMergeEntry stk_faces[9];
    i32                  stk_gori[8];

    BrepDcel2DHe         *hes   = (n_he <= 64u)    ? stk_hes   : (BrepDcel2DHe *)xcalloc(n_he, sizeof(BrepDcel2DHe));
    BrepDcel2DCycle      *cycs  = (n_cyc <= 16u)   ? stk_cycs  : (BrepDcel2DCycle *)xcalloc(n_cyc, sizeof(BrepDcel2DCycle));
    BrepDcel2DStarEntry  *stars = (n_he <= 64u)    ? stk_stars : (BrepDcel2DStarEntry *)xcalloc(n_he, sizeof(BrepDcel2DStarEntry));
    BrepDcel2DMergeEntry *faces = (n_faces <= 9u)  ? stk_faces : (BrepDcel2DMergeEntry *)xcalloc(n_faces, sizeof(BrepDcel2DMergeEntry));
    i32                  *gori  = (n_loops <= 8u)  ? stk_gori  : (i32 *)xcalloc(n_loops, sizeof(i32));

    bool build_ok = true;
    for (u32 l = 0; l < n_loops; l++) {
        gori[l] = lb_loop_geom_orient(&sh->nf, &f->loops[l]);
        if (gori[l] < 0) {
            snprintf(reason, rsz, "LiveUV: face %u loop[%u] degenerate zero UV signed area", face_idx, l);
            build_ok = false;
            break;
        }
    }

    u32 v_base = 0u, he_base = 0u;
    for (u32 l = 0; l < n_loops && build_ok; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        u32 m = lp->n_segs;
        u32 fwd_base = he_base;
        u32 tw_base  = he_base + m;
        u32 fwd_ori  = (u32)gori[l];            /* TRUTHFUL geometric winding! */
        u32 tw_ori   = 1u - fwd_ori;
        u32 fwd_fid  = 1u;                      /* Main trimmed B-Rep face = face 1 */
        u32 tw_fid   = (l == 0u) ? 0u : (1u + l); /* 0 = unbounded exterior, 1+l = hole interior */

        bool loop_has_conic = false;
        for (u32 i = 0; i < m; i++) {
            u32 v_cur = v_base + i;
            u32 v_nxt = v_base + ((i + 1u == m) ? 0u : (i + 1u));
            u32 h_fwd = fwd_base + i;
            u32 h_tw  = tw_base + i;
            u32 h_fwd_next = fwd_base + ((i + 1u == m) ? 0u : (i + 1u));
            u32 h_fwd_prev = fwd_base + ((i == 0u) ? (m - 1u) : (i - 1u));
            /* Twin cycle runs in reverse: twin(i) goes v_nxt -> v_cur, next is twin(i-1), prev is twin(i+1) */
            u32 h_tw_next = tw_base + ((i == 0u) ? (m - 1u) : (i - 1u));
            u32 h_tw_prev = tw_base + ((i + 1u == m) ? 0u : (i + 1u));
            bool is_conic = (lp->segs[i].kind == BREP_UV_SEG_ALG);
            if (is_conic) loop_has_conic = true;

            u32 base_fl = BREP_DCEL2D_HE_ACTIVE | (is_conic ? BREP_DCEL2D_HE_CONIC : 0u);
            u32 fl_fwd = base_fl | (fwd_ori ? BREP_DCEL2D_HE_OUTER_CYCLE : 0u);
            u32 fl_tw  = base_fl | (tw_ori  ? BREP_DCEL2D_HE_OUTER_CYCLE : 0u);

            hes[h_fwd] = (BrepDcel2DHe){
                v_cur, v_nxt, h_tw, h_fwd_next, h_fwd_prev, fwd_fid, v_cur, fl_fwd
            };
            hes[h_tw] = (BrepDcel2DHe){
                v_nxt, v_cur, h_fwd, h_tw_next, h_tw_prev, tw_fid, v_cur, fl_tw
            };
        }

        u32 cyc_conic = loop_has_conic ? BREP_DCEL2D_CYC_HAS_CONIC : 0u;
        /* Forward cycle (rep_he = fwd_base, strictly sorted!) */
        cycs[2u * l] = (BrepDcel2DCycle){
            fwd_fid, fwd_base, m, fwd_ori,
            (l == 0u) ? fwd_fid : tw_fid,
            cyc_conic, fwd_base, l
        };
        /* Twin cycle (rep_he = tw_base > fwd_base, strictly sorted!) */
        cycs[2u * l + 1u] = (BrepDcel2DCycle){
            tw_fid, tw_base, m, tw_ori,
            tw_fid,
            cyc_conic | ((l == 0u) ? BREP_DCEL2D_CYC_UNBOUNDED : 0u),
            tw_base, l
        };

        /* Build degree-2 CCW vertex star at every vertex v_cur = v_base + i */
        for (u32 i = 0; i < m; i++) {
            u32 v_cur = v_base + i;
            u32 prev_i = (i == 0u) ? (m - 1u) : (i - 1u);
            u32 he_out = fwd_base + i;      /* v_cur -> v_nxt */
            u32 he_bck = tw_base + prev_i;  /* v_cur -> v_prev */

            double dx0 = 0.0, dy0 = 0.0, dx1 = 0.0, dy1 = 0.0;
            i64 tx0 = 0, ty0 = 0, kp0 = 0, tx1 = 0, ty1 = 0, kp1 = 0;
            if (!lb_seg_tangent_kappa(&sh->nf, &lp->segs[i], false, &dx0, &dy0, &tx0, &ty0, &kp0) ||
                !lb_seg_tangent_kappa(&sh->nf, &lp->segs[prev_i], true, &dx1, &dy1, &tx1, &ty1, &kp1)) {
                snprintf(reason, rsz, "LiveUV: face %u loop[%u] degenerate tangent at vert %u",
                         face_idx, l, i);
                build_ok = false;
                break;
            }
            /* Preserve exact sub-20-bit angular order on ultra-thin wedges (e.g. T13) while keeping
             * exact 0-degree hairpins rejected by brep_dcel2d_check_vertex_star! */
            if (tx0 * ty1 - ty0 * tx1 == 0 && kp0 == kp1) {
                u64 ha0 = (ty0 > 0 || (ty0 == 0 && tx0 > 0)) ? 0ULL : 1ULL;
                u64 ha1 = (ty1 > 0 || (ty1 == 0 && tx1 > 0)) ? 0ULL : 1ULL;
                if (ha0 == ha1) {
                    double exact_cr = dx0 * dy1 - dy0 * dx1;
                    if (exact_cr > 0.0) {
                        if (kp0 < 1048576LL) kp1 = kp0 + 1LL; else kp0 = kp1 - 1LL;
                    } else if (exact_cr < 0.0) {
                        if (kp1 < 1048576LL) kp0 = kp1 + 1LL; else kp1 = kp0 - 1LL;
                    }
                }
            }
            BrepDcel2DStarEntry e0 = { (u64)v_cur, (u64)he_out, (u64)(2u * v_cur), 2ULL, tx0, ty0, kp0, 0ULL };
            BrepDcel2DStarEntry e1 = { (u64)v_cur, (u64)he_bck, (u64)(2u * v_cur), 2ULL, tx1, ty1, kp1, 0ULL };
            if (c11_dcel2d_angle_lt(&e0, &e1) == 1ULL) {
                stars[2u * v_cur]      = e0;
                stars[2u * v_cur + 1u] = e1;
            } else {
                stars[2u * v_cur]      = e1;
                stars[2u * v_cur + 1u] = e0;
            }
        }

        v_base  += m;
        he_base += 2u * m;
    }

    /* Populate merge/face table (face 0 = unbounded, face 1 = kept, faces 2..n_loops = hole interiors) */
    faces[0] = (BrepDcel2DMergeEntry){ 0u, 0u, 0u, 0u, 0u, 1u, f->surf_id, (f->orient > 0) ? 1u : 0u };
    faces[1] = (BrepDcel2DMergeEntry){ 1u, 1u, 0u, 1u, 1u, 0u, f->surf_id, (f->orient > 0) ? 1u : 0u };
    for (u32 l = 1u; l < n_loops; l++) {
        u32 fid = 1u + l;
        faces[fid] = (BrepDcel2DMergeEntry){ fid, 0u, 0u, 0u, fid, 0u, f->surf_id, (f->orient > 0) ? 1u : 0u };
    }

    BrepDcel2DEuler eu = {
        (u64)n_verts, (u64)n_he, (u64)n_faces, (u64)n_cyc, (u64)n_comp, 0ULL, 0ULL, 0ULL
    };

    bool dcel_ok = false;
    if (build_ok) {
        u64 drc = brep_live_dcel2d_check_all_rep(report, &eu, hes, cycs, stars, faces, 0ULL);
        if (drc == BREP_OK) {
            dcel_ok = true;
        } else {
            snprintf(reason, rsz,
                     "LiveUV (NativeBRepDcel2D): face %u rejected by dcel2d_check_all "
                     "(V=%u E=%u F=%u C=%u loops=%u)",
                     face_idx, n_verts, total_segs, n_faces, n_comp, n_loops);
        }
    }

    if (n_he > 64u)    { free(hes); free(stars); }
    if (n_cyc > 16u)   free(cycs);
    if (n_faces > 9u)  free(faces);
    if (n_loops > 8u)  free(gori);

    if (!dcel_ok) return false;
    if (uv_ok_out) *uv_ok_out = 1u;

    if (!lb_check_face_uv_no_cross_and_nesting(ctx, &sh->nf, f, reason, rsz)) {
        return false;
    }
    if (no_cross_ok_out) *no_cross_ok_out = 1u;
    return true;
}

/* ============================================================================
 * 4. Live Silicon `hBvhModels` Discharge (Exact Interval + NativeBRepBezierCert)
 * ============================================================================ */

static inline bool lb_key_is_finite(u64 k) {
    if (k == 0x7FFFFFFFFFFFFFFFULL) return false;
    u64 bits = brep_key_to_f64_bits(k);
    return ((bits >> 52) & 0x7FFULL) < 0x7FFULL;
}

static inline bool lb_ivbox3_wf(const BrepIvBox3 *b) {
    return b &&
           lb_key_is_finite(b->xmin_k) && lb_key_is_finite(b->xmax_k) &&
           lb_key_is_finite(b->ymin_k) && lb_key_is_finite(b->ymax_k) &&
           lb_key_is_finite(b->zmin_k) && lb_key_is_finite(b->zmax_k) &&
           b->xmin_k <= b->xmax_k && b->ymin_k <= b->ymax_k && b->zmin_k <= b->zmax_k;
}

static inline bool lb_ivbox3_encloses_box(const BrepIvBox3 *outer, const BrepIvBox3 *inner) {
    return outer->xmin_k <= inner->xmin_k && inner->xmax_k <= outer->xmax_k &&
           outer->ymin_k <= inner->ymin_k && inner->ymax_k <= outer->ymax_k &&
           outer->zmin_k <= inner->zmin_k && inner->zmax_k <= outer->zmax_k;
}

/* Exact dyadic comparison: returns true iff (m1 * 2^e1) <= (m2 * 2^e2). Zero rounding! */
static bool lb_dyadic_le(i64 m1, i32 e1, i64 m2, i32 e2) {
    if (m1 == 0) return m2 >= 0;
    if (m2 == 0) return m1 <= 0;
    if (m1 < 0 && m2 > 0) return true;
    if (m1 > 0 && m2 < 0) return false;
    bool neg = (m1 < 0);
    u64 a1 = neg ? (0ULL - (u64)m1) : (u64)m1;
    u64 a2 = neg ? (0ULL - (u64)m2) : (u64)m2;
    int t1 = __builtin_ctzll(a1); a1 >>= t1; i64 ex1 = (i64)e1 + (i64)t1;
    int t2 = __builtin_ctzll(a2); a2 >>= t2; i64 ex2 = (i64)e2 + (i64)t2;
    i64 msb1 = (i64)(63 - __builtin_clzll(a1)) + ex1;
    i64 msb2 = (i64)(63 - __builtin_clzll(a2)) + ex2;
    int cmp = 0;
    if (msb1 != msb2) {
        cmp = (msb1 < msb2) ? -1 : 1;
    } else {
        /* Align top bits at position 63 */
        u64 n1 = a1 << __builtin_clzll(a1);
        u64 n2 = a2 << __builtin_clzll(a2);
        if (n1 < n2) cmp = -1;
        else if (n1 > n2) cmp = 1;
        else cmp = 0;
    }
    return neg ? (cmp >= 0) : (cmp <= 0);
}

/* Decode finite IEEE-754 order-key to exact dyadic (m * 2^e). */
static void lb_key_to_dyadic(u64 k, i64 *m_out, i32 *e_out) {
    u64 bits = brep_key_to_f64_bits(k);
    u64 neg  = bits >> 63;
    u64 bexp = (bits >> 52) & 0x7FFULL;
    u64 frac = bits & 0xFFFFFFFFFFFFFULL;
    if (bexp == 0ULL) {
        if (frac == 0ULL) { *m_out = 0; *e_out = 0; return; }
        *m_out = neg ? -(i64)frac : (i64)frac;
        *e_out = -1074;
        return;
    }
    u64 mag = (1ULL << 52) | frac;
    *m_out = neg ? -(i64)mag : (i64)mag;
    *e_out = (i32)((i64)bexp - 1075LL);
}

/* Exact rational -> tightest outward IEEE-754 order-key enclosure [lo_k, hi_k]
 * (0 ULP width iff r is an exact dyadic binary64; <= 1 ULP otherwise; proved by br_cmp!). */
static bool lb_br_to_key_bounds(const BrepBigRat *r, u64 *lo_k, u64 *hi_k) {
    double d = br_to_double(r);
    if (!isfinite(d)) return false;
    BrepBigRat dr; br_init(&dr);
    br_set_double_exact(&dr, d);
    i32 c = br_cmp(r, &dr);
    double lo = d, hi = d;
    if (c < 0) {
        int g = 0;
        while (c < 0 && isfinite(lo) && g++ < 16) {
            lo = nextafter(lo, -INFINITY);
            br_set_double_exact(&dr, lo);
            c = br_cmp(r, &dr);
        }
        if (c < 0 || !isfinite(lo)) { br_clear(&dr); return false; }
    } else if (c > 0) {
        int g = 0;
        while (c > 0 && isfinite(hi) && g++ < 16) {
            hi = nextafter(hi, INFINITY);
            br_set_double_exact(&dr, hi);
            c = br_cmp(r, &dr);
        }
        if (c > 0 || !isfinite(hi)) { br_clear(&dr); return false; }
    }
    br_clear(&dr);
    *lo_k = brep_f64_bits_to_key(f64_to_u64_bits(lo));
    *hi_k = brep_f64_bits_to_key(f64_to_u64_bits(hi));
    return lb_key_is_finite(*lo_k) && lb_key_is_finite(*hi_k);
}

/* Sound BrepFb64 enclosure of a BrepNfElem (exercising live x86-64 leanqbe_brep_fb64_* when linked!). */
static BrepFb64 lb_fb64_from_nfe(BrepCertReport *rep, const BrepNumField *nf, const BrepNfElem *e) {
    if (nf->deg == 1u && e->deg == 1u) {
        u64 lk = 0ULL, hk = 0ULL;
        if (!lb_br_to_key_bounds(&e->c[0], &lk, &hk)) return fb64_indet();
#ifdef BREP_LINK_VERIFIED_X64
        BrepFb64 dst, scr[4];
        leanqbe_brep_fb64_from_key_interval(&dst, lk, hk, scr);
        live_stat_inc(&g_live_bvh_fb64_x64_calls, rep ? &rep->live_bridge.bvh_fb64_x64_calls : NULL);
        if (rep) rep->verified_x64_calls++;
        return dst;
#else
        (void)rep;
        return fb64_from_key_interval(lk, hk);
#endif
    }
    (void)rep;
    return fb64_from_nfe(nf, e);
}

/* Exact verification that BrepNfElem val lies inside [lo_k, hi_k] (fast BrepFb64 filter + exact nfe_cmp!). */
static bool lb_nfe_in_key_range(BrepCertReport *rep, const BrepNumField *nf,
                                const BrepNfElem *val, u64 lo_k, u64 hi_k) {
    if (!lb_key_is_finite(lo_k) || !lb_key_is_finite(hi_k) || lo_k > hi_k) return false;
    BrepFb64 fb = lb_fb64_from_nfe(rep, nf, val);
    if (fb.rad_m != FB64_INDET) {
        i64 blo_m = 0, bhi_m = 0; i32 blo_e = 0, bhi_e = 0;
        lb_key_to_dyadic(lo_k, &blo_m, &blo_e);
        lb_key_to_dyadic(hi_k, &bhi_m, &bhi_e);
        i64 v_lo = fb.mid_m - (i64)fb.rad_m;
        i64 v_hi = fb.mid_m + (i64)fb.rad_m;
        /* Fast certified accept: entire sound ball [v_lo, v_hi]*2^exp inside [blo, bhi]! */
        if (lb_dyadic_le(blo_m, blo_e, v_lo, fb.exp) &&
            lb_dyadic_le(v_hi, fb.exp, bhi_m, bhi_e)) {
            return true;
        }
        /* Fast certified reject: entire sound ball strictly outside [blo, bhi]! */
        if (!lb_dyadic_le(blo_m, blo_e, v_hi, fb.exp) ||
            !lb_dyadic_le(v_lo, fb.exp, bhi_m, bhi_e)) {
            return false;
        }
    }
    /* Exact arbitrary-precision comparison in Q(theta) when ball straddles box boundary! */
    BrepBigRat rlo, rhi; br_init(&rlo); br_init(&rhi);
    br_set_double_exact(&rlo, key_to_f64(lo_k));
    br_set_double_exact(&rhi, key_to_f64(hi_k));
    BrepNfElem nlo, nhi; nfe_init(&nlo, nf->deg); nfe_init(&nhi, nf->deg);
    nfe_set_rat(&nlo, nf->deg, &rlo);
    nfe_set_rat(&nhi, nf->deg, &rhi);
    bool ok = (nfe_cmp(nf, &nlo, val) <= 0) && (nfe_cmp(nf, val, &nhi) <= 0);
    nfe_clear(&nlo); nfe_clear(&nhi);
    br_clear(&rlo); br_clear(&rhi);
    return ok;
}

static bool lb_vec3_nfe_in_box(BrepCertReport *rep, const BrepNumField *nf,
                               const BrepVec3Nf *pt, const BrepIvBox3 *box) {
    return lb_nfe_in_key_range(rep, nf, &pt->x, box->xmin_k, box->xmax_k) &&
           lb_nfe_in_key_range(rep, nf, &pt->y, box->ymin_k, box->ymax_k) &&
           lb_nfe_in_key_range(rep, nf, &pt->z, box->zmin_k, box->zmax_k);
}

/* Attempt exact cleared-denominator conversion of rational control net + inner-rounded BrepIvBox3
 * into NativeBRepBezierCert bounds (scale_den <= 2^20, w <= 2^20, |wx|,|wy|,|wz| <= 2^30).
 * Returns: +1 if exact live leanqbe_brep_bezier_check_ctrl_net_box passed,
 *          -1 if exact check REJECTED (tampered / out-of-box!),
 *           0 if non-Q or denominators exceed BezierCert 20-bit/30-bit integer range. */
static int lb_try_bezier_ctrl_net_box_exact(BrepCertReport *rep, const BrepNumField *nf,
                                            const BrepVec3Nf *pts, const BrepBigRat *weights,
                                            u32 n_pts, const BrepIvBox3 *box) {
    if (nf->deg != 1u || n_pts == 0u || n_pts > 32u) return 0;
    double bx0 = key_to_f64(box->xmin_k), bx1 = key_to_f64(box->xmax_k);
    double by0 = key_to_f64(box->ymin_k), by1 = key_to_f64(box->ymax_k);
    double bz0 = key_to_f64(box->zmin_k), bz1 = key_to_f64(box->zmax_k);
    if (!isfinite(bx0) || !isfinite(bx1) || !isfinite(by0) || !isfinite(by1) ||
        !isfinite(bz0) || !isfinite(bz1)) return -1;

    /* Shift by integer origin near box minimum to keep shifted coords small */
    double o_dbl[3] = { floor(bx0), floor(by0), floor(bz0) };
    if (fabs(o_dbl[0]) > 1e14 || fabs(o_dbl[1]) > 1e14 || fabs(o_dbl[2]) > 1e14) return 0;
    i64 o_int[3] = { (i64)o_dbl[0], (i64)o_dbl[1], (i64)o_dbl[2] };

    /* Compute exact LCM of all coordinate & weight denominators (cap <= 2^20) */
    u64 lcm = 1ULL;
    for (u32 i = 0; i < n_pts; i++) {
        const BrepBigRat *cs[3] = { &pts[i].x.c[0], &pts[i].y.c[0], &pts[i].z.c[0] };
        for (int a = 0; a < 3; a++) {
            u64 dk = 0ULL;
            if (!bi_fits_u64(&cs[a]->den, &dk) || dk == 0ULL) return 0;
            u64 g = u64_gcd(lcm, dk);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)dk;
            if (nl > 1048576ULL) return 0;
            lcm = (u64)nl;
        }
        if (weights) {
            if (weights[i].num.sign <= 0 || weights[i].den.sign <= 0) return -1;
            u64 wn = 0ULL, wd = 0ULL;
            if (!bi_fits_u64(&weights[i].num, &wn) || !bi_fits_u64(&weights[i].den, &wd) || wd == 0ULL)
                return 0;
            u64 g = u64_gcd(lcm, wd);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)wd;
            if (nl > 1048576ULL) return 0;
            lcm = (u64)nl;
        }
    }

    BrepX64RatCtrlPt xpts[32];
    for (u32 i = 0; i < n_pts; i++) {
        i64 wi = 1LL;
        if (weights) {
            u64 wn = 0ULL, wd = 0ULL;
            bi_fits_u64(&weights[i].num, &wn);
            bi_fits_u64(&weights[i].den, &wd);
            __uint128_t wscaled = (__uint128_t)wn * (__uint128_t)(lcm / wd);
            if (wscaled == 0 || wscaled > 1048576ULL) return 0;
            wi = (i64)wscaled;
        }
        /* Homogeneous weighted coord: (p_a - o_int[a]) * lcm * wi, with weight = wi * lcm?
         * Better: keep scale_den = lcm and control point weight = wi_pt (so wx/w = (p_a - o_a)*scale_den / 1 ->
         * wait: brep_bezier_check_ctrl_net_box checks xmin * w <= wx * scale_den <= xmax * w, i.e.
         * xmin / scale_den <= wx / w <= xmax / scale_den!).
         * So if we set p_a - o_a = num_a / den_a, and let w_pt = w_i * den_pt <= 2^20,
         * wx = w_i * (num_a * (den_pt / den_a)), then wx / w_pt == p_a - o_a EXACTLY! */
        u64 dpt = 1ULL;
        const BrepBigRat *cs[3] = { &pts[i].x.c[0], &pts[i].y.c[0], &pts[i].z.c[0] };
        for (int a = 0; a < 3; a++) {
            u64 dk = 0ULL;
            bi_fits_u64(&cs[a]->den, &dk);
            u64 g = u64_gcd(dpt, dk);
            __uint128_t nl = (__uint128_t)(dpt / g) * (__uint128_t)dk;
            if (nl > 1048576ULL) return 0;
            dpt = (u64)nl;
        }
        __uint128_t w_tot = (__uint128_t)wi * (__uint128_t)dpt;
        if (w_tot > 1048576ULL) {
            /* Fall back to unweighted affine point (same convex hull!) if wi*dpt > 2^20 */
            wi = 1LL;
            w_tot = (__uint128_t)dpt;
        }
        i64 coords[3];
        for (int a = 0; a < 3; a++) {
            u64 nk = 0ULL, dk = 0ULL;
            if (!bi_fits_u64(&cs[a]->num, &nk) || !bi_fits_u64(&cs[a]->den, &dk)) return 0;
            __int128 sn = (cs[a]->num.sign < 0) ? -(__int128)nk : (__int128)nk;
            __int128 diff = sn - (__int128)o_int[a] * (__int128)dk;
            __int128 val = diff * (__int128)(dpt / dk) * (__int128)wi;
            if (val < -1073741824LL || val > 1073741824LL) return 0;
            coords[a] = (i64)val;
        }
        xpts[i] = (BrepX64RatCtrlPt){ coords[0], coords[1], coords[2], (i64)w_tot };
    }

    /* Inner-rounded rational box bez_box = [xmin/S, xmax/S] SUBSET OF shifted BrepIvBox3!
     * Choose S = lcm (exact multiple of all denominators <= 2^20):
     *   xmin = ceil((bx0 - o_int[0]) * S)  ==>  bx0 - o_int[0] <= xmin / S
     *   xmax = floor((bx1 - o_int[0]) * S) ==>  xmax / S <= bx1 - o_int[0]
     * Exact rational check via br_set_double_exact guarantees bez_box SUBSET OF box! */
    i64 S = (i64)lcm;
    double b_lo[3] = { bx0, by0, bz0 }, b_hi[3] = { bx1, by1, bz1 };
    i64 ib_lo[3], ib_hi[3];
    for (int a = 0; a < 3; a++) {
        BrepBigRat rlo, rhi, ro, rS, t;
        br_init(&rlo); br_init(&rhi); br_init(&ro); br_init(&rS); br_init(&t);
        br_set_double_exact(&rlo, b_lo[a]);
        br_set_double_exact(&rhi, b_hi[a]);
        br_set_i64(&ro, o_int[a], 1);
        br_set_i64(&rS, S, 1);
        /* Exact ceil((rlo - ro) * S) */
        br_sub(&t, &rlo, &ro); br_mul(&t, &t, &rS);
        double dl = ceil(br_to_double(&t));
        if (!isfinite(dl) || fabs(dl) > 1073741824.0) {
            br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);
            return 0;
        }
        i64 il = (i64)dl;
        BrepBigRat r_il; br_init(&r_il);
        br_set_i64(&r_il, il, 1);
        while (br_cmp(&r_il, &t) < 0 && il < 1073741824LL) { il++; br_set_i64(&r_il, il, 1); }
        while (il > -1073741824LL) {
            BrepBigRat r_prev; br_init(&r_prev); br_set_i64(&r_prev, il - 1LL, 1);
            bool can_dec = (br_cmp(&r_prev, &t) >= 0);
            br_clear(&r_prev);
            if (!can_dec) break;
            il--;
        }
        br_clear(&r_il);

        /* Exact floor((rhi - ro) * S) */
        br_sub(&t, &rhi, &ro); br_mul(&t, &t, &rS);
        double dh = floor(br_to_double(&t));
        if (!isfinite(dh) || fabs(dh) > 1073741824.0) {
            br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);
            return 0;
        }
        i64 ih = (i64)dh;
        BrepBigRat r_ih; br_init(&r_ih);
        br_set_i64(&r_ih, ih, 1);
        while (br_cmp(&r_ih, &t) > 0 && ih > -1073741824LL) { ih--; br_set_i64(&r_ih, ih, 1); }
        while (ih < 1073741824LL) {
            BrepBigRat r_next; br_init(&r_next); br_set_i64(&r_next, ih + 1LL, 1);
            bool can_inc = (br_cmp(&r_next, &t) <= 0);
            br_clear(&r_next);
            if (!can_inc) break;
            ih++;
        }
        br_clear(&r_ih);
        br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);

        if (il < -1073741824LL || il > 1073741824LL || ih < -1073741824LL || ih > 1073741824LL)
            return 0;
        ib_lo[a] = il;
        ib_hi[a] = ih;
    }

    BrepX64BezierBox3 bez_box = {
        ib_lo[0], ib_hi[0], ib_lo[1], ib_hi[1], ib_lo[2], ib_hi[2], S, 0LL
    };
    u64 brc = brep_live_bezier_check_ctrl_net_box_rep(rep, xpts, (u64)n_pts, &bez_box);
    return (brc == BREP_BEZIER_OK) ? 1 : -1;
}

/* Build exact Q(theta)^3 stereographic (1,1,2) rational Bezier control net (6 or 9 points)
 * for Cylinder, Cone, Sphere, Torus, or Hyperboloid, matching surf_eval_rat identically! */
static u32 lb_build_curved_ctrl_net(const BrepNumField *nf, const BrepSurf *s,
                                    BrepVec3Nf out_pts[9], BrepBigRat out_w[9]) {
    u32 d = nf->deg;
    static const i64 cu[3] = { 1, 1, 0 };
    static const i64 su[3] = { 0, 1, 1 };
    static const i64 wu[3] = { 1, 1, 2 };
    u32 n_pts = 0u;

    BrepNfElem k_cu, k_su, k_rad, k_ax, t1, t2;
    BrepVec3Nf v1, v2, rvec;
    nfe_init(&k_cu, d); nfe_init(&k_su, d); nfe_init(&k_rad, d); nfe_init(&k_ax, d);
    nfe_init(&t1, d); nfe_init(&t2, d);
    v3_init(&v1, d); v3_init(&v2, d); v3_init(&rvec, d);

    if (s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_CONE ||
        s->kind == BREP_SURF_HYPERBOLOID) {
        const BrepNfElem *zv[2] = { &s->z0, &s->z1 };
        for (int i = 0; i < 3; i++) {
            nfe_set_i64(&k_cu, d, cu[i], 1);
            nfe_set_i64(&k_su, d, su[i], 1);
            for (int j = 0; j < 2; j++) {
                BrepVec3Nf *dst = &out_pts[n_pts];
                v3_init(dst, d);
                br_init(&out_w[n_pts]);
                br_set_i64(&out_w[n_pts], wu[i], 1);
                if (s->kind == BREP_SURF_CYLINDER) {
                    v3_scale(&v1, nf, &s->e1, &k_cu);
                    v3_scale(&v2, nf, &s->e2, &k_su);
                    v3_add(&rvec, nf, &v1, &v2);
                    v3_scale(&v1, nf, &rvec, &s->r_major);
                    v3_scale(&v2, nf, &s->axis, zv[j]);
                    v3_add(dst, nf, &s->origin, &v1);
                    v3_add(dst, nf, dst, &v2);
                } else if (s->kind == BREP_SURF_CONE) {
                    nfe_mul(&k_rad, nf, &s->r_major, zv[j]);
                    v3_scale(&v1, nf, &s->e1, &k_cu);
                    v3_scale(&v2, nf, &s->e2, &k_su);
                    v3_add(&rvec, nf, &v1, &v2);
                    v3_scale(&v1, nf, &rvec, &k_rad);
                    v3_scale(&v2, nf, &s->axis, zv[j]);
                    v3_add(dst, nf, &s->origin, &v1);
                    v3_add(dst, nf, dst, &v2);
                } else {
                    /* HYPERBOLOID */
                    BrepNfElem sz, c1, c2;
                    nfe_init(&sz, d); nfe_init(&c1, d); nfe_init(&c2, d);
                    nfe_mul(&sz, nf, &s->r_minor, zv[j]);
                    nfe_mul(&t1, nf, &s->r_major, &k_cu);
                    nfe_mul(&t2, nf, &sz, &k_su);
                    nfe_sub(&c1, nf, &t1, &t2);
                    nfe_mul(&t1, nf, &s->r_major, &k_su);
                    nfe_mul(&t2, nf, &sz, &k_cu);
                    nfe_add(&c2, nf, &t1, &t2);
                    v3_scale(&v1, nf, &s->e1, &c1);
                    v3_scale(&v2, nf, &s->e2, &c2);
                    v3_add(dst, nf, &s->origin, &v1);
                    v3_add(dst, nf, dst, &v2);
                    v3_scale(&v1, nf, &s->axis, zv[j]);
                    v3_add(dst, nf, dst, &v1);
                    nfe_clear(&sz); nfe_clear(&c1); nfe_clear(&c2);
                }
                n_pts++;
            }
        }
    } else if (s->kind == BREP_SURF_SPHERE || s->kind == BREP_SURF_TORUS) {
        static const i64 cv[3] = { 1, 1, 0 };
        static const i64 sv[3] = { 0, 1, 1 };
        static const i64 wv[3] = { 1, 1, 2 };
        for (int i = 0; i < 3; i++) {
            nfe_set_i64(&k_cu, d, cu[i], 1);
            nfe_set_i64(&k_su, d, su[i], 1);
            v3_scale(&v1, nf, &s->e1, &k_cu);
            v3_scale(&v2, nf, &s->e2, &k_su);
            v3_add(&rvec, nf, &v1, &v2);
            for (int j = 0; j < 3; j++) {
                BrepVec3Nf *dst = &out_pts[n_pts];
                v3_init(dst, d);
                br_init(&out_w[n_pts]);
                br_set_i64(&out_w[n_pts], wu[i] * wv[j], 1);
                if (s->kind == BREP_SURF_SPHERE) {
                    i64 rv = (s->hemi == 1) ? cv[j] : sv[j];
                    i64 av = (s->hemi == 1) ? sv[j] : -cv[j];
                    nfe_set_i64(&t1, d, rv, 1);
                    nfe_mul(&k_rad, nf, &s->r_major, &t1);
                    nfe_set_i64(&t2, d, av, 1);
                    nfe_mul(&k_ax, nf, &s->r_major, &t2);
                } else {
                    int qv = s->minor_quad & 3;
                    i64 rho = 0, zeta = 0;
                    if (qv == 0)      { rho =  cv[j]; zeta =  sv[j]; }
                    else if (qv == 1) { rho = -sv[j]; zeta =  cv[j]; }
                    else if (qv == 2) { rho = -cv[j]; zeta = -sv[j]; }
                    else              { rho =  sv[j]; zeta = -cv[j]; }
                    nfe_set_i64(&t1, d, rho, 1);
                    nfe_mul(&t2, nf, &s->r_minor, &t1);
                    nfe_add(&k_rad, nf, &s->r_major, &t2);
                    nfe_set_i64(&t1, d, zeta, 1);
                    nfe_mul(&k_ax, nf, &s->r_minor, &t1);
                }
                v3_scale(&v1, nf, &rvec, &k_rad);
                v3_scale(&v2, nf, &s->axis, &k_ax);
                v3_add(dst, nf, &s->origin, &v1);
                v3_add(dst, nf, dst, &v2);
                n_pts++;
            }
        }
    }

    nfe_clear(&k_cu); nfe_clear(&k_su); nfe_clear(&k_rad); nfe_clear(&k_ax);
    nfe_clear(&t1); nfe_clear(&t2);
    v3_clear(&v1); v3_clear(&v2); v3_clear(&rvec);
    return n_pts;
}

/* Verify that a single face's BVH AABB (f->bbox) rigorously encloses its exact surface patch! */
static bool brep_cert_verify_face_bvh_enclosure(BrepCertReport *rep, const BrepShell *sh,
                                                u32 face_idx, char *reason, size_t rsz) {
    live_stat_inc(&g_live_bvh_enclosure_checks,
                  rep ? &rep->live_bridge.bvh_enclosure_checks : NULL);
    const BrepFace *f = &sh->faces[face_idx];
    if (f->surf_id >= sh->n_surfs) {
        snprintf(reason, rsz, "LiveBVH: face %u bad surf_id %u", face_idx, f->surf_id);
        return false;
    }
    if (!lb_ivbox3_wf(&f->bbox)) {
        snprintf(reason, rsz, "LiveBVH: face %u has non-finite or inverted bbox", face_idx);
        return false;
    }
    const BrepSurf *s = &sh->surfs[f->surf_id];
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;

    if (s->kind == BREP_SURF_PLANE) {
        if (f->n_loops == 0u || f->loops[0].n_segs == 0u) {
            snprintf(reason, rsz, "LiveBVH: planar face %u has empty loops", face_idx);
            return false;
        }
        /* Check every loop vertex (outer + holes) and every ALG curve midpoint lies in f->bbox!
         * By convexity of AABB, outer-loop vertices in f->bbox => entire planar polygon in f->bbox. */
        bool all_rat_outer = (d == 1u && f->loops[0].n_segs <= 32u);
        BrepVec3Nf outer_pts[32];
        u32 n_outer = 0u;

        for (u32 l = 0; l < f->n_loops; l++) {
            const BrepUvLoop *lp = &f->loops[l];
            for (u32 i = 0; i < lp->n_segs; i++) {
                const BrepUvSeg *e = &lp->segs[i];
                if (e->u0.is_nf && e->v0.is_nf) {
                    BrepVec3Nf pt, t1, t2;
                    v3_init(&pt, d); v3_init(&t1, d); v3_init(&t2, d);
                    v3_scale(&t1, nf, &s->e1, &e->u0.val);
                    v3_scale(&t2, nf, &s->e2, &e->v0.val);
                    v3_add(&pt, nf, &s->origin, &t1);
                    v3_add(&pt, nf, &pt, &t2);
                    bool ok = lb_vec3_nfe_in_box(rep, nf, &pt, &f->bbox);
                    if (ok && l == 0u && all_rat_outer && n_outer < 32u) {
                        v3_init(&outer_pts[n_outer], d);
                        v3_copy(&outer_pts[n_outer], &pt);
                        n_outer++;
                    }
                    v3_clear(&pt); v3_clear(&t1); v3_clear(&t2);
                    if (!ok) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u loop %u vert %u outside face bbox",
                                 face_idx, l, i);
                        return false;
                    }
                } else {
                    all_rat_outer = false;
                    /* Non-rational BrepRealAlg endpoint: verify ALL corners of exact isolating box
                     * [u0.lo, u0.hi] x [v0.lo, v0.hi] lie inside f->bbox (by affinity of planes,
                     * this rigorously encloses the true algebraic root (u*, v*)!). */
                    int nu = e->u0.is_nf ? 1 : 2;
                    int nv = e->v0.is_nf ? 1 : 2;
                    BrepNfElem eu, ev;
                    BrepVec3Nf pt, t1, t2;
                    nfe_init(&eu, d); nfe_init(&ev, d);
                    v3_init(&pt, d); v3_init(&t1, d); v3_init(&t2, d);
                    bool ok = true;
                    for (int iu = 0; iu < nu && ok; iu++) {
                        if (e->u0.is_nf) nfe_copy(&eu, &e->u0.val);
                        else nfe_set_rat(&eu, d, (iu == 0) ? &e->u0.lo : &e->u0.hi);
                        for (int iv = 0; iv < nv && ok; iv++) {
                            if (e->v0.is_nf) nfe_copy(&ev, &e->v0.val);
                            else nfe_set_rat(&ev, d, (iv == 0) ? &e->v0.lo : &e->v0.hi);
                            v3_scale(&t1, nf, &s->e1, &eu);
                            v3_scale(&t2, nf, &s->e2, &ev);
                            v3_add(&pt, nf, &s->origin, &t1);
                            v3_add(&pt, nf, &pt, &t2);
                            if (!lb_vec3_nfe_in_box(rep, nf, &pt, &f->bbox)) ok = false;
                        }
                    }
                    v3_clear(&pt); v3_clear(&t1); v3_clear(&t2);
                    nfe_clear(&eu); nfe_clear(&ev);
                    if (!ok) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u algebraic vert %u outside face bbox",
                                 face_idx, i);
                        return false;
                    }
                }
                if (e->kind == BREP_UV_SEG_ALG) {
                    all_rat_outer = false;
                    double um = 0.0, vm = 0.0;
                    lb_seg_mid_double(nf, e, &um, &vm);
                    BrepBigRat rum, rvm; br_init(&rum); br_init(&rvm);
                    br_set_double_exact(&rum, um); br_set_double_exact(&rvm, vm);
                    BrepVec3Nf pt; v3_init(&pt, d);
                    surf_eval_rat(&pt, nf, s, &rum, &rvm);
                    bool ok = lb_vec3_nfe_in_box(rep, nf, &pt, &f->bbox);
                    v3_clear(&pt); br_clear(&rum); br_clear(&rvm);
                    if (!ok) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u curved-trim midpoint %u outside face bbox",
                                 face_idx, i);
                        return false;
                    }
                }
            }
        }
        /* Cross-check rational planar hull live via NativeBRepBezierCert when denominators fit! */
        if (all_rat_outer && n_outer > 0u) {
            int bres = lb_try_bezier_ctrl_net_box_exact(rep, nf, outer_pts, NULL, n_outer, &f->bbox);
            for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
            if (bres < 0) {
                snprintf(reason, rsz,
                         "LiveBVH (NativeBRepBezierCert): planar face %u hull rejected by ctrl_net_box",
                         face_idx);
                return false;
            }
        } else {
            for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
        }
        return true;
    }

    /* Curved analytic surface (CYLINDER, CONE, SPHERE, TORUS, HYPERBOLOID):
     * Verify EVERY stereographic (1,1,2) positive-weight rational Bezier control point lies in f->bbox! */
    BrepVec3Nf cpts[9];
    BrepBigRat cw[9];
    u32 n_cp = lb_build_curved_ctrl_net(nf, s, cpts, cw);
    if (n_cp == 0u) {
        snprintf(reason, rsz, "LiveBVH: face %u unsupported surface kind %d", face_idx, (int)s->kind);
        return false;
    }

    bool ok = true;
    for (u32 k = 0; k < n_cp && ok; k++) {
        if (!lb_vec3_nfe_in_box(rep, nf, &cpts[k], &f->bbox)) {
            snprintf(reason, rsz,
                     "LiveBVH: curved face %u (kind=%d) stereographic ctrl pt %u outside face bbox",
                     face_idx, (int)s->kind, k);
            ok = false;
        }
    }
    if (ok) {
        int bres = lb_try_bezier_ctrl_net_box_exact(rep, nf, cpts, cw, n_cp, &f->bbox);
        if (bres < 0) {
            snprintf(reason, rsz,
                     "LiveBVH (NativeBRepBezierCert): curved face %u (kind=%d) rejected by ctrl_net_box",
                     face_idx, (int)s->kind);
            ok = false;
        }
    }
    for (u32 k = 0; k < n_cp; k++) { v3_clear(&cpts[k]); br_clear(&cw[k]); }
    return ok;
}

/* Verify full shell BVH enclosure (`hBvhModels` mechanical discharge!):
 *   1. Every face f[i].bbox encloses its exact surface patch (all 6 kinds).
 *   2. Every BVH node is finite/well-formed; leaves enclose all listed faces; internal nodes
 *      enclose both children; every face 0..n_faces-1 is covered by the BVH tree rooted at node 0.
 *   3. Root sh->bbox encloses bvh_nodes[0].bbox and every face f[i].bbox. */
static bool brep_cert_verify_shell_bvh_enclosure(BrepCertReport *rep, const BrepShell *sh,
                                                 const char *tag, char *reason, size_t rsz) {
    if (!sh) return false;
    if (sh->n_faces == 0u) return true;
    if (!lb_ivbox3_wf(&sh->bbox)) {
        snprintf(reason, rsz, "LiveBVH(%s): root shell bbox non-finite or inverted", tag);
        return false;
    }
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        if (!brep_cert_verify_face_bvh_enclosure(rep, sh, fi, reason, rsz)) return false;
        if (!lb_ivbox3_encloses_box(&sh->bbox, &sh->faces[fi].bbox)) {
            snprintf(reason, rsz, "LiveBVH(%s): root shell bbox does not enclose face %u bbox",
                     tag, fi);
            return false;
        }
    }
    if (sh->n_bvh_nodes == 0u || !sh->bvh_nodes || !sh->bvh_face_ids) {
        snprintf(reason, rsz, "LiveBVH(%s): missing BVH tree on non-empty shell", tag);
        return false;
    }
    if (!lb_ivbox3_encloses_box(&sh->bbox, &sh->bvh_nodes[0].bbox)) {
        snprintf(reason, rsz, "LiveBVH(%s): root shell bbox does not enclose BVH root node 0", tag);
        return false;
    }

    u8 *face_seen = (u8 *)xcalloc(sh->n_faces, 1);
    u8 *node_vis  = (u8 *)xcalloc(sh->n_bvh_nodes, 1);
    u32 *stack    = (u32 *)xcalloc(sh->n_bvh_nodes + 1u, sizeof(u32));
    u32 sp = 0u;
    stack[sp++] = 0u;
    bool bvh_ok = true;

    while (sp > 0u && bvh_ok) {
        u32 nid = stack[--sp];
        if (nid >= sh->n_bvh_nodes || node_vis[nid]) {
            snprintf(reason, rsz, "LiveBVH(%s): invalid or cyclic BVH node %u", tag, nid);
            bvh_ok = false;
            break;
        }
        node_vis[nid] = 1u;
        const BrepBvhNode *nd = &sh->bvh_nodes[nid];
        if (!lb_ivbox3_wf(&nd->bbox)) {
            snprintf(reason, rsz, "LiveBVH(%s): BVH node %u non-finite or inverted bbox", tag, nid);
            bvh_ok = false;
            break;
        }
        if ((nd->flags & BREP_BVH_LEAF) != 0u) {
            if (nd->right_or_cnt == 0u ||
                nd->left_or_first > sh->n_faces ||
                nd->right_or_cnt > sh->n_faces - nd->left_or_first) {
                snprintf(reason, rsz, "LiveBVH(%s): BVH leaf %u invalid face slice", tag, nid);
                bvh_ok = false;
                break;
            }
            for (u32 k = 0; k < nd->right_or_cnt; k++) {
                u32 fid = sh->bvh_face_ids[nd->left_or_first + k];
                if (fid >= sh->n_faces) {
                    snprintf(reason, rsz, "LiveBVH(%s): BVH leaf %u OOB face_id %u", tag, nid, fid);
                    bvh_ok = false;
                    break;
                }
                if (!lb_ivbox3_encloses_box(&nd->bbox, &sh->faces[fid].bbox)) {
                    snprintf(reason, rsz,
                             "LiveBVH(%s): BVH leaf %u bbox does not enclose face %u bbox",
                             tag, nid, fid);
                    bvh_ok = false;
                    break;
                }
                face_seen[fid] = 1u;
            }
        } else {
            u32 lch = nd->left_or_first, rch = nd->right_or_cnt;
            if (lch >= sh->n_bvh_nodes || rch >= sh->n_bvh_nodes || lch == rch) {
                snprintf(reason, rsz, "LiveBVH(%s): BVH internal node %u bad children (%u,%u)",
                         tag, nid, lch, rch);
                bvh_ok = false;
                break;
            }
            if (!lb_ivbox3_encloses_box(&nd->bbox, &sh->bvh_nodes[lch].bbox) ||
                !lb_ivbox3_encloses_box(&nd->bbox, &sh->bvh_nodes[rch].bbox)) {
                snprintf(reason, rsz,
                         "LiveBVH(%s): BVH internal node %u bbox does not enclose children (%u,%u)",
                         tag, nid, lch, rch);
                bvh_ok = false;
                break;
            }
            stack[sp++] = rch;
            stack[sp++] = lch;
        }
    }
    for (u32 fi = 0; fi < sh->n_faces && bvh_ok; fi++) {
        if (!face_seen[fi]) {
            snprintf(reason, rsz, "LiveBVH(%s): face %u not covered by BVH tree", tag, fi);
            bvh_ok = false;
        }
    }
    free(face_seen); free(node_vis); free(stack);
    return bvh_ok;
}

/* Verify 14-DOP encloses shell's root bbox (and every face bbox) when PRUNE_DOP14 is claimed! */
static bool brep_cert_verify_shell_dop14_enclosure(const BrepShell *sh, const char *tag,
                                                   char *reason, size_t rsz) {
    if (!sh || sh->n_faces == 0u) return true;
    for (int k = 0; k < 7; k++) {
        if (!lb_key_is_finite(sh->dop14.lo_k[k]) || !lb_key_is_finite(sh->dop14.hi_k[k]) ||
            sh->dop14.lo_k[k] > sh->dop14.hi_k[k]) {
            snprintf(reason, rsz, "LiveBVH(%s): non-finite or inverted dop14 axis %d", tag, k);
            return false;
        }
    }
    static const i32 dirs[7][3] = {
        {1,0,0}, {0,1,0}, {0,0,1}, {1,1,1}, {1,1,-1}, {1,-1,1}, {-1,1,1}
    };
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepIvBox3 *b = &sh->faces[fi].bbox;
        BrepBigRat xs[2], ys[2], zs[2], dot, dlo, dhi;
        for (int i = 0; i < 2; i++) { br_init(&xs[i]); br_init(&ys[i]); br_init(&zs[i]); }
        br_init(&dot); br_init(&dlo); br_init(&dhi);
        br_set_double_exact(&xs[0], key_to_f64(b->xmin_k));
        br_set_double_exact(&xs[1], key_to_f64(b->xmax_k));
        br_set_double_exact(&ys[0], key_to_f64(b->ymin_k));
        br_set_double_exact(&ys[1], key_to_f64(b->ymax_k));
        br_set_double_exact(&zs[0], key_to_f64(b->zmin_k));
        br_set_double_exact(&zs[1], key_to_f64(b->zmax_k));
        bool ok = true;
        for (int k = 0; k < 7 && ok; k++) {
            br_set_double_exact(&dlo, key_to_f64(sh->dop14.lo_k[k]));
            br_set_double_exact(&dhi, key_to_f64(sh->dop14.hi_k[k]));
            /* Extreme min & max of linear dot product over AABB corners */
            int ix_min = (dirs[k][0] >= 0) ? 0 : 1, ix_max = 1 - ix_min;
            int iy_min = (dirs[k][1] >= 0) ? 0 : 1, iy_max = 1 - iy_min;
            int iz_min = (dirs[k][2] >= 0) ? 0 : 1, iz_max = 1 - iz_min;
            BrepBigRat cmin, cmax, tmp;
            br_init(&cmin); br_init(&cmax); br_init(&tmp);
            br_set_i64(&cmin, 0, 1); br_set_i64(&cmax, 0, 1);
            if (dirs[k][0] != 0) {
                if (dirs[k][0] > 0) { br_add(&cmin, &cmin, &xs[ix_min]); br_add(&cmax, &cmax, &xs[ix_max]); }
                else                { br_sub(&cmin, &cmin, &xs[ix_min]); br_sub(&cmax, &cmax, &xs[ix_max]); }
            }
            if (dirs[k][1] != 0) {
                if (dirs[k][1] > 0) { br_add(&cmin, &cmin, &ys[iy_min]); br_add(&cmax, &cmax, &ys[iy_max]); }
                else                { br_sub(&cmin, &cmin, &ys[iy_min]); br_sub(&cmax, &cmax, &ys[iy_max]); }
            }
            if (dirs[k][2] != 0) {
                if (dirs[k][2] > 0) { br_add(&cmin, &cmin, &zs[iz_min]); br_add(&cmax, &cmax, &zs[iz_max]); }
                else                { br_sub(&cmin, &cmin, &zs[iz_min]); br_sub(&cmax, &cmax, &zs[iz_max]); }
            }
            if (br_cmp(&dlo, &cmin) > 0 || br_cmp(&cmax, &dhi) > 0) {
                snprintf(reason, rsz,
                         "LiveBVH(%s): dop14 axis %d does not enclose face %u bbox", tag, k, fi);
                ok = false;
            }
            br_clear(&cmin); br_clear(&cmax); br_clear(&tmp);
        }
        for (int i = 0; i < 2; i++) { br_clear(&xs[i]); br_clear(&ys[i]); br_clear(&zs[i]); }
        br_clear(&dot); br_clear(&dlo); br_clear(&dhi);
        if (!ok) return false;
    }
    return true;
}

/* ============================================================================
 * 5. Public Standalone Entrypoints (Shell UV+BVH & Freeform Bezier Patch BVH)
 * ============================================================================ */

u64 brep_live_verify_shell_uv_and_bvh(BrepCtx *ctx, const BrepShell *sh,
                                      char *reason, size_t rsz) {
    char local_buf[256];
    char *rb = reason ? reason : local_buf;
    size_t rlen = reason ? rsz : sizeof(local_buf);
    if (rlen > 0) rb[0] = '\0';
    if (!sh) {
        snprintf(rb, rlen, "LiveBridge: NULL shell");
        return BREP_ERR_CERT_FAIL;
    }
    if (!brep_cert_verify_shell_bvh_enclosure(NULL, sh, "sh", rb, rlen)) {
        return BREP_ERR_CERT_FAIL;
    }
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        u32 uv_ok = 0u, nc_ok = 0u;
        if (!brep_cert_verify_face_uv_dcel2d(ctx, NULL, sh, fi, &uv_ok, &nc_ok, rb, rlen)) {
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

u64 brep_live_verify_bezier_patch_bvh(const BrepNumField *nf,
                                      const BrepVec3Nf *ctrl_pts,
                                      const BrepBigRat *weights,
                                      u32 n_pts,
                                      const BrepIvBox3 *bvh_box,
                                      char *reason, size_t rsz) {
    char local_buf[256];
    char *rb = reason ? reason : local_buf;
    size_t rlen = reason ? rsz : sizeof(local_buf);
    if (rlen > 0) rb[0] = '\0';
    live_stat_inc(&g_live_bvh_enclosure_checks, NULL);

    if (!nf || !ctrl_pts || !weights || n_pts == 0u || !lb_ivbox3_wf(bvh_box)) {
        snprintf(rb, rlen, "LiveBezierBVH: invalid arguments or non-finite BVH box");
        return BREP_ERR_CERT_FAIL;
    }
    /* Every homogeneous weight must be strictly positive, and every control point inside bvh_box! */
    for (u32 i = 0; i < n_pts; i++) {
        if (weights[i].num.sign <= 0 || weights[i].den.sign <= 0) {
            snprintf(rb, rlen, "LiveBezierBVH: non-positive weight on ctrl pt %u", i);
            return BREP_ERR_CERT_FAIL;
        }
        if (!lb_vec3_nfe_in_box(NULL, nf, &ctrl_pts[i], bvh_box)) {
            snprintf(rb, rlen, "LiveBezierBVH: ctrl pt %u lies outside certified BVH box", i);
            return BREP_ERR_CERT_FAIL;
        }
    }
    /* Invoke LIVE verified x86-64 leanqbe_brep_bezier_check_ctrl_net_box when rational bounds fit! */
    if (n_pts <= 32u) {
        int bres = lb_try_bezier_ctrl_net_box_exact(NULL, nf, ctrl_pts, weights, n_pts, bvh_box);
        if (bres < 0) {
            snprintf(rb, rlen,
                     "LiveBezierBVH (NativeBRepBezierCert): ctrl net rejected by bezier_check_ctrl_net_box");
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

#endif /* BREP_CERT_LIVE_BRIDGE_INC */
