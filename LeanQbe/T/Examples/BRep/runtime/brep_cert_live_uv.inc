/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon `uv_loops_ok` Discharge (`brep_cert_live_uv.inc`):
 *   - Thread-safe atomic live-bridge telemetry (`BrepLiveBridgeStats`)
 *   - Fail-closed NULL-guarded verified SysV x86-64 dispatch to:
 *       * `leanqbe_brep_dcel2d_check_all` (`NativeBRepDcel2D`)
 *       * `leanqbe_brep_bezier_check_ctrl_net_box` (`NativeBRepBezierCert`)
 *     with exact pure-C11 parity mirrors of `Src/Dcel2DCert.lean` and
 *     `Src/BezierCert.lean` when unlinked (NEVER no-op stubs!).
 *   - Exact per-face 2D UV trim-loop arrangement builder, simple-loop vertex
 *     uniqueness, LINE/ALG crossing & T-intersection rejection, half-open
 *     `[umin, umax)` ray-winding outer/hole nesting (supporting both u-monotone
 *     and v-monotone algebraic curves), and live `dcel2d_check_all` certification.
 */
#ifndef BREP_CERT_LIVE_UV_INC
#define BREP_CERT_LIVE_UV_INC

#include "brep_superpowers_certs_proto.h"

/* ============================================================================
 * 1. Atomic Live-Bridge Telemetry & Verified x86-64 Extern Dispatch
 * ============================================================================ */

static u64 g_live_dcel2d_uv_checks       = 0ULL;
static u64 g_live_dcel2d_uv_x64_calls    = 0ULL;
static u64 g_live_bvh_enclosure_checks   = 0ULL;
static u64 g_live_bvh_fb64_x64_calls     = 0ULL;
static u64 g_live_bvh_bezier_checks      = 0ULL;
static u64 g_live_bvh_bezier_x64_calls   = 0ULL;
static u64 g_live_face_side_wit_checks   = 0ULL;
static u64 g_live_face_side_ray_samples  = 0ULL;
static u64 g_live_face_side_bsp3d_q      = 0ULL;
static u64 g_live_bsp3d_fastpath_hits    = 0ULL;
static u64 g_live_bsp3d_x64_calls        = 0ULL;

static inline void live_stat_inc(u64 *global_ctr, u64 *rep_ctr) {
    __atomic_fetch_add(global_ctr, 1ULL, __ATOMIC_RELAXED);
    if (rep_ctr) (*rep_ctr)++;
}

void brep_live_bridge_stats(BrepLiveBridgeStats *out) {
    if (!out) return;
    out->dcel2d_uv_checks         = __atomic_load_n(&g_live_dcel2d_uv_checks, __ATOMIC_RELAXED);
    out->dcel2d_uv_x64_calls      = __atomic_load_n(&g_live_dcel2d_uv_x64_calls, __ATOMIC_RELAXED);
    out->bvh_enclosure_checks     = __atomic_load_n(&g_live_bvh_enclosure_checks, __ATOMIC_RELAXED);
    out->bvh_fb64_x64_calls       = __atomic_load_n(&g_live_bvh_fb64_x64_calls, __ATOMIC_RELAXED);
    out->bvh_bezier_checks        = __atomic_load_n(&g_live_bvh_bezier_checks, __ATOMIC_RELAXED);
    out->bvh_bezier_x64_calls     = __atomic_load_n(&g_live_bvh_bezier_x64_calls, __ATOMIC_RELAXED);
    out->face_side_witness_checks = __atomic_load_n(&g_live_face_side_wit_checks, __ATOMIC_RELAXED);
    out->face_side_ray_samples    = __atomic_load_n(&g_live_face_side_ray_samples, __ATOMIC_RELAXED);
    out->face_side_bsp3d_queries  = __atomic_load_n(&g_live_face_side_bsp3d_q, __ATOMIC_RELAXED);
    out->bsp3d_fastpath_hits      = __atomic_load_n(&g_live_bsp3d_fastpath_hits, __ATOMIC_RELAXED);
    out->bsp3d_x64_calls          = __atomic_load_n(&g_live_bsp3d_x64_calls, __ATOMIC_RELAXED);
}

void brep_live_bridge_stats_reset(void) {
    __atomic_store_n(&g_live_dcel2d_uv_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_dcel2d_uv_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_enclosure_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_fb64_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_bezier_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bvh_bezier_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_face_side_wit_checks, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_face_side_ray_samples, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_face_side_bsp3d_q, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bsp3d_fastpath_hits, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_live_bsp3d_x64_calls, 0ULL, __ATOMIC_RELAXED);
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
 * 2. Exact Pure-C11 Parity Fallback for NativeBRepDcel2D & NativeBRepBezierCert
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
    u64 rep = (u64)cyc->rep_he, len = (u64)cyc->cycle_len;
    u64 fid = (u64)cyc->face_id, ori = (u64)cyc->orient;
    u32 cfl = cyc->flags;
    if (rep >= n_he || len < 2ULL || len > n_he || ori > 1ULL) return 0ULL;
    u64 cur = rep, has_conic = 0ULL;
    for (u64 step = 0ULL; step < len; step++) {
        if (cur >= n_he || (u64)hes[cur].face_id != fid) return 0ULL;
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
        if (stars[idx].vert_id != v || stars[idx].star_first != pos || stars[idx].star_deg != deg)
            return 0ULL;
        i64 tx = stars[idx].tx, ty = stars[idx].ty, kp = stars[idx].kappa;
        if (((u64)tx + 1048576ULL) > 2097152ULL || ((u64)ty + 1048576ULL) > 2097152ULL)
            return 0ULL;
        if (((u64)tx | (u64)ty) == 0ULL || ((u64)kp + 1048576ULL) > 2097152ULL)
            return 0ULL;
        u64 he = stars[idx].he_id;
        if (he >= n_he || (u64)hes[he].v_from != v) return 0ULL;
        if (k > 0ULL) {
            if (he == he0 || c11_dcel2d_angle_lt(&stars[idx - 1ULL], &stars[idx]) != 1ULL)
                return 0ULL;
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
        if (hes[tw].curve_id != cid || (hes[tw].flags & 11u) != (fl & 11u)) return BREP_ERR_CERT_FAIL;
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
    if (n_he == 0ULL || n_he > 0x0FFFFFFFULL || n_cycles == 0ULL || n_cycles > 0x0FFFFFFFULL ||
        n_faces == 0ULL || n_faces > 0x0FFFFFFFULL || n_comp == 0ULL || n_comp > 0x0FFFFFFFULL)
        return BREP_ERR_CERT_FAIL;
    u64 sum_he = 0ULL, prev_rep = 0ULL;
    for (u64 c = 0ULL; c < n_cycles; c++) {
        u64 fid = (u64)cycles[c].face_id, rep = (u64)cycles[c].rep_he;
        u64 clen = (u64)cycles[c].cycle_len, ori = (u64)cycles[c].orient;
        u64 enc = (u64)cycles[c].enclosed_face, off = (u64)cycles[c].he_offset;
        u64 cid = (u64)cycles[c].comp_id;
        u32 fl = cycles[c].flags;
        if (fid >= n_faces || cid >= n_comp || off != sum_he || clen > n_he - sum_he)
            return BREP_ERR_CERT_FAIL;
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
    if (n_he == 0ULL || n_he > 0x0FFFFFFFULL || n_verts == 0ULL || n_verts > 0x0FFFFFFFULL)
        return BREP_ERR_CERT_FAIL;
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
    if (nv == 0ULL || nv > 0x0FFFFFFFULL || nhe == 0ULL || nhe > 0x0FFFFFFFULL ||
        (nhe & 1ULL) != 0ULL || nf == 0ULL || nf > 0x0FFFFFFFULL ||
        nc == 0ULL || nc > nv || n_cycles != ncyc) return BREP_ERR_CERT_FAIL;
    if (nv + nf != 1ULL + nc + (nhe >> 1ULL) || ncyc != (nf - 1ULL) + nc)
        return BREP_ERR_CERT_FAIL;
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
    if (((u64)xmin + 1073741824ULL) > 2147483648ULL ||
        ((u64)xmax + 1073741824ULL) > 2147483648ULL ||
        ((u64)ymin + 1073741824ULL) > 2147483648ULL ||
        ((u64)ymax + 1073741824ULL) > 2147483648ULL ||
        ((u64)zmin + 1073741824ULL) > 2147483648ULL ||
        ((u64)zmax + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
    if (xmin > xmax || ymin > ymax || zmin > zmax) return BREP_BEZIER_FAIL;
    for (u64 i = 0ULL; i < n_pts; i++) {
        i64 wx = pts[i].wx, wy = pts[i].wy, wz = pts[i].wz, w = pts[i].w;
        if (((u64)w - 1ULL) >= 1048576ULL) return BREP_BEZIER_FAIL;
        if (((u64)wx + 1073741824ULL) > 2147483648ULL ||
            ((u64)wy + 1073741824ULL) > 2147483648ULL ||
            ((u64)wz + 1073741824ULL) > 2147483648ULL) return BREP_BEZIER_FAIL;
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
    /* [P0-2] Explicit fail-closed NULL guards BEFORE dispatching to verified x86-64! */
    if (!eu || !hes || !cycles || !stars || !faces) return BREP_ERR_CERT_FAIL;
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
    /* [P0-2] Explicit fail-closed NULL guards BEFORE dispatching to verified x86-64! */
    if (!pts || !box || n_pts == 0ULL) return BREP_BEZIER_FAIL;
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
    double sum = 0.0, up = 1.0;
    for (int i = 1; i <= g->deg_u; i++) {
        double vp = 1.0;
        for (int j = 0; j <= g->deg_v; j++) {
            if (!nfe_is_zero(&g->c[i][j]))
                sum += (double)i * nfe_to_double(nf, &g->c[i][j]) * up * vp;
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

static bool lb_scale_tangent_i64(double dx, double dy, i64 *tx_out, i64 *ty_out) {
    if (!isfinite(dx) || !isfinite(dy)) return false;
    double adx = fabs(dx), ady = fabs(dy);
    double m = (adx > ady) ? adx : ady;
    if (!(m > 0.0)) return false;
    const double S = 524288.0;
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
    *tx_out = tx; *ty_out = ty;
    return true;
}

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
    *raw_dx = dx; *raw_dy = dy;
    return lb_scale_tangent_i64(dx, dy, tx, ty);
}

static i32 lb_loop_geom_orient(const BrepNumField *nf, const BrepUvLoop *lp) {
    return lb_loop_geom_orient_exact(nf, lp);
}

/* [R182-P1-2] Exact algebraic 2D segment proper-crossing, T-intersection, tangency, and overlap
 * detector (ZERO 7-sample double heuristic, ZERO 1e-12 deg > 1 fallback!). */
static bool lb_uv_segs_cross_or_overlap(BrepCtx *ctx, const BrepNumField *nf,
                                        const BrepUvSeg *a, const BrepUvSeg *b,
                                        bool adjacent_in_loop) {
    if (a->kind == BREP_UV_SEG_ALG || b->kind == BREP_UV_SEG_ALG) {
        return lb_alg_segs_cross_exact(nf, a, b, adjacent_in_loop);
    }
    return lb_linear_segs_cross_exact(ctx, nf, a, b, adjacent_in_loop);
}

/* Exact comparison of a u-monotone segment's v(uq) against vq (returns +1 if v(uq) > vq,
 * -1 if v(uq) < vq, 0 if on-curve/unresolved). Works for ANY nf->deg >= 1 AND irrational uq! */
static i32 lb_seg_cmp_v_at_ra(const BrepNumField *nf, const BrepUvSeg *e,
                              const BrepRealAlg *uq, const BrepRealAlg *vq) {
    u32 d = nf->deg;
    if (e->kind != BREP_UV_SEG_ALG) {
        bool res_ok = true;
        i32 ori = lb_ra_orient2d(nf, &e->u0, &e->v0, &e->u1, &e->v1, uq, vq, &res_ok);
        if (!res_ok || ori == 0) return 0;
        bool goes_right = (ra_cmp(nf, &e->u0, &e->u1) < 0);
        return goes_right ? -ori : ori;
    }
    if (uq->is_nf) {
        BrepRealAlg vseg; ra_init(&vseg, d);
        bool ok = lb_alg_eval_v_at_nfe_exact(&vseg, nf, e, &uq->val);
        i32 cv = ok ? ra_cmp(nf, &vseg, vq) : 0;
        ra_clear(&vseg);
        return cv;
    }
    /* Genuinely irrational uq strictly inside (umin, umax): exact certified interval check! */
    const BrepRealAlg *umin = (ra_cmp(nf, &e->u0, &e->u1) <= 0) ? &e->u0 : &e->u1;
    const BrepRealAlg *umax = (ra_cmp(nf, &e->u0, &e->u1) <= 0) ? &e->u1 : &e->u0;
    BrepRealAlg ur; ra_init(&ur, d); ra_copy(&ur, uq);
    ra_refine_bits(nf, &ur, 40);
    BrepBigRat th_lo, th_hi, th_mid, ulo, uhi;
    br_init(&th_lo); br_init(&th_hi); br_init(&th_mid); br_init(&ulo); br_init(&uhi);
    br_copy(&th_lo, &nf->theta_lo); br_copy(&th_hi, &nf->theta_hi);
    i32 slo = (d > 1u) ? nf_eval_minpoly_sgn(nf, &th_lo) : 0;
    i32 side = 0;
    for (int it = 0; it < 48; it++) {
        lb_ra_get_rat_bounds(nf, &ur, &th_lo, &th_hi, &ulo, &uhi);
        BrepRealAlg rl, rh; ra_init(&rl, d); ra_init(&rh, d);
        ra_set_rat(&rl, nf, &ulo); ra_set_rat(&rh, nf, &uhi);
        bool in_ok = (ra_cmp(nf, &rl, umin) > 0 && ra_cmp(nf, &rh, umax) < 0);
        ra_clear(&rl); ra_clear(&rh);
        if (in_ok) {
            side = lb_seg_certified_side_of_val_on_iv(nf, e, e->curve_g, &ulo, &uhi, vq);
            if (side != 0) break;
        }
        if (!ur.is_nf && ur.poly) ra_bisect_once(nf, &ur);
        if (d > 1u && br_cmp(&th_lo, &th_hi) < 0) {
            br_mid(&th_mid, &th_lo, &th_hi);
            i32 sm = nf_eval_minpoly_sgn(nf, &th_mid);
            if (sm == 0) { br_copy(&th_lo, &th_mid); br_copy(&th_hi, &th_mid); }
            else if (sm == slo) br_copy(&th_lo, &th_mid);
            else                br_copy(&th_hi, &th_mid);
        }
    }
    br_clear(&th_lo); br_clear(&th_hi); br_clear(&th_mid);
    br_clear(&ulo); br_clear(&uhi); ra_clear(&ur);
    return side;
}

/* Exact upward (+v) ray winding contribution of a v-monotone BREP_UV_SEG_ALG arc `e` at x = uq!
 * Returns false if (uq, vq) lies ON `e` (or cannot be resolved); otherwise adds exact crossing
 * count to `*winding_io` using the same half-open u >= uq rule as u-monotone segments! */
static bool lb_v_mono_alg_upward_ray_winding(const BrepNumField *nf, const BrepUvSeg *e,
                                             const BrepRealAlg *uq, const BrepRealAlg *vq,
                                             int *winding_io) {
    if (!e || e->kind != BREP_UV_SEG_ALG || e->u_monotone || !e->curve_g) return false;
    u32 d = nf->deg;
    const BrepRealAlg *vmin = (ra_cmp(nf, &e->v0, &e->v1) <= 0) ? &e->v0 : &e->v1;
    const BrepRealAlg *vmax = (ra_cmp(nf, &e->v0, &e->v1) <= 0) ? &e->v1 : &e->v0;
    bool goes_up = (ra_cmp(nf, &e->v0, &e->v1) < 0);

    BrepPoly1 fv; p1_init(&fv, d);
    bool have_fv = false;
    if (uq->is_nf) {
        p2_eval_u_nf(&fv, nf, e->curve_g, &uq->val);
        have_fv = true;
    } else if (uq->poly && uq->poly->deg > 0) {
        p2_resultant_u_poly1(&fv, nf, uq->poly, e->curve_g);
        have_fv = true;
    }
    if (!have_fv || fv.deg < 0) { p1_clear(&fv); return false; }

    /* Collect all real roots v_k of F(uq, v) = 0 lying on `e`'s selected branch */
    BrepRealAlg part[BREP_POLY1_MAX_DEG + 4];
    for (int i = 0; i < BREP_POLY1_MAX_DEG + 4; i++) ra_init(&part[i], d);
    int n_part = 0;
    bool ok = lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, vmin) &&
              lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, vmax);
    if (ok && fv.deg > 0) {
        BrepRealAlg vrts[BREP_POLY1_MAX_DEG];
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_init(&vrts[i], d);
        int nv = lb_p1_all_real_roots(nf, &fv, vrts, BREP_POLY1_MAX_DEG);
        for (int i = 0; i < nv && ok; i++) {
            if (ra_cmp(nf, &vrts[i], vmin) > 0 && ra_cmp(nf, &vrts[i], vmax) < 0) {
                if (lb_point_on_monotone_seg_branch(nf, e, uq, &vrts[i])) {
                    if (ra_cmp(nf, &vrts[i], vq) == 0) { ok = false; break; }
                    if (!lb_ra_insert_sorted_uniq(nf, part, &n_part, BREP_POLY1_MAX_DEG + 4, &vrts[i]))
                        ok = false;
                }
            }
        }
        for (int i = 0; i < BREP_POLY1_MAX_DEG; i++) ra_clear(&vrts[i]);
    }
    p1_clear(&fv);

    if (ok && n_part >= 2) {
        /* Compute exact sign of (u(v) - uq) on each open sub-interval (part[i], part[i+1])! */
        i32 sub_sgn[BREP_POLY1_MAX_DEG + 4];
        BrepBigRat qi; br_init(&qi);
        BrepRealAlg ui; ra_init(&ui, d);
        for (int i = 0; i + 1 < n_part && ok; i++) {
            ra_rational_between(&qi, nf, &part[i], &part[i + 1]);
            if (!lb_alg_eval_seg_monotone_all_R(&ui, nf, e, &qi)) {
                ok = false;
                break;
            }
            sub_sgn[i] = ra_cmp(nf, &ui, uq);
            if (sub_sgn[i] == 0) ok = false;
        }
        br_clear(&qi); ra_clear(&ui);

        /* Each interior crossing part[k] (1 <= k <= n_part - 2) with part[k] > vq contributes
         * when sub_sgn[k-1] != sub_sgn[k]; endpoints at u == uq follow half-open u >= uq rule! */
        if (ok) {
            for (int k = 1; k + 1 < n_part; k++) {
                if (ra_cmp(nf, &part[k], vq) <= 0) continue;
                i32 s_before = goes_up ? sub_sgn[k - 1] : sub_sgn[k];
                i32 s_after  = goes_up ? sub_sgn[k]     : sub_sgn[k - 1];
                if (s_before < 0 && s_after > 0) *winding_io -= 1; /* Left-to-right above vq */
                if (s_before > 0 && s_after < 0) *winding_io += 1; /* Right-to-left above vq */
            }
            /* Endpoint part[0] == vmin (u == uq, vmin > vq): counts iff adjacent sub-interval is u > uq! */
            if (ra_cmp(nf, vmin, vq) > 0) {
                const BrepRealAlg *u_at_vmin = goes_up ? &e->u0 : &e->u1;
                if (ra_cmp(nf, u_at_vmin, uq) == 0 && sub_sgn[0] > 0) {
                    *winding_io += (goes_up ? -1 : 1);
                }
            }
            /* Endpoint part[n_part-1] == vmax (u == uq, vmax > vq): counts iff adjacent sub-interval is u > uq! */
            if (ra_cmp(nf, vmax, vq) > 0) {
                const BrepRealAlg *u_at_vmax = goes_up ? &e->u1 : &e->u0;
                if (ra_cmp(nf, u_at_vmax, uq) == 0 && sub_sgn[n_part - 2] > 0) {
                    *winding_io += (goes_up ? 1 : -1);
                }
            }
        }
    }

    for (int i = 0; i < BREP_POLY1_MAX_DEG + 4; i++) ra_clear(&part[i]);
    return ok;
}

/* [R182-P1-2 / P1-3] 100% Exact algebraic half-open upward ray-crossing point-in-single-loop test
 * (+1 inside, 0 on boundary/unresolved, -1 outside) across ALL loop types (LINE, pure u-mono ALG,
 * pure v-mono ALG, AND mixed u+v ALG) and ANY nf->deg >= 1 (ZERO double on_eps = 1e-11 fallback!). */
static i32 lb_point_in_single_loop_ra(const BrepNumField *nf, const BrepUvLoop *lp,
                                      const BrepRealAlg *uq, const BrepRealAlg *vq,
                                      bool is_ccw) {
    bool has_v_mono_alg = false;
    bool has_u_mono_alg = false;
    for (u32 i = 0; i < lp->n_segs; i++) {
        if (lp->segs[i].kind == BREP_UV_SEG_ALG) {
            if (lp->segs[i].u_monotone) has_u_mono_alg = true;
            else                        has_v_mono_alg = true;
        }
    }
    if (has_v_mono_alg && !has_u_mono_alg) {
        /* Pure v-monotone ALG + LINE loop: exact horizontal +u ray using half-open [vmin, vmax)! */
        int winding = 0;
        for (u32 i = 0; i < lp->n_segs; i++) {
            const BrepUvSeg *e = &lp->segs[i];
            if (lb_ra_pt_eq(nf, uq, vq, &e->u0, &e->v0) || lb_ra_pt_eq(nf, uq, vq, &e->u1, &e->v1))
                return 0;
            i32 cv0 = ra_cmp(nf, vq, &e->v0);
            i32 cv1 = ra_cmp(nf, vq, &e->v1);
            if ((cv0 < 0 && cv1 < 0) || (cv0 > 0 && cv1 > 0)) continue;
            if (cv0 == 0 && cv1 == 0) {
                i32 cu0 = ra_cmp(nf, uq, &e->u0), cu1 = ra_cmp(nf, uq, &e->u1);
                if ((cu0 >= 0 && cu1 <= 0) || (cu0 <= 0 && cu1 >= 0)) return 0;
                continue;
            }
            bool goes_up = (ra_cmp(nf, &e->v0, &e->v1) < 0);
            const BrepRealAlg *vmin = goes_up ? &e->v0 : &e->v1;
            const BrepRealAlg *vmax = goes_up ? &e->v1 : &e->v0;
            if (ra_cmp(nf, vq, vmin) < 0 || ra_cmp(nf, vq, vmax) >= 0) continue;
            if (e->kind != BREP_UV_SEG_ALG) {
                bool res_ok = true;
                i32 ori = lb_ra_orient2d(nf, &e->u0, &e->v0, &e->u1, &e->v1, uq, vq, &res_ok);
                if (!res_ok || ori == 0) return 0;
                if (goes_up && ori > 0)  winding += 1;
                if (!goes_up && ori < 0) winding -= 1;
            } else {
                BrepUvSeg sw; BrepPoly2 swp;
                lb_seg_make_swapped(&sw, &swp, nf, e);
                i32 cu = lb_seg_cmp_v_at_ra(nf, &sw, vq, uq);
                lb_seg_clear_swapped(&sw, &swp);
                if (cu == 0) return 0;
                if (cu > 0) winding += (goes_up ? 1 : -1);
            }
        }
        int inside = is_ccw ? (winding > 0) : (winding < 0);
        return inside ? 1 : -1;
    }

    /* General upward (+v) ray: handles pure LINE, pure u-mono ALG, AND mixed u+v ALG! */
    int winding = 0;
    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        if (lb_ra_pt_eq(nf, uq, vq, &e->u0, &e->v0) || lb_ra_pt_eq(nf, uq, vq, &e->u1, &e->v1))
            return 0;
        if (e->kind == BREP_UV_SEG_ALG && !e->u_monotone) {
            if (!lb_v_mono_alg_upward_ray_winding(nf, e, uq, vq, &winding)) return 0;
            continue;
        }
        i32 cu0 = ra_cmp(nf, uq, &e->u0);
        i32 cu1 = ra_cmp(nf, uq, &e->u1);
        if ((cu0 < 0 && cu1 < 0) || (cu0 > 0 && cu1 > 0)) continue;
        if (cu0 == 0 && cu1 == 0) {
            i32 cv0 = ra_cmp(nf, vq, &e->v0), cv1 = ra_cmp(nf, vq, &e->v1);
            if ((cv0 >= 0 && cv1 <= 0) || (cv0 <= 0 && cv1 >= 0)) return 0;
            continue;
        }
        bool goes_right = (ra_cmp(nf, &e->u0, &e->u1) < 0);
        const BrepRealAlg *umin = goes_right ? &e->u0 : &e->u1;
        const BrepRealAlg *umax = goes_right ? &e->u1 : &e->u0;
        if (ra_cmp(nf, uq, umin) < 0 || ra_cmp(nf, uq, umax) >= 0) continue;
        i32 cv = lb_seg_cmp_v_at_ra(nf, e, uq, vq);
        if (cv == 0) return 0;
        if (cv > 0) winding += (goes_right ? -1 : 1);
    }
    int inside = is_ccw ? (winding > 0) : (winding < 0);
    return inside ? 1 : -1;
}

/* Classify a hole segment against a target loop using 100% exact rational/algebraic samples! */
static i32 lb_classify_seg_in_loop(const BrepNumField *nf, const BrepUvSeg *seg,
                                   const BrepUvLoop *target, bool target_ccw) {
    u32 d = nf->deg;
    if (seg->kind == BREP_UV_SEG_ALG && seg->curve_g) {
        /* Try exact midpoint (mid_param, mid_val) first, then exact rational samples on both halves! */
        BrepRealAlg mp_ra; ra_init(&mp_ra, d); ra_set_rat(&mp_ra, nf, &seg->mid_param);
        i32 c0 = seg->u_monotone
            ? lb_point_in_single_loop_ra(nf, target, &mp_ra, &seg->mid_val, target_ccw)
            : lb_point_in_single_loop_ra(nf, target, &seg->mid_val, &mp_ra, target_ccw);
        if (c0 != 0) { ra_clear(&mp_ra); return c0; }

        const BrepRealAlg *p0 = seg->u_monotone ? &seg->u0 : &seg->v0;
        const BrepRealAlg *p1 = seg->u_monotone ? &seg->u1 : &seg->v1;
        const BrepRealAlg *pmin = (ra_cmp(nf, p0, p1) <= 0) ? p0 : p1;
        const BrepRealAlg *pmax = (ra_cmp(nf, p0, p1) <= 0) ? p1 : p0;
        const BrepRealAlg *ivs[2][2] = { { pmin, &mp_ra }, { &mp_ra, pmax } };
        BrepBigRat q; br_init(&q);
        BrepRealAlg q_ra, dep; ra_init(&q_ra, d); ra_init(&dep, d);
        i32 ans = 0;
        for (int k = 0; k < 2 && ans == 0; k++) {
            if (ra_cmp(nf, ivs[k][0], ivs[k][1]) < 0) {
                ra_rational_between(&q, nf, ivs[k][0], ivs[k][1]);
                if (lb_alg_eval_seg_monotone_all_R(&dep, nf, seg, &q)) {
                    ra_set_rat(&q_ra, nf, &q);
                    ans = seg->u_monotone
                        ? lb_point_in_single_loop_ra(nf, target, &q_ra, &dep, target_ccw)
                        : lb_point_in_single_loop_ra(nf, target, &dep, &q_ra, target_ccw);
                }
            }
        }
        br_clear(&q); ra_clear(&q_ra); ra_clear(&dep); ra_clear(&mp_ra);
        return ans;
    }

    /* Exact LINE / POLE interior sampling (ZERO double on_eps fallback!) */
    BrepNfElem u0n, v0n, u1n, v1n;
    nfe_init(&u0n, d); nfe_init(&v0n, d); nfe_init(&u1n, d); nfe_init(&v1n, d);
    bool exact_ep = lb_ra_as_exact_nfe(&u0n, d, &seg->u0) && lb_ra_as_exact_nfe(&v0n, d, &seg->v0) &&
                    lb_ra_as_exact_nfe(&u1n, d, &seg->u1) && lb_ra_as_exact_nfe(&v1n, d, &seg->v1);
    if (exact_ep) {
        static const i64 num_t[3] = { 1, 3, 5 };
        static const i64 den_t[3] = { 2, 8, 8 };
        BrepNfElem tk, onem, a1, a2, pu, pv;
        nfe_init(&tk, d); nfe_init(&onem, d); nfe_init(&a1, d); nfe_init(&a2, d);
        nfe_init(&pu, d); nfe_init(&pv, d);
        BrepRealAlg pu_ra, pv_ra; ra_init(&pu_ra, d); ra_init(&pv_ra, d);
        i32 ans = 0;
        for (int k = 0; k < 3 && ans == 0; k++) {
            nfe_set_i64(&tk, d, num_t[k], den_t[k]);
            nfe_set_i64(&onem, d, den_t[k] - num_t[k], den_t[k]);
            nfe_mul(&a1, nf, &onem, &u0n); nfe_mul(&a2, nf, &tk, &u1n); nfe_add(&pu, nf, &a1, &a2);
            nfe_mul(&a1, nf, &onem, &v0n); nfe_mul(&a2, nf, &tk, &v1n); nfe_add(&pv, nf, &a1, &a2);
            ra_set_nf(&pu_ra, nf, &pu); ra_set_nf(&pv_ra, nf, &pv);
            ans = lb_point_in_single_loop_ra(nf, target, &pu_ra, &pv_ra, target_ccw);
        }
        nfe_clear(&tk); nfe_clear(&onem); nfe_clear(&a1); nfe_clear(&a2);
        nfe_clear(&pu); nfe_clear(&pv); ra_clear(&pu_ra); ra_clear(&pv_ra);
        nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);
        return ans;
    }
    nfe_clear(&u0n); nfe_clear(&v0n); nfe_clear(&u1n); nfe_clear(&v1n);

    /* LINE with irrational endpoint: pick exact rational coordinate on the non-degenerate axis */
    if (ra_cmp(nf, &seg->u0, &seg->u1) != 0) {
        const BrepRealAlg *umin = (ra_cmp(nf, &seg->u0, &seg->u1) < 0) ? &seg->u0 : &seg->u1;
        const BrepRealAlg *umax = (ra_cmp(nf, &seg->u0, &seg->u1) < 0) ? &seg->u1 : &seg->u0;
        BrepBigRat q; br_init(&q); ra_rational_between(&q, nf, umin, umax);
        BrepRealAlg q_ra, v_ra; ra_init(&q_ra, d); ra_init(&v_ra, d);
        ra_set_rat(&q_ra, nf, &q);
        i32 ans = 0;
        if (lb_seg_eval_v_exact_rat(&v_ra, nf, seg, &q)) {
            ans = lb_point_in_single_loop_ra(nf, target, &q_ra, &v_ra, target_ccw);
        }
        br_clear(&q); ra_clear(&q_ra); ra_clear(&v_ra);
        if (ans != 0) return ans;
    } else if (ra_cmp(nf, &seg->v0, &seg->v1) != 0) {
        const BrepRealAlg *vmin = (ra_cmp(nf, &seg->v0, &seg->v1) < 0) ? &seg->v0 : &seg->v1;
        const BrepRealAlg *vmax = (ra_cmp(nf, &seg->v0, &seg->v1) < 0) ? &seg->v1 : &seg->v0;
        BrepBigRat q; br_init(&q); ra_rational_between(&q, nf, vmin, vmax);
        BrepRealAlg q_ra; ra_init(&q_ra, d); ra_set_rat(&q_ra, nf, &q);
        i32 ans = lb_point_in_single_loop_ra(nf, target, &seg->u0, &q_ra, target_ccw);
        br_clear(&q); ra_clear(&q_ra);
        if (ans != 0) return ans;
    }
    return 0;
}

static bool lb_check_face_uv_no_cross_and_nesting(BrepCtx *ctx, const BrepNumField *nf,
                                                  const BrepFace *f, char *reason, size_t rsz) {
    /* 1. Pairwise non-crossing check (LINE & ALG, X-crossings, T-intersections, & overlaps) */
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

    /* 2. Hole-inside-outer & hole-disjointness (checked at BOTH vertices and interior samples!) */
    for (u32 h = 1u; h < f->n_loops; h++) {
        const BrepUvLoop *hlp = &f->loops[h];
        bool found_strict_inside = false;
        for (u32 i = 0; i < hlp->n_segs; i++) {
            i32 cls = lb_classify_seg_in_loop(nf, &hlp->segs[i], &f->loops[0], true);
            if (cls < 0) {
                snprintf(reason, rsz,
                         "LiveUV: hole loop %u seg %u lies outside outer CCW loop", h, i);
                return false;
            }
            if (cls > 0) found_strict_inside = true;
            /* [P1-3] Exact algebraic vertex check against outer & every other hole h2 != h
             * (ZERO double on_eps = 1e-11 tolerance: catches -1e-12 exterior hole vertices!) */
            if (lb_point_in_single_loop_ra(nf, &f->loops[0], &hlp->segs[i].u0, &hlp->segs[i].v0, true) < 0) {
                snprintf(reason, rsz,
                         "LiveUV: hole loop %u vert %u lies outside outer CCW loop", h, i);
                return false;
            }
            for (u32 h2 = 1u; h2 < f->n_loops; h2++) {
                if (h2 == h) continue;
                i32 c2_seg = lb_classify_seg_in_loop(nf, &hlp->segs[i], &f->loops[h2], false);
                i32 c2_vrt = lb_point_in_single_loop_ra(nf, &f->loops[h2], &hlp->segs[i].u0, &hlp->segs[i].v0, false);
                if (c2_seg > 0 || c2_vrt > 0) {
                    snprintf(reason, rsz,
                             "LiveUV: hole loop %u overlaps or nests inside hole loop %u", h, h2);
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

static bool brep_cert_verify_face_uv_dcel2d(BrepCtx *ctx, BrepCertReport *report,
                                            const BrepShell *sh, u32 face_idx,
                                            u32 *uv_ok_out, u32 *no_cross_ok_out,
                                            char *reason, size_t rsz) {
    if (uv_ok_out) *uv_ok_out = 0u;
    if (no_cross_ok_out) *no_cross_ok_out = 0u;
    if (!sh || !sh->faces || !sh->surfs || face_idx >= sh->n_faces) {
        snprintf(reason, rsz, "LiveUV: invalid shell or face index %u", face_idx);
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
            snprintf(reason, rsz, "LiveUV: face %u loop[%u] invalid n_segs=%u",
                     face_idx, l, lp->n_segs);
            return false;
        }
        total_segs += lp->n_segs;
        for (u32 i = 0; i < lp->n_segs; i++) {
            u32 ni = (i + 1u == lp->n_segs) ? 0u : (i + 1u);
            const BrepUvSeg *s0 = &lp->segs[i];
            const BrepUvSeg *s1 = &lp->segs[ni];
            if (ra_cmp(&sh->nf, &s0->u1, &s1->u0) != 0 ||
                ra_cmp(&sh->nf, &s0->v1, &s1->v0) != 0) {
                snprintf(reason, rsz, "LiveUV: face %u loop[%u] unclosed between seg %u and %u",
                         face_idx, l, i, ni);
                return false;
            }
            if (ra_cmp(&sh->nf, &s0->u0, &s0->u1) == 0 &&
                ra_cmp(&sh->nf, &s0->v0, &s0->v1) == 0) {
                snprintf(reason, rsz, "LiveUV: face %u loop[%u] zero-length UV segment %u",
                         face_idx, l, i);
                return false;
            }
        }
        /* [P1-2] Exact 2k-ray CCW cyclic star non-crossing check at any repeated UV pinch vertex
         * within loop l: valid tangent hole-to-boundary kisses (T54/T56) have unlinked interior
         * wedges (succ(O_a) == R_a in strict CCW star order), whereas self-crossing / figure-8
         * shared-vertex bowties (E4.7) interleave (succ(O_a) != R_a) and fail closed! */
        for (u32 i = 0; i < lp->n_segs; i++) {
            /* Count visits to vertex lp->segs[i].(u0, v0) (only process first occurrence) */
            bool seen_before = false;
            for (u32 p = 0; p < i; p++) {
                if (ra_cmp(&sh->nf, &lp->segs[p].u0, &lp->segs[i].u0) == 0 &&
                    ra_cmp(&sh->nf, &lp->segs[p].v0, &lp->segs[i].v0) == 0) {
                    seen_before = true;
                    break;
                }
            }
            if (seen_before) continue;
            u32 visits[16];
            u32 n_vis = 0u;
            for (u32 j = i; j < lp->n_segs; j++) {
                if (ra_cmp(&sh->nf, &lp->segs[j].u0, &lp->segs[i].u0) == 0 &&
                    ra_cmp(&sh->nf, &lp->segs[j].v0, &lp->segs[i].v0) == 0) {
                    if (n_vis >= 16u) {
                        snprintf(reason, rsz,
                                 "LiveUV: face %u loop[%u] excessive pinch multiplicity at vert %u",
                                 face_idx, l, i);
                        return false;
                    }
                    visits[n_vis++] = j;
                }
            }
            if (n_vis >= 2u) {
                /* Build all 2*n_vis outgoing rays: 2*a = O_a (fwd), 2*a+1 = R_a (rev prev) */
                BrepDcel2DStarEntry rays[32];
                u32 nr = 2u * n_vis;
                for (u32 a = 0; a < n_vis; a++) {
                    u32 vi = visits[a];
                    u32 pi = (vi == 0u) ? (lp->n_segs - 1u) : (vi - 1u);
                    double dx0 = 0.0, dy0 = 0.0, dx1 = 0.0, dy1 = 0.0;
                    i64 tx0 = 0, ty0 = 0, kp0 = 0, tx1 = 0, ty1 = 0, kp1 = 0;
                    if (!lb_seg_tangent_kappa(&sh->nf, &lp->segs[vi], false,
                                              &dx0, &dy0, &tx0, &ty0, &kp0) ||
                        !lb_seg_tangent_kappa(&sh->nf, &lp->segs[pi], true,
                                              &dx1, &dy1, &tx1, &ty1, &kp1)) {
                        snprintf(reason, rsz,
                                 "LiveUV: face %u loop[%u] degenerate pinch tangent at vert %u",
                                 face_idx, l, vi);
                        return false;
                    }
                    rays[2u * a]      = (BrepDcel2DStarEntry){ 0ULL, (u64)(2u * a),      0ULL, nr, tx0, ty0, kp0, 0ULL };
                    rays[2u * a + 1u] = (BrepDcel2DStarEntry){ 0ULL, (u64)(2u * a + 1u), 0ULL, nr, tx1, ty1, kp1, 0ULL };
                }
                /* Insertion-sort rays in strict CCW order via verified angle_lt */
                for (u32 a = 1u; a < nr; a++) {
                    BrepDcel2DStarEntry key = rays[a];
                    u32 b = a;
                    while (b > 0u && c11_dcel2d_angle_lt(&key, &rays[b - 1u]) == 1ULL) {
                        rays[b] = rays[b - 1u];
                        b--;
                    }
                    rays[b] = key;
                }
                /* Verify strict ordering (no coinciding rays) AND succ(O_a) == R_a for every visit! */
                for (u32 a = 0; a < nr; a++) {
                    u32 na = (a + 1u == nr) ? 0u : (a + 1u);
                    if (a + 1u < nr && c11_dcel2d_angle_lt(&rays[a], &rays[a + 1u]) != 1ULL) {
                        snprintf(reason, rsz,
                                 "LiveUV: face %u loop[%u] overlapping pinch rays at vert %u",
                                 face_idx, l, i);
                        return false;
                    }
                    if ((rays[a].he_id & 1ULL) == 0ULL) {
                        if (rays[na].he_id != rays[a].he_id + 1ULL) {
                            snprintf(reason, rsz,
                                     "LiveUV: face %u loop[%u] self-crossing pinch/bowtie at vert %u",
                                     face_idx, l, i);
                            return false;
                        }
                    }
                }
            }
        }
    }

    u32 n_loops = f->n_loops;
    u32 n_verts = total_segs;
    u32 n_he    = 2u * total_segs;
    u32 n_faces = 1u + n_loops;
    u32 n_cyc   = 2u * n_loops;
    u32 n_comp  = n_loops;

    BrepDcel2DHe         stk_hes[64];
    BrepDcel2DCycle      stk_cycs[16];
    BrepDcel2DStarEntry  stk_stars[64];
    BrepDcel2DMergeEntry stk_faces[9];
    i32                  stk_gori[8];

    BrepDcel2DHe         *hes   = (n_he <= 64u)   ? stk_hes   : (BrepDcel2DHe *)xcalloc(n_he, sizeof(BrepDcel2DHe));
    BrepDcel2DCycle      *cycs  = (n_cyc <= 16u)  ? stk_cycs  : (BrepDcel2DCycle *)xcalloc(n_cyc, sizeof(BrepDcel2DCycle));
    BrepDcel2DStarEntry  *stars = (n_he <= 64u)   ? stk_stars : (BrepDcel2DStarEntry *)xcalloc(n_he, sizeof(BrepDcel2DStarEntry));
    BrepDcel2DMergeEntry *faces = (n_faces <= 9u) ? stk_faces : (BrepDcel2DMergeEntry *)xcalloc(n_faces, sizeof(BrepDcel2DMergeEntry));
    i32                  *gori  = (n_loops <= 8u) ? stk_gori  : (i32 *)xcalloc(n_loops, sizeof(i32));
    if (!hes || !cycs || !stars || !faces || !gori) {
        if (hes != stk_hes)     free(hes);
        if (stars != stk_stars) free(stars);
        if (cycs != stk_cycs)   free(cycs);
        if (faces != stk_faces) free(faces);
        if (gori != stk_gori)   free(gori);
        snprintf(reason, rsz, "LiveUV: OOM allocating DCEL2D scratch buffers");
        return false;
    }

    bool build_ok = true;
    for (u32 l = 0; l < n_loops; l++) {
        gori[l] = lb_loop_geom_orient(&sh->nf, &f->loops[l]);
        if (gori[l] < 0) {
            snprintf(reason, rsz, "LiveUV: face %u loop[%u] degenerate zero UV signed area",
                     face_idx, l);
            build_ok = false;
            break;
        }
    }

    u32 v_base = 0u, he_base = 0u;
    for (u32 l = 0; l < n_loops && build_ok; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        u32 m = lp->n_segs;
        u32 fwd_base = he_base, tw_base = he_base + m;
        u32 fwd_ori = (u32)gori[l], tw_ori = 1u - fwd_ori;
        u32 fwd_fid = 1u, tw_fid = (l == 0u) ? 0u : (1u + l);
        bool loop_has_conic = false;

        for (u32 i = 0; i < m; i++) {
            u32 v_cur = v_base + i;
            u32 v_nxt = v_base + ((i + 1u == m) ? 0u : (i + 1u));
            u32 h_fwd = fwd_base + i, h_tw = tw_base + i;
            u32 h_fwd_next = fwd_base + ((i + 1u == m) ? 0u : (i + 1u));
            u32 h_fwd_prev = fwd_base + ((i == 0u) ? (m - 1u) : (i - 1u));
            u32 h_tw_next  = tw_base + ((i == 0u) ? (m - 1u) : (i - 1u));
            u32 h_tw_prev  = tw_base + ((i + 1u == m) ? 0u : (i + 1u));
            bool is_conic = (lp->segs[i].kind == BREP_UV_SEG_ALG);
            if (is_conic) loop_has_conic = true;
            u32 base_fl = BREP_DCEL2D_HE_ACTIVE | (is_conic ? BREP_DCEL2D_HE_CONIC : 0u);
            hes[h_fwd] = (BrepDcel2DHe){
                v_cur, v_nxt, h_tw, h_fwd_next, h_fwd_prev, fwd_fid, v_cur,
                base_fl | (fwd_ori ? BREP_DCEL2D_HE_OUTER_CYCLE : 0u)
            };
            hes[h_tw] = (BrepDcel2DHe){
                v_nxt, v_cur, h_fwd, h_tw_next, h_tw_prev, tw_fid, v_cur,
                base_fl | (tw_ori ? BREP_DCEL2D_HE_OUTER_CYCLE : 0u)
            };
        }

        u32 cyc_conic = loop_has_conic ? BREP_DCEL2D_CYC_HAS_CONIC : 0u;
        cycs[2u * l] = (BrepDcel2DCycle){
            fwd_fid, fwd_base, m, fwd_ori, (l == 0u) ? fwd_fid : tw_fid, cyc_conic, fwd_base, l
        };
        cycs[2u * l + 1u] = (BrepDcel2DCycle){
            tw_fid, tw_base, m, tw_ori, tw_fid,
            cyc_conic | ((l == 0u) ? BREP_DCEL2D_CYC_UNBOUNDED : 0u), tw_base, l
        };

        for (u32 i = 0; i < m; i++) {
            u32 v_cur = v_base + i;
            u32 prev_i = (i == 0u) ? (m - 1u) : (i - 1u);
            u32 he_out = fwd_base + i, he_bck = tw_base + prev_i;
            double dx0 = 0.0, dy0 = 0.0, dx1 = 0.0, dy1 = 0.0;
            i64 tx0 = 0, ty0 = 0, kp0 = 0, tx1 = 0, ty1 = 0, kp1 = 0;
            if (!lb_seg_tangent_kappa(&sh->nf, &lp->segs[i], false, &dx0, &dy0, &tx0, &ty0, &kp0) ||
                !lb_seg_tangent_kappa(&sh->nf, &lp->segs[prev_i], true, &dx1, &dy1, &tx1, &ty1, &kp1)) {
                snprintf(reason, rsz, "LiveUV: face %u loop[%u] degenerate tangent at vert %u",
                         face_idx, l, i);
                build_ok = false;
                break;
            }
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
                stars[2u * v_cur] = e0; stars[2u * v_cur + 1u] = e1;
            } else {
                stars[2u * v_cur] = e1; stars[2u * v_cur + 1u] = e0;
            }
        }
        v_base += m; he_base += 2u * m;
    }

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

    if (hes != stk_hes)     free(hes);
    if (stars != stk_stars) free(stars);
    if (cycs != stk_cycs)   free(cycs);
    if (faces != stk_faces) free(faces);
    if (gori != stk_gori)   free(gori);

    if (!dcel_ok) return false;
    if (uv_ok_out) *uv_ok_out = 1u;
    if (!lb_check_face_uv_no_cross_and_nesting(ctx, &sh->nf, f, reason, rsz)) return false;
    if (no_cross_ok_out) *no_cross_ok_out = 1u;
    return true;
}

#endif /* BREP_CERT_LIVE_UV_INC */
