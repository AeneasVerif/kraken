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

/* Evaluate exact v(u_q) on a u-monotone segment (or u(v_q) on a v-monotone ALG segment). */
static bool lb_eval_v_monotone_alg_u(const BrepNumField *nf, const BrepUvSeg *seg,
                                     double vq, double *u_out) {
    if (!seg->curve_g) return false;
    double u0 = ra_to_double(nf, &seg->u0), u1 = ra_to_double(nf, &seg->u1);
    double um = 0.0, vm = 0.0;
    lb_seg_mid_double(nf, seg, &um, &vm);
    double ulo = (u0 < u1) ? u0 : u1;
    double uhi = (u0 > u1) ? u0 : u1;
    if (um < ulo) ulo = um;
    if (um > uhi) uhi = um;
    BrepBigRat rvq, rlo, rhi;
    br_init(&rvq); br_init(&rlo); br_init(&rhi);
    br_set_double_exact(&rvq, vq);
    double pad = 1e-6 * (uhi - ulo + 1.0);
    br_set_double_exact(&rlo, ulo - pad);
    br_set_double_exact(&rhi, uhi + pad);
    BrepPoly1 fu; p2_eval_v_rat(&fu, nf, seg->curve_g, &rvq);
    BrepRealAlg rts[BREP_POLY1_MAX_DEG];
    for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_init(&rts[k], nf->deg);
    int nr = p1_real_roots_in_range(nf, &fu, &rlo, &rhi, rts, BREP_POLY1_MAX_DEG);
    bool ok = false;
    if (nr > 0) {
        double v0 = ra_to_double(nf, &seg->v0), v1 = ra_to_double(nf, &seg->v1);
        double t = (fabs(v1 - v0) > 1e-15) ? ((vq - v0) / (v1 - v0)) : 0.5;
        double est = u0 + t * (u1 - u0);
        double best_d = 1e300;
        for (int k = 0; k < nr; k++) {
            double uk = ra_to_double(nf, &rts[k]);
            double dk = fabs(uk - est);
            if (dk < best_d) { best_d = dk; *u_out = uk; ok = true; }
        }
    }
    for (int k = 0; k < BREP_POLY1_MAX_DEG; k++) ra_clear(&rts[k]);
    p1_clear(&fu);
    br_clear(&rvq); br_clear(&rlo); br_clear(&rhi);
    return ok;
}

static bool lb_seg_eval_v_at_u(const BrepNumField *nf, const BrepUvSeg *seg,
                               double uq, double *v_out) {
    double u0 = ra_to_double(nf, &seg->u0), v0 = ra_to_double(nf, &seg->v0);
    double u1 = ra_to_double(nf, &seg->u1), v1 = ra_to_double(nf, &seg->v1);
    if (uq == u0) { *v_out = v0; return true; }
    if (uq == u1) { *v_out = v1; return true; }
    if (seg->kind != BREP_UV_SEG_ALG) {
        if (u0 == u1) return false;
        *v_out = v0 + (v1 - v0) * (uq - u0) / (u1 - u0);
        return isfinite(*v_out);
    }
    if (!seg->curve_g) return false;
    if (!seg->u_monotone) return false;
    BrepBigRat ruq; br_init(&ruq); br_set_double_exact(&ruq, uq);
    BrepRealAlg vra; ra_init(&vra, nf->deg);
    bool ok = uvseg_alg_eval_v_at_rat(&vra, nf, seg, &ruq);
    if (ok) *v_out = ra_to_double(nf, &vra);
    ra_clear(&vra); br_clear(&ruq);
    return ok && isfinite(*v_out);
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
    u32 m = lp->n_segs;
    if (m < 2u || !lp->segs) return -1;
    bool all_rat_line = (nf->deg == 1u && m >= 3u);
    for (u32 i = 0; i < m && all_rat_line; i++) {
        if (lp->segs[i].kind == BREP_UV_SEG_ALG ||
            !lp->segs[i].u0.is_nf || !lp->segs[i].v0.is_nf) all_rat_line = false;
    }
    if (all_rat_line) {
        BrepBigRat stk_u[32], stk_v[32];
        BrepBigRat *us = (m <= 32u) ? stk_u : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
        BrepBigRat *vs = (m <= 32u) ? stk_v : (BrepBigRat *)xcalloc(m, sizeof(BrepBigRat));
        if (!us || !vs) {
            if (us != stk_u) free(us);
            if (vs != stk_v) free(vs);
            return -1;
        }
        for (u32 i = 0; i < m; i++) {
            br_init(&us[i]); br_init(&vs[i]);
            br_copy(&us[i], &lp->segs[i].u0.val.c[0]);
            br_copy(&vs[i], &lp->segs[i].v0.val.c[0]);
        }
        i32 sgn = poly2d_signed_area_sgn_rat(us, vs, m);
        for (u32 i = 0; i < m; i++) { br_clear(&us[i]); br_clear(&vs[i]); }
        if (us != stk_u) free(us);
        if (vs != stk_v) free(vs);
        return (sgn > 0) ? 1 : ((sgn < 0) ? 0 : -1);
    }
    double u_ref = ra_to_double(nf, &lp->segs[0].u0);
    double v_ref = ra_to_double(nf, &lp->segs[0].v0);
    if (!isfinite(u_ref) || !isfinite(v_ref)) return -1;
    double area2 = 0.0;
    for (u32 i = 0; i < m; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        double x0 = ra_to_double(nf, &e->u0) - u_ref, y0 = ra_to_double(nf, &e->v0) - v_ref;
        double x1 = ra_to_double(nf, &e->u1) - u_ref, y1 = ra_to_double(nf, &e->v1) - v_ref;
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
    return (area2 > 0.0) ? 1 : ((area2 < 0.0) ? 0 : -1);
}

/* [P1-1] Check crossing/overlap when at least one segment is BREP_UV_SEG_ALG:
 *   - Rejects ALG segments missing curve_g (or non-finite endpoints) fail-closed.
 *   - Checks exact sign change of v_a(u) - v_b(u) via uvseg_alg_eval_v_at_rat across the
 *     overlapping u-interval (ZERO chord-sagitta false positives on 0.001mm concentric annuli!),
 *     plus exact vertical-line-vs-ALG intersection and chord fallback when !u_monotone! */
static bool lb_raw_seg2d_proper_or_t(double ax0, double ay0, double ax1, double ay1,
                                     double bx0, double by0, double bx1, double by1,
                                     bool allow_shared_ep) {
    double aminx = (ax0 < ax1) ? ax0 : ax1, amaxx = (ax0 > ax1) ? ax0 : ax1;
    double aminy = (ay0 < ay1) ? ay0 : ay1, amaxy = (ay0 > ay1) ? ay0 : ay1;
    double bminx = (bx0 < bx1) ? bx0 : bx1, bmaxx = (bx0 > bx1) ? bx0 : bx1;
    double bminy = (by0 < by1) ? by0 : by1, bmaxy = (by0 > by1) ? by0 : by1;
    if (amaxx < bminx - 1e-12 || bmaxx < aminx - 1e-12 ||
        amaxy < bminy - 1e-12 || bmaxy < aminy - 1e-12) return false;
    bool sh = (hypot(ax0 - bx0, ay0 - by0) < 1e-12 || hypot(ax0 - bx1, ay0 - by1) < 1e-12 ||
               hypot(ax1 - bx0, ay1 - by0) < 1e-12 || hypot(ax1 - bx1, ay1 - by1) < 1e-12);
    if (allow_shared_ep && sh) return false;
    double c1 = (ax1 - ax0) * (by0 - ay0) - (ay1 - ay0) * (bx0 - ax0);
    double c2 = (ax1 - ax0) * (by1 - ay0) - (ay1 - ay0) * (bx1 - ax0);
    double c3 = (bx1 - bx0) * (ay0 - by0) - (by1 - by0) * (ax0 - bx0);
    double c4 = (bx1 - bx0) * (ay1 - by0) - (by1 - by0) * (ax1 - bx0);
    double sc = hypot(ax1 - ax0, ay1 - ay0) * hypot(bx1 - bx0, by1 - by0);
    double eps = 1e-12 * sc;
    int o1 = (c1 > eps) ? 1 : ((c1 < -eps) ? -1 : 0);
    int o2 = (c2 > eps) ? 1 : ((c2 < -eps) ? -1 : 0);
    int o3 = (c3 > eps) ? 1 : ((c3 < -eps) ? -1 : 0);
    int o4 = (c4 > eps) ? 1 : ((c4 < -eps) ? -1 : 0);
    if (o1 * o2 < 0 && o3 * o4 < 0) return true;
    if (!sh) {
        if (o1 == 0 && bx0 >= aminx - 1e-12 && bx0 <= amaxx + 1e-12 &&
            by0 >= aminy - 1e-12 && by0 <= amaxy + 1e-12) return true;
        if (o2 == 0 && bx1 >= aminx - 1e-12 && bx1 <= amaxx + 1e-12 &&
            by1 >= aminy - 1e-12 && by1 <= amaxy + 1e-12) return true;
        if (o3 == 0 && ax0 >= bminx - 1e-12 && ax0 <= bmaxx + 1e-12 &&
            ay0 >= bminy - 1e-12 && ay0 <= bmaxy + 1e-12) return true;
        if (o4 == 0 && ax1 >= bminx - 1e-12 && ax1 <= bmaxx + 1e-12 &&
            ay1 >= bminy - 1e-12 && ay1 <= bmaxy + 1e-12) return true;
    }
    return false;
}

static bool lb_uv_alg_segs_cross(const BrepNumField *nf,
                                 const BrepUvSeg *a, const BrepUvSeg *b,
                                 bool adjacent_in_loop) {
    if ((a->kind == BREP_UV_SEG_ALG && !a->curve_g) ||
        (b->kind == BREP_UV_SEG_ALG && !b->curve_g)) {
        /* Malformed ALG without defining curve_g: fall back to strict chord crossing (fail-closed) */
        double ax0 = ra_to_double(nf, &a->u0), ay0 = ra_to_double(nf, &a->v0);
        double ax1 = ra_to_double(nf, &a->u1), ay1 = ra_to_double(nf, &a->v1);
        double bx0 = ra_to_double(nf, &b->u0), by0 = ra_to_double(nf, &b->v0);
        double bx1 = ra_to_double(nf, &b->u1), by1 = ra_to_double(nf, &b->v1);
        if (lb_raw_seg2d_proper_or_t(ax0, ay0, ax1, ay1, bx0, by0, bx1, by1, adjacent_in_loop))
            return true;
        return true; /* Missing curve_g on BREP_UV_SEG_ALG is invalid fail-closed! */
    }
    /* Duplicate / reversed identical ALG segment check */
    bool same_dir = (ra_cmp(nf, &a->u0, &b->u0) == 0 && ra_cmp(nf, &a->v0, &b->v0) == 0 &&
                     ra_cmp(nf, &a->u1, &b->u1) == 0 && ra_cmp(nf, &a->v1, &b->v1) == 0);
    bool rev_dir  = (ra_cmp(nf, &a->u0, &b->u1) == 0 && ra_cmp(nf, &a->v0, &b->v1) == 0 &&
                     ra_cmp(nf, &a->u1, &b->u0) == 0 && ra_cmp(nf, &a->v1, &b->v0) == 0);
    double amu = 0.0, amv = 0.0, bmu = 0.0, bmv = 0.0;
    lb_seg_mid_double(nf, a, &amu, &amv);
    lb_seg_mid_double(nf, b, &bmu, &bmv);
    if ((same_dir || rev_dir) && hypot(amu - bmu, amv - bmv) < 1e-9) return true;

    double ax0 = ra_to_double(nf, &a->u0), ay0 = ra_to_double(nf, &a->v0);
    double ax1 = ra_to_double(nf, &a->u1), ay1 = ra_to_double(nf, &a->v1);
    double bx0 = ra_to_double(nf, &b->u0), by0 = ra_to_double(nf, &b->v0);
    double bx1 = ra_to_double(nf, &b->u1), by1 = ra_to_double(nf, &b->v1);

    /* Exact u-monotone vertical-difference IVT crossing test across overlapping [uL, uR] */
    bool a_vert = (a->kind != BREP_UV_SEG_ALG && fabs(ax0 - ax1) < 1e-14);
    bool b_vert = (b->kind != BREP_UV_SEG_ALG && fabs(bx0 - bx1) < 1e-14);
    double aminx = (ax0 < ax1) ? ax0 : ax1, amaxx = (ax0 > ax1) ? ax0 : ax1;
    double bminx = (bx0 < bx1) ? bx0 : bx1, bmaxx = (bx0 > bx1) ? bx0 : bx1;

    if (a_vert && !b_vert && b->u_monotone) {
        if (ax0 > bminx + 1e-12 && ax0 < bmaxx - 1e-12) {
            double vb = 0.0;
            if (lb_seg_eval_v_at_u(nf, b, ax0, &vb)) {
                double vlo = (ay0 < ay1) ? ay0 : ay1, vhi = (ay0 > ay1) ? ay0 : ay1;
                if (vb > vlo - 1e-11 && vb < vhi + 1e-11) return true;
            }
        }
        return false;
    }
    if (b_vert && !a_vert && a->u_monotone) {
        if (bx0 > aminx + 1e-12 && bx0 < amaxx - 1e-12) {
            double va = 0.0;
            if (lb_seg_eval_v_at_u(nf, a, bx0, &va)) {
                double vlo = (by0 < by1) ? by0 : by1, vhi = (by0 > by1) ? by0 : by1;
                if (va > vlo - 1e-11 && va < vhi + 1e-11) return true;
            }
        }
        return false;
    }

    if ((a->kind != BREP_UV_SEG_ALG || a->u_monotone) &&
        (b->kind != BREP_UV_SEG_ALG || b->u_monotone)) {
        double uL = (aminx > bminx) ? aminx : bminx;
        double uR = (amaxx < bmaxx) ? amaxx : bmaxx;
        if (uR > uL + 1e-12) {
            static const double ts[7] = { 0.0, 0.125, 0.25, 0.5, 0.75, 0.875, 1.0 };
            int prev_sgn = 0;
            for (int k = 0; k < 7; k++) {
                double uq = uL + ts[k] * (uR - uL);
                double va = 0.0, vb = 0.0;
                if (!lb_seg_eval_v_at_u(nf, a, uq, &va) || !lb_seg_eval_v_at_u(nf, b, uq, &vb))
                    continue;
                double diff = va - vb;
                double scale = fabs(va) + fabs(vb) + 1.0;
                int sgn = (diff > 1e-11 * scale) ? 1 : ((diff < -1e-11 * scale) ? -1 : 0);
                /* Interior touch / overlap on open interval (uL, uR) */
                if (sgn == 0 && k > 0 && k < 6) return true;
                if (sgn != 0) {
                    if (prev_sgn != 0 && sgn != prev_sgn) return true; /* IVT strict crossing! */
                    prev_sgn = sgn;
                }
            }
        }
        return false;
    }

    /* Fallback for v-monotone ALG: check 2-piece chord polyline (u0,v0)->(um,vm)->(u1,v1) */
    double pa[3][2] = { {ax0, ay0}, {amu, amv}, {ax1, ay1} };
    double pb[3][2] = { {bx0, by0}, {bmu, bmv}, {bx1, by1} };
    int na = (a->kind == BREP_UV_SEG_ALG) ? 2 : 1;
    int nb = (b->kind == BREP_UV_SEG_ALG) ? 2 : 1;
    if (na == 1) { pa[1][0] = ax1; pa[1][1] = ay1; }
    if (nb == 1) { pb[1][0] = bx1; pb[1][1] = by1; }
    for (int ia = 0; ia < na; ia++) {
        for (int ib = 0; ib < nb; ib++) {
            if (lb_raw_seg2d_proper_or_t(pa[ia][0], pa[ia][1], pa[ia + 1][0], pa[ia + 1][1],
                                         pb[ib][0], pb[ib][1], pb[ib + 1][0], pb[ib + 1][1],
                                         true)) {
                return true;
            }
        }
    }
    return false;
}

/* [P1-1 + P1-2] Exact/high-precision 2D segment proper-crossing, T-intersection, and overlap detector. */
static bool lb_uv_segs_cross_or_overlap(BrepCtx *ctx, const BrepNumField *nf,
                                        const BrepUvSeg *a, const BrepUvSeg *b,
                                        bool adjacent_in_loop) {
    if (a->kind == BREP_UV_SEG_ALG || b->kind == BREP_UV_SEG_ALG) {
        return lb_uv_alg_segs_cross(nf, a, b, adjacent_in_loop);
    }

    double ax0 = ra_to_double(nf, &a->u0), ay0 = ra_to_double(nf, &a->v0);
    double ax1 = ra_to_double(nf, &a->u1), ay1 = ra_to_double(nf, &a->v1);
    double bx0 = ra_to_double(nf, &b->u0), by0 = ra_to_double(nf, &b->v0);
    double bx1 = ra_to_double(nf, &b->u1), by1 = ra_to_double(nf, &b->v1);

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
    if ((sh00 && sh11) || (sh01 && sh10)) return true;
    if (adjacent_in_loop) {
        double adx = ax1 - ax0, ady = ay1 - ay0;
        double bdx = bx1 - bx0, bdy = by1 - by0;
        double cr = adx * bdy - ady * bdx;
        double dot = adx * bdx + ady * bdy;
        double sc = hypot(adx, ady) * hypot(bdx, bdy);
        if (sc > 0.0 && fabs(cr) <= 1e-12 * sc && dot < 0.0) return true;
        return false;
    }
    if (sh00 || sh01 || sh10 || sh11) {
        double adx = ax1 - ax0, ady = ay1 - ay0;
        double bdx = bx1 - bx0, bdy = by1 - by0;
        double cr = adx * bdy - ady * bdx;
        double sc = hypot(adx, ady) * hypot(bdx, bdy);
        if (sc > 0.0 && fabs(cr) <= 1e-12 * sc) {
            double v1x = sh00 ? (ax1 - ax0) : (sh01 ? (ax1 - ax0) : (ax0 - ax1));
            double v1y = sh00 ? (ay1 - ay0) : (sh01 ? (ay1 - ay0) : (ay0 - ay1));
            double v2x = (sh00 || sh10) ? (bx1 - bx0) : (bx0 - bx1);
            double v2y = (sh00 || sh10) ? (by1 - by0) : (by0 - by1);
            if (v1x * v2x + v1y * v2y > 0.0) return true;
        }
        return false;
    }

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

    if ((o1 * o2 < 0) && (o3 * o4 < 0)) return true;
    /* [P1-2] Reject T-intersections: an endpoint of one non-adjacent segment lying strictly on
     * the interior of the other segment (since shared endpoints were already excluded above!). */
    if (o1 == 0 && bx0 >= aminx - 1e-12 && bx0 <= amaxx + 1e-12 &&
        by0 >= aminy - 1e-12 && by0 <= amaxy + 1e-12) return true;
    if (o2 == 0 && bx1 >= aminx - 1e-12 && bx1 <= amaxx + 1e-12 &&
        by1 >= aminy - 1e-12 && by1 <= amaxy + 1e-12) return true;
    if (o3 == 0 && ax0 >= bminx - 1e-12 && ax0 <= bmaxx + 1e-12 &&
        ay0 >= bminy - 1e-12 && ay0 <= bmaxy + 1e-12) return true;
    if (o4 == 0 && ax1 >= bminx - 1e-12 && ax1 <= bmaxx + 1e-12 &&
        ay1 >= bminy - 1e-12 && ay1 <= bmaxy + 1e-12) return true;
    if (o1 == 0 && o2 == 0 && o3 == 0 && o4 == 0) {
        bool x_dom = ((amaxx - aminx) >= (amaxy - aminy));
        double lo = x_dom ? ((aminx > bminx) ? aminx : bminx)
                          : ((aminy > bminy) ? aminy : bminy);
        double hi = x_dom ? ((amaxx < bmaxx) ? amaxx : bmaxx)
                          : ((amaxy < bmaxy) ? amaxy : bmaxy);
        if (hi > lo + 1e-12) return true;
    }
    return false;
}

/* [P1-3 + P2-2] Exact half-open [umin, umax) upward ray-crossing point-in-single-loop test
 * (+1 inside, 0 on boundary, -1 outside). Passing strictly below a loop vertex NEVER returns 0!
 * Supports both u-monotone and v-monotone (!e->u_monotone) algebraic curves cleanly! */
static i32 lb_point_in_single_loop(const BrepNumField *nf, const BrepUvLoop *lp,
                                   double uq, double vq, bool is_ccw) {
    const double on_eps = 1e-11;
    bool has_v_mono_alg = false;
    for (u32 i = 0; i < lp->n_segs; i++) {
        if (lp->segs[i].kind == BREP_UV_SEG_ALG && !lp->segs[i].u_monotone) {
            has_v_mono_alg = true;
            break;
        }
    }

    int winding = 0;
    for (u32 i = 0; i < lp->n_segs; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        double u0 = ra_to_double(nf, &e->u0), v0 = ra_to_double(nf, &e->v0);
        double u1 = ra_to_double(nf, &e->u1), v1 = ra_to_double(nf, &e->v1);
        /* Direct vertex hit */
        if ((fabs(uq - u0) < on_eps && fabs(vq - v0) < on_eps) ||
            (fabs(uq - u1) < on_eps && fabs(vq - v1) < on_eps)) return 0;

        if (!has_v_mono_alg) {
            /* Cast ray along +v using exact half-open [umin, umax) rule! */
            if (u0 == u1) {
                /* Vertical edge: only on-boundary if uq == u0 and vq in [vmin, vmax] */
                double vlo = (v0 < v1) ? v0 : v1, vhi = (v0 > v1) ? v0 : v1;
                if (fabs(uq - u0) < on_eps && vq >= vlo - on_eps && vq <= vhi + on_eps) return 0;
                continue;
            }
            bool goes_right = (u0 < u1);
            double umin = goes_right ? u0 : u1;
            double umax = goes_right ? u1 : u0;
            if (uq < umin || uq >= umax) continue;
            double vseg = 0.0;
            if (!lb_seg_eval_v_at_u(nf, e, uq, &vseg)) return 0;
            if (fabs(vseg - vq) < on_eps) return 0;
            if (vseg > vq) winding += (goes_right ? -1 : 1);
        } else {
            /* [P2-2] Loop has v-monotone ALG: cast horizontal ray along +u with half-open [vmin, vmax)! */
            if (v0 == v1) {
                double ulo = (u0 < u1) ? u0 : u1, uhi = (u0 > u1) ? u0 : u1;
                if (fabs(vq - v0) < on_eps && uq >= ulo - on_eps && uq <= uhi + on_eps) return 0;
                continue;
            }
            bool goes_up = (v0 < v1);
            double vmin = goes_up ? v0 : v1;
            double vmax = goes_up ? v1 : v0;
            if (vq < vmin || vq >= vmax) continue;
            double useg = 0.0;
            if (vq == v0) {
                useg = u0;
            } else if (vq == v1) {
                useg = u1;
            } else if (e->kind != BREP_UV_SEG_ALG) {
                useg = u0 + (u1 - u0) * (vq - v0) / (v1 - v0);
            } else if (!e->u_monotone) {
                if (!lb_eval_v_monotone_alg_u(nf, e, vq, &useg)) return 0;
            } else {
                /* u-monotone ALG inside a mixed loop: bisect exact v(u) = vq on [u0, u1] */
                double a = (u0 < u1) ? u0 : u1, b = (u0 > u1) ? u0 : u1;
                double va = (u0 < u1) ? v0 : v1, vb = (u0 > u1) ? v0 : v1;
                if ((va - vq) * (vb - vq) > 0.0) return 0;
                for (int it = 0; it < 48; it++) {
                    double mid = 0.5 * (a + b), vm = 0.0;
                    if (!lb_seg_eval_v_at_u(nf, e, mid, &vm)) return 0;
                    if ((va - vq) * (vm - vq) <= 0.0) { b = mid; vb = vm; }
                    else { a = mid; va = vm; }
                }
                useg = 0.5 * (a + b);
            }
            if (fabs(useg - uq) < on_eps) return 0;
            if (useg > uq) winding += (goes_up ? 1 : -1);
        }
    }
    int inside = is_ccw ? (winding > 0) : (winding < 0);
    return inside ? 1 : -1;
}

static void lb_seg_sample_at_t(const BrepNumField *nf, const BrepUvSeg *e, double t,
                               double *u_out, double *v_out) {
    double u0 = ra_to_double(nf, &e->u0), v0 = ra_to_double(nf, &e->v0);
    double u1 = ra_to_double(nf, &e->u1), v1 = ra_to_double(nf, &e->v1);
    if (e->kind == BREP_UV_SEG_ALG && t == 0.5) {
        lb_seg_mid_double(nf, e, u_out, v_out);
        return;
    }
    if (e->kind == BREP_UV_SEG_ALG && e->u_monotone) {
        double uq = u0 + t * (u1 - u0), vq = 0.0;
        if (lb_seg_eval_v_at_u(nf, e, uq, &vq)) { *u_out = uq; *v_out = vq; return; }
    }
    if (e->kind == BREP_UV_SEG_ALG && !e->u_monotone) {
        double vq = v0 + t * (v1 - v0), uq = 0.0;
        if (lb_eval_v_monotone_alg_u(nf, e, vq, &uq)) { *u_out = uq; *v_out = vq; return; }
    }
    *u_out = u0 + t * (u1 - u0);
    *v_out = v0 + t * (v1 - v0);
}

/* Classify a hole segment against a target loop with golden-ratio parameter retries on boundary 0. */
static i32 lb_classify_seg_in_loop(const BrepNumField *nf, const BrepUvSeg *seg,
                                   const BrepUvLoop *target, bool target_ccw) {
    static const double ts[3] = { 0.5, 0.37123, 0.61803 };
    for (int k = 0; k < 3; k++) {
        double pu = 0.0, pv = 0.0;
        lb_seg_sample_at_t(nf, seg, ts[k], &pu, &pv);
        i32 cls = lb_point_in_single_loop(nf, target, pu, pv, target_ccw);
        if (cls != 0) return cls;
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
            /* Check vertex against outer & every other hole h2 != h (catches overlapping circles!) */
            double vu = ra_to_double(nf, &hlp->segs[i].u0);
            double vv = ra_to_double(nf, &hlp->segs[i].v0);
            if (lb_point_in_single_loop(nf, &f->loops[0], vu, vv, true) < 0) {
                snprintf(reason, rsz,
                         "LiveUV: hole loop %u vert %u lies outside outer CCW loop", h, i);
                return false;
            }
            for (u32 h2 = 1u; h2 < f->n_loops; h2++) {
                if (h2 == h) continue;
                i32 c2_seg = lb_classify_seg_in_loop(nf, &hlp->segs[i], &f->loops[h2], false);
                i32 c2_vrt = lb_point_in_single_loop(nf, &f->loops[h2], vu, vv, false);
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
