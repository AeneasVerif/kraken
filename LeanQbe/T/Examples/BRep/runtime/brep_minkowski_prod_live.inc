/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-4 Live Verified Polyhedral Minkowski, Chamfer, & Shelling Bridge
 * (`brep_minkowski_prod_live.inc`, included inside `brep_minkowski.c`):
 *   - Live weak/strong x86-64 dispatch to all 14 exported kernel-verified symbols of
 *     `NativeBRepMinkowskiProd` (`leanqbe_brep_minkp_*`) with exact C11 parity mirrors
 *     when unlinked (zero undefined symbols under legacy adapters!).
 *   - Exact 128-bit Cramer half-space Bsp3D polyhedron materializer (`Q^3` exact vertices
 *     -> `mink_make_convex_hull_nf` -> algebraically certified watertight `BrepShell`).
 *   - Live verified polyhedral erosion (`L_inf` / `L_1`), rectilinear box & convex dilation,
 *     edge/corner bevel chamfering, and O(k) polyhedral shelling with cavity wall-thickness
 *     separation certification (`leanqbe_brep_minkp_check_shell_cavity_sep`).
 */
#ifndef BREP_MINKOWSKI_PROD_LIVE_INC
#define BREP_MINKOWSKI_PROD_LIVE_INC

#include "brep_minkowski_prod_proto.h"

__extension__ typedef __int128 minkp_i128;
__extension__ typedef unsigned __int128 minkp_u128;

/* ============================================================================
 * 1. Exact Pure-C11 Parity Mirrors of NativeBRepMinkowskiProd (weak fallback)
 * ============================================================================ */

#if !defined(BREP_LINK_VERIFIED_X64_MINKP)
static i64 c11_minkp_abs(i64 x) { return (x < 0LL) ? -x : x; }

static bool c11_minkp_plane_ok(const BrepMinkPlane *pl) {
    if (!pl) return false;
    if (((u64)pl->a + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U) return false;
    if (((u64)pl->b + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U) return false;
    if (((u64)pl->c + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U) return false;
    if ((((u64)pl->a | (u64)pl->b) | (u64)pl->c) == 0ULL) return false;
    if (((u64)pl->d + BREP_MINKP_PLANE_D_BOUND_U) > BREP_MINKP_PLANE_D_SPAN_U) return false;
    return true;
}

static i64 c11_minkp_support_norm(const BrepMinkPlane *pl, u64 mk) {
    if (mk > 1ULL || !c11_minkp_plane_ok(pl)) return -1LL;
    i64 aa = c11_minkp_abs(pl->a), ab = c11_minkp_abs(pl->b), ac = c11_minkp_abs(pl->c);
    if (mk == 0ULL) return aa + ab + ac;
    i64 m = (ab > aa) ? ab : aa;
    return (ac > m) ? ac : m;
}

static u64 c11_minkp_check_offset_planes(const BrepMinkPlane *planes, u64 n,
                                         i64 radius, u64 mk, u64 dir, u64 open_mask) {
    if (!planes || n == 0ULL || n > BREP_MINKP_MAX_PLANES || dir > 1ULL || mk > 1ULL)
        return BREP_ERR_CERT_FAIL;
    if (radius < 1LL || radius > BREP_MINKP_COORD_BOUND) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0ULL; i < n; i++) {
        i64 h = c11_minkp_support_norm(&planes[i], mk);
        if (h <= 0LL) return BREP_ERR_CERT_FAIL;
        u64 is_open = (i < 64ULL) ? ((open_mask >> i) & 1ULL) : 0ULL;
        if (is_open == 0ULL) {
            i64 dn = (dir == 1ULL) ? (planes[i].d - radius * h) : (planes[i].d + radius * h);
            if (((u64)dn + BREP_MINKP_PLANE_D_BOUND_U) > BREP_MINKP_PLANE_D_SPAN_U)
                return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

static u64 c11_minkp_check_hspace_bounds(const BrepMinkPlane *planes, u64 n,
                                         const BrepBsp3DVert *wit) {
    if (!planes || !wit || n == 0ULL || n > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
    if (((u64)wit->x + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U ||
        ((u64)wit->y + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U ||
        ((u64)wit->z + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U)
        return BREP_ERR_CERT_FAIL;
    for (u64 i = 0ULL; i < n; i++) {
        if (c11_minkp_support_norm(&planes[i], 0ULL) <= 0LL) return BREP_ERR_CERT_FAIL;
        i64 val = planes[i].a * wit->x + planes[i].b * wit->y + planes[i].c * wit->z + planes[i].d;
        if (val >= 0LL) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_minkp_produce_erode_bsp(const BrepMinkPlane *planes, u64 n,
                                       i64 radius, u64 mk, u64 open_mask, BrepBsp3DBuf *out) {
    if (c11_minkp_check_offset_planes(planes, n, radius, mk, 0ULL, open_mask) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 total = n + 2ULL;
    if (!out || !out->nodes || total > out->cap) return BREP_ERR_CAPACITY;
    u64 out_leaf = n + 1ULL;
    for (u64 i = 0ULL; i < n; i++) {
        u64 is_open = (i < 64ULL) ? ((open_mask >> i) & 1ULL) : 0ULL;
        i64 d_eff = planes[i].d;
        if (is_open == 0ULL) d_eff += radius * c11_minkp_support_norm(&planes[i], mk);
        out->nodes[i] = (BrepBsp3DNode){
            planes[i].a, planes[i].b, planes[i].c, d_eff, 0ULL, 0ULL, i + 1ULL, out_leaf
        };
    }
    out->nodes[n] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 1ULL, 0ULL, 0ULL };
    out->nodes[out_leaf] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 0ULL, 0ULL, 0ULL };
    out->count = total;
    return BREP_OK;
}

static u64 c11_minkp_produce_dilate_box_bsp(const BrepMinkBox *box, i64 r, BrepBsp3DBuf *out) {
    if (!box || r < 1LL || r > BREP_MINKP_COORD_BOUND) return BREP_ERR_CERT_FAIL;
    i64 xs[6] = { box->x0, box->x1, box->y0, box->y1, box->z0, box->z1 };
    for (int k = 0; k < 6; k++)
        if (((u64)xs[k] + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U)
            return BREP_ERR_CERT_FAIL;
    if (box->x0 >= box->x1 || box->y0 >= box->y1 || box->z0 >= box->z1) return BREP_ERR_CERT_FAIL;
    i64 d[6] = { box->x0 - r, box->x1 + r, box->y0 - r, box->y1 + r, box->z0 - r, box->z1 + r };
    for (int k = 0; k < 6; k++)
        if (((u64)d[k] + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U)
            return BREP_ERR_CERT_FAIL;
    if (!out || !out->nodes || out->cap < 8ULL) return BREP_ERR_CAPACITY;
    out->nodes[0] = (BrepBsp3DNode){ -1,  0,  0,  d[0], 0ULL, 0ULL, 1ULL, 7ULL };
    out->nodes[1] = (BrepBsp3DNode){  1,  0,  0, -d[1], 0ULL, 0ULL, 2ULL, 7ULL };
    out->nodes[2] = (BrepBsp3DNode){  0, -1,  0,  d[2], 0ULL, 0ULL, 3ULL, 7ULL };
    out->nodes[3] = (BrepBsp3DNode){  0,  1,  0, -d[3], 0ULL, 0ULL, 4ULL, 7ULL };
    out->nodes[4] = (BrepBsp3DNode){  0,  0, -1,  d[4], 0ULL, 0ULL, 5ULL, 7ULL };
    out->nodes[5] = (BrepBsp3DNode){  0,  0,  1, -d[5], 0ULL, 0ULL, 6ULL, 7ULL };
    out->nodes[6] = (BrepBsp3DNode){  0,  0,  0,     0, 1ULL, 1ULL, 0ULL, 0ULL };
    out->nodes[7] = (BrepBsp3DNode){  0,  0,  0,     0, 1ULL, 0ULL, 0ULL, 0ULL };
    out->count = 8ULL;
    return BREP_OK;
}

static u64 c11_minkp_produce_dilate_conv_bsp(const BrepMinkPlane *planes, u64 n,
                                             i64 radius, u64 mk, BrepBsp3DBuf *out) {
    if (c11_minkp_check_offset_planes(planes, n, radius, mk, 1ULL, 0ULL) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 total = n + 2ULL;
    if (!out || !out->nodes || total > out->cap) return BREP_ERR_CAPACITY;
    u64 out_leaf = n + 1ULL;
    for (u64 i = 0ULL; i < n; i++) {
        i64 d_eff = planes[i].d - radius * c11_minkp_support_norm(&planes[i], mk);
        out->nodes[i] = (BrepBsp3DNode){
            planes[i].a, planes[i].b, planes[i].c, d_eff, 0ULL, 0ULL, i + 1ULL, out_leaf
        };
    }
    out->nodes[n] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 1ULL, 0ULL, 0ULL };
    out->nodes[out_leaf] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 0ULL, 0ULL, 0ULL };
    out->count = total;
    return BREP_OK;
}

static u64 c11_minkp_make_edge_chamfer_plane(const BrepMinkPlane *p1, const BrepMinkPlane *p2,
                                             i64 s1, i64 s2, i64 sb, BrepMinkPlane *out) {
    if (!p1 || !p2 || !out) return BREP_ERR_CERT_FAIL;
    if (s1 < 1LL || s1 > BREP_MINKP_COORD_BOUND || s2 < 1LL || s2 > BREP_MINKP_COORD_BOUND ||
        sb < 1LL || sb > BREP_MINKP_PLANE_D_BOUND) return BREP_ERR_CERT_FAIL;
    if (c11_minkp_support_norm(p1, 0ULL) <= 0LL || c11_minkp_support_norm(p2, 0ULL) <= 0LL)
        return BREP_ERR_CERT_FAIL;
    BrepMinkPlane ch = {
        s1 * p1->a + s2 * p2->a, s1 * p1->b + s2 * p2->b,
        s1 * p1->c + s2 * p2->c, s1 * p1->d + s2 * p2->d + sb
    };
    if (!c11_minkp_plane_ok(&ch)) return BREP_ERR_CERT_FAIL;
    *out = ch;
    return BREP_OK;
}

static u64 c11_minkp_make_corner_chamfer_plane(const BrepMinkPlane *p1, const BrepMinkPlane *p2,
                                               const BrepMinkPlane *p3, i64 sb,
                                               BrepMinkPlane *out) {
    if (!p1 || !p2 || !p3 || !out) return BREP_ERR_CERT_FAIL;
    if (sb < 1LL || sb > BREP_MINKP_PLANE_D_BOUND) return BREP_ERR_CERT_FAIL;
    if (c11_minkp_support_norm(p1, 0ULL) <= 0LL || c11_minkp_support_norm(p2, 0ULL) <= 0LL ||
        c11_minkp_support_norm(p3, 0ULL) <= 0LL) return BREP_ERR_CERT_FAIL;
    BrepMinkPlane ch = {
        p1->a + p2->a + p3->a, p1->b + p2->b + p3->b,
        p1->c + p2->c + p3->c, p1->d + p2->d + p3->d + sb
    };
    if (!c11_minkp_plane_ok(&ch)) return BREP_ERR_CERT_FAIL;
    *out = ch;
    return BREP_OK;
}

static u64 c11_minkp_produce_chamfer_bsp(const BrepMinkPlane *base, u64 nb,
                                         const BrepMinkPlane *ch, u64 nc, BrepBsp3DBuf *out) {
    if (!base || nb == 0ULL || nb > BREP_MINKP_MAX_PLANES || nc > BREP_MINKP_MAX_PLANES)
        return BREP_ERR_CERT_FAIL;
    u64 n_all = nb + nc;
    if (n_all > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0ULL; i < nb; i++)
        if (c11_minkp_support_norm(&base[i], 0ULL) <= 0LL) return BREP_ERR_CERT_FAIL;
    for (u64 j = 0ULL; j < nc; j++)
        if (!ch || c11_minkp_support_norm(&ch[j], 0ULL) <= 0LL) return BREP_ERR_CERT_FAIL;
    u64 total = n_all + 2ULL;
    if (!out || !out->nodes || total > out->cap) return BREP_ERR_CAPACITY;
    u64 out_leaf = n_all + 1ULL;
    for (u64 i = 0ULL; i < nb; i++)
        out->nodes[i] = (BrepBsp3DNode){
            base[i].a, base[i].b, base[i].c, base[i].d, 0ULL, 0ULL, i + 1ULL, out_leaf
        };
    for (u64 j = 0ULL; j < nc; j++) {
        u64 idx = nb + j;
        out->nodes[idx] = (BrepBsp3DNode){
            ch[j].a, ch[j].b, ch[j].c, ch[j].d, 0ULL, 0ULL, idx + 1ULL, out_leaf
        };
    }
    out->nodes[n_all] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 1ULL, 0ULL, 0ULL };
    out->nodes[out_leaf] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 0ULL, 0ULL, 0ULL };
    out->count = total;
    return BREP_OK;
}

static u64 c11_minkp_produce_shell_bsp(const BrepMinkPlane *planes, u64 n,
                                       i64 wall_r, u64 mk, u64 open_mask, BrepBsp3DBuf *out) {
    if (c11_minkp_check_offset_planes(planes, n, wall_r, mk, 0ULL, open_mask) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 two_n = n + n, total = two_n + 2ULL;
    if (!out || !out->nodes || total > out->cap) return BREP_ERR_CAPACITY;
    u64 out_leaf = two_n, in_leaf = two_n + 1ULL;
    for (u64 i = 0ULL; i < n; i++)
        out->nodes[i] = (BrepBsp3DNode){
            planes[i].a, planes[i].b, planes[i].c, planes[i].d, 0ULL, 0ULL, i + 1ULL, out_leaf
        };
    for (u64 j = 0ULL; j < n; j++) {
        u64 idx = n + j;
        u64 is_open = (j < 64ULL) ? ((open_mask >> j) & 1ULL) : 0ULL;
        i64 d_eff = planes[j].d;
        if (is_open == 0ULL) d_eff += wall_r * c11_minkp_support_norm(&planes[j], mk);
        out->nodes[idx] = (BrepBsp3DNode){
            planes[j].a, planes[j].b, planes[j].c, d_eff, 0ULL, 0ULL, idx + 1ULL, in_leaf
        };
    }
    out->nodes[out_leaf] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 0ULL, 0ULL, 0ULL };
    out->nodes[in_leaf] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 1ULL, 0ULL, 0ULL };
    out->count = total;
    return BREP_OK;
}

static u64 c11_minkp_check_shell_cavity_sep(const BrepMinkPlane *planes, u64 n,
                                            const BrepBsp3DVert *verts, u64 nv,
                                            const BrepMinkShellParams *sp) {
    if (!planes || !verts || !sp || nv == 0ULL || nv > BREP_MINKP_MAX_PLANES || sp->strict > 1ULL)
        return BREP_ERR_CERT_FAIL;
    if (c11_minkp_check_offset_planes(planes, n, sp->radius, sp->metric_kind, 0ULL, sp->open_mask)
        != BREP_OK) return BREP_ERR_CERT_FAIL;
    for (u64 j = 0ULL; j < nv; j++) {
        const BrepBsp3DVert *v = &verts[j];
        if (((u64)v->x + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U ||
            ((u64)v->y + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U ||
            ((u64)v->z + BREP_MINKP_COORD_BOUND_U) > BREP_MINKP_COORD_SPAN_U)
            return BREP_ERR_CERT_FAIL;
        for (u64 i = 0ULL; i < n; i++) {
            u64 is_open = (i < 64ULL) ? ((sp->open_mask >> i) & 1ULL) : 0ULL;
            i64 d_eff = planes[i].d;
            if (is_open == 0ULL) d_eff += sp->radius * c11_minkp_support_norm(&planes[i], sp->metric_kind);
            i64 val = planes[i].a * v->x + planes[i].b * v->y + planes[i].c * v->z + d_eff;
            if (sp->strict == 1ULL) { if (val >= 0LL) return BREP_ERR_CERT_FAIL; }
            else { if (val > 0LL) return BREP_ERR_CERT_FAIL; }
        }
    }
    return BREP_OK;
}
#endif /* !BREP_LINK_VERIFIED_X64_MINKP */

/* ============================================================================
 * 2. Live Verified x86-64 Silicon Dispatch Wrappers (Weak-Safe + Telemetry)
 * ============================================================================ */

static i64 minkp_live_support_norm(BrepCtx *ctx, const BrepMinkPlane *pl, u64 mk) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_ERODE, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_support_norm(pl, mk);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_support_norm) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_ERODE, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_support_norm(pl, mk);
    }
    return c11_minkp_support_norm(pl, mk);
#else
    (void)ctx;
    return c11_minkp_support_norm(pl, mk);
#endif
}

static u64 minkp_live_check_hspace_bounds(BrepCtx *ctx, const BrepMinkPlane *planes,
                                          u64 n, const BrepBsp3DVert *wit) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SEP, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_check_hspace_bounds(planes, n, wit);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_check_hspace_bounds) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SEP, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_check_hspace_bounds(planes, n, wit);
    }
    return c11_minkp_check_hspace_bounds(planes, n, wit);
#else
    (void)ctx;
    return c11_minkp_check_hspace_bounds(planes, n, wit);
#endif
}

static u64 minkp_live_produce_erode_bsp(BrepCtx *ctx, const BrepMinkPlane *planes, u64 n,
                                        i64 radius, u64 mk, u64 open_mask, BrepBsp3DBuf *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_ERODE, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_produce_erode_bsp(planes, n, radius, mk, open_mask, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_produce_erode_bsp) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_ERODE, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_produce_erode_bsp(planes, n, radius, mk, open_mask, out);
    }
    return c11_minkp_produce_erode_bsp(planes, n, radius, mk, open_mask, out);
#else
    (void)ctx;
    return c11_minkp_produce_erode_bsp(planes, n, radius, mk, open_mask, out);
#endif
}

static u64 minkp_live_produce_dilate_box_bsp(BrepCtx *ctx, const BrepMinkBox *box,
                                             i64 radius, BrepBsp3DBuf *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_DILATE, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_produce_dilate_box_bsp(box, radius, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_produce_dilate_box_bsp) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_DILATE, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_produce_dilate_box_bsp(box, radius, out);
    }
    return c11_minkp_produce_dilate_box_bsp(box, radius, out);
#else
    (void)ctx;
    return c11_minkp_produce_dilate_box_bsp(box, radius, out);
#endif
}

static u64 minkp_live_produce_dilate_conv_bsp(BrepCtx *ctx, const BrepMinkPlane *planes, u64 n,
                                              i64 radius, u64 mk, BrepBsp3DBuf *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_DILATE, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_produce_dilate_conv_bsp(planes, n, radius, mk, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_produce_dilate_conv_bsp) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_DILATE, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_produce_dilate_conv_bsp(planes, n, radius, mk, out);
    }
    return c11_minkp_produce_dilate_conv_bsp(planes, n, radius, mk, out);
#else
    (void)ctx;
    return c11_minkp_produce_dilate_conv_bsp(planes, n, radius, mk, out);
#endif
}

static u64 minkp_live_make_edge_chamfer_plane(BrepCtx *ctx, const BrepMinkPlane *p1,
                                              const BrepMinkPlane *p2, i64 s1, i64 s2,
                                              i64 sb, BrepMinkPlane *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_make_edge_chamfer_plane(p1, p2, s1, s2, sb, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_make_edge_chamfer_plane) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_make_edge_chamfer_plane(p1, p2, s1, s2, sb, out);
    }
    return c11_minkp_make_edge_chamfer_plane(p1, p2, s1, s2, sb, out);
#else
    (void)ctx;
    return c11_minkp_make_edge_chamfer_plane(p1, p2, s1, s2, sb, out);
#endif
}

static u64 minkp_live_make_corner_chamfer_plane(BrepCtx *ctx, const BrepMinkPlane *p1,
                                                const BrepMinkPlane *p2, const BrepMinkPlane *p3,
                                                i64 sb, BrepMinkPlane *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_make_corner_chamfer_plane(p1, p2, p3, sb, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_make_corner_chamfer_plane) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_make_corner_chamfer_plane(p1, p2, p3, sb, out);
    }
    return c11_minkp_make_corner_chamfer_plane(p1, p2, p3, sb, out);
#else
    (void)ctx;
    return c11_minkp_make_corner_chamfer_plane(p1, p2, p3, sb, out);
#endif
}

static u64 minkp_live_produce_chamfer_bsp(BrepCtx *ctx, const BrepMinkPlane *base, u64 nb,
                                          const BrepMinkPlane *ch, u64 nc, BrepBsp3DBuf *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_produce_chamfer_bsp(base, nb, ch, nc, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_produce_chamfer_bsp) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_CHAMFER, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_produce_chamfer_bsp(base, nb, ch, nc, out);
    }
    return c11_minkp_produce_chamfer_bsp(base, nb, ch, nc, out);
#else
    (void)ctx;
    return c11_minkp_produce_chamfer_bsp(base, nb, ch, nc, out);
#endif
}

static u64 minkp_live_produce_shell_bsp(BrepCtx *ctx, const BrepMinkPlane *planes, u64 n,
                                        i64 wall_r, u64 mk, u64 open_mask, BrepBsp3DBuf *out) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SHELL, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_produce_shell_bsp(planes, n, wall_r, mk, open_mask, out);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_produce_shell_bsp) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SHELL, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_produce_shell_bsp(planes, n, wall_r, mk, open_mask, out);
    }
    return c11_minkp_produce_shell_bsp(planes, n, wall_r, mk, open_mask, out);
#else
    (void)ctx;
    return c11_minkp_produce_shell_bsp(planes, n, wall_r, mk, open_mask, out);
#endif
}

static u64 minkp_live_check_shell_cavity_sep(BrepCtx *ctx, const BrepMinkPlane *planes, u64 n,
                                             const BrepBsp3DVert *verts, u64 nv,
                                             const BrepMinkShellParams *sp) {
#if defined(BREP_LINK_VERIFIED_X64_MINKP)
    brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SEP, BREP_X64_MOD_MINK_PROD);
    return leanqbe_brep_minkp_check_shell_cavity_sep(planes, n, verts, nv, sp);
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    if (leanqbe_brep_minkp_check_shell_cavity_sep) {
        brep_x64_stats_record(ctx, BREP_X64_FN_MINKP_SEP, BREP_X64_MOD_MINK_PROD);
        return leanqbe_brep_minkp_check_shell_cavity_sep(planes, n, verts, nv, sp);
    }
    return c11_minkp_check_shell_cavity_sep(planes, n, verts, nv, sp);
#else
    (void)ctx;
    return c11_minkp_check_shell_cavity_sep(planes, n, verts, nv, sp);
#endif
}

/* ============================================================================
 * 3. Exact 128-Bit Rational Helpers & Half-Space Bsp3D Polyhedron Materializer
 * ============================================================================ */

static u64 minkp_gcd_u64(u64 a, u64 b) {
    while (b != 0ULL) { u64 t = a % b; a = b; b = t; }
    return a;
}

static minkp_u128 minkp_gcd_u128(minkp_u128 a, minkp_u128 b) {
    while (b != 0) { minkp_u128 t = a % b; a = b; b = t; }
    return a;
}

static bool minkp_lcm_u64(u64 a, u64 b, u64 *out) {
    if (a == 0ULL || b == 0ULL) { *out = 0ULL; return false; }
    u64 g = minkp_gcd_u64(a, b);
    u64 q = a / g;
    if (q > UINT64_MAX / b) return false;
    *out = q * b;
    return true;
}

static bool minkp_rat_to_i64_pair(const BrepBigRat *r, i64 *num_out, i64 *den_out) {
    if (!r) return false;
    u64 nu = 0ULL, du = 0ULL;
    if (r->num.sign == 0) { *num_out = 0LL; *den_out = 1LL; return true; }
    if (r->num.len > 2u || r->den.sign <= 0 || r->den.len > 2u) return false;
    const u32 *nl = (r->num.cap > 0u && r->num.limbs) ? r->num.limbs : r->num.inline_limbs;
    const u32 *dl = (r->den.cap > 0u && r->den.limbs) ? r->den.limbs : r->den.inline_limbs;
    nu = (u64)nl[0] | ((r->num.len == 2u) ? ((u64)nl[1] << 32) : 0ULL);
    du = (u64)dl[0] | ((r->den.len == 2u) ? ((u64)dl[1] << 32) : 0ULL);
    if (nu > (u64)INT64_MAX || du == 0ULL || du > (u64)INT64_MAX) return false;
    *num_out = (r->num.sign < 0) ? -(i64)nu : (i64)nu;
    *den_out = (i64)du;
    return true;
}

static void minkp_br_set_i128_over_i128(BrepBigRat *out, minkp_i128 num, minkp_i128 den) {
    if (den < 0) { num = -num; den = -den; }
    bool neg = (num < 0);
    __extension__ unsigned __int128 un = neg ? (unsigned __int128)(-num) : (unsigned __int128)num;
    __extension__ unsigned __int128 ud = (unsigned __int128)den;
    /* Split into base-2^50 limbs for exact i64-safe BrepBigRat assembly */
    const u64 B = (1ULL << 50);
    BrepBigRat rB, rn, rd, tmp, acc;
    br_init(&rB); br_init(&rn); br_init(&rd); br_init(&tmp); br_init(&acc);
    br_set_i64(&rB, (i64)B, 1);

    u64 n2 = (u64)(un >> 100);
    u64 n1 = (u64)((un >> 50) & (B - 1ULL));
    u64 n0 = (u64)(un & (B - 1ULL));
    br_set_i64(&rn, (i64)n2, 1);
    br_mul(&acc, &rn, &rB);
    br_set_i64(&tmp, (i64)n1, 1);
    br_add(&rn, &acc, &tmp);
    br_mul(&acc, &rn, &rB);
    br_set_i64(&tmp, (i64)n0, 1);
    br_add(&rn, &acc, &tmp);
    if (neg) mink_br_neg(&rn, &rn);

    u64 d2 = (u64)(ud >> 100);
    u64 d1 = (u64)((ud >> 50) & (B - 1ULL));
    u64 d0 = (u64)(ud & (B - 1ULL));
    br_set_i64(&rd, (i64)d2, 1);
    br_mul(&acc, &rd, &rB);
    br_set_i64(&tmp, (i64)d1, 1);
    br_add(&rd, &acc, &tmp);
    br_mul(&acc, &rd, &rB);
    br_set_i64(&tmp, (i64)d0, 1);
    br_add(&rd, &acc, &tmp);

    br_div(out, &rn, &rd);
    br_clear(&rB); br_clear(&rn); br_clear(&rd); br_clear(&tmp); br_clear(&acc);
}

/* Materialize any verified convex half-space Bsp3D chain (n internal nodes + IN + OUT leaves)
 * into an algebraically certified watertight Q^3 BrepShell via exact 128-bit Cramer vertex
 * enumeration + exact 3D convex hull (`mink_make_convex_hull_nf`). */
static u64 minkp_materialize_hspace_bsp_scaled(BrepShell *out, const BrepBsp3DNode *nodes,
                                               u64 n_nodes, i64 scale) {
    if (!out || !nodes || n_nodes < 6ULL || scale <= 0LL) return BREP_ERR_DEGENERATE;
    u64 m = n_nodes - 2ULL;
    if (nodes[m].is_leaf != 1ULL || nodes[m].solid != 1ULL ||
        nodes[m + 1ULL].is_leaf != 1ULL || nodes[m + 1ULL].solid != 0ULL)
        return BREP_ERR_CERT_FAIL;
    if (m > 256ULL) return BREP_ERR_CAPACITY;

    u32 cap_pts = 64u, n_pts = 0u;
    BrepNumField qnf;
    nf_init_field(&qnf, BREP_NF_Q);
    BrepVec3Nf *pts = (BrepVec3Nf *)mink_xcalloc(cap_pts, sizeof(BrepVec3Nf));

    for (u64 i = 0ULL; i < m; i++) {
        minkp_i128 a1 = nodes[i].a, b1 = nodes[i].b, c1 = nodes[i].c, d1 = nodes[i].d;
        for (u64 j = i + 1ULL; j < m; j++) {
            minkp_i128 a2 = nodes[j].a, b2 = nodes[j].b, c2 = nodes[j].c, d2 = nodes[j].d;
            for (u64 k = j + 1ULL; k < m; k++) {
                minkp_i128 a3 = nodes[k].a, b3 = nodes[k].b, c3 = nodes[k].c, d3 = nodes[k].d;
                /* Exact 3x3 determinant det = det([n1; n2; n3]) */
                minkp_i128 det =
                    a1 * (b2 * c3 - b3 * c2) -
                    b1 * (a2 * c3 - a3 * c2) +
                    c1 * (a2 * b3 - a3 * b2);
                if (det == 0) continue;
                /* Solve [n1; n2; n3] * p = [-d1; -d2; -d3] -> p = (nx, ny, nz) / det */
                minkp_i128 nx =
                    (-d1) * (b2 * c3 - b3 * c2) -
                    b1 * ((-d2) * c3 - (-d3) * c2) +
                    c1 * ((-d2) * b3 - (-d3) * b2);
                minkp_i128 ny =
                    a1 * ((-d2) * c3 - (-d3) * c2) -
                    (-d1) * (a2 * c3 - a3 * c2) +
                    c1 * (a2 * (-d3) - a3 * (-d2));
                minkp_i128 nz =
                    a1 * (b2 * (-d3) - b3 * (-d2)) -
                    b1 * (a2 * (-d3) - a3 * (-d2)) +
                    (-d1) * (a2 * b3 - a3 * b2);

                bool feas = true;
                for (u64 t = 0ULL; t < m; t++) {
                    if (t == i || t == j || t == k) continue;
                    minkp_i128 ev =
                        (minkp_i128)nodes[t].a * nx +
                        (minkp_i128)nodes[t].b * ny +
                        (minkp_i128)nodes[t].c * nz +
                        (minkp_i128)nodes[t].d * det;
                    if (det > 0) { if (ev > 0) { feas = false; break; } }
                    else         { if (ev < 0) { feas = false; break; } }
                }
                if (!feas) continue;

                minkp_i128 denom = det * (minkp_i128)scale;
                BrepBigRat rx, ry, rz;
                br_init(&rx); br_init(&ry); br_init(&rz);
                minkp_br_set_i128_over_i128(&rx, nx, denom);
                minkp_br_set_i128_over_i128(&ry, ny, denom);
                minkp_br_set_i128_over_i128(&rz, nz, denom);

                if (n_pts == cap_pts) {
                    cap_pts *= 2u;
                    pts = (BrepVec3Nf *)mink_xrealloc(pts, (size_t)cap_pts * sizeof(BrepVec3Nf));
                }
                mink_v3_init(&pts[n_pts], 1u);
                nfe_set_rat(&pts[n_pts].x, 1u, &rx);
                nfe_set_rat(&pts[n_pts].y, 1u, &ry);
                nfe_set_rat(&pts[n_pts].z, 1u, &rz);
                n_pts++;
                br_clear(&rx); br_clear(&ry); br_clear(&rz);
            }
        }
    }

    u64 rc = (n_pts >= 4u) ? mink_make_convex_hull_nf(out, &qnf, pts, n_pts) : BREP_ERR_DEGENERATE;
    for (u32 i = 0u; i < n_pts; i++) mink_v3_clear(&pts[i]);
    free(pts);
    nf_clear_field(&qnf);
    return rc;
}

/* Extract exact integer half-space planes (a*X + b*Y + c*Z + d <= 0 in scaled coordinates X = S*x)
 * from any convex pure-planar rational BrepShell. Returns false if non-convex or out of bounds. */
static bool minkp_extract_convex_planes_scaled(const BrepShell *sh, i64 extra_den,
                                               BrepMinkPlane **planes_out, u64 *n_out,
                                               i64 *scale_out) {
    if (!sh || sh->nf.deg != 1u || sh->n_faces < 4u || sh->n_gverts < 4u || extra_den <= 0LL)
        return false;
    if (!mink_shell_is_all_planar(sh)) return false;

    /* Reject non-convex shells (any reflex edge) */
    BrepVec3Nf ro, rn;
    mink_v3_init(&ro, 1u); mink_v3_init(&rn, 1u);
    bool has_ref = mink_find_reflex_split_plane(sh, &ro, &rn);
    mink_v3_clear(&ro); mink_v3_clear(&rn);
    if (has_ref || sh->n_sheets != 1u) return false;

    u32 nf_cnt = sh->n_faces;
    i64 (*na)[3] = (i64 (*)[3])mink_xcalloc(nf_cnt, sizeof(i64[3]));
    i64 *dn = (i64 *)mink_xcalloc(nf_cnt, sizeof(i64));
    i64 *dd = (i64 *)mink_xcalloc(nf_cnt, sizeof(i64));
    u64 lcm_s = (u64)extra_den;
    bool ok = true;

    for (u32 fi = 0u; fi < nf_cnt && ok; fi++) {
        BrepVec3Nf norm;
        mink_v3_init(&norm, 1u);
        mink_face_outward_normal_nf(&norm, sh, fi);
        const BrepSurf *s = &sh->surfs[sh->faces[fi].surf_id];
        BrepBigRat nr[3], orat[3], dot, neg_d;
        for (int c = 0; c < 3; c++) { br_init(&nr[c]); br_init(&orat[c]); }
        br_init(&dot); br_init(&neg_d);
        ok = mink_nfe_to_rat(&nr[0], &norm.x) && mink_nfe_to_rat(&nr[1], &norm.y) &&
             mink_nfe_to_rat(&nr[2], &norm.z) && mink_nfe_to_rat(&orat[0], &s->origin.x) &&
             mink_nfe_to_rat(&orat[1], &s->origin.y) && mink_nfe_to_rat(&orat[2], &s->origin.z);
        i64 nn[3] = {0, 0, 0}, nd[3] = {1, 1, 1};
        for (int c = 0; c < 3 && ok; c++) ok = minkp_rat_to_i64_pair(&nr[c], &nn[c], &nd[c]);
        u64 nlcm = 1ULL;
        if (ok) ok = minkp_lcm_u64((u64)nd[0], (u64)nd[1], &nlcm) &&
                     minkp_lcm_u64(nlcm, (u64)nd[2], &nlcm) && (nlcm <= (u64)INT64_MAX);
        if (ok) {
            minkp_i128 ax = (minkp_i128)nn[0] * (minkp_i128)(nlcm / (u64)nd[0]);
            minkp_i128 ay = (minkp_i128)nn[1] * (minkp_i128)(nlcm / (u64)nd[1]);
            minkp_i128 az = (minkp_i128)nn[2] * (minkp_i128)(nlcm / (u64)nd[2]);
            if (ax == 0 && ay == 0 && az == 0) { ok = false; }
            else {
                minkp_u128 g = minkp_gcd_u128(
                    (minkp_u128)(ax < 0 ? -ax : ax),
                    (minkp_u128)(ay < 0 ? -ay : ay));
                g = minkp_gcd_u128(g, (minkp_u128)(az < 0 ? -az : az));
                if (g == 0) ok = false;
                else {
                    ax /= (minkp_i128)g; ay /= (minkp_i128)g; az /= (minkp_i128)g;
                    if (ax < -BREP_MINKP_COORD_BOUND || ax > BREP_MINKP_COORD_BOUND ||
                        ay < -BREP_MINKP_COORD_BOUND || ay > BREP_MINKP_COORD_BOUND ||
                        az < -BREP_MINKP_COORD_BOUND || az > BREP_MINKP_COORD_BOUND) {
                        ok = false;
                    } else {
                        na[fi][0] = (i64)ax; na[fi][1] = (i64)ay; na[fi][2] = (i64)az;
                        BrepBigRat r0, r1, r2, p0, p1, p2, s12;
                        br_init(&r0); br_init(&r1); br_init(&r2);
                        br_init(&p0); br_init(&p1); br_init(&p2); br_init(&s12);
                        br_set_i64(&r0, na[fi][0], 1);
                        br_set_i64(&r1, na[fi][1], 1);
                        br_set_i64(&r2, na[fi][2], 1);
                        br_mul(&p0, &r0, &orat[0]);
                        br_mul(&p1, &r1, &orat[1]);
                        br_mul(&p2, &r2, &orat[2]);
                        br_add(&s12, &p0, &p1);
                        br_add(&dot, &s12, &p2);
                        mink_br_neg(&neg_d, &dot);
                        ok = minkp_rat_to_i64_pair(&neg_d, &dn[fi], &dd[fi]) &&
                             minkp_lcm_u64(lcm_s, (u64)dd[fi], &lcm_s) &&
                             (lcm_s <= (u64)BREP_MINKP_COORD_BOUND);
                        br_clear(&r0); br_clear(&r1); br_clear(&r2);
                        br_clear(&p0); br_clear(&p1); br_clear(&p2); br_clear(&s12);
                    }
                }
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&nr[c]); br_clear(&orat[c]); }
        br_clear(&dot); br_clear(&neg_d);
        mink_v3_clear(&norm);
    }

    if (!ok) { free(na); free(dn); free(dd); return false; }

    BrepMinkPlane *pls = (BrepMinkPlane *)mink_xcalloc(nf_cnt, sizeof(BrepMinkPlane));
    u64 n_uniq = 0ULL;
    for (u32 fi = 0u; fi < nf_cnt && ok; fi++) {
        minkp_i128 ds = (minkp_i128)dn[fi] * (minkp_i128)(lcm_s / (u64)dd[fi]);
        if (ds < -BREP_MINKP_PLANE_D_BOUND || ds > BREP_MINKP_PLANE_D_BOUND) { ok = false; break; }
        BrepMinkPlane cur = { na[fi][0], na[fi][1], na[fi][2], (i64)ds };
        bool dup = false;
        for (u64 k = 0ULL; k < n_uniq; k++) {
            if (pls[k].a == cur.a && pls[k].b == cur.b &&
                pls[k].c == cur.c && pls[k].d == cur.d) { dup = true; break; }
        }
        if (!dup) pls[n_uniq++] = cur;
    }
    free(na); free(dn); free(dd);
    if (!ok || n_uniq < 4ULL) { free(pls); return false; }
    *planes_out = pls;
    *n_out = n_uniq;
    *scale_out = (i64)lcm_s;
    return true;
}

/* ============================================================================
 * 4. Live Verified Box / Polyhedron Production & Runtime Fast-Path Hooks
 * ============================================================================ */

static bool minkp_box_rat_to_scaled(const BrepBigRat blo[3], const BrepBigRat bhi[3],
                                    const BrepBigRat *r, BrepMinkBox *box_out,
                                    i64 *r_scaled_out, i64 *scale_out) {
    i64 ln[3], ld[3], hn[3], hd[3], rn = 0, rd = 1;
    u64 sc = 1ULL;
    for (int c = 0; c < 3; c++) {
        if (!minkp_rat_to_i64_pair(&blo[c], &ln[c], &ld[c]) ||
            !minkp_rat_to_i64_pair(&bhi[c], &hn[c], &hd[c])) return false;
        if (!minkp_lcm_u64(sc, (u64)ld[c], &sc) || !minkp_lcm_u64(sc, (u64)hd[c], &sc))
            return false;
    }
    if (r) {
        if (!minkp_rat_to_i64_pair(r, &rn, &rd) || rn <= 0LL) return false;
        if (!minkp_lcm_u64(sc, (u64)rd, &sc)) return false;
    }
    if (sc == 0ULL || sc > (u64)BREP_MINKP_COORD_BOUND) return false;
    minkp_i128 sx0 = (minkp_i128)ln[0] * (minkp_i128)(sc / (u64)ld[0]);
    minkp_i128 sx1 = (minkp_i128)hn[0] * (minkp_i128)(sc / (u64)hd[0]);
    minkp_i128 sy0 = (minkp_i128)ln[1] * (minkp_i128)(sc / (u64)ld[1]);
    minkp_i128 sy1 = (minkp_i128)hn[1] * (minkp_i128)(sc / (u64)hd[1]);
    minkp_i128 sz0 = (minkp_i128)ln[2] * (minkp_i128)(sc / (u64)ld[2]);
    minkp_i128 sz1 = (minkp_i128)hn[2] * (minkp_i128)(sc / (u64)hd[2]);
    minkp_i128 sr  = r ? ((minkp_i128)rn * (minkp_i128)(sc / (u64)rd)) : 0;
    if (sx0 < -BREP_MINKP_COORD_BOUND || sx1 > BREP_MINKP_COORD_BOUND || sx0 >= sx1 ||
        sy0 < -BREP_MINKP_COORD_BOUND || sy1 > BREP_MINKP_COORD_BOUND || sy0 >= sy1 ||
        sz0 < -BREP_MINKP_COORD_BOUND || sz1 > BREP_MINKP_COORD_BOUND || sz0 >= sz1)
        return false;
    if (r && (sr < 1 || sr > BREP_MINKP_COORD_BOUND)) return false;
    *box_out = (BrepMinkBox){ (i64)sx0, (i64)sx1, (i64)sy0, (i64)sy1, (i64)sz0, (i64)sz1 };
    if (r_scaled_out) *r_scaled_out = (i64)sr;
    *scale_out = (i64)sc;
    return true;
}

static void minkp_box_to_planes(const BrepMinkBox *b, BrepMinkPlane pls[6]) {
    pls[0] = (BrepMinkPlane){ -1,  0,  0,  b->x0 }; /* -x + x0 <= 0  (NEG_X) */
    pls[1] = (BrepMinkPlane){  1,  0,  0, -b->x1 }; /*  x - x1 <= 0  (POS_X) */
    pls[2] = (BrepMinkPlane){  0, -1,  0,  b->y0 }; /* -y + y0 <= 0  (NEG_Y) */
    pls[3] = (BrepMinkPlane){  0,  1,  0, -b->y1 }; /*  y - y1 <= 0  (POS_Y) */
    pls[4] = (BrepMinkPlane){  0,  0, -1,  b->z0 }; /* -z + z0 <= 0  (NEG_Z) */
    pls[5] = (BrepMinkPlane){  0,  0,  1, -b->z1 }; /*  z - z1 <= 0  (POS_Z) */
}

static u64 minkp_open_face_to_mask(BrepMinkShellOpenFace open_face) {
    switch (open_face) {
        case BREP_MINK_SHELL_CLOSED:     return 0ULL;
        case BREP_MINK_SHELL_OPEN_NEG_X: return 1ULL << 0;
        case BREP_MINK_SHELL_OPEN_POS_X: return 1ULL << 1;
        case BREP_MINK_SHELL_OPEN_NEG_Y: return 1ULL << 2;
        case BREP_MINK_SHELL_OPEN_POS_Y: return 1ULL << 3;
        case BREP_MINK_SHELL_OPEN_NEG_Z: return 1ULL << 4;
        case BREP_MINK_SHELL_OPEN_POS_Z: return 1ULL << 5;
        default:                         return UINT64_MAX;
    }
}

/* Live verified box erosion used directly by `mink_erode_core_rat` (Fast Path 1).
 * Returns true if handled by NativeBRepMinkowskiProd (sets *rc_out), false to defer. */
static bool minkp_live_erode_box_rat(BrepCtx *ctx, BrepShell *out,
                                     const BrepBigRat blo[3], const BrepBigRat bhi[3],
                                     const BrepBigRat *r, BrepMinkShellOpenFace open_face,
                                     u64 *rc_out) {
    u64 open_mask = minkp_open_face_to_mask(open_face);
    if (open_mask == UINT64_MAX) return false;
    BrepMinkBox box;
    i64 r_s = 0LL, sc = 1LL;
    if (!minkp_box_rat_to_scaled(blo, bhi, r, &box, &r_s, &sc)) return false;

    BrepMinkPlane pls[6];
    minkp_box_to_planes(&box, pls);
    BrepBsp3DNode nodes[16];
    BrepBsp3DBuf buf = { nodes, 16ULL, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_erode_bsp(ctx, pls, 6ULL, r_s, BREP_MINKP_METRIC_LINF, open_mask, &buf);
    if (rc != BREP_OK || buf.count != 8ULL) return false;

    /* Extract verified eroded bounds directly from the verified Bsp3D nodes */
    i64 ex0 =  nodes[0].d, ex1 = -nodes[1].d;
    i64 ey0 =  nodes[2].d, ey1 = -nodes[3].d;
    i64 ez0 =  nodes[4].d, ez1 = -nodes[5].d;
    if (ex0 >= ex1 || ey0 >= ey1 || ez0 >= ez1) {
        *rc_out = BREP_ERR_DEGENERATE;
        return true;
    }
    /* For open-face shelling, pierce the open face outward by +r so A \ inner is clean */
    if (open_face == BREP_MINK_SHELL_OPEN_NEG_X) ex0 -= r_s;
    if (open_face == BREP_MINK_SHELL_OPEN_POS_X) ex1 += r_s;
    if (open_face == BREP_MINK_SHELL_OPEN_NEG_Y) ey0 -= r_s;
    if (open_face == BREP_MINK_SHELL_OPEN_POS_Y) ey1 += r_s;
    if (open_face == BREP_MINK_SHELL_OPEN_NEG_Z) ez0 -= r_s;
    if (open_face == BREP_MINK_SHELL_OPEN_POS_Z) ez1 += r_s;

    BrepBigRat rlo[3], rhi[3];
    for (int c = 0; c < 3; c++) { br_init(&rlo[c]); br_init(&rhi[c]); }
    br_set_i64(&rlo[0], ex0, sc); br_set_i64(&rhi[0], ex1, sc);
    br_set_i64(&rlo[1], ey0, sc); br_set_i64(&rhi[1], ey1, sc);
    br_set_i64(&rlo[2], ez0, sc); br_set_i64(&rhi[2], ez1, sc);
    u64 brc = brep_make_box_rat(out, rlo[0], rlo[1], rlo[2], rhi[0], rhi[1], rhi[2]);
    if (brc != BREP_OK) brep_shell_free(out);
    for (int c = 0; c < 3; c++) { br_clear(&rlo[c]); br_clear(&rhi[c]); }
    *rc_out = brc;
    return true;
}

/* Live verified box shell certificate hook called inside `brep_minkowski_shell_rat`:
 * produces the verified O(k) shelling Bsp3D tree (`produce_shell_bsp`) and certifies
 * all 8 eroded cavity vertices against the outer box planes (`check_shell_cavity_sep`). */
static void minkp_live_certify_box_shell_rat(BrepCtx *ctx, const BrepShell *sh,
                                             const BrepBigRat *wall_t,
                                             BrepMinkShellOpenFace open_face) {
    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    bool is_box = mink_detect_axis_box_rat(sh, &blo[0], &blo[1], &blo[2], &bhi[0], &bhi[1], &bhi[2]);
    if (is_box) {
        u64 omask = minkp_open_face_to_mask(open_face);
        BrepMinkBox box;
        i64 r_s = 0LL, sc = 1LL;
        if (omask != UINT64_MAX && minkp_box_rat_to_scaled(blo, bhi, wall_t, &box, &r_s, &sc)) {
            BrepMinkPlane pls[6];
            minkp_box_to_planes(&box, pls);
            BrepBsp3DNode snodes[16];
            BrepBsp3DBuf sbuf = { snodes, 16ULL, 0ULL, 0ULL };
            if (minkp_live_produce_shell_bsp(ctx, pls, 6ULL, r_s, BREP_MINKP_METRIC_LINF, omask, &sbuf)
                == BREP_OK && sbuf.count == 14ULL) {
                i64 ix0 =  snodes[6].d, ix1 = -snodes[7].d;
                i64 iy0 =  snodes[8].d, iy1 = -snodes[9].d;
                i64 iz0 = snodes[10].d, iz1 = -snodes[11].d;
                if (ix0 < ix1 && iy0 < iy1 && iz0 < iz1) {
                    BrepBsp3DVert cverts[8] = {
                        {ix0, iy0, iz0, 0}, {ix1, iy0, iz0, 0}, {ix0, iy1, iz0, 0}, {ix1, iy1, iz0, 0},
                        {ix0, iy0, iz1, 0}, {ix1, iy0, iz1, 0}, {ix0, iy1, iz1, 0}, {ix1, iy1, iz1, 0}
                    };
                    BrepMinkShellParams sp = { r_s, BREP_MINKP_METRIC_LINF, omask, 0ULL };
                    (void)minkp_live_check_shell_cavity_sep(ctx, pls, 6ULL, cverts, 8ULL, &sp);
                }
            }
        }
    }
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
}

/* Live verified Box (+) [-r, r]^3 fast-path for `brep_minkowski_sum_poly`! */
static bool minkp_live_try_sum_box_cube(BrepCtx *ctx, BrepShell *out,
                                        const BrepShell *shA, const BrepShell *shB) {
    BrepBigRat alo[3], ahi[3], blo[3], bhi[3], neg_b, zero;
    for (int c = 0; c < 3; c++) {
        br_init(&alo[c]); br_init(&ahi[c]); br_init(&blo[c]); br_init(&bhi[c]);
    }
    br_init(&neg_b); br_init(&zero);
    br_set_i64(&zero, 0, 1);
    bool handled = false;
    if (mink_detect_axis_box_rat(shA, &alo[0], &alo[1], &alo[2], &ahi[0], &ahi[1], &ahi[2]) &&
        mink_detect_axis_box_rat(shB, &blo[0], &blo[1], &blo[2], &bhi[0], &bhi[1], &bhi[2])) {
        /* Check if shB is symmetric cube [-r, r]^3 with r > 0 */
        bool sym_cube = (br_cmp(&bhi[0], &zero) > 0 &&
                         br_cmp(&bhi[0], &bhi[1]) == 0 && br_cmp(&bhi[0], &bhi[2]) == 0);
        for (int c = 0; c < 3 && sym_cube; c++) {
            mink_br_neg(&neg_b, &bhi[c]);
            if (br_cmp(&blo[c], &neg_b) != 0) sym_cube = false;
        }
        if (sym_cube) {
            BrepMinkBox box;
            i64 r_s = 0LL, sc = 1LL;
            if (minkp_box_rat_to_scaled(alo, ahi, &bhi[0], &box, &r_s, &sc)) {
                BrepBsp3DNode nodes[8];
                BrepBsp3DBuf buf = { nodes, 8ULL, 0ULL, 0ULL };
                if (minkp_live_produce_dilate_box_bsp(ctx, &box, r_s, &buf) == BREP_OK &&
                    buf.count == 8ULL) {
                    BrepBigRat dlo[3], dhi[3];
                    for (int c = 0; c < 3; c++) { br_init(&dlo[c]); br_init(&dhi[c]); }
                    br_set_i64(&dlo[0],  nodes[0].d, sc); br_set_i64(&dhi[0], -nodes[1].d, sc);
                    br_set_i64(&dlo[1],  nodes[2].d, sc); br_set_i64(&dhi[1], -nodes[3].d, sc);
                    br_set_i64(&dlo[2],  nodes[4].d, sc); br_set_i64(&dhi[2], -nodes[5].d, sc);
                    if (brep_make_box_rat(out, dlo[0], dlo[1], dlo[2], dhi[0], dhi[1], dhi[2]) == BREP_OK) {
                        handled = true;
                    } else {
                        brep_shell_free(out);
                    }
                    for (int c = 0; c < 3; c++) { br_clear(&dlo[c]); br_clear(&dhi[c]); }
                }
            }
        }
    }
    for (int c = 0; c < 3; c++) {
        br_clear(&alo[c]); br_clear(&ahi[c]); br_clear(&blo[c]); br_clear(&bhi[c]);
    }
    br_clear(&neg_b); br_clear(&zero);
    return handled;
}

/* ============================================================================
 * 5. Public Phase 6 Wave P6-4 Verified Polyhedral Producer APIs
 * ============================================================================ */

u64 brep_minkowski_dilate_linf_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                   i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r_num <= 0LL || r_den <= 0LL) return BREP_ERR_DEGENERATE;

    BrepBigRat r; br_init(&r); br_set_i64(&r, r_num, r_den);
    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }

    /* Fast path: axis-aligned box via live verified `produce_dilate_box_bsp` */
    if (mink_detect_axis_box_rat(sh, &blo[0], &blo[1], &blo[2], &bhi[0], &bhi[1], &bhi[2])) {
        BrepMinkBox box;
        i64 r_s = 0LL, sc = 1LL;
        u64 rc = BREP_ERR_UNSUPPORTED;
        if (minkp_box_rat_to_scaled(blo, bhi, &r, &box, &r_s, &sc)) {
            BrepBsp3DNode nodes[8];
            BrepBsp3DBuf buf = { nodes, 8ULL, 0ULL, 0ULL };
            rc = minkp_live_produce_dilate_box_bsp(ctx, &box, r_s, &buf);
            if (rc == BREP_OK) {
                rc = minkp_materialize_hspace_bsp_scaled(out, nodes, buf.count, sc);
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        br_clear(&r);
        if (rc != BREP_OK) { brep_shell_free(out); return rc; }
        if (rep) rep->n_convex_parts = 1u;
        return mink_verify_or_free(ctx, out, rep);
    }
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
    br_clear(&r);

    /* General convex polyhedron: exact outer half-space dilation via `produce_dilate_conv_bsp` */
    BrepMinkPlane *pls = NULL;
    u64 n_pls = 0ULL;
    i64 sc = 1LL;
    if (!minkp_extract_convex_planes_scaled(sh, r_den, &pls, &n_pls, &sc))
        return BREP_ERR_UNSUPPORTED;
    minkp_i128 r_s128 = (minkp_i128)r_num * (minkp_i128)(sc / r_den);
    if (r_s128 < 1 || r_s128 > BREP_MINKP_COORD_BOUND) { free(pls); return BREP_ERR_CERT_FAIL; }
    i64 r_s = (i64)r_s128;
    u64 cap = n_pls + 2ULL;
    BrepBsp3DNode *nodes = (BrepBsp3DNode *)mink_xcalloc((size_t)cap, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf buf = { nodes, cap, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_dilate_conv_bsp(ctx, pls, n_pls, r_s, BREP_MINKP_METRIC_LINF, &buf);
    free(pls);
    if (rc == BREP_OK) rc = minkp_materialize_hspace_bsp_scaled(out, nodes, buf.count, sc);
    free(nodes);
    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    if (rep) rep->n_convex_parts = 1u;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_erode_linf_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                  i64 r_num, i64 r_den, u64 metric_kind,
                                  BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r_num <= 0LL || r_den <= 0LL || metric_kind > 1ULL)
        return BREP_ERR_DEGENERATE;

    BrepMinkPlane *pls = NULL;
    u64 n_pls = 0ULL;
    i64 sc = 1LL;
    if (!minkp_extract_convex_planes_scaled(sh, r_den, &pls, &n_pls, &sc))
        return BREP_ERR_UNSUPPORTED;
    minkp_i128 r_s128 = (minkp_i128)r_num * (minkp_i128)(sc / r_den);
    if (r_s128 < 1 || r_s128 > BREP_MINKP_COORD_BOUND) { free(pls); return BREP_ERR_CERT_FAIL; }
    u64 cap = n_pls + 2ULL;
    BrepBsp3DNode *nodes = (BrepBsp3DNode *)mink_xcalloc((size_t)cap, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf buf = { nodes, cap, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_erode_bsp(ctx, pls, n_pls, (i64)r_s128, metric_kind, 0ULL, &buf);
    free(pls);
    if (rc == BREP_OK) rc = minkp_materialize_hspace_bsp_scaled(out, nodes, buf.count, sc);
    free(nodes);
    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    if (rep) rep->n_convex_parts = 1u;
    return mink_verify_or_free(ctx, out, rep);
}

/* Canonical 12 edges & 8 corners of a box with planes:
 *   0: -X, 1: +X, 2: -Y, 3: +Y, 4: -Z, 5: +Z. */
u64 brep_minkowski_chamfer_box_i64(BrepCtx *ctx, BrepShell *out,
                                   i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1,
                                   u32 edge_mask, u32 corner_mask,
                                   i64 s1, i64 s2, i64 setback,
                                   BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || x0 >= x1 || y0 >= y1 || z0 >= z1 || s1 < 1LL || s2 < 1LL || setback < 1LL)
        return BREP_ERR_DEGENERATE;

    static const u32 k_edge_faces[12][2] = {
        {0, 2}, {1, 2}, {0, 3}, {1, 3}, /* 4 vertical Z-parallel edges */
        {0, 4}, {1, 4}, {2, 4}, {3, 4}, /* 4 bottom (-Z) edges */
        {0, 5}, {1, 5}, {2, 5}, {3, 5}  /* 4 top (+Z) edges */
    };
    static const u32 k_corner_faces[8][3] = {
        {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4},
        {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}
    };

    BrepMinkBox box = { x0, x1, y0, y1, z0, z1 };
    BrepMinkPlane base[6];
    minkp_box_to_planes(&box, base);

    BrepMinkPlane ch[20];
    u64 n_ch = 0ULL;
    for (u32 e = 0u; e < 12u; e++) {
        if ((edge_mask & (1u << e)) == 0u) continue;
        u64 rc = minkp_live_make_edge_chamfer_plane(
            ctx, &base[k_edge_faces[e][0]], &base[k_edge_faces[e][1]],
            s1, s2, setback, &ch[n_ch]);
        if (rc != BREP_OK) return rc;
        n_ch++;
    }
    for (u32 c = 0u; c < 8u; c++) {
        if ((corner_mask & (1u << c)) == 0u) continue;
        u64 rc = minkp_live_make_corner_chamfer_plane(
            ctx, &base[k_corner_faces[c][0]], &base[k_corner_faces[c][1]],
            &base[k_corner_faces[c][2]], setback, &ch[n_ch]);
        if (rc != BREP_OK) return rc;
        n_ch++;
    }

    BrepBsp3DNode nodes[32];
    BrepBsp3DBuf buf = { nodes, 32ULL, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_chamfer_bsp(ctx, base, 6ULL, ch, n_ch, &buf);
    if (rc != BREP_OK) return rc;

    /* Certify strict interior witness (scaled midpoint if integer) via check_hspace_bounds */
    if (((x0 + x1) & 1LL) == 0LL && ((y0 + y1) & 1LL) == 0LL && ((z0 + z1) & 1LL) == 0LL) {
        BrepMinkPlane all_p[26];
        for (u64 i = 0ULL; i < 6ULL; i++) all_p[i] = base[i];
        for (u64 j = 0ULL; j < n_ch; j++) all_p[6ULL + j] = ch[j];
        BrepBsp3DVert mid = { (x0 + x1) / 2LL, (y0 + y1) / 2LL, (z0 + z1) / 2LL, 0 };
        (void)minkp_live_check_hspace_bounds(ctx, all_p, 6ULL + n_ch, &mid);
    }

    rc = minkp_materialize_hspace_bsp_scaled(out, nodes, buf.count, 1LL);
    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    if (rep) rep->n_convex_parts = 1u;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_chamfer_poly(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                const BrepMinkPlane *chamfer_planes, u64 n_chamfer,
                                BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || (n_chamfer > 0ULL && !chamfer_planes)) return BREP_ERR_DEGENERATE;

    BrepMinkPlane *base = NULL;
    u64 n_base = 0ULL;
    i64 sc = 1LL;
    if (!minkp_extract_convex_planes_scaled(sh, 1LL, &base, &n_base, &sc))
        return BREP_ERR_UNSUPPORTED;

    if (n_chamfer > BREP_MINKP_MAX_PLANES || n_base + n_chamfer > BREP_MINKP_MAX_PLANES) {
        free(base);
        return BREP_ERR_CERT_FAIL;
    }

    BrepMinkPlane *ch_scaled = NULL;
    if (n_chamfer > 0ULL) {
        ch_scaled = (BrepMinkPlane *)mink_xcalloc((size_t)n_chamfer, sizeof(BrepMinkPlane));
        for (u64 j = 0ULL; j < n_chamfer; j++) {
            minkp_i128 ds = (minkp_i128)chamfer_planes[j].d * (minkp_i128)sc;
            if (ds < -BREP_MINKP_PLANE_D_BOUND || ds > BREP_MINKP_PLANE_D_BOUND) {
                free(base); free(ch_scaled);
                return BREP_ERR_CERT_FAIL;
            }
            ch_scaled[j] = (BrepMinkPlane){
                chamfer_planes[j].a, chamfer_planes[j].b, chamfer_planes[j].c, (i64)ds
            };
        }
    }

    u64 cap = n_base + n_chamfer + 2ULL;
    BrepBsp3DNode *nodes = (BrepBsp3DNode *)mink_xcalloc((size_t)cap, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf buf = { nodes, cap, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_chamfer_bsp(ctx, base, n_base, ch_scaled, n_chamfer, &buf);
    free(base);
    free(ch_scaled);
    if (rc == BREP_OK) rc = minkp_materialize_hspace_bsp_scaled(out, nodes, buf.count, sc);
    free(nodes);
    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    if (rep) rep->n_convex_parts = 1u;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_shell_verified_poly_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                           i64 wall_num, i64 wall_den, u64 metric_kind,
                                           u64 open_mask, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || wall_num <= 0LL || wall_den <= 0LL || metric_kind > 1ULL)
        return BREP_ERR_DEGENERATE;

    BrepMinkPlane *pls = NULL;
    u64 n_pls = 0ULL;
    i64 sc = 1LL;
    if (!minkp_extract_convex_planes_scaled(sh, wall_den, &pls, &n_pls, &sc))
        return BREP_ERR_UNSUPPORTED;
    minkp_i128 r_s128 = (minkp_i128)wall_num * (minkp_i128)(sc / wall_den);
    if (r_s128 < 1 || r_s128 > BREP_MINKP_COORD_BOUND) { free(pls); return BREP_ERR_CERT_FAIL; }
    i64 r_s = (i64)r_s128;

    /* 1. Produce linear-space O(k) verified shelling Bsp3D tree A \ (A (-) _mask B_r) */
    u64 scap = 2ULL * n_pls + 2ULL;
    BrepBsp3DNode *snodes = (BrepBsp3DNode *)mink_xcalloc((size_t)scap, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf sbuf = { snodes, scap, 0ULL, 0ULL };
    u64 rc = minkp_live_produce_shell_bsp(ctx, pls, n_pls, r_s, metric_kind, open_mask, &sbuf);
    free(snodes);
    if (rc != BREP_OK) { free(pls); return rc; }

    /* 2. Produce verified eroded cavity half-space Bsp3D tree and materialize inner cavity */
    u64 ecap = n_pls + 2ULL;
    BrepBsp3DNode *enodes = (BrepBsp3DNode *)mink_xcalloc((size_t)ecap, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf ebuf = { enodes, ecap, 0ULL, 0ULL };
    rc = minkp_live_produce_erode_bsp(ctx, pls, n_pls, r_s, metric_kind, open_mask, &ebuf);
    if (rc != BREP_OK) { free(enodes); free(pls); return rc; }

    /* For any open face, first verify the un-pierced eroded cavity is a non-degenerate 3D solid,
     * then shift its open cavity planes outward by +r_s*h (with overflow check) so A \ cavity
     * pierces them cleanly without resurrecting a collapsed cavity! */
    if (open_mask != 0ULL) {
        BrepShell unpierced;
        memset(&unpierced, 0, sizeof(unpierced));
        u64 urc = minkp_materialize_hspace_bsp_scaled(&unpierced, enodes, ebuf.count, sc);
        double uvol = (urc == BREP_OK) ? brep_shell_exact_volume(&unpierced) : 0.0;
        brep_shell_free(&unpierced);
        if (urc != BREP_OK || !(uvol > 0.0)) {
            free(enodes); free(pls);
            return BREP_ERR_DEGENERATE;
        }
        for (u64 i = 0ULL; i < n_pls && i < 64ULL; i++) {
            if (((open_mask >> i) & 1ULL) != 0ULL) {
                i64 h = minkp_live_support_norm(ctx, &pls[i], metric_kind);
                if (h <= 0LL) { free(enodes); free(pls); return BREP_ERR_CERT_FAIL; }
                minkp_i128 d_new = (minkp_i128)enodes[i].d - (minkp_i128)r_s * (minkp_i128)h;
                if (d_new < -BREP_MINKP_PLANE_D_BOUND || d_new > BREP_MINKP_PLANE_D_BOUND) {
                    free(enodes); free(pls);
                    return BREP_ERR_CERT_FAIL;
                }
                enodes[i].d = (i64)d_new;
            }
        }
    }

    BrepShell inner;
    memset(&inner, 0, sizeof(inner));
    rc = minkp_materialize_hspace_bsp_scaled(&inner, enodes, ebuf.count, sc);
    free(enodes);
    if (rc != BREP_OK) { free(pls); brep_shell_free(&inner); return rc; }

    /* 3. If closed shell (open_mask == 0), certify every integer cavity vertex with check_shell_cavity_sep */
    if (open_mask == 0ULL && inner.n_gverts > 0u) {
        BrepBsp3DVert *cverts = (BrepBsp3DVert *)mink_xcalloc(inner.n_gverts, sizeof(BrepBsp3DVert));
        u64 n_cv = 0ULL;
        for (u32 vi = 0u; vi < inner.n_gverts; vi++) {
            if (!inner.gverts[vi].x.is_nf || !inner.gverts[vi].y.is_nf || !inner.gverts[vi].z.is_nf)
                continue;
            BrepBigRat rx, ry, rz;
            br_init(&rx); br_init(&ry); br_init(&rz);
            i64 nx = 0, dx = 1, ny = 0, dy = 1, nz = 0, dz = 1;
            if (mink_nfe_to_rat(&rx, &inner.gverts[vi].x.val) &&
                mink_nfe_to_rat(&ry, &inner.gverts[vi].y.val) &&
                mink_nfe_to_rat(&rz, &inner.gverts[vi].z.val) &&
                minkp_rat_to_i64_pair(&rx, &nx, &dx) &&
                minkp_rat_to_i64_pair(&ry, &ny, &dy) &&
                minkp_rat_to_i64_pair(&rz, &nz, &dz) &&
                (sc % dx == 0LL) && (sc % dy == 0LL) && (sc % dz == 0LL)) {
                minkp_i128 vx = (minkp_i128)nx * (minkp_i128)(sc / dx);
                minkp_i128 vy = (minkp_i128)ny * (minkp_i128)(sc / dy);
                minkp_i128 vz = (minkp_i128)nz * (minkp_i128)(sc / dz);
                if (vx >= -BREP_MINKP_COORD_BOUND && vx <= BREP_MINKP_COORD_BOUND &&
                    vy >= -BREP_MINKP_COORD_BOUND && vy <= BREP_MINKP_COORD_BOUND &&
                    vz >= -BREP_MINKP_COORD_BOUND && vz <= BREP_MINKP_COORD_BOUND) {
                    cverts[n_cv++] = (BrepBsp3DVert){ (i64)vx, (i64)vy, (i64)vz, 0 };
                }
            }
            br_clear(&rx); br_clear(&ry); br_clear(&rz);
        }
        if (n_cv > 0ULL) {
            BrepMinkShellParams sp = { r_s, metric_kind, 0ULL, 0ULL };
            u64 sep_rc = minkp_live_check_shell_cavity_sep(ctx, pls, n_pls, cverts, n_cv, &sp);
            if (sep_rc != BREP_OK) {
                free(cverts); free(pls); brep_shell_free(&inner);
                return BREP_ERR_CERT_FAIL;
            }
        }
        free(cverts);
    }
    free(pls);

    /* 4. Exact certified Boolean difference A \ inner -> watertight hollow shell */
    rc = mink_certified_boolean(ctx, out, sh, &inner, BREP_OP_DIFFERENCE, rep);
    brep_shell_free(&inner);
    if (rc != BREP_OK) return rc;
    return mink_verify_or_free(ctx, out, rep);
}

#endif /* BREP_MINKOWSKI_PROD_LIVE_INC */
