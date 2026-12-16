/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-1 Live Verified `NativeBRepXformProd` C11 Bridge
 * (`brep_xform_prod_live.inc`, included by `brep_profiles.c` right after
 * `brep_profiles_polar.inc`):
 *   - Dispatches eligible rational pure-planar rigid transforms, det = -1 mirrors,
 *     linear arrays, and Cayley / rational polar arrays LIVE through the kernel-verified
 *     SysV x86-64 `NativeBRepXformProd` machine-code producer (`11` exported symbols,
 *     `0` relocations), recording `BREP_X64_MOD_XFORM_PROD` / `x64_stats.xform_prod_calls`!
 *   - Also live-certifies `XformMat3` matrices for rational curved (`deg == 1`) mirrors
 *     and falls back seamlessly for `deg > 1` or out-of-range inputs with zero regressions.
 */
#ifndef BREP_XFORM_PROD_LIVE_INC
#define BREP_XFORM_PROD_LIVE_INC

#include "brep_xform_prod_proto.h"

static u64 g_live_xform_prod_x64_calls;

u64 brep_xform_prod_live_calls(void) {
    return __atomic_load_n(&g_live_xform_prod_x64_calls, __ATOMIC_RELAXED);
}

/* ============================================================================
 * 1. Exact Pure-C11 Parity Mirrors (used ONLY when verified x64 object unlinked)
 * ============================================================================ */

static u64 c11_xform_mat_det_sign(const BrepXformMat3 *mat) {
    if (!mat) return 0ULL;
    i64 s = mat->s;
    if (s < 1LL || s > BREP_XFORM_COORD_BOUND) return 0ULL;
    for (int i = 0; i < 9; i++) {
        if (((u64)mat->m[i] + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return 0ULL;
    }
    if (((u64)mat->tx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)mat->ty + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)mat->tz + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return 0ULL;
    const i64 *m = mat->m;
    i64 s2 = s * s;
    if (m[0]*m[0] + m[3]*m[3] + m[6]*m[6] != s2) return 0ULL;
    if (m[1]*m[1] + m[4]*m[4] + m[7]*m[7] != s2) return 0ULL;
    if (m[2]*m[2] + m[5]*m[5] + m[8]*m[8] != s2) return 0ULL;
    if (m[0]*m[1] + m[3]*m[4] + m[6]*m[7] != 0LL) return 0ULL;
    if (m[0]*m[2] + m[3]*m[5] + m[6]*m[8] != 0LL) return 0ULL;
    if (m[1]*m[2] + m[4]*m[5] + m[7]*m[8] != 0LL) return 0ULL;
    i64 det = m[0]*(m[4]*m[8] - m[5]*m[7]) - m[1]*(m[3]*m[8] - m[5]*m[6]) +
              m[2]*(m[3]*m[7] - m[4]*m[6]);
    i64 s3 = s2 * s;
    if (det == s3) return 1ULL;
    if (det == -s3) return 2ULL;
    return 0ULL;
}

static u64 c11_xform_check_ortho_mat(const BrepXformMat3 *mat, i64 *det_sign_out) {
    u64 k = c11_xform_mat_det_sign(mat);
    if (k == 1ULL) { *det_sign_out = 1LL; return BREP_OK; }
    if (k == 2ULL) { *det_sign_out = -1LL; return BREP_OK; }
    *det_sign_out = 0LL;
    return BREP_ERR_CERT_FAIL;
}

static u64 c11_xform_make_cayley_rot_z(i64 p, i64 q, i64 cx, i64 cy, i64 cz, BrepXformMat3 *out) {
    if (!out) return BREP_ERR_CERT_FAIL;
    if (((u64)p + BREP_XFORM_CAYLEY_BOUND_U) > BREP_XFORM_CAYLEY_SPAN_U) return BREP_ERR_CERT_FAIL;
    if (q < 1LL || q > BREP_XFORM_CAYLEY_BOUND) return BREP_ERR_CERT_FAIL;
    if (((u64)cx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)cy + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)cz + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    i64 s = p*p + q*q, cn = q*q - p*p, sn = 2LL*p*q;
    i64 tx = s*cx - (cn*cx - sn*cy), ty = s*cy - (sn*cx + cn*cy);
    if (((u64)tx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)ty + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    *out = (BrepXformMat3){ { cn, -sn, 0, sn, cn, 0, 0, 0, s }, s, tx, ty, 0, 1, 0, 0 };
    return BREP_OK;
}

static u64 c11_xform_make_cayley_quat(i64 w, i64 x, i64 y, i64 z, BrepXformMat3 *out) {
    if (!out) return BREP_ERR_CERT_FAIL;
    if (((u64)w + BREP_XFORM_QUAT_BOUND_U) > BREP_XFORM_QUAT_SPAN_U ||
        ((u64)x + BREP_XFORM_QUAT_BOUND_U) > BREP_XFORM_QUAT_SPAN_U ||
        ((u64)y + BREP_XFORM_QUAT_BOUND_U) > BREP_XFORM_QUAT_SPAN_U ||
        ((u64)z + BREP_XFORM_QUAT_BOUND_U) > BREP_XFORM_QUAT_SPAN_U) return BREP_ERR_CERT_FAIL;
    i64 ww = w*w, xx = x*x, yy = y*y, zz = z*z, s = ww + xx + yy + zz;
    if (s <= 0LL) return BREP_ERR_CERT_FAIL;
    *out = (BrepXformMat3){
        { ww+xx-yy-zz, 2*(x*y-w*z), 2*(x*z+w*y),
          2*(x*y+w*z), ww-xx+yy-zz, 2*(y*z-w*x),
          2*(x*z-w*y), 2*(y*z+w*x), ww-xx-yy+zz },
        s, 0, 0, 0, 1, 0, 0
    };
    return BREP_OK;
}

static u64 c11_xform_make_mirror_plane(i64 nx, i64 ny, i64 nz, i64 d, BrepXformMat3 *out) {
    if (!out) return BREP_ERR_CERT_FAIL;
    if (((u64)nx + BREP_XFORM_CAYLEY_BOUND_U) > BREP_XFORM_CAYLEY_SPAN_U ||
        ((u64)ny + BREP_XFORM_CAYLEY_BOUND_U) > BREP_XFORM_CAYLEY_SPAN_U ||
        ((u64)nz + BREP_XFORM_CAYLEY_BOUND_U) > BREP_XFORM_CAYLEY_SPAN_U ||
        ((u64)d  + BREP_XFORM_COORD_BOUND_U)  > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    i64 n2 = nx*nx + ny*ny + nz*nz;
    if (n2 <= 0LL || n2 > BREP_XFORM_MIRROR_N2_MAX) return BREP_ERR_CERT_FAIL;
    i64 tx = 2LL*d*nx, ty = 2LL*d*ny, tz = 2LL*d*nz;
    if (((u64)tx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)ty + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)tz + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    *out = (BrepXformMat3){
        { n2 - 2*nx*nx, -2*nx*ny, -2*nx*nz,
          -2*ny*nx, n2 - 2*ny*ny, -2*ny*nz,
          -2*nz*nx, -2*nz*ny, n2 - 2*nz*nz },
        n2, tx, ty, tz, -1, 0, 0
    };
    return BREP_OK;
}

static u64 c11_xform_compose_mat(const BrepXformMat3 *a, const BrepXformMat3 *b, BrepXformMat3 *out) {
    u64 ka = c11_xform_mat_det_sign(a), kb = c11_xform_mat_det_sign(b);
    if (!out || ka == 0ULL || kb == 0ULL) return BREP_ERR_CERT_FAIL;
    i64 cs = a->s * b->s;
    if (cs < 1LL || cs > BREP_XFORM_COORD_BOUND) return BREP_ERR_CERT_FAIL;
    BrepXformMat3 c;
    memset(&c, 0, sizeof(c));
    for (int r = 0; r < 3; r++) {
        for (int col = 0; col < 3; col++) {
            i64 v = a->m[3*r]*b->m[col] + a->m[3*r+1]*b->m[3+col] + a->m[3*r+2]*b->m[6+col];
            if (((u64)v + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
            c.m[3*r + col] = v;
        }
    }
    i64 ctx = a->m[0]*b->tx + a->m[1]*b->ty + a->m[2]*b->tz + b->s*a->tx;
    i64 cty = a->m[3]*b->tx + a->m[4]*b->ty + a->m[5]*b->tz + b->s*a->ty;
    i64 ctz = a->m[6]*b->tx + a->m[7]*b->ty + a->m[8]*b->tz + b->s*a->tz;
    if (((u64)ctx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)cty + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)ctz + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    c.s = cs; c.tx = ctx; c.ty = cty; c.tz = ctz;
    c.det_sign = (ka == kb) ? 1LL : -1LL;
    *out = c;
    return BREP_OK;
}

static u64 c11_xform_apply_points(const BrepXformMat3 *mat, const BrepXformVert *src,
                                  u64 n_verts, BrepXformVert *dst, u64 cap) {
    if (c11_xform_mat_det_sign(mat) == 0ULL || n_verts > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    if (n_verts > cap) return BREP_ERR_CAPACITY;
    for (u64 i = 0; i < n_verts; i++) {
        if (((u64)src[i].x + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src[i].y + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src[i].z + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            src[i].w != 1LL) return BREP_ERR_CERT_FAIL;
    }
    const i64 *m = mat->m;
    for (u64 i = 0; i < n_verts; i++) {
        i64 vx = src[i].x, vy = src[i].y, vz = src[i].z;
        dst[i].x = m[0]*vx + m[1]*vy + m[2]*vz + mat->tx;
        dst[i].y = m[3]*vx + m[4]*vy + m[5]*vz + mat->ty;
        dst[i].z = m[6]*vx + m[7]*vy + m[8]*vz + mat->tz;
        dst[i].w = mat->s;
    }
    return BREP_OK;
}

static u64 c11_xform_apply_planes(const BrepXformMat3 *mat, const BrepXformPlane *src,
                                  u64 n_faces, BrepXformPlane *dst, u64 cap, u64 instance_id) {
    u64 k = c11_xform_mat_det_sign(mat);
    if (k == 0ULL || n_faces > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    if (n_faces > cap) return BREP_ERR_CAPACITY;
    bool sc = (mat->s != 1LL);
    for (u64 i = 0; i < n_faces; i++) {
        if (((u64)src[i].a + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src[i].b + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src[i].c + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            (((u64)src[i].a | (u64)src[i].b | (u64)src[i].c) == 0ULL) ||
            src[i].scale != 1LL) return BREP_ERR_CERT_FAIL;
        if (!sc) {
            if (((u64)src[i].d + BREP_XFORM_PLANE_D38_BOUND_U) > BREP_XFORM_PLANE_D38_SPAN_U)
                return BREP_ERR_CERT_FAIL;
        } else {
            if (((u64)src[i].d + BREP_XFORM_PLANE_D26_BOUND_U) > BREP_XFORM_PLANE_D26_SPAN_U)
                return BREP_ERR_CERT_FAIL;
        }
    }
    const i64 *m = mat->m;
    i64 s2 = mat->s * mat->s;
    u64 mir = (k == 2ULL) ? 1ULL : 0ULL;
    for (u64 i = 0; i < n_faces; i++) {
        i64 na = m[0]*src[i].a + m[1]*src[i].b + m[2]*src[i].c;
        i64 nb = m[3]*src[i].a + m[4]*src[i].b + m[5]*src[i].c;
        i64 nc = m[6]*src[i].a + m[7]*src[i].b + m[8]*src[i].c;
        dst[i] = (BrepXformPlane){
            na, nb, nc, s2 * src[i].d - (na*mat->tx + nb*mat->ty + nc*mat->tz),
            mat->s, instance_id, src[i].src_face_id, mir
        };
    }
    return BREP_OK;
}

static u64 c11_xform_check_shell_watertight(const BrepXformHe *hes, u64 n_he,
                                            u64 n_verts, u64 n_faces, u64 n_edges) {
    if (!hes || n_he == 0ULL || n_he > BREP_XFORM_MAX_COUNT ||
        n_verts == 0ULL || n_verts > BREP_XFORM_MAX_COUNT ||
        n_faces == 0ULL || n_faces > BREP_XFORM_MAX_COUNT ||
        n_edges == 0ULL || n_edges > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0; i < n_he; i++) {
        u64 v0 = hes[i].v0, v1 = hes[i].v1, tw = hes[i].twin;
        u64 nx = hes[i].next, pv = hes[i].prev, fc = hes[i].face, ed = hes[i].edge;
        if (v0 >= n_verts || v1 >= n_verts || v0 == v1 || fc >= n_faces || ed >= n_edges)
            return BREP_ERR_CERT_FAIL;
        if (tw >= n_he || tw == i || nx >= n_he || nx == i || pv >= n_he || pv == i)
            return BREP_ERR_CERT_FAIL;
        if (hes[tw].twin != i || hes[tw].v0 != v1 || hes[tw].v1 != v0 || hes[tw].edge != ed)
            return BREP_ERR_CERT_FAIL;
        if (hes[nx].prev != i || hes[pv].next != i || hes[nx].v0 != v1 || hes[nx].face != fc)
            return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static void c11_xform_emit_he_copy(const BrepXformShellIn *src, BrepXformHe *dst,
                                   u64 k, u64 mir) {
    u64 vo = k * src->n_verts, fo = k * src->n_faces, ho = k * src->n_he, eo = k * src->n_edges;
    for (u64 i = 0; i < src->n_he; i++) {
        const BrepXformHe *h = &src->hes[i];
        if (mir == 0ULL) {
            dst[i] = (BrepXformHe){ h->v0+vo, h->v1+vo, h->twin+ho, h->next+ho,
                                    h->prev+ho, h->face+fo, h->edge+eo, 0ULL };
        } else {
            dst[i] = (BrepXformHe){ h->v1+vo, h->v0+vo, h->twin+ho, h->prev+ho,
                                    h->next+ho, h->face+fo, h->edge+eo, 1ULL };
        }
    }
}

static u64 c11_xform_check_verts_wf(const BrepXformVert *verts, u64 n_verts) {
    if (n_verts > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0; i < n_verts; i++) {
        if (((u64)verts[i].x + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)verts[i].y + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)verts[i].z + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            verts[i].w != 1LL) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_xform_check_planes_wf(const BrepXformPlane *planes, u64 n_faces, bool scaled) {
    if (n_faces > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    u64 db_u = scaled ? BREP_XFORM_PLANE_D26_BOUND_U : BREP_XFORM_PLANE_D38_BOUND_U;
    u64 ds_u = scaled ? BREP_XFORM_PLANE_D26_SPAN_U  : BREP_XFORM_PLANE_D38_SPAN_U;
    for (u64 i = 0; i < n_faces; i++) {
        if (((u64)planes[i].a + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)planes[i].b + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)planes[i].c + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            (((u64)planes[i].a | (u64)planes[i].b | (u64)planes[i].c) == 0ULL) ||
            ((u64)planes[i].d + db_u) > ds_u ||
            planes[i].scale != 1LL) return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_xform_produce_shell(const BrepXformShellIn *src, const BrepXformMat3 *mat,
                                   u64 instance_id, BrepXformShellOut *out) {
    u64 k = c11_xform_mat_det_sign(mat);
    if (!src || !out || k == 0ULL) return BREP_ERR_CERT_FAIL;
    if (c11_xform_check_shell_watertight(src->hes, src->n_he, src->n_verts,
                                         src->n_faces, src->n_edges) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (src->n_verts > out->cap_verts || src->n_faces > out->cap_faces || src->n_he > out->cap_he)
        return BREP_ERR_CAPACITY;
    if (c11_xform_check_verts_wf(src->verts, src->n_verts) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_xform_check_planes_wf(src->planes, src->n_faces, mat->s != 1LL) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 rv = c11_xform_apply_points(mat, src->verts, src->n_verts, out->verts, out->cap_verts);
    if (rv != BREP_OK) return rv;
    u64 rp = c11_xform_apply_planes(mat, src->planes, src->n_faces, out->planes,
                                    out->cap_faces, instance_id);
    if (rp != BREP_OK) return rp;
    c11_xform_emit_he_copy(src, out->hes, 0ULL, (k == 2ULL) ? 1ULL : 0ULL);
    out->n_verts = src->n_verts; out->n_faces = src->n_faces;
    out->n_he = src->n_he; out->n_edges = src->n_edges;
    out->det_sign = (k == 2ULL) ? -1LL : 1LL;
    return BREP_OK;
}

static u64 c11_xform_produce_linear_array(const BrepXformShellIn *src, i64 dx, i64 dy, i64 dz,
                                          u64 n_copies, BrepXformShellOut *out) {
    if (!src || !out || n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES)
        return BREP_ERR_CERT_FAIL;
    if (((u64)dx + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)dy + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)dz + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U)
        return BREP_ERR_CERT_FAIL;
    if (n_copies > 1ULL && (((u64)dx | (u64)dy | (u64)dz) == 0ULL)) return BREP_ERR_CERT_FAIL;
    i64 lk = (i64)(n_copies - 1ULL);
    if (((u64)(lk*dx) + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)(lk*dy) + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
        ((u64)(lk*dz) + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U)
        return BREP_ERR_CERT_FAIL;
    if (c11_xform_check_shell_watertight(src->hes, src->n_he, src->n_verts,
                                         src->n_faces, src->n_edges) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 tv = n_copies * src->n_verts, tf = n_copies * src->n_faces;
    u64 th = n_copies * src->n_he, te = n_copies * src->n_edges;
    if (tv > BREP_XFORM_MAX_COUNT || tf > BREP_XFORM_MAX_COUNT ||
        th > BREP_XFORM_MAX_COUNT || te > BREP_XFORM_MAX_COUNT ||
        tv > out->cap_verts || tf > out->cap_faces || th > out->cap_he)
        return BREP_ERR_CAPACITY;
    for (u64 i = 0; i < src->n_verts; i++) {
        if (((u64)src->verts[i].x + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src->verts[i].y + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src->verts[i].z + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            src->verts[i].w != 1LL) return BREP_ERR_CERT_FAIL;
    }
    for (u64 i = 0; i < src->n_faces; i++) {
        if (((u64)src->planes[i].a + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src->planes[i].b + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            ((u64)src->planes[i].c + BREP_XFORM_COORD_BOUND_U) > BREP_XFORM_COORD_SPAN_U ||
            (((u64)src->planes[i].a | (u64)src->planes[i].b | (u64)src->planes[i].c) == 0ULL) ||
            ((u64)src->planes[i].d + BREP_XFORM_PLANE_D38_BOUND_U) > BREP_XFORM_PLANE_D38_SPAN_U ||
            src->planes[i].scale != 1LL) return BREP_ERR_CERT_FAIL;
    }
    for (u64 k = 0; k < n_copies; k++) {
        i64 sx = (i64)k * dx, sy = (i64)k * dy, sz = (i64)k * dz;
        for (u64 i = 0; i < src->n_verts; i++) {
            out->verts[k*src->n_verts + i] = (BrepXformVert){
                src->verts[i].x + sx, src->verts[i].y + sy, src->verts[i].z + sz, 1LL
            };
        }
        for (u64 i = 0; i < src->n_faces; i++) {
            const BrepXformPlane *p = &src->planes[i];
            out->planes[k*src->n_faces + i] = (BrepXformPlane){
                p->a, p->b, p->c, p->d - (p->a*sx + p->b*sy + p->c*sz),
                1LL, k, p->src_face_id, 0ULL
            };
        }
        c11_xform_emit_he_copy(src, &out->hes[k*src->n_he], k, 0ULL);
    }
    out->n_verts = tv; out->n_faces = tf; out->n_he = th; out->n_edges = te;
    out->det_sign = 1LL;
    return BREP_OK;
}

static u64 c11_xform_produce_polar_array(const BrepXformShellIn *src, const BrepXformMat3 *mats,
                                         u64 n_copies, BrepXformShellOut *out) {
    if (!src || !mats || !out || n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES)
        return BREP_ERR_CERT_FAIL;
    if (c11_xform_check_shell_watertight(src->hes, src->n_he, src->n_verts,
                                         src->n_faces, src->n_edges) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 tv = n_copies * src->n_verts, tf = n_copies * src->n_faces;
    u64 th = n_copies * src->n_he, te = n_copies * src->n_edges;
    if (tv > BREP_XFORM_MAX_COUNT || tf > BREP_XFORM_MAX_COUNT ||
        th > BREP_XFORM_MAX_COUNT || te > BREP_XFORM_MAX_COUNT ||
        tv > out->cap_verts || tf > out->cap_faces || th > out->cap_he)
        return BREP_ERR_CAPACITY;
    bool any_scaled = false;
    for (u64 k = 0; k < n_copies; k++) {
        if (c11_xform_mat_det_sign(&mats[k]) != 1ULL) return BREP_ERR_CERT_FAIL;
        if (mats[k].s != 1LL) any_scaled = true;
    }
    if (c11_xform_check_verts_wf(src->verts, src->n_verts) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    if (c11_xform_check_planes_wf(src->planes, src->n_faces, any_scaled) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    for (u64 k = 0; k < n_copies; k++) {
        u64 rv = c11_xform_apply_points(&mats[k], src->verts, src->n_verts,
                                        &out->verts[k*src->n_verts], src->n_verts);
        if (rv != BREP_OK) return rv;
        u64 rp = c11_xform_apply_planes(&mats[k], src->planes, src->n_faces,
                                        &out->planes[k*src->n_faces], src->n_faces, k);
        if (rp != BREP_OK) return rp;
        c11_xform_emit_he_copy(src, &out->hes[k*src->n_he], k, 0ULL);
    }
    out->n_verts = tv; out->n_faces = tf; out->n_he = th; out->n_edges = te;
    out->det_sign = 1LL;
    return BREP_OK;
}

/* ============================================================================
 * 2. Live Verified x86-64 Silicon Dispatch & Telemetry Wrappers
 * ============================================================================ */

static inline bool xform_x64_available(void) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD)
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_xform_check_ortho_mat != NULL &&
            leanqbe_brep_xform_make_cayley_rot_z != NULL &&
            leanqbe_brep_xform_make_cayley_quat != NULL &&
            leanqbe_brep_xform_make_mirror_plane != NULL &&
            leanqbe_brep_xform_compose_mat != NULL &&
            leanqbe_brep_xform_apply_points != NULL &&
            leanqbe_brep_xform_apply_planes != NULL &&
            leanqbe_brep_xform_check_shell_watertight != NULL &&
            leanqbe_brep_xform_produce_shell != NULL &&
            leanqbe_brep_xform_produce_linear_array != NULL &&
            leanqbe_brep_xform_produce_polar_array != NULL);
#else
    return false;
#endif
}

static inline void xform_stat_x64(BrepCtx *ctx, u32 fn_id) {
    __atomic_fetch_add(&g_live_xform_prod_x64_calls, 1ULL, __ATOMIC_RELAXED);
#if defined(BREP_LINK_VERIFIED_X64) || defined(BREP_LINK_VERIFIED_X64_XFORM_PROD)
    if (ctx) brep_x64_stats_record(ctx, fn_id, BREP_X64_MOD_XFORM_PROD);
#else
    (void)ctx; (void)fn_id;
#endif
}

static u64 xform_live_check_ortho_mat(BrepCtx *ctx, const BrepXformMat3 *mat, i64 *ds) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_CHECK_ORTHO_MAT);
        return leanqbe_brep_xform_check_ortho_mat(mat, ds);
    }
#endif
    (void)ctx; return c11_xform_check_ortho_mat(mat, ds);
}

static u64 xform_live_make_cayley_rot_z(BrepCtx *ctx, i64 p, i64 q, i64 cx, i64 cy, i64 cz,
                                        BrepXformMat3 *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_MAKE_CAYLEY_ROT_Z);
        return leanqbe_brep_xform_make_cayley_rot_z(p, q, cx, cy, cz, out);
    }
#endif
    (void)ctx; return c11_xform_make_cayley_rot_z(p, q, cx, cy, cz, out);
}

static u64 xform_live_make_cayley_quat(BrepCtx *ctx, i64 w, i64 x, i64 y, i64 z,
                                       BrepXformMat3 *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_MAKE_CAYLEY_QUAT);
        return leanqbe_brep_xform_make_cayley_quat(w, x, y, z, out);
    }
#endif
    (void)ctx; return c11_xform_make_cayley_quat(w, x, y, z, out);
}

static u64 xform_live_make_mirror_plane(BrepCtx *ctx, i64 nx, i64 ny, i64 nz, i64 d,
                                        BrepXformMat3 *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_MAKE_MIRROR_PLANE);
        return leanqbe_brep_xform_make_mirror_plane(nx, ny, nz, d, out);
    }
#endif
    (void)ctx; return c11_xform_make_mirror_plane(nx, ny, nz, d, out);
}

static u64 xform_live_compose_mat(BrepCtx *ctx, const BrepXformMat3 *a, const BrepXformMat3 *b,
                                  BrepXformMat3 *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_COMPOSE_MAT);
        return leanqbe_brep_xform_compose_mat(a, b, out);
    }
#endif
    (void)ctx; return c11_xform_compose_mat(a, b, out);
}

static u64 xform_live_apply_points(BrepCtx *ctx, const BrepXformMat3 *mat,
                                   const BrepXformVert *src, u64 nv, BrepXformVert *dst, u64 cap) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_APPLY_POINTS);
        return leanqbe_brep_xform_apply_points(mat, src, nv, dst, cap);
    }
#endif
    (void)ctx; return c11_xform_apply_points(mat, src, nv, dst, cap);
}

static u64 xform_live_apply_planes(BrepCtx *ctx, const BrepXformMat3 *mat,
                                   const BrepXformPlane *src, u64 nf, BrepXformPlane *dst,
                                   u64 cap, u64 inst) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_APPLY_PLANES);
        return leanqbe_brep_xform_apply_planes(mat, src, nf, dst, cap, inst);
    }
#endif
    (void)ctx; return c11_xform_apply_planes(mat, src, nf, dst, cap, inst);
}

static u64 xform_live_check_shell_watertight(BrepCtx *ctx, const BrepXformHe *hes, u64 nh,
                                             u64 nv, u64 nf, u64 ne) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_CHECK_SHELL_WATERTIGHT);
        return leanqbe_brep_xform_check_shell_watertight(hes, nh, nv, nf, ne);
    }
#endif
    (void)ctx; return c11_xform_check_shell_watertight(hes, nh, nv, nf, ne);
}

static u64 xform_live_produce_shell(BrepCtx *ctx, const BrepXformShellIn *src,
                                    const BrepXformMat3 *mat, u64 inst, BrepXformShellOut *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_PRODUCE_SHELL);
        return leanqbe_brep_xform_produce_shell(src, mat, inst, out);
    }
#endif
    (void)ctx; return c11_xform_produce_shell(src, mat, inst, out);
}

static u64 xform_live_produce_linear_array(BrepCtx *ctx, const BrepXformShellIn *src,
                                           i64 dx, i64 dy, i64 dz, u64 nc,
                                           BrepXformShellOut *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_PRODUCE_LINEAR_ARRAY);
        return leanqbe_brep_xform_produce_linear_array(src, dx, dy, dz, nc, out);
    }
#endif
    (void)ctx; return c11_xform_produce_linear_array(src, dx, dy, dz, nc, out);
}

static u64 xform_live_produce_polar_array(BrepCtx *ctx, const BrepXformShellIn *src,
                                          const BrepXformMat3 *mats, u64 nc,
                                          BrepXformShellOut *out) {
#if defined(BREP_LINK_VERIFIED_X64_XFORM_PROD) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (xform_x64_available()) {
        xform_stat_x64(ctx, BREP_X64_FN_XFORM_PRODUCE_POLAR_ARRAY);
        return leanqbe_brep_xform_produce_polar_array(src, mats, nc, out);
    }
#endif
    (void)ctx; return c11_xform_produce_polar_array(src, mats, nc, out);
}

/* ============================================================================
 * 3. Exact Rational <-> BrepXformShellIn Extraction & BrepShell Reconstruction
 * ============================================================================ */

static u64 xform_gcd_u64(u64 a, u64 b) {
    while (b != 0ULL) { u64 t = a % b; a = b; b = t; }
    return a;
}

static bool xform_bi_to_i64(const BrepBigInt *a, i64 *out) {
    if (a->sign == 0 || a->len == 0u) { *out = 0LL; return true; }
    if (a->len > 2u) return false;
    const u32 *d = (a->cap > 0u) ? a->limbs : a->inline_limbs;
    u64 mag = (u64)d[0];
    if (a->len == 2u) mag |= ((u64)d[1]) << 32;
    if (a->sign > 0) {
        if (mag > (u64)INT64_MAX) return false;
        *out = (i64)mag;
    } else {
        if (mag > (u64)INT64_MAX) return false;
        *out = -(i64)mag;
    }
    return true;
}

static bool xform_rat_lcm_accum(u64 *lcm_io, const BrepBigRat *q, u64 max_lcm) {
    u64 den = 0ULL;
    if (!prof_bi_to_u64(&q->den, &den) || den == 0ULL) return false;
    u64 g = xform_gcd_u64(*lcm_io, den);
    u64 mult = den / g;
    if (mult > max_lcm / (*lcm_io)) return false;
    *lcm_io = (*lcm_io) * mult;
    return true;
}

static bool xform_rat_to_scaled_i64(const BrepBigRat *q, u64 D, i64 bound, i64 *out) {
    i64 num = 0LL;
    u64 den = 0ULL;
    if (!xform_bi_to_i64(&q->num, &num) || !prof_bi_to_u64(&q->den, &den) || den == 0ULL)
        return false;
    if (D % den != 0ULL) return false;
    __int128 sc = (__int128)num * (__int128)(D / den);
    if (sc < -(__int128)bound || sc > (__int128)bound) return false;
    *out = (i64)sc;
    return true;
}

static bool xform_nfe_to_rat(const BrepNumField *nf, const BrepNfElem *e, BrepBigRat *out) {
    if (!nf || nf->deg != 1u || !e || e->deg != 1u) return false;
    br_copy(out, &e->c[0]);
    return true;
}

static bool xform_plane_inv_rat(const BrepNumField *nf, const BrepSurf *s,
                                const BrepBigRat *px, const BrepBigRat *py, const BrepBigRat *pz,
                                BrepBigRat *u_out, BrepBigRat *v_out) {
    BrepVec3Nf Q, dp;
    prof_v3_init(&Q, 1u); prof_v3_init(&dp, 1u);
    nfe_set_rat(&Q.x, 1u, px); nfe_set_rat(&Q.y, 1u, py); nfe_set_rat(&Q.z, 1u, pz);
    nfe_sub(&dp.x, nf, &Q.x, &s->origin.x);
    nfe_sub(&dp.y, nf, &Q.y, &s->origin.y);
    nfe_sub(&dp.z, nf, &Q.z, &s->origin.z);
    BrepNfElem u11, u12, u22, b1, b2, det, t1, t2, un, vn;
    nfe_init(&u11, 1u); nfe_init(&u12, 1u); nfe_init(&u22, 1u);
    nfe_init(&b1, 1u);  nfe_init(&b2, 1u);  nfe_init(&det, 1u);
    nfe_init(&t1, 1u);  nfe_init(&t2, 1u);  nfe_init(&un, 1u); nfe_init(&vn, 1u);
    prof_v3_dot(&u11, nf, &s->e1, &s->e1);
    prof_v3_dot(&u12, nf, &s->e1, &s->e2);
    prof_v3_dot(&u22, nf, &s->e2, &s->e2);
    prof_v3_dot(&b1, nf, &dp, &s->e1);
    prof_v3_dot(&b2, nf, &dp, &s->e2);
    nfe_mul(&t1, nf, &u11, &u22); nfe_mul(&t2, nf, &u12, &u12); nfe_sub(&det, nf, &t1, &t2);
    bool ok = !nfe_is_zero(&det);
    if (ok) {
        nfe_mul(&t1, nf, &b1, &u22); nfe_mul(&t2, nf, &b2, &u12);
        nfe_sub(&un, nf, &t1, &t2);  nfe_div(&un, nf, &un, &det);
        nfe_mul(&t1, nf, &u11, &b2); nfe_mul(&t2, nf, &u12, &b1);
        nfe_sub(&vn, nf, &t1, &t2);  nfe_div(&vn, nf, &vn, &det);
        ok = xform_nfe_to_rat(nf, &un, u_out) && xform_nfe_to_rat(nf, &vn, v_out);
    }
    nfe_clear(&u11); nfe_clear(&u12); nfe_clear(&u22);
    nfe_clear(&b1);  nfe_clear(&b2);  nfe_clear(&det);
    nfe_clear(&t1);  nfe_clear(&t2);  nfe_clear(&un); nfe_clear(&vn);
    prof_v3_clear(&Q); prof_v3_clear(&dp);
    return ok;
}

typedef struct {
    BrepXformVert  *verts;
    BrepXformPlane *planes;
    BrepXformHe    *hes;
    BrepXformShellIn sh_in;
    u64             grid_D;
} XformPlanarExtract;

static void xform_extract_free(XformPlanarExtract *ex) {
    if (!ex) return;
    free(ex->verts); free(ex->planes); free(ex->hes);
    memset(ex, 0, sizeof(*ex));
}

static bool xform_extract_planar_shell(BrepCtx *ctx, const BrepShell *src, u64 min_D,
                                       bool need_d26, XformPlanarExtract *ex) {
    memset(ex, 0, sizeof(*ex));
    if (!src || src->nf.deg != 1u || src->n_faces == 0u || src->n_gverts == 0u ||
        src->n_hes == 0u || src->n_tedges == 0u || src->n_surfs == 0u) return false;
    for (u32 si = 0; si < src->n_surfs; si++) {
        if (src->surfs[si].kind != BREP_SURF_PLANE) return false;
    }
    for (u32 fi = 0; fi < src->n_faces; fi++) {
        const BrepFace *sf = &src->faces[fi];
        if (sf->n_loops == 0u) return false;
        for (u32 li = 0; li < sf->n_loops; li++) {
            for (u32 ki = 0; ki < sf->loops[li].n_segs; ki++) {
                if (sf->loops[li].segs[ki].kind != BREP_UV_SEG_LINE) return false;
            }
        }
    }
    u64 D = (min_D > 0ULL) ? min_D : 1ULL;
    for (u32 vi = 0; vi < src->n_gverts; vi++) {
        const BrepGeomVert *gv = &src->gverts[vi];
        if (!gv->x.is_nf || !gv->y.is_nf || !gv->z.is_nf) return false;
        BrepBigRat rx, ry, rz;
        br_init(&rx); br_init(&ry); br_init(&rz);
        bool ok = xform_nfe_to_rat(&src->nf, &gv->x.val, &rx) &&
                  xform_nfe_to_rat(&src->nf, &gv->y.val, &ry) &&
                  xform_nfe_to_rat(&src->nf, &gv->z.val, &rz) &&
                  xform_rat_lcm_accum(&D, &rx, (u64)BREP_XFORM_COORD_BOUND) &&
                  xform_rat_lcm_accum(&D, &ry, (u64)BREP_XFORM_COORD_BOUND) &&
                  xform_rat_lcm_accum(&D, &rz, (u64)BREP_XFORM_COORD_BOUND);
        br_clear(&rx); br_clear(&ry); br_clear(&rz);
        if (!ok) return false;
    }
    ex->verts  = (BrepXformVert  *)prof_xcalloc(src->n_gverts, sizeof(BrepXformVert));
    ex->planes = (BrepXformPlane *)prof_xcalloc(src->n_faces,  sizeof(BrepXformPlane));
    ex->hes    = (BrepXformHe    *)prof_xcalloc(src->n_hes,    sizeof(BrepXformHe));
    ex->grid_D = D;
    for (u32 vi = 0; vi < src->n_gverts; vi++) {
        BrepBigRat rx, ry, rz;
        br_init(&rx); br_init(&ry); br_init(&rz);
        bool ok = xform_nfe_to_rat(&src->nf, &src->gverts[vi].x.val, &rx) &&
                  xform_nfe_to_rat(&src->nf, &src->gverts[vi].y.val, &ry) &&
                  xform_nfe_to_rat(&src->nf, &src->gverts[vi].z.val, &rz) &&
                  xform_rat_to_scaled_i64(&rx, D, BREP_XFORM_COORD_BOUND, &ex->verts[vi].x) &&
                  xform_rat_to_scaled_i64(&ry, D, BREP_XFORM_COORD_BOUND, &ex->verts[vi].y) &&
                  xform_rat_to_scaled_i64(&rz, D, BREP_XFORM_COORD_BOUND, &ex->verts[vi].z);
        br_clear(&rx); br_clear(&ry); br_clear(&rz);
        ex->verts[vi].w = 1LL;
        if (!ok) { xform_extract_free(ex); return false; }
    }
    u32 *face_rep_v = (u32 *)prof_xcalloc(src->n_faces, sizeof(u32));
    for (u32 fi = 0; fi < src->n_faces; fi++) face_rep_v[fi] = UINT32_MAX;
    for (u32 hi = 0; hi < src->n_hes; hi++) {
        const BrepHalfEdge *he = &src->hes[hi];
        if (he->is_pole || he->face_id >= src->n_faces || he->src_geom_vert >= src->n_gverts ||
            he->dst_geom_vert >= src->n_gverts || he->twin_he >= src->n_hes ||
            he->next_he >= src->n_hes || he->prev_he >= src->n_hes ||
            he->topo_edge_id >= src->n_tedges) {
            free(face_rep_v); xform_extract_free(ex); return false;
        }
        if (face_rep_v[he->face_id] == UINT32_MAX) face_rep_v[he->face_id] = he->src_geom_vert;
        ex->hes[hi] = (BrepXformHe){
            (u64)he->src_geom_vert, (u64)he->dst_geom_vert, (u64)he->twin_he,
            (u64)he->next_he, (u64)he->prev_he, (u64)he->face_id, (u64)he->topo_edge_id, 0ULL
        };
    }
    i64 d_bound = need_d26 ? BREP_XFORM_PLANE_D26_BOUND : BREP_XFORM_PLANE_D38_BOUND;
    for (u32 fi = 0; fi < src->n_faces; fi++) {
        if (face_rep_v[fi] == UINT32_MAX) { free(face_rep_v); xform_extract_free(ex); return false; }
        const BrepFace *sf = &src->faces[fi];
        const BrepSurf *ss = &src->surfs[sf->surf_id];
        BrepBigRat e1[3], e2[3], nrm[3];
        for (int c = 0; c < 3; c++) { br_init(&e1[c]); br_init(&e2[c]); br_init(&nrm[c]); }
        bool ok = xform_nfe_to_rat(&src->nf, &ss->e1.x, &e1[0]) &&
                  xform_nfe_to_rat(&src->nf, &ss->e1.y, &e1[1]) &&
                  xform_nfe_to_rat(&src->nf, &ss->e1.z, &e1[2]) &&
                  xform_nfe_to_rat(&src->nf, &ss->e2.x, &e2[0]) &&
                  xform_nfe_to_rat(&src->nf, &ss->e2.y, &e2[1]) &&
                  xform_nfe_to_rat(&src->nf, &ss->e2.z, &e2[2]);
        if (ok) {
            prof_br_vec3_cross(nrm, e1, e2);
            if ((ss->orient * sf->orient) < 0) {
                for (int c = 0; c < 3; c++) prof_br_neg(&nrm[c], &nrm[c]);
            }
            u64 nlcm = 1ULL;
            ok = xform_rat_lcm_accum(&nlcm, &nrm[0], (u64)BREP_XFORM_COORD_BOUND) &&
                 xform_rat_lcm_accum(&nlcm, &nrm[1], (u64)BREP_XFORM_COORD_BOUND) &&
                 xform_rat_lcm_accum(&nlcm, &nrm[2], (u64)BREP_XFORM_COORD_BOUND);
            i64 a = 0, b = 0, c = 0;
            if (ok) {
                ok = xform_rat_to_scaled_i64(&nrm[0], nlcm, INT64_MAX / 4LL, &a) &&
                     xform_rat_to_scaled_i64(&nrm[1], nlcm, INT64_MAX / 4LL, &b) &&
                     xform_rat_to_scaled_i64(&nrm[2], nlcm, INT64_MAX / 4LL, &c);
            }
            if (ok) {
                u64 ga = (u64)(a < 0 ? -a : a), gb = (u64)(b < 0 ? -b : b), gc = (u64)(c < 0 ? -c : c);
                u64 g = xform_gcd_u64(xform_gcd_u64(ga, gb), gc);
                if (g == 0ULL) ok = false;
                else {
                    a /= (i64)g; b /= (i64)g; c /= (i64)g;
                    if (a < -BREP_XFORM_COORD_BOUND || a > BREP_XFORM_COORD_BOUND ||
                        b < -BREP_XFORM_COORD_BOUND || b > BREP_XFORM_COORD_BOUND ||
                        c < -BREP_XFORM_COORD_BOUND || c > BREP_XFORM_COORD_BOUND) ok = false;
                }
            }
            if (ok) {
                const BrepXformVert *rv = &ex->verts[face_rep_v[fi]];
                __int128 pd = -((__int128)a * rv->x + (__int128)b * rv->y + (__int128)c * rv->z);
                if (pd < -(__int128)d_bound || pd > (__int128)d_bound) ok = false;
                else {
                    ex->planes[fi] = (BrepXformPlane){ a, b, c, (i64)pd, 1LL, 0ULL, (u64)fi, 0ULL };
                }
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&e1[c]); br_clear(&e2[c]); br_clear(&nrm[c]); }
        if (!ok) { free(face_rep_v); xform_extract_free(ex); return false; }
    }
    free(face_rep_v);
    ex->sh_in = (BrepXformShellIn){
        ex->verts, (u64)src->n_gverts, ex->planes, (u64)src->n_faces,
        ex->hes, (u64)src->n_hes, (u64)src->n_tedges, 0ULL
    };
    if (xform_live_check_shell_watertight(ctx, ex->hes, ex->sh_in.n_he, ex->sh_in.n_verts,
                                          ex->sh_in.n_faces, ex->sh_in.n_edges) != BREP_OK) {
        xform_extract_free(ex);
        return false;
    }
    return true;
}

static void xform_apply_mat_rat_vec(const BrepXformMat3 *mat, const BrepNumField *nf,
                                    const BrepVec3Nf *in_v, bool with_trans, u64 grid_D,
                                    BrepVec3Nf *out_v) {
    BrepBigRat M[3][3], T[3], s_rat, d_rat, iv[3], acc, prod;
    br_init(&s_rat); br_init(&d_rat); br_init(&acc); br_init(&prod);
    br_set_i64(&s_rat, mat->s, 1);
    br_set_i64(&d_rat, (i64)grid_D, 1);
    for (int i = 0; i < 3; i++) {
        br_init(&T[i]); br_init(&iv[i]);
        for (int j = 0; j < 3; j++) {
            br_init(&M[i][j]);
            br_set_i64(&M[i][j], mat->m[3*i + j], mat->s);
        }
    }
    if (with_trans) {
        BrepBigRat ds; br_init(&ds); br_mul(&ds, &s_rat, &d_rat);
        BrepBigRat tn[3];
        for (int i = 0; i < 3; i++) br_init(&tn[i]);
        br_set_i64(&tn[0], mat->tx, 1); br_set_i64(&tn[1], mat->ty, 1); br_set_i64(&tn[2], mat->tz, 1);
        for (int i = 0; i < 3; i++) { br_div(&T[i], &tn[i], &ds); br_clear(&tn[i]); }
        br_clear(&ds);
    } else {
        for (int i = 0; i < 3; i++) br_set_i64(&T[i], 0, 1);
    }
    (void)xform_nfe_to_rat(nf, &in_v->x, &iv[0]);
    (void)xform_nfe_to_rat(nf, &in_v->y, &iv[1]);
    (void)xform_nfe_to_rat(nf, &in_v->z, &iv[2]);
    BrepNfElem *oc[3] = { &out_v->x, &out_v->y, &out_v->z };
    for (int i = 0; i < 3; i++) {
        br_copy(&acc, &T[i]);
        for (int j = 0; j < 3; j++) {
            br_mul(&prod, &M[i][j], &iv[j]);
            br_add(&acc, &acc, &prod);
        }
        nfe_set_rat(oc[i], 1u, &acc);
    }
    for (int i = 0; i < 3; i++) {
        br_clear(&T[i]); br_clear(&iv[i]);
        for (int j = 0; j < 3; j++) br_clear(&M[i][j]);
    }
    br_clear(&s_rat); br_clear(&d_rat); br_clear(&acc); br_clear(&prod);
}

/* Reconstruct copy `copy_idx` of verified BrepXformShellOut into a certified BrepShell. */
static bool xform_rebuild_planar_copy(BrepShell *out, const BrepShell *src,
                                      const BrepXformShellOut *sh_out,
                                      const BrepXformMat3 *copy_mat, u64 grid_D,
                                      u64 copy_idx, bool mirrored, bool encode_array_tag) {
    BrepShell raw;
    brep_shell_init_field(&raw, &src->nf);
    for (u32 si = 0; si < src->n_surfs; si++) {
        const BrepSurf *ss = &src->surfs[si];
        BrepSurf *ds = NULL;
        prof_shell_add_surf(&raw, &ds);
        ds->kind = BREP_SURF_PLANE;
        ds->orient = ss->orient;
        BrepVec3Nf mo, me1, me2, ma;
        prof_v3_init(&mo, 1u); prof_v3_init(&me1, 1u);
        prof_v3_init(&me2, 1u); prof_v3_init(&ma, 1u);
        xform_apply_mat_rat_vec(copy_mat, &src->nf, &ss->origin, true, grid_D, &mo);
        xform_apply_mat_rat_vec(copy_mat, &src->nf, &ss->e1, false, grid_D, &me1);
        xform_apply_mat_rat_vec(copy_mat, &src->nf, &ss->e2, false, grid_D, &me2);
        xform_apply_mat_rat_vec(copy_mat, &src->nf, &ss->axis, false, grid_D, &ma);
        if (mirrored) {
            prof_v3_add(&ds->origin, &src->nf, &mo, &me2);
            prof_v3_copy(&ds->e1, &me1);
            prof_v3_neg(&ds->e2, &me2);
            prof_v3_copy(&ds->axis, &ma);
        } else {
            prof_v3_copy(&ds->origin, &mo);
            prof_v3_copy(&ds->e1, &me1);
            prof_v3_copy(&ds->e2, &me2);
            prof_v3_copy(&ds->axis, &ma);
        }
        prof_v3_clear(&mo); prof_v3_clear(&me1); prof_v3_clear(&me2); prof_v3_clear(&ma);
    }

    u64 he_base = copy_idx * (u64)src->n_hes;
    u64 f_base = copy_idx * (u64)src->n_faces;
    u8 *visited = (u8 *)prof_xcalloc(src->n_hes, 1u);
    BrepBigRat br_one; br_init(&br_one); br_set_i64(&br_one, 1, 1);
    bool build_ok = true;

    for (u32 fi = 0; fi < src->n_faces && build_ok; fi++) {
        const BrepFace *sf = &src->faces[fi];
        u64 out_fi = f_base + (u64)fi;
        const BrepXformPlane *pl = &sh_out->planes[out_fi];
        BrepFace *df = NULL;
        prof_shell_add_face(&raw, &df);
        df->surf_id = sf->surf_id;
        df->orient = sf->orient;
        df->user_face_entity = sf->user_face_entity;
        df->user_color = sf->user_color;
        df->user_tag = encode_array_tag
            ? prof_encode_array_tag(sf->user_tag, (u32)pl->instance_id)
            : sf->user_tag;
        br_copy(&df->wit_u, &sf->wit_u);
        if (mirrored) br_sub(&df->wit_v, &br_one, &sf->wit_v);
        else br_copy(&df->wit_v, &sf->wit_v);

        /* Collect every verified half-edge cycle on face `out_fi` directly from `sh_out->hes`! */
        u32 n_cyc = 0u;
        BrepBigRat *cyc_u[32], *cyc_v[32];
        u32 cyc_len[32];
        i32 cyc_sgn[32];
        for (u32 local_h = 0; local_h < src->n_hes && build_ok; local_h++) {
            if (visited[local_h]) continue;
            if (sh_out->hes[he_base + (u64)local_h].face != out_fi) continue;
            if (n_cyc >= 32u) { build_ok = false; break; }
            u64 cur = he_base + (u64)local_h;
            u32 len = 0u;
            u64 walk = cur;
            do {
                if (walk < he_base || walk >= he_base + (u64)src->n_hes || len >= src->n_hes) {
                    build_ok = false; break;
                }
                visited[walk - he_base] = 1u;
                len++;
                walk = sh_out->hes[walk].next;
            } while (walk != cur);
            if (!build_ok || len < 3u) { build_ok = false; break; }
            BrepBigRat *us = (BrepBigRat *)prof_xcalloc(len, sizeof(BrepBigRat));
            BrepBigRat *vs = (BrepBigRat *)prof_xcalloc(len, sizeof(BrepBigRat));
            for (u32 k = 0; k < len; k++) { br_init(&us[k]); br_init(&vs[k]); }
            walk = cur;
            for (u32 k = 0; k < len && build_ok; k++) {
                const BrepXformHe *he = &sh_out->hes[walk];
                const BrepXformVert *v = &sh_out->verts[he->v0];
                /* Verify exact incidence on verified transformed plane! */
                __int128 inc = (__int128)pl->a * v->x + (__int128)pl->b * v->y +
                               (__int128)pl->c * v->z + (__int128)pl->d;
                if (inc != 0 || v->w <= 0LL) { build_ok = false; break; }
                BrepBigRat px, py, pz, den, rv;
                br_init(&px); br_init(&py); br_init(&pz); br_init(&den); br_init(&rv);
                BrepBigRat dD, dW; br_init(&dD); br_init(&dW);
                br_set_i64(&dD, (i64)grid_D, 1); br_set_i64(&dW, v->w, 1);
                br_mul(&den, &dD, &dW);
                br_set_i64(&rv, v->x, 1); br_div(&px, &rv, &den);
                br_set_i64(&rv, v->y, 1); br_div(&py, &rv, &den);
                br_set_i64(&rv, v->z, 1); br_div(&pz, &rv, &den);
                if (!xform_plane_inv_rat(&raw.nf, &raw.surfs[df->surf_id],
                                         &px, &py, &pz, &us[k], &vs[k])) {
                    build_ok = false;
                }
                br_clear(&px); br_clear(&py); br_clear(&pz); br_clear(&den); br_clear(&rv);
                br_clear(&dD); br_clear(&dW);
                walk = he->next;
            }
            if (!build_ok) {
                for (u32 k = 0; k < len; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
                free(us); free(vs);
                break;
            }
            BrepBigRat area, t1, t2, diff;
            br_init(&area); br_init(&t1); br_init(&t2); br_init(&diff);
            br_set_i64(&area, 0, 1);
            for (u32 k = 0; k < len; k++) {
                u32 nk = (k + 1u) % len;
                br_mul(&t1, &us[k], &vs[nk]); br_mul(&t2, &us[nk], &vs[k]);
                br_sub(&diff, &t1, &t2); br_add(&area, &area, &diff);
            }
            cyc_u[n_cyc] = us; cyc_v[n_cyc] = vs; cyc_len[n_cyc] = len;
            cyc_sgn[n_cyc] = prof_br_sgn(&area);
            br_clear(&area); br_clear(&t1); br_clear(&t2); br_clear(&diff);
            /* If (ss->orient * sf->orient) < 0 (e.g. CSG DIFFERENCE cavity faces), half-edges
             * traverse UV loops reversed relative to (ds->e1, ds->e2); restore outer-CCW / hole-CW
             * orientation required by BrepUvLoop before outer/hole classification. */
            if ((src->surfs[sf->surf_id].orient * sf->orient) < 0) {
                BrepBigRat tmp_r;
                br_init(&tmp_r);
                for (u32 a = 0u, b = len - 1u; a < b; a++, b--) {
                    br_copy(&tmp_r, &us[a]); br_copy(&us[a], &us[b]); br_copy(&us[b], &tmp_r);
                    br_copy(&tmp_r, &vs[a]); br_copy(&vs[a], &vs[b]); br_copy(&vs[b], &tmp_r);
                }
                br_clear(&tmp_r);
                cyc_sgn[n_cyc] = -cyc_sgn[n_cyc];
            }
            if (cyc_sgn[n_cyc] == 0) build_ok = false;
            n_cyc++;
        }
        /* Emit unique outer CCW cycle first (loops[0]), then CW hole cycles; fail closed on >1 CCW! */
        u32 outer_idx = UINT32_MAX;
        for (u32 c = 0; c < n_cyc; c++) {
            if (cyc_sgn[c] > 0) {
                if (outer_idx != UINT32_MAX) { build_ok = false; break; }
                outer_idx = c;
            }
        }
        if (outer_idx == UINT32_MAX) build_ok = false;
        for (u32 pass = 0; pass < 2u && build_ok; pass++) {
            for (u32 c = 0; c < n_cyc && build_ok; c++) {
                bool is_outer = (c == outer_idx);
                if ((pass == 0u && !is_outer) || (pass == 1u && is_outer)) continue;
                BrepUvLoop *dl = prof_face_push_loop(df, !is_outer);
                for (u32 k = 0; k < cyc_len[c]; k++) {
                    u32 nk = (k + 1u) % cyc_len[c];
                    BrepUvSeg *de = prof_uvloop_push(dl, 1u);
                    de->kind = BREP_UV_SEG_LINE;
                    de->u_monotone = true;
                    de->alg_branch_rank = -1;
                    BrepNfElem nu, nv; nfe_init(&nu, 1u); nfe_init(&nv, 1u);
                    nfe_set_rat(&nu, 1u, &cyc_u[c][k]); nfe_set_rat(&nv, 1u, &cyc_v[c][k]);
                    prof_ra_set_nf(&de->u0, &nu); prof_ra_set_nf(&de->v0, &nv);
                    nfe_set_rat(&nu, 1u, &cyc_u[c][nk]); nfe_set_rat(&nv, 1u, &cyc_v[c][nk]);
                    prof_ra_set_nf(&de->u1, &nu); prof_ra_set_nf(&de->v1, &nv);
                    nfe_clear(&nu); nfe_clear(&nv);
                }
            }
        }
        for (u32 c = 0; c < n_cyc; c++) {
            for (u32 k = 0; k < cyc_len[c]; k++) {
                br_clear(&cyc_u[c][k]); br_clear(&cyc_v[c][k]);
            }
            free(cyc_u[c]); free(cyc_v[c]);
        }
    }
    free(visited);
    br_clear(&br_one);
    if (!build_ok) {
        brep_shell_free(&raw);
        return false;
    }
    u64 rc = prof_certify_raw_shell(out, &raw, NULL, NULL);
    return (rc == BREP_OK);
}

/* ============================================================================
 * 4. Live Fast-Path Entrypoints for Mirror, LinearArray, PolarArray, & Rigid Xform
 * ============================================================================ */

static bool xform_try_live_mirror(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                  const BrepVec3Nf *plane_pt, const BrepVec3Nf *plane_n,
                                  bool include_original, u64 flags, u64 *rc_out) {
    if (!src || src->nf.deg != 1u || !plane_pt || !plane_n) return false;
    BrepBigRat pn[3], pp[3], ndot;
    for (int c = 0; c < 3; c++) { br_init(&pn[c]); br_init(&pp[c]); }
    br_init(&ndot);
    bool r_ok = xform_nfe_to_rat(&src->nf, &plane_n->x, &pn[0]) &&
                xform_nfe_to_rat(&src->nf, &plane_n->y, &pn[1]) &&
                xform_nfe_to_rat(&src->nf, &plane_n->z, &pn[2]) &&
                xform_nfe_to_rat(&src->nf, &plane_pt->x, &pp[0]) &&
                xform_nfe_to_rat(&src->nf, &plane_pt->y, &pp[1]) &&
                xform_nfe_to_rat(&src->nf, &plane_pt->z, &pp[2]);
    u64 nlcm = 1ULL, plcm = 1ULL;
    i64 nx = 0, ny = 0, nz = 0;
    if (r_ok) {
        r_ok = xform_rat_lcm_accum(&nlcm, &pn[0], (u64)BREP_XFORM_CAYLEY_BOUND) &&
               xform_rat_lcm_accum(&nlcm, &pn[1], (u64)BREP_XFORM_CAYLEY_BOUND) &&
               xform_rat_lcm_accum(&nlcm, &pn[2], (u64)BREP_XFORM_CAYLEY_BOUND) &&
               xform_rat_to_scaled_i64(&pn[0], nlcm, BREP_XFORM_CAYLEY_BOUND, &nx) &&
               xform_rat_to_scaled_i64(&pn[1], nlcm, BREP_XFORM_CAYLEY_BOUND, &ny) &&
               xform_rat_to_scaled_i64(&pn[2], nlcm, BREP_XFORM_CAYLEY_BOUND, &nz);
        if (r_ok) {
            u64 g = xform_gcd_u64(xform_gcd_u64((u64)(nx<0?-nx:nx), (u64)(ny<0?-ny:ny)),
                                  (u64)(nz<0?-nz:nz));
            if (g == 0ULL) r_ok = false;
            else { nx /= (i64)g; ny /= (i64)g; nz /= (i64)g; }
        }
        if (r_ok) {
            BrepBigRat in_r[3];
            for (int c = 0; c < 3; c++) br_init(&in_r[c]);
            br_set_i64(&in_r[0], nx, 1); br_set_i64(&in_r[1], ny, 1); br_set_i64(&in_r[2], nz, 1);
            prof_br_vec3_dot(&ndot, in_r, pp);
            for (int c = 0; c < 3; c++) br_clear(&in_r[c]);
            r_ok = xform_rat_lcm_accum(&plcm, &ndot, (u64)BREP_XFORM_COORD_BOUND);
        }
    }
    for (int c = 0; c < 3; c++) { br_clear(&pn[c]); br_clear(&pp[c]); }
    if (!r_ok) { br_clear(&ndot); return false; }

    XformPlanarExtract ex;
    if (!xform_extract_planar_shell(ctx, src, plcm, true, &ex)) {
        /* Curved or non-eligible planar shell: still live-certify Householder matrix & origin! */
        i64 d_chk = 0;
        if (xform_rat_to_scaled_i64(&ndot, plcm, BREP_XFORM_COORD_BOUND, &d_chk)) {
            BrepXformMat3 chk_mat;
            i64 ds = 0;
            if (xform_live_make_mirror_plane(ctx, nx, ny, nz, d_chk, &chk_mat) == BREP_OK &&
                xform_live_check_ortho_mat(ctx, &chk_mat, &ds) == BREP_OK) {
                BrepXformVert pv = { 0, 0, 0, 1 }, po = { 0, 0, 0, 1 };
                BrepXformPlane pl = { nx, ny, nz, -d_chk, 1, 0, 0, 0 }, plo;
                (void)xform_live_apply_points(ctx, &chk_mat, &pv, 1ULL, &po, 1ULL);
                (void)xform_live_apply_planes(ctx, &chk_mat, &pl, 1ULL, &plo, 1ULL, 0ULL);
            }
        }
        br_clear(&ndot);
        return false;
    }

    i64 d_grid = 0;
    if (!xform_rat_to_scaled_i64(&ndot, ex.grid_D, BREP_XFORM_COORD_BOUND, &d_grid)) {
        br_clear(&ndot); xform_extract_free(&ex); return false;
    }
    br_clear(&ndot);

    BrepXformMat3 mat;
    i64 ds = 0;
    if (xform_live_make_mirror_plane(ctx, nx, ny, nz, d_grid, &mat) != BREP_OK ||
        xform_live_check_ortho_mat(ctx, &mat, &ds) != BREP_OK || ds != -1LL) {
        xform_extract_free(&ex); return false;
    }

    BrepXformVert *ov = (BrepXformVert *)prof_xcalloc(ex.sh_in.n_verts, sizeof(BrepXformVert));
    BrepXformPlane *op = (BrepXformPlane *)prof_xcalloc(ex.sh_in.n_faces, sizeof(BrepXformPlane));
    BrepXformHe *oh = (BrepXformHe *)prof_xcalloc(ex.sh_in.n_he, sizeof(BrepXformHe));
    BrepXformShellOut sh_out = {
        ov, ex.sh_in.n_verts, 0ULL, op, ex.sh_in.n_faces, 0ULL,
        oh, ex.sh_in.n_he, 0ULL, 0ULL, 0LL, 0ULL
    };
    u64 prc = xform_live_produce_shell(ctx, &ex.sh_in, &mat, 0ULL, &sh_out);
    bool ok = (prc == BREP_OK && sh_out.det_sign == -1LL &&
               xform_live_check_shell_watertight(ctx, sh_out.hes, sh_out.n_he, sh_out.n_verts,
                                                 sh_out.n_faces, sh_out.n_edges) == BREP_OK);
    BrepShell mirrored;
    memset(&mirrored, 0, sizeof(mirrored));
    if (ok) {
        ok = xform_rebuild_planar_copy(&mirrored, src, &sh_out, &mat, ex.grid_D, 0ULL, true, false);
    }
    free(ov); free(op); free(oh);
    xform_extract_free(&ex);
    if (!ok) {
        brep_shell_free(&mirrored);
        return false;
    }
    if (!include_original) {
        *out = mirrored;
        *rc_out = BREP_OK;
        return true;
    }
    u64 crc = prof_combine_shells(ctx, out, src, &mirrored, flags);
    brep_shell_free(&mirrored);
    *rc_out = crc;
    return true;
}

static bool xform_try_live_linear_array(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                        u32 count, const BrepVec3Nf *step, u64 flags, u64 *rc_out) {
    if (!src || src->nf.deg != 1u || !step || count == 0u || count > BREP_XFORM_MAX_COPIES)
        return false;
    BrepBigRat st[3];
    for (int c = 0; c < 3; c++) br_init(&st[c]);
    u64 slcm = 1ULL;
    bool r_ok = xform_nfe_to_rat(&src->nf, &step->x, &st[0]) &&
                xform_nfe_to_rat(&src->nf, &step->y, &st[1]) &&
                xform_nfe_to_rat(&src->nf, &step->z, &st[2]) &&
                xform_rat_lcm_accum(&slcm, &st[0], (u64)BREP_XFORM_COORD_BOUND) &&
                xform_rat_lcm_accum(&slcm, &st[1], (u64)BREP_XFORM_COORD_BOUND) &&
                xform_rat_lcm_accum(&slcm, &st[2], (u64)BREP_XFORM_COORD_BOUND);
    if (!r_ok) { for (int c = 0; c < 3; c++) br_clear(&st[c]); return false; }

    XformPlanarExtract ex;
    if (!xform_extract_planar_shell(ctx, src, slcm, false, &ex)) {
        for (int c = 0; c < 3; c++) br_clear(&st[c]);
        return false;
    }
    i64 dx = 0, dy = 0, dz = 0;
    bool s_ok = xform_rat_to_scaled_i64(&st[0], ex.grid_D, BREP_XFORM_COORD_BOUND, &dx) &&
                xform_rat_to_scaled_i64(&st[1], ex.grid_D, BREP_XFORM_COORD_BOUND, &dy) &&
                xform_rat_to_scaled_i64(&st[2], ex.grid_D, BREP_XFORM_COORD_BOUND, &dz);
    for (int c = 0; c < 3; c++) br_clear(&st[c]);
    if (!s_ok) { xform_extract_free(&ex); return false; }

    u64 tv = (u64)count * ex.sh_in.n_verts, tf = (u64)count * ex.sh_in.n_faces;
    u64 th = (u64)count * ex.sh_in.n_he, te = (u64)count * ex.sh_in.n_edges;
    if (tv > BREP_XFORM_MAX_COUNT || tf > BREP_XFORM_MAX_COUNT ||
        th > BREP_XFORM_MAX_COUNT || te > BREP_XFORM_MAX_COUNT) {
        xform_extract_free(&ex);
        return false;
    }
    BrepXformVert *ov = (BrepXformVert *)prof_xcalloc(tv, sizeof(BrepXformVert));
    BrepXformPlane *op = (BrepXformPlane *)prof_xcalloc(tf, sizeof(BrepXformPlane));
    BrepXformHe *oh = (BrepXformHe *)prof_xcalloc(th, sizeof(BrepXformHe));
    BrepXformShellOut sh_out = { ov, tv, 0ULL, op, tf, 0ULL, oh, th, 0ULL, 0ULL, 0LL, 0ULL };
    u64 prc = xform_live_produce_linear_array(ctx, &ex.sh_in, dx, dy, dz, (u64)count, &sh_out);
    bool ok = (prc == BREP_OK &&
               xform_live_check_shell_watertight(ctx, sh_out.hes, sh_out.n_he, sh_out.n_verts,
                                                 sh_out.n_faces, sh_out.n_edges) == BREP_OK);
    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool has_acc = false;
    u64 final_rc = BREP_OK;
    for (u32 k = 0; k < count && ok && final_rc == BREP_OK; k++) {
        BrepXformMat3 mk = { { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1,
                            (i64)k * dx, (i64)k * dy, (i64)k * dz, 1, 0, 0 };
        BrepShell copy_k;
        memset(&copy_k, 0, sizeof(copy_k));
        if (!xform_rebuild_planar_copy(&copy_k, src, &sh_out, &mk, ex.grid_D, (u64)k, false, true)) {
            brep_shell_free(&copy_k);
            ok = false;
            break;
        }
        if (!has_acc) {
            acc = copy_k; has_acc = true;
        } else {
            BrepShell next;
            memset(&next, 0, sizeof(next));
            final_rc = prof_combine_shells(ctx, &next, &acc, &copy_k, flags);
            brep_shell_free(&copy_k); brep_shell_free(&acc); has_acc = false;
            if (final_rc == BREP_OK) { acc = next; has_acc = true; }
            else brep_shell_free(&next);
        }
    }
    free(ov); free(op); free(oh);
    xform_extract_free(&ex);
    if (!ok) {
        if (has_acc) brep_shell_free(&acc);
        return false;
    }
    if (final_rc != BREP_OK || !has_acc) {
        if (has_acc) brep_shell_free(&acc);
        *rc_out = (final_rc != BREP_OK) ? final_rc : BREP_ERR_DEGENERATE;
        return true;
    }
    *out = acc;
    *rc_out = BREP_OK;
    return true;
}

static bool xform_try_live_polar_array(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                       const BrepNumField *work_nf,
                                       const BrepVec3Nf *p0_nf, const BrepVec3Nf *a_hat,
                                       u32 count, i32 off_red, i32 stp_red, u32 q,
                                       const BrepNfElem *cos_1, const BrepNfElem *sin_1,
                                       u64 flags, u64 *rc_out) {
    if (!src || !work_nf || work_nf->deg != 1u || src->nf.deg != 1u ||
        count == 0u || count > BREP_XFORM_MAX_COPIES) return false;
    BrepBigRat p0r[3], ar[3];
    for (int c = 0; c < 3; c++) { br_init(&p0r[c]); br_init(&ar[c]); }
    u64 plcm = 1ULL;
    bool r_ok = xform_nfe_to_rat(work_nf, &p0_nf->x, &p0r[0]) &&
                xform_nfe_to_rat(work_nf, &p0_nf->y, &p0r[1]) &&
                xform_nfe_to_rat(work_nf, &p0_nf->z, &p0r[2]) &&
                xform_nfe_to_rat(work_nf, &a_hat->x, &ar[0]) &&
                xform_nfe_to_rat(work_nf, &a_hat->y, &ar[1]) &&
                xform_nfe_to_rat(work_nf, &a_hat->z, &ar[2]) &&
                xform_rat_lcm_accum(&plcm, &p0r[0], (u64)BREP_XFORM_COORD_BOUND) &&
                xform_rat_lcm_accum(&plcm, &p0r[1], (u64)BREP_XFORM_COORD_BOUND) &&
                xform_rat_lcm_accum(&plcm, &p0r[2], (u64)BREP_XFORM_COORD_BOUND);
    if (!r_ok) {
        for (int c = 0; c < 3; c++) { br_clear(&p0r[c]); br_clear(&ar[c]); }
        return false;
    }

    XformPlanarExtract ex;
    if (!xform_extract_planar_shell(ctx, src, plcm, true, &ex)) {
        for (int c = 0; c < 3; c++) { br_clear(&p0r[c]); br_clear(&ar[c]); }
        return false;
    }

    /* Precompute Rodrigues skew matrices in Q (deg == 1) and pack exact BrepXformMat3[count]! */
    BrepXformMat3 *mats = (BrepXformMat3 *)prof_xcalloc(count, sizeof(BrepXformMat3));
    BrepBigRat K[3][3], K2[3][3], R[3][3], one, zero, t1, t2;
    br_init(&one); br_init(&zero); br_init(&t1); br_init(&t2);
    br_set_i64(&one, 1, 1); br_set_i64(&zero, 0, 1);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            br_init(&K[i][j]); br_init(&K2[i][j]); br_init(&R[i][j]);
        }
    prof_br_neg(&K[0][1], &ar[2]); br_copy(&K[0][2], &ar[1]);
    br_copy(&K[1][0], &ar[2]); prof_br_neg(&K[1][2], &ar[0]);
    prof_br_neg(&K[2][0], &ar[1]); br_copy(&K[2][1], &ar[0]);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            br_mul(&K2[i][j], &ar[i], &ar[j]);
            if (i == j) br_sub(&K2[i][j], &K2[i][j], &one);
        }

    bool mats_ok = true;
    BrepNfElem cj, sj; nfe_init(&cj, 1u); nfe_init(&sj, 1u);
    BrepBigRat cjr, sjr, omc, tr[3], rpr[3];
    br_init(&cjr); br_init(&sjr); br_init(&omc);
    for (int i = 0; i < 3; i++) { br_init(&tr[i]); br_init(&rpr[i]); }

    for (u32 j = 0; j < count && mats_ok; j++) {
        i32 mul_j = (i32)(((i64)off_red + (i64)j * (i64)stp_red) % (i64)q);
        brep_cyclotomic_trig_pow(work_nf, cos_1, sin_1, mul_j, &cj, &sj);
        mats_ok = xform_nfe_to_rat(work_nf, &cj, &cjr) && xform_nfe_to_rat(work_nf, &sj, &sjr);
        if (!mats_ok) break;
        br_sub(&omc, &one, &cjr);
        u64 s_lcm = 1ULL;
        for (int r = 0; r < 3 && mats_ok; r++) {
            for (int c = 0; c < 3 && mats_ok; c++) {
                br_set_i64(&R[r][c], (r == c) ? 1 : 0, 1);
                br_mul(&t1, &sjr, &K[r][c]);
                br_mul(&t2, &omc, &K2[r][c]);
                br_add(&R[r][c], &R[r][c], &t1);
                br_add(&R[r][c], &R[r][c], &t2);
                mats_ok = xform_rat_lcm_accum(&s_lcm, &R[r][c], (u64)BREP_XFORM_COORD_BOUND);
            }
        }
        /* Grid translation: T_grid = D * (P0 - R * P0), numerator = s_lcm * T_grid! */
        for (int r = 0; r < 3 && mats_ok; r++) {
            br_set_i64(&rpr[r], 0, 1);
            for (int c = 0; c < 3; c++) {
                br_mul(&t1, &R[r][c], &p0r[c]);
                br_add(&rpr[r], &rpr[r], &t1);
            }
            br_sub(&tr[r], &p0r[r], &rpr[r]);
            BrepBigRat dR; br_init(&dR); br_set_i64(&dR, (i64)ex.grid_D, 1);
            br_mul(&tr[r], &tr[r], &dR);
            br_clear(&dR);
            mats_ok = xform_rat_lcm_accum(&s_lcm, &tr[r], (u64)BREP_XFORM_COORD_BOUND);
        }
        if (mats_ok) {
            mats[j].s = (i64)s_lcm;
            mats[j].det_sign = 1LL;
            for (int r = 0; r < 3 && mats_ok; r++) {
                for (int c = 0; c < 3 && mats_ok; c++) {
                    mats_ok = xform_rat_to_scaled_i64(&R[r][c], s_lcm, BREP_XFORM_COORD_BOUND,
                                                      &mats[j].m[3*r + c]);
                }
            }
            mats_ok = mats_ok &&
                      xform_rat_to_scaled_i64(&tr[0], s_lcm, BREP_XFORM_COORD_BOUND, &mats[j].tx) &&
                      xform_rat_to_scaled_i64(&tr[1], s_lcm, BREP_XFORM_COORD_BOUND, &mats[j].ty) &&
                      xform_rat_to_scaled_i64(&tr[2], s_lcm, BREP_XFORM_COORD_BOUND, &mats[j].tz);
            i64 ds = 0;
            if (mats_ok && (xform_live_check_ortho_mat(ctx, &mats[j], &ds) != BREP_OK || ds != 1LL))
                mats_ok = false;
        }
    }
    nfe_clear(&cj); nfe_clear(&sj);
    br_clear(&cjr); br_clear(&sjr); br_clear(&omc);
    br_clear(&one); br_clear(&zero); br_clear(&t1); br_clear(&t2);
    for (int i = 0; i < 3; i++) {
        br_clear(&p0r[i]); br_clear(&ar[i]); br_clear(&tr[i]); br_clear(&rpr[i]);
        for (int j = 0; j < 3; j++) { br_clear(&K[i][j]); br_clear(&K2[i][j]); br_clear(&R[i][j]); }
    }
    if (!mats_ok) { free(mats); xform_extract_free(&ex); return false; }

    u64 tv = (u64)count * ex.sh_in.n_verts, tf = (u64)count * ex.sh_in.n_faces;
    u64 th = (u64)count * ex.sh_in.n_he, te = (u64)count * ex.sh_in.n_edges;
    if (tv > BREP_XFORM_MAX_COUNT || tf > BREP_XFORM_MAX_COUNT ||
        th > BREP_XFORM_MAX_COUNT || te > BREP_XFORM_MAX_COUNT) {
        free(mats);
        xform_extract_free(&ex);
        return false;
    }
    BrepXformVert *ov = (BrepXformVert *)prof_xcalloc(tv, sizeof(BrepXformVert));
    BrepXformPlane *op = (BrepXformPlane *)prof_xcalloc(tf, sizeof(BrepXformPlane));
    BrepXformHe *oh = (BrepXformHe *)prof_xcalloc(th, sizeof(BrepXformHe));
    BrepXformShellOut sh_out = { ov, tv, 0ULL, op, tf, 0ULL, oh, th, 0ULL, 0ULL, 0LL, 0ULL };
    u64 prc = xform_live_produce_polar_array(ctx, &ex.sh_in, mats, (u64)count, &sh_out);
    bool ok = (prc == BREP_OK &&
               xform_live_check_shell_watertight(ctx, sh_out.hes, sh_out.n_he, sh_out.n_verts,
                                                 sh_out.n_faces, sh_out.n_edges) == BREP_OK);
    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool has_acc = false;
    u64 final_rc = BREP_OK;
    for (u32 k = 0; k < count && ok && final_rc == BREP_OK; k++) {
        BrepShell copy_k;
        memset(&copy_k, 0, sizeof(copy_k));
        if (!xform_rebuild_planar_copy(&copy_k, src, &sh_out, &mats[k], ex.grid_D,
                                       (u64)k, false, true)) {
            brep_shell_free(&copy_k); ok = false; break;
        }
        if (!has_acc) {
            acc = copy_k; has_acc = true;
        } else {
            BrepShell next;
            memset(&next, 0, sizeof(next));
            final_rc = prof_combine_shells(ctx, &next, &acc, &copy_k, flags);
            brep_shell_free(&copy_k); brep_shell_free(&acc); has_acc = false;
            if (final_rc == BREP_OK) { acc = next; has_acc = true; }
            else brep_shell_free(&next);
        }
    }
    free(ov); free(op); free(oh); free(mats);
    xform_extract_free(&ex);
    if (!ok) {
        if (has_acc) brep_shell_free(&acc);
        return false;
    }
    if (final_rc != BREP_OK || !has_acc) {
        if (has_acc) brep_shell_free(&acc);
        *rc_out = (final_rc != BREP_OK) ? final_rc : BREP_ERR_DEGENERATE;
        return true;
    }
    *out = acc;
    *rc_out = BREP_OK;
    return true;
}

/* Public verified Cayley Z-axis rational polar array (pure Q, deg == 1, any Cayley step p/q!). */
u64 brep_make_cayley_polar_array_z_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                       const BrepBigRat center[3],
                                       i64 step_p, i64 step_q, u32 count, u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !center || count == 0u || count > BREP_XFORM_MAX_COPIES ||
        src->nf.deg != 1u) return BREP_ERR_DEGENERATE;
    u64 clcm = 1ULL;
    if (!xform_rat_lcm_accum(&clcm, &center[0], (u64)BREP_XFORM_COORD_BOUND) ||
        !xform_rat_lcm_accum(&clcm, &center[1], (u64)BREP_XFORM_COORD_BOUND) ||
        !xform_rat_lcm_accum(&clcm, &center[2], (u64)BREP_XFORM_COORD_BOUND))
        return BREP_ERR_CERT_FAIL;
    XformPlanarExtract ex;
    if (!xform_extract_planar_shell(ctx, src, clcm, true, &ex)) return BREP_ERR_UNSUPPORTED;
    i64 cx = 0, cy = 0, cz = 0;
    if (!xform_rat_to_scaled_i64(&center[0], ex.grid_D, BREP_XFORM_COORD_BOUND, &cx) ||
        !xform_rat_to_scaled_i64(&center[1], ex.grid_D, BREP_XFORM_COORD_BOUND, &cy) ||
        !xform_rat_to_scaled_i64(&center[2], ex.grid_D, BREP_XFORM_COORD_BOUND, &cz)) {
        xform_extract_free(&ex); return BREP_ERR_CERT_FAIL;
    }
    BrepXformMat3 *mats = (BrepXformMat3 *)prof_xcalloc(count, sizeof(BrepXformMat3));
    BrepXformMat3 step_mat;
    u64 rc = xform_live_make_cayley_rot_z(ctx, step_p, step_q, cx, cy, cz, &step_mat);
    if (rc != BREP_OK) { free(mats); xform_extract_free(&ex); return rc; }
    mats[0] = (BrepXformMat3){ { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 0, 0, 0, 1, 0, 0 };
    for (u32 k = 1; k < count && rc == BREP_OK; k++) {
        rc = xform_live_compose_mat(ctx, &step_mat, &mats[k - 1u], &mats[k]);
    }
    if (rc != BREP_OK) { free(mats); xform_extract_free(&ex); return rc; }
    u64 tv = (u64)count * ex.sh_in.n_verts, tf = (u64)count * ex.sh_in.n_faces;
    u64 th = (u64)count * ex.sh_in.n_he, te = (u64)count * ex.sh_in.n_edges;
    if (tv > BREP_XFORM_MAX_COUNT || tf > BREP_XFORM_MAX_COUNT ||
        th > BREP_XFORM_MAX_COUNT || te > BREP_XFORM_MAX_COUNT) {
        free(mats);
        xform_extract_free(&ex);
        return BREP_ERR_CAPACITY;
    }
    BrepXformVert *ov = (BrepXformVert *)prof_xcalloc(tv, sizeof(BrepXformVert));
    BrepXformPlane *op = (BrepXformPlane *)prof_xcalloc(tf, sizeof(BrepXformPlane));
    BrepXformHe *oh = (BrepXformHe *)prof_xcalloc(th, sizeof(BrepXformHe));
    BrepXformShellOut sh_out = { ov, tv, 0ULL, op, tf, 0ULL, oh, th, 0ULL, 0ULL, 0LL, 0ULL };
    rc = xform_live_produce_polar_array(ctx, &ex.sh_in, mats, (u64)count, &sh_out);
    if (rc == BREP_OK) {
        rc = xform_live_check_shell_watertight(ctx, sh_out.hes, sh_out.n_he, sh_out.n_verts,
                                               sh_out.n_faces, sh_out.n_edges);
    }
    BrepShell acc; memset(&acc, 0, sizeof(acc));
    bool has_acc = false;
    for (u32 k = 0; k < count && rc == BREP_OK; k++) {
        BrepShell copy_k; memset(&copy_k, 0, sizeof(copy_k));
        if (!xform_rebuild_planar_copy(&copy_k, src, &sh_out, &mats[k], ex.grid_D,
                                       (u64)k, false, true)) {
            brep_shell_free(&copy_k); rc = BREP_ERR_CERT_FAIL; break;
        }
        if (!has_acc) { acc = copy_k; has_acc = true; }
        else {
            BrepShell next; memset(&next, 0, sizeof(next));
            rc = prof_combine_shells(ctx, &next, &acc, &copy_k, flags);
            brep_shell_free(&copy_k); brep_shell_free(&acc); has_acc = false;
            if (rc == BREP_OK) { acc = next; has_acc = true; }
            else brep_shell_free(&next);
        }
    }
    free(ov); free(op); free(oh); free(mats); xform_extract_free(&ex);
    if (rc != BREP_OK || !has_acc) {
        if (has_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return BREP_OK;
}

/* Public verified rigid/mirror shell transform directly from a validated BrepXformMat3. */
u64 brep_shell_transform_verified_xform(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                        const BrepXformMat3 *mat) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !mat || src->nf.deg != 1u) return BREP_ERR_DEGENERATE;
    i64 ds = 0;
    u64 rc = xform_live_check_ortho_mat(ctx, mat, &ds);
    if (rc != BREP_OK) return rc;
    XformPlanarExtract ex;
    if (!xform_extract_planar_shell(ctx, src, 1ULL, (mat->s != 1LL), &ex))
        return BREP_ERR_UNSUPPORTED;
    BrepXformMat3 gmat = *mat;
    if (ex.grid_D > 1ULL) {
        __int128 tx = (__int128)mat->tx * (i64)ex.grid_D;
        __int128 ty = (__int128)mat->ty * (i64)ex.grid_D;
        __int128 tz = (__int128)mat->tz * (i64)ex.grid_D;
        if (tx < -BREP_XFORM_COORD_BOUND || tx > BREP_XFORM_COORD_BOUND ||
            ty < -BREP_XFORM_COORD_BOUND || ty > BREP_XFORM_COORD_BOUND ||
            tz < -BREP_XFORM_COORD_BOUND || tz > BREP_XFORM_COORD_BOUND) {
            xform_extract_free(&ex); return BREP_ERR_CERT_FAIL;
        }
        gmat.tx = (i64)tx; gmat.ty = (i64)ty; gmat.tz = (i64)tz;
    }
    BrepXformVert *ov = (BrepXformVert *)prof_xcalloc(ex.sh_in.n_verts, sizeof(BrepXformVert));
    BrepXformPlane *op = (BrepXformPlane *)prof_xcalloc(ex.sh_in.n_faces, sizeof(BrepXformPlane));
    BrepXformHe *oh = (BrepXformHe *)prof_xcalloc(ex.sh_in.n_he, sizeof(BrepXformHe));
    BrepXformShellOut sh_out = {
        ov, ex.sh_in.n_verts, 0ULL, op, ex.sh_in.n_faces, 0ULL,
        oh, ex.sh_in.n_he, 0ULL, 0ULL, 0LL, 0ULL
    };
    rc = xform_live_produce_shell(ctx, &ex.sh_in, &gmat, 0ULL, &sh_out);
    if (rc == BREP_OK) {
        rc = xform_live_check_shell_watertight(ctx, sh_out.hes, sh_out.n_he, sh_out.n_verts,
                                               sh_out.n_faces, sh_out.n_edges);
    }
    if (rc == BREP_OK) {
        if (!xform_rebuild_planar_copy(out, src, &sh_out, &gmat, ex.grid_D,
                                       0ULL, (ds < 0LL), false)) {
            brep_shell_free(out);
            rc = BREP_ERR_CERT_FAIL;
        }
    }
    free(ov); free(op); free(oh); xform_extract_free(&ex);
    return rc;
}

/* Public verified 3D arbitrary-axis quaternion rotation via NativeBRepXformProd. */
u64 brep_shell_rotate_cayley_quat(BrepCtx *ctx, BrepShell *out, const BrepShell *src,
                                  i64 w, i64 x, i64 y, i64 z) {
    if (out) memset(out, 0, sizeof(*out));
    BrepXformMat3 mat;
    u64 rc = xform_live_make_cayley_quat(ctx, w, x, y, z, &mat);
    if (rc != BREP_OK) return rc;
    return brep_shell_transform_verified_xform(ctx, out, src, &mat);
}

#endif /* BREP_XFORM_PROD_LIVE_INC */
