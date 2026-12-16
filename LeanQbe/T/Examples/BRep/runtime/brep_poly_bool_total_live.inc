/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Arbitrary-Precision Total Polyhedral B-Rep Boolean Producer Bridge
 * (`brep_poly_bool_total_live.inc`, included right after `brep_bsp3d_fastpath.inc`
 * in `brep_exact_core.c`):
 *   - Routes pure-planar rational (`nf->deg == 1`) polyhedral Booleans through the
 *     kernel-verified SysV x86-64 `NativeBRepPolyBoolTotal` machine-code producer
 *     (`15` exported pure-GPR functions / `22` verified fns, `<= std3`, `0 sorry`,
 *     `0` relocations):
 *       1. Rejects inverted / non-positive-volume input shells via exact rational
 *          Green-Gauss signed volume BEFORE invoking any verified x86-64 symbol.
 *       2. Losslessly packs arbitrary-precision `BrepBigRat` planes & vertices
 *          (bridging multi-hole planar faces in Eberly descending-`u_max` order)
 *          into homogeneous multi-limb `BrepPbtHomPlane` / `BrepPbtHomPt` (ZERO
 *          `2^18` cap!).
 *       3. Builds exact arbitrary-precision BSP trees via live verified
 *          `leanqbe_brep_pbt_sh_split_poly_hom`, certifies both trees live with
 *          `leanqbe_brep_pbt_check_bsp_wf`, and verifies exteriority at infinity
 *          `(+inf, +inf^2, +inf^3)`, at an explicit AABB-exterior point via
 *          `leanqbe_brep_pbt_eval_plane_hom`, and per-face input boundary
 *          agreement (`sn == 1 && sp == 0`) via fail-closed `pbt_live_probe_side_bsp`.
 *       4. Filters ALL candidate faces of `shA` against `treeB` and `shB` against
 *          `treeA` 100% inside live verified `leanqbe_brep_pbt_filter_poly_in_bsp`
 *          (ZERO unverified C11 polygon splitting, ZERO `SPLIT_NEEDED` handoff!),
 *          with bounded capacity-doubling retry (`1x..8x`) on `BREP_ERR_CAPACITY`.
 *       5. Runs live verified `leanqbe_brep_pbt_cancel_coplanar_seams` on coplanar
 *          surviving face groups, records full kept+discarded `BrepSubFaceWit`
 *          partitions (dual-subtree clipping on coplanar splits, fail-closed on
 *          any probe/push error), merges coplanar planar faces, and finalizes
 *          watertight multi-shell topology via live verified
 *          `leanqbe_brep_pbt_pair_pinch_edge` (exact arbitrary-precision
 *          `(BWD, next CCW FWD)` interior-sweeping pairing) and
 *          `leanqbe_brep_pbt_extract_cellular_shells`!
 *   - Records live x86-64 telemetry in `ctx->x64_stats.pbt_calls` (and global
 *     atomics `g_live_pbt_x64_calls` / `g_live_pbt_fastpath_hits`).
 */
#ifndef BREP_POLY_BOOL_TOTAL_LIVE_INC
#define BREP_POLY_BOOL_TOTAL_LIVE_INC

#include "brep_poly_bool_total_proto.h"

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
#define BREP_PBT_HAS_X64_DECLS 1
static u64 g_live_pbt_fastpath_hits = 0ULL;
static u64 g_live_pbt_x64_calls     = 0ULL;
#endif

/* ============================================================================
 * 1. Live Kernel-Verified SysV x86-64 Availability & Telemetry
 * ============================================================================ */

bool brep_pbt_x64_available(void) {
#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL)
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_pbt_eval_plane_hom != NULL &&
            leanqbe_brep_pbt_plane_dot_sgn != NULL &&
            leanqbe_brep_pbt_hom_pt_eq != NULL &&
            leanqbe_brep_pbt_hom_edge_isect != NULL &&
            leanqbe_brep_pbt_sh_split_poly_hom != NULL &&
            leanqbe_brep_pbt_check_bsp_wf != NULL &&
            leanqbe_brep_pbt_filter_poly_in_bsp != NULL &&
            leanqbe_brep_pbt_cancel_coplanar_seams != NULL &&
            leanqbe_brep_pbt_dihedral_lt != NULL &&
            leanqbe_brep_pbt_pair_pinch_edge != NULL &&
            leanqbe_brep_pbt_extract_cellular_shells != NULL);
#else
    return false;
#endif
}

#ifdef BREP_PBT_HAS_X64_DECLS
static inline void pbt_stat_x64(BrepCtx *ctx, BrepCertReport *rep) {
    __atomic_fetch_add(&g_live_pbt_x64_calls, 1ULL, __ATOMIC_RELAXED);
    if (ctx) {
        ctx->stat_verified_x64_calls++;
        ctx->x64_stats.pbt_calls++;
    }
    if (rep) {
        rep->verified_x64_calls++;
        rep->x64_stats.pbt_calls++;
    }
}

/* ============================================================================
 * 2. Lossless Arbitrary-Precision BrepBigInt/BrepBigRat <-> BrepPbtArena Bridge
 * ============================================================================ */

static bool pbt_live_push_bi(BrepPbtArena *a, const BrepBigInt *bi, BrepPbtNum *out) {
    out->off = a->len;
    out->len = (uint64_t)bi->len;
    out->neg = (bi->len > 0u && bi->sign < 0) ? 1ULL : 0ULL;
    out->pad = 0ULL;
    if (a->len + (uint64_t)bi->len > a->cap) return false;
    const u32 *d = bi_cdata(bi);
    for (u32 i = 0u; i < bi->len; i++) {
        a->limbs[a->len++] = (uint64_t)d[i];
    }
    return true;
}

static void pbt_live_num_to_bi(BrepBigInt *out, const BrepPbtArena *a, const BrepPbtNum *n) {
    if (n->len == 0ULL) {
        out->sign = 0;
        out->len = 0u;
        return;
    }
    bi_reserve(out, (u32)n->len);
    u32 *d = bi_data(out);
    for (u32 i = 0u; i < (u32)n->len; i++) {
        d[i] = (u32)(a->limbs[n->off + i] & BREP_PBT_LIMB_MASK);
    }
    out->len = (u32)n->len;
    out->sign = n->neg ? -1 : 1;
    bi_norm(out);
}

static void pbt_live_hom_to_rat3(BrepBigRat *ox, BrepBigRat *oy, BrepBigRat *oz,
                                 const BrepPbtArena *a, const BrepPbtHomPt *pt) {
    BrepBigInt w; bi_init(&w);
    pbt_live_num_to_bi(&w, a, &pt->w);
    pbt_live_num_to_bi(&ox->num, a, &pt->x); bi_copy(&ox->den, &w); br_reduce(ox);
    pbt_live_num_to_bi(&oy->num, a, &pt->y); bi_copy(&oy->den, &w); br_reduce(oy);
    pbt_live_num_to_bi(&oz->num, a, &pt->z); bi_copy(&oz->den, &w); br_reduce(oz);
    bi_clear(&w);
}

static bool pbt_live_push_rat_pt(BrepPbtArena *a, const BrepBigRat *rx,
                                 const BrepBigRat *ry, const BrepBigRat *rz,
                                 BrepPbtHomPt *out) {
    BrepBigInt dyz, dxz, dxy, w, bx, by, bz;
    bi_init(&dyz); bi_init(&dxz); bi_init(&dxy); bi_init(&w);
    bi_init(&bx);  bi_init(&by);  bi_init(&bz);
    bi_mul(&dyz, &ry->den, &rz->den);
    bi_mul(&dxz, &rx->den, &rz->den);
    bi_mul(&dxy, &rx->den, &ry->den);
    bi_mul(&w,   &rx->den, &dyz);
    bi_mul(&bx,  &rx->num, &dyz);
    bi_mul(&by,  &ry->num, &dxz);
    bi_mul(&bz,  &rz->num, &dxy);
    bool ok = (w.len > 0u && w.sign > 0) &&
              pbt_live_push_bi(a, &bx, &out->x) &&
              pbt_live_push_bi(a, &by, &out->y) &&
              pbt_live_push_bi(a, &bz, &out->z) &&
              pbt_live_push_bi(a, &w,  &out->w);
    bi_clear(&dyz); bi_clear(&dxz); bi_clear(&dxy); bi_clear(&w);
    bi_clear(&bx);  bi_clear(&by);  bi_clear(&bz);
    return ok;
}

static bool pbt_live_push_rat_plane(BrepPbtArena *a, const BrepBigRat *rn_x,
                                    const BrepBigRat *rn_y, const BrepBigRat *rn_z,
                                    const BrepBigRat *rd, BrepPbtHomPlane *out) {
    BrepBigInt dyz, dxy, da, db, dc, dd, ba, bb, bc, bd;
    bi_init(&dyz); bi_init(&dxy);
    bi_init(&da);  bi_init(&db);  bi_init(&dc); bi_init(&dd);
    bi_init(&ba);  bi_init(&bb);  bi_init(&bc); bi_init(&bd);

    bi_mul(&dyz, &rn_y->den, &rn_z->den);
    bi_mul(&dxy, &rn_x->den, &rn_y->den);
    bi_mul(&da, &dyz, &rd->den);
    bi_mul(&db, &rn_x->den, &rn_z->den); bi_mul(&db, &db, &rd->den);
    bi_mul(&dc, &dxy, &rd->den);
    bi_mul(&dd, &rn_x->den, &dyz);

    bi_mul(&ba, &rn_x->num, &da);
    bi_mul(&bb, &rn_y->num, &db);
    bi_mul(&bc, &rn_z->num, &dc);
    bi_mul(&bd, &rd->num,   &dd);

    bool ok = ((ba.len | bb.len | bc.len) != 0u) &&
              pbt_live_push_bi(a, &ba, &out->a) &&
              pbt_live_push_bi(a, &bb, &out->b) &&
              pbt_live_push_bi(a, &bc, &out->c) &&
              pbt_live_push_bi(a, &bd, &out->d);

    bi_clear(&dyz); bi_clear(&dxy);
    bi_clear(&da);  bi_clear(&db);  bi_clear(&dc); bi_clear(&dd);
    bi_clear(&ba);  bi_clear(&bb);  bi_clear(&bc); bi_clear(&bd);
    return ok;
}
#endif /* BREP_PBT_HAS_X64_DECLS */

/* ============================================================================
 * 3. Live Verified Pinch-Edge Dihedral Pairing & Cellular Shell Extraction
 *    (Invoked from `shell_build_topology_ctx` in `brep_exact_core.c`)
 * ============================================================================ */

static void pbt_live_rat_cross3(BrepBigRat *ox, BrepBigRat *oy, BrepBigRat *oz,
                                const BrepBigRat *ax, const BrepBigRat *ay, const BrepBigRat *az,
                                const BrepBigRat *bx, const BrepBigRat *by, const BrepBigRat *bz) {
    BrepBigRat t0, t1;
    br_init(&t0); br_init(&t1);
    br_mul(&t0, ay, bz); br_mul(&t1, az, by); br_sub(ox, &t0, &t1);
    br_mul(&t0, az, bx); br_mul(&t1, ax, bz); br_sub(oy, &t0, &t1);
    br_mul(&t0, ax, by); br_mul(&t1, ay, bx); br_sub(oz, &t0, &t1);
    br_clear(&t0); br_clear(&t1);
}

static void pbt_live_rat_dot3(BrepBigRat *out,
                              const BrepBigRat *ax, const BrepBigRat *ay, const BrepBigRat *az,
                              const BrepBigRat *bx, const BrepBigRat *by, const BrepBigRat *bz) {
    BrepBigRat t0, t1, t2;
    br_init(&t0); br_init(&t1); br_init(&t2);
    br_mul(&t0, ax, bx); br_mul(&t1, ay, by); br_mul(&t2, az, bz);
    br_add(out, &t0, &t1); br_add(out, out, &t2);
    br_clear(&t0); br_clear(&t1); br_clear(&t2);
}

/* Exact arbitrary-precision `(BWD, next CCW FWD)` pinch-edge pairing via live verified
 * `leanqbe_brep_pbt_pair_pinch_edge`. Returns `true` iff all `cnt` incident faces are planar
 * rational and verified pairing succeeded (`out_twins[2*p], out_twins[2*p+1]` populated). */
static bool pbt_live_pair_pinch_edge_gcurve(BrepCtx *ctx, const BrepShell *sh, u32 gc,
                                            const u32 *hes, u32 cnt, u32 *out_twins) {
#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (!brep_pbt_x64_available() || !sh || sh->nf.deg != 1u) return false;
    if (cnt < 4u || (cnt & 1u) != 0u || gc >= sh->n_gcurves) return false;
    const BrepGeomCurve *gcrv = &sh->gcurves[gc];
    if (gcrv->v_start >= sh->n_gverts || gcrv->v_end >= sh->n_gverts) return false;
    const BrepGeomVert *gv0 = &sh->gverts[gcrv->v_start];
    const BrepGeomVert *gv1 = &sh->gverts[gcrv->v_end];
    if (!gv0->x.is_nf || !gv0->y.is_nf || !gv0->z.is_nf ||
        !gv1->x.is_nf || !gv1->y.is_nf || !gv1->z.is_nf) return false;

    for (u32 i = 0u; i < cnt; i++) {
        u32 h = hes[i];
        if (h >= sh->n_hes || sh->hes[h].face_id >= sh->n_faces) return false;
        const BrepFace *f = &sh->faces[sh->hes[h].face_id];
        if (f->surf_id >= sh->n_surfs || sh->surfs[f->surf_id].kind != BREP_SURF_PLANE)
            return false;
    }

    BrepBigRat tx, ty, tz, ux, uy, uz, b1x, b1y, b1z, b2x, b2y, b2z;
    br_init(&tx);  br_init(&ty);  br_init(&tz);
    br_init(&ux);  br_init(&uy);  br_init(&uz);
    br_init(&b1x); br_init(&b1y); br_init(&b1z);
    br_init(&b2x); br_init(&b2y); br_init(&b2z);

    br_sub(&tx, &gv1->x.val.c[0], &gv0->x.val.c[0]);
    br_sub(&ty, &gv1->y.val.c[0], &gv0->y.val.c[0]);
    br_sub(&tz, &gv1->z.val.c[0], &gv0->z.val.c[0]);
    if (br_is_zero(&tx) && br_is_zero(&ty) && br_is_zero(&tz)) {
        br_clear(&tx); br_clear(&ty); br_clear(&tz);
        br_clear(&ux); br_clear(&uy); br_clear(&uz);
        br_clear(&b1x); br_clear(&b1y); br_clear(&b1z);
        br_clear(&b2x); br_clear(&b2y); br_clear(&b2z);
        return false;
    }

    /* Exact rational right-handed orthogonal frame (b1, b2, T) with b1 x b2 = |b1|^2 * T!
     * Positive scaling of |b2| = |T|*|b1| leaves half-plane & cross-product signs invariant! */
    if (!br_is_zero(&ty) || !br_is_zero(&tz)) {
        br_set_i64(&ux, 1, 1); br_set_i64(&uy, 0, 1); br_set_i64(&uz, 0, 1);
    } else {
        br_set_i64(&ux, 0, 1); br_set_i64(&uy, 1, 1); br_set_i64(&uz, 0, 1);
    }
    pbt_live_rat_cross3(&b1x, &b1y, &b1z, &tx, &ty, &tz, &ux, &uy, &uz);
    pbt_live_rat_cross3(&b2x, &b2y, &b2z, &tx, &ty, &tz, &b1x, &b1y, &b1z);

    const uint64_t LIMB_CAP = 65536ULL;
    uint64_t *limbs = (uint64_t *)xcalloc(LIMB_CAP, sizeof(uint64_t));
    BrepPbtNum arena_tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, LIMB_CAP, arena_tmp };
    BrepPbtPinchHe *items = (BrepPbtPinchHe *)xcalloc(cnt, sizeof(BrepPbtPinchHe));
    uint64_t *order = (uint64_t *)xcalloc(cnt, sizeof(uint64_t));
    uint64_t *twins = (uint64_t *)xcalloc(cnt, sizeof(uint64_t));

    bool ok = true;
    BrepVec3Nf nrm; v3_init(&nrm, 1u);
    BrepBigRat ex, ey, ez, inx, iny, inz, ur, vr;
    br_init(&ex); br_init(&ey); br_init(&ez);
    br_init(&inx); br_init(&iny); br_init(&inz);
    br_init(&ur); br_init(&vr);
    BrepBigInt wu_bi, wv_bi;
    bi_init(&wu_bi); bi_init(&wv_bi);

    for (u32 i = 0u; i < cnt && ok; i++) {
        u32 h = hes[i];
        const BrepFace *f = &sh->faces[sh->hes[h].face_id];
        const BrepSurf *s = &sh->surfs[f->surf_id];
        bool fwd = (sh->hes[h].src_geom_vert == gcrv->v_start);
        surf_outward_normal_nf(&nrm, &sh->nf, s, f->orient, &f->wit_pt3);
        if (fwd) {
            br_copy(&ex, &tx); br_copy(&ey, &ty); br_copy(&ez, &tz);
        } else {
            br_neg(&ex, &tx); br_neg(&ey, &ty); br_neg(&ez, &tz);
        }
        pbt_live_rat_cross3(&inx, &iny, &inz,
                            &nrm.x.c[0], &nrm.y.c[0], &nrm.z.c[0],
                            &ex, &ey, &ez);
        pbt_live_rat_dot3(&ur, &inx, &iny, &inz, &b1x, &b1y, &b1z);
        pbt_live_rat_dot3(&vr, &inx, &iny, &inz, &b2x, &b2y, &b2z);
        /* Clear common positive denominator ur.den * vr.den > 0 */
        bi_mul(&wu_bi, &ur.num, &vr.den);
        bi_mul(&wv_bi, &vr.num, &ur.den);
        items[i].he_id = (uint64_t)h;
        items[i].dir = fwd ? 0ULL : 1ULL;
        if ((wu_bi.len | wv_bi.len) == 0u ||
            !pbt_live_push_bi(&arena, &wu_bi, &items[i].wu) ||
            !pbt_live_push_bi(&arena, &wv_bi, &items[i].wv)) {
            ok = false;
        }
    }

    if (ok) {
        pbt_stat_x64(ctx, NULL);
        uint64_t rc = leanqbe_brep_pbt_pair_pinch_edge(&arena, items, (uint64_t)cnt, order, twins);
        if (rc == BREP_OK) {
            for (u32 i = 0u; i < cnt; i++) out_twins[i] = (u32)twins[i];
        } else {
            ok = false;
        }
    }

    bi_clear(&wu_bi); bi_clear(&wv_bi);
    br_clear(&ur); br_clear(&vr);
    br_clear(&inx); br_clear(&iny); br_clear(&inz);
    br_clear(&ex); br_clear(&ey); br_clear(&ez);
    v3_clear(&nrm);
    free(twins); free(order); free(items); free(limbs);
    br_clear(&tx); br_clear(&ty); br_clear(&tz);
    br_clear(&ux); br_clear(&uy); br_clear(&uz);
    br_clear(&b1x); br_clear(&b1y); br_clear(&b1z);
    br_clear(&b2x); br_clear(&b2y); br_clear(&b2z);
    return ok;
#else
    (void)ctx; (void)sh; (void)gc; (void)hes; (void)cnt; (void)out_twins;
    return false;
#endif
}

/* Certify `PbtCellManifoldOk` and partition faces into disjoint watertight closed shells via
 * live verified `leanqbe_brep_pbt_extract_cellular_shells`. */
static bool pbt_live_extract_cellular_shells_topo(BrepCtx *ctx, BrepShell *sh) {
#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (!brep_pbt_x64_available() || !sh) return false;
    if (sh->n_faces == 0u && sh->n_hes == 0u) {
        uint64_t n_shells = 0ULL;
        uint64_t dummy_fs = 0ULL, dummy_q = 0ULL;
        BrepPbtCellHe dummy_he = { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
        pbt_stat_x64(ctx, NULL);
        if (leanqbe_brep_pbt_extract_cellular_shells(&dummy_he, 0ULL, 0ULL,
                                                     &dummy_fs, &dummy_q, &n_shells) != BREP_OK)
            return false;
        sh->n_sheets = 0u;
        return true;
    }
    if (sh->n_faces == 0u || sh->n_hes == 0u) return false;

    BrepPbtCellHe *cell_hes = (BrepPbtCellHe *)xcalloc(sh->n_hes, sizeof(BrepPbtCellHe));
    for (u32 h = 0u; h < sh->n_hes; h++) {
        const BrepHalfEdge *he = &sh->hes[h];
        if (he->face_id >= sh->n_faces || he->twin_he >= sh->n_hes ||
            he->next_he >= sh->n_hes || he->prev_he >= sh->n_hes) {
            free(cell_hes);
            return false;
        }
        cell_hes[h] = (BrepPbtCellHe){
            (uint64_t)he->face_id,
            (uint64_t)he->src_geom_vert,
            (uint64_t)he->dst_geom_vert,
            (uint64_t)he->twin_he,
            (uint64_t)he->next_he,
            (uint64_t)he->prev_he,
            0ULL, 0ULL
        };
    }

    uint64_t *face_shell = (uint64_t *)xcalloc(sh->n_faces, sizeof(uint64_t));
    uint64_t *queue = (uint64_t *)xcalloc(sh->n_faces, sizeof(uint64_t));
    uint64_t n_shells = 0ULL;
    pbt_stat_x64(ctx, NULL);
    uint64_t rc = leanqbe_brep_pbt_extract_cellular_shells(
        cell_hes, (uint64_t)sh->n_hes, (uint64_t)sh->n_faces, face_shell, queue, &n_shells);
    free(cell_hes);
    free(queue);
    if (rc != BREP_OK || n_shells > (uint64_t)sh->n_faces) {
        free(face_shell);
        return false;
    }

    sh->n_sheets = 0u;
    if ((u32)n_shells > sh->cap_sheets) {
        sh->sheets = (BrepSheet *)xrealloc(sh->sheets, (size_t)n_shells * sizeof(BrepSheet));
        sh->cap_sheets = (u32)n_shells;
    }
    for (u32 s = 0u; s < (u32)n_shells; s++) {
        memset(&sh->sheets[s], 0, sizeof(BrepSheet));
        sh->sheets[s].rep_face_id = UINT32_MAX;
        sh->sheets[s].bbox = ivbox3_empty();
    }
    sh->n_sheets = (u32)n_shells;
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        u32 sid = (u32)face_shell[fi];
        sh->faces[fi].sheet_id = sid;
        BrepSheet *sheet = &sh->sheets[sid];
        if (sheet->rep_face_id == UINT32_MAX) sheet->rep_face_id = fi;
        sheet->n_faces++;
        if (sh->faces[fi].n_loops > 1u) sheet->n_hole_rings += (sh->faces[fi].n_loops - 1u);
        ivbox3_merge(&sheet->bbox, &sh->faces[fi].bbox);
    }
    free(face_shell);
    return true;
#else
    (void)ctx; (void)sh;
    return false;
#endif
}

/* ============================================================================
 * 4. Arbitrary-Precision Planar Shell Extraction, Exact Volume Guard & BSP
 * ============================================================================ */

#ifdef BREP_PBT_HAS_X64_DECLS
typedef struct {
    BrepPbtHomPlane *planes;
    uint64_t         n_planes;
    uint64_t         cap_planes;
    BrepPbtPoly     *polys_a;
    uint64_t         n_a;
    uint64_t         cap_a;
    BrepPbtPoly     *polys_b;
    uint64_t         n_b;
    uint64_t         cap_b;
    BrepBigRat       max_a[3];
    BrepBigRat       max_b[3];
    bool             has_a;
    bool             has_b;
    bool             need_grow;
} PbtLiveScene;

static bool pbt_live_push_poly(PbtLiveScene *sc, uint64_t src_solid, const BrepPbtPoly *p) {
    if (src_solid == 0ULL) {
        if (sc->n_a >= sc->cap_a) { sc->need_grow = true; return false; }
        sc->polys_a[sc->n_a++] = *p;
    } else {
        if (sc->n_b >= sc->cap_b) { sc->need_grow = true; return false; }
        sc->polys_b[sc->n_b++] = *p;
    }
    return true;
}

static void pbt_live_update_max(PbtLiveScene *sc, uint64_t src_solid,
                                const BrepBigRat *x, const BrepBigRat *y, const BrepBigRat *z) {
    BrepBigRat *mx = (src_solid == 0ULL) ? sc->max_a : sc->max_b;
    bool *has = (src_solid == 0ULL) ? &sc->has_a : &sc->has_b;
    if (!*has) {
        br_copy(&mx[0], x); br_copy(&mx[1], y); br_copy(&mx[2], z);
        *has = true;
    } else {
        if (br_cmp(x, &mx[0]) > 0) br_copy(&mx[0], x);
        if (br_cmp(y, &mx[1]) > 0) br_copy(&mx[1], y);
        if (br_cmp(z, &mx[2]) > 0) br_copy(&mx[2], z);
    }
}
#endif /* BREP_PBT_HAS_X64_DECLS */

/* Exact rational Green-Gauss 6*signed_volume pre-check for a pure-planar rational BrepShell!
 * Runs strictly BEFORE calling any verified x86-64 symbol so inverted/degenerate inputs
 * (e.g., A2.8 [R184-P1-1]) fail closed with 0 `pbt_calls`! */
static bool pbt_live_shell_exact_vol_pos(const BrepShell *sh) {
    if (!sh || sh->nf.deg != 1u || sh->n_faces == 0u) return false;
    BrepBigRat vol6, cx, cy, cz, odotc, cdotn, uv2, t0, t1, contrib;
    br_init(&vol6); br_set_i64(&vol6, 0, 1);
    br_init(&cx); br_init(&cy); br_init(&cz);
    br_init(&odotc); br_init(&cdotn); br_init(&uv2);
    br_init(&t0); br_init(&t1); br_init(&contrib);
    BrepVec3Nf nrm; v3_init(&nrm, 1u);

    bool ok = true;
    for (u32 fi = 0u; fi < sh->n_faces && ok; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs || f->n_loops == 0u || !f->loops) { ok = false; break; }
        const BrepSurf *s = &sh->surfs[f->surf_id];
        if (s->kind != BREP_SURF_PLANE) { ok = false; break; }

        br_set_i64(&uv2, 0, 1);
        for (u32 l = 0u; l < f->n_loops && ok; l++) {
            const BrepUvLoop *lp = &f->loops[l];
            if (lp->n_segs < 3u || !lp->segs) { ok = false; break; }
            for (u32 i = 0u; i < lp->n_segs; i++) {
                const BrepUvSeg *e = &lp->segs[i];
                if (e->kind != BREP_UV_SEG_LINE ||
                    !e->u0.is_nf || !e->v0.is_nf || !e->u1.is_nf || !e->v1.is_nf) {
                    ok = false; break;
                }
                br_mul(&t0, &e->u0.val.c[0], &e->v1.val.c[0]);
                br_mul(&t1, &e->u1.val.c[0], &e->v0.val.c[0]);
                br_sub(&t0, &t0, &t1);
                br_add(&uv2, &uv2, &t0);
            }
        }
        if (!ok) break;

        pbt_live_rat_cross3(&cx, &cy, &cz,
                            &s->e1.x.c[0], &s->e1.y.c[0], &s->e1.z.c[0],
                            &s->e2.x.c[0], &s->e2.y.c[0], &s->e2.z.c[0]);
        surf_outward_normal_nf(&nrm, &sh->nf, s, f->orient, &f->wit_pt3);
        pbt_live_rat_dot3(&cdotn, &cx, &cy, &cz, &nrm.x.c[0], &nrm.y.c[0], &nrm.z.c[0]);
        if (br_is_zero(&cdotn)) { ok = false; break; }
        pbt_live_rat_dot3(&odotc, &s->origin.x.c[0], &s->origin.y.c[0], &s->origin.z.c[0],
                          &cx, &cy, &cz);
        br_mul(&contrib, &odotc, &uv2);
        if (cdotn.num.sign < 0) br_neg(&contrib, &contrib);
        br_add(&vol6, &vol6, &contrib);
    }

    bool pos = ok && (vol6.num.sign > 0);
    v3_clear(&nrm);
    br_clear(&vol6); br_clear(&cx); br_clear(&cy); br_clear(&cz);
    br_clear(&odotc); br_clear(&cdotn); br_clear(&uv2);
    br_clear(&t0); br_clear(&t1); br_clear(&contrib);
    return pos;
}

#ifdef BREP_PBT_HAS_X64_DECLS
static bool pbt_live_lift_uv_poly(BrepPbtCtx *ctx, PbtLiveScene *sc, const BrepNumField *nf,
                                  const BrepSurf *s, const BrepBigRat *us, const BrepBigRat *vs,
                                  u32 n, uint64_t plane_id, uint64_t src_solid, u32 orig_face) {
    if (n < 3u) return false;
    if (ctx->v_len + (uint64_t)n > ctx->v_cap) { sc->need_grow = true; return false; }
    uint64_t v_start = ctx->v_len;
    BrepVec3Nf pt; v3_init(&pt, 1u);
    bool ok = true;
    for (u32 i = 0u; i < n && ok; i++) {
        surf_eval_rat(&pt, nf, s, &us[i], &vs[i]);
        pbt_live_update_max(sc, src_solid, &pt.x.c[0], &pt.y.c[0], &pt.z.c[0]);
        if (!pbt_live_push_rat_pt(ctx->arena, &pt.x.c[0], &pt.y.c[0], &pt.z.c[0],
                                  &ctx->verts[ctx->v_len])) {
            sc->need_grow = true;
            ok = false;
        } else {
            ctx->v_len++;
        }
    }
    v3_clear(&pt);
    if (!ok) return false;
    BrepPbtPoly poly = { plane_id, v_start, (uint64_t)n, src_solid, (uint64_t)orig_face,
                         0ULL, 0ULL, 0ULL };
    return pbt_live_push_poly(sc, src_solid, &poly);
}

/* Extract all faces of a pure-planar rational BrepShell into arbitrary-precision homogeneous
 * planes & convex polygons with ZERO 2^18 cap and Eberly descending-u_max hole bridging! */
static bool pbt_live_extract_shell(BrepPbtCtx *ctx, PbtLiveScene *sc,
                                   const BrepShell *sh, uint64_t src_solid) {
    if (!sh || sh->nf.deg != 1u || sh->n_faces == 0u) return false;
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs || f->n_loops == 0u || !f->loops) return false;
        const BrepSurf *s = &sh->surfs[f->surf_id];
        if (s->kind != BREP_SURF_PLANE) return false;

        for (u32 l = 0u; l < f->n_loops; l++) {
            const BrepUvLoop *lp = &f->loops[l];
            if (lp->n_segs < 3u || !lp->segs) return false;
            for (u32 i = 0u; i < lp->n_segs; i++) {
                const BrepUvSeg *e = &lp->segs[i];
                if (e->kind != BREP_UV_SEG_LINE ||
                    !e->u0.is_nf || !e->v0.is_nf || !e->u1.is_nf || !e->v1.is_nf) return false;
            }
        }

        if (sc->n_planes >= sc->cap_planes) { sc->need_grow = true; return false; }
        BrepVec3Nf nrm; v3_init(&nrm, 1u);
        surf_outward_normal_nf(&nrm, &sh->nf, s, f->orient, &f->wit_pt3);
        BrepBigRat tx, ty, tz, dot, d_rat;
        br_init(&tx); br_init(&ty); br_init(&tz); br_init(&dot); br_init(&d_rat);
        br_mul(&tx, &nrm.x.c[0], &s->origin.x.c[0]);
        br_mul(&ty, &nrm.y.c[0], &s->origin.y.c[0]);
        br_mul(&tz, &nrm.z.c[0], &s->origin.z.c[0]);
        br_add(&dot, &tx, &ty); br_add(&dot, &dot, &tz);
        br_neg(&d_rat, &dot);
        uint64_t pid = sc->n_planes;
        bool pl_ok = pbt_live_push_rat_plane(ctx->arena, &nrm.x.c[0], &nrm.y.c[0], &nrm.z.c[0],
                                             &d_rat, &sc->planes[pid]);
        v3_clear(&nrm);
        br_clear(&tx); br_clear(&ty); br_clear(&tz); br_clear(&dot); br_clear(&d_rat);
        if (!pl_ok) { sc->need_grow = true; return false; }
        sc->n_planes++;

        u32 no = f->loops[0].n_segs;
        BrepBigRat *ou = (BrepBigRat *)xcalloc(no, sizeof(BrepBigRat));
        BrepBigRat *ov = (BrepBigRat *)xcalloc(no, sizeof(BrepBigRat));
        for (u32 i = 0u; i < no; i++) {
            br_init(&ou[i]); br_init(&ov[i]);
            br_copy(&ou[i], &f->loops[0].segs[i].u0.val.c[0]);
            br_copy(&ov[i], &f->loops[0].segs[i].v0.val.c[0]);
        }
        if (poly2d_signed_area_sgn_rat(ou, ov, no) <= 0) {
            for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
            free(ou); free(ov);
            return false;
        }

        if (f->n_loops == 1u) {
            bool is_convex = true;
            for (u32 i = 0u; i < no; i++) {
                u32 pi = (i == 0u) ? (no - 1u) : (i - 1u);
                u32 ni = (i + 1u) % no;
                if (bsp_cross2d_rat_sgn(&ou[pi], &ov[pi], &ou[i], &ov[i], &ou[ni], &ov[ni]) < 0) {
                    is_convex = false;
                    break;
                }
            }
            if (is_convex) {
                bool lok = pbt_live_lift_uv_poly(ctx, sc, &sh->nf, s, ou, ov, no, pid, src_solid, fi);
                for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
                free(ou); free(ov);
                if (!lok) return false;
                continue;
            }
        }

        /* Bridge any holes sorted by descending rightmost u-coordinate (standard Eberly order!) */
        if (f->n_loops > 1u) {
            u32 nh_lps = f->n_loops - 1u;
            u32 *order = (u32 *)xcalloc(nh_lps, sizeof(u32));
            BrepBigRat *rmax = (BrepBigRat *)xcalloc(nh_lps, sizeof(BrepBigRat));
            for (u32 h = 0u; h < nh_lps; h++) {
                order[h] = h + 1u;
                const BrepUvLoop *hlp = &f->loops[h + 1u];
                br_init(&rmax[h]);
                br_copy(&rmax[h], &hlp->segs[0].u0.val.c[0]);
                for (u32 i = 1u; i < hlp->n_segs; i++) {
                    if (br_cmp(&hlp->segs[i].u0.val.c[0], &rmax[h]) > 0)
                        br_copy(&rmax[h], &hlp->segs[i].u0.val.c[0]);
                }
            }
            for (u32 i = 0u; i < nh_lps; i++) {
                for (u32 j = i + 1u; j < nh_lps; j++) {
                    if (br_cmp(&rmax[j], &rmax[i]) > 0) {
                        u32 ti = order[i]; order[i] = order[j]; order[j] = ti;
                        BrepBigRat tr; br_init(&tr);
                        br_copy(&tr, &rmax[i]); br_copy(&rmax[i], &rmax[j]); br_copy(&rmax[j], &tr);
                        br_clear(&tr);
                    }
                }
            }
            bool bridge_ok = true;
            for (u32 k = 0u; k < nh_lps && bridge_ok; k++) {
                const BrepUvLoop *hlp = &f->loops[order[k]];
                u32 nh = hlp->n_segs;
                BrepBigRat *hu = (BrepBigRat *)xcalloc(nh, sizeof(BrepBigRat));
                BrepBigRat *hv = (BrepBigRat *)xcalloc(nh, sizeof(BrepBigRat));
                for (u32 i = 0u; i < nh; i++) {
                    br_init(&hu[i]); br_init(&hv[i]);
                    br_copy(&hu[i], &hlp->segs[i].u0.val.c[0]);
                    br_copy(&hv[i], &hlp->segs[i].v0.val.c[0]);
                }
                if (!bsp_bridge_hole_rat(&ou, &ov, &no, hu, hv, nh)) bridge_ok = false;
                for (u32 i = 0u; i < nh; i++) { br_clear(&hu[i]); br_clear(&hv[i]); }
                free(hu); free(hv);
            }
            for (u32 h = 0u; h < nh_lps; h++) br_clear(&rmax[h]);
            free(rmax); free(order);
            if (!bridge_ok) {
                for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
                free(ou); free(ov);
                return false;
            }
        }

        u32 *idx = (u32 *)xcalloc(no, sizeof(u32));
        for (u32 i = 0u; i < no; i++) idx[i] = i;
        u32 rem = no;
        bool ok = true;
        while (rem > 3u && ok) {
            bool clipped = false;
            for (u32 i = 0u; i < rem; i++) {
                u32 a = idx[(i == 0u) ? (rem - 1u) : (i - 1u)];
                u32 b = idx[i];
                u32 c = idx[(i + 1u) % rem];
                i32 cr = bsp_cross2d_rat_sgn(&ou[a], &ov[a], &ou[b], &ov[b], &ou[c], &ov[c]);
                if (cr == 0) {
                    for (u32 k = i; k + 1u < rem; k++) idx[k] = idx[k + 1u];
                    rem--;
                    clipped = true;
                    break;
                }
                if (cr < 0) continue;
                bool empty = true;
                for (u32 j = 0u; j < rem; j++) {
                    u32 v = idx[j];
                    if (v == a || v == b || v == c) continue;
                    if ((br_cmp(&ou[v], &ou[a]) == 0 && br_cmp(&ov[v], &ov[a]) == 0) ||
                        (br_cmp(&ou[v], &ou[b]) == 0 && br_cmp(&ov[v], &ov[b]) == 0) ||
                        (br_cmp(&ou[v], &ou[c]) == 0 && br_cmp(&ov[v], &ov[c]) == 0)) continue;
                    if (bsp_pt_in_tri_rat(&ou[v], &ov[v], &ou[a], &ov[a],
                                          &ou[b], &ov[b], &ou[c], &ov[c])) {
                        empty = false;
                        break;
                    }
                }
                if (empty) {
                    BrepBigRat tu[3], tv[3];
                    for (int k = 0; k < 3; k++) { br_init(&tu[k]); br_init(&tv[k]); }
                    br_copy(&tu[0], &ou[a]); br_copy(&tv[0], &ov[a]);
                    br_copy(&tu[1], &ou[b]); br_copy(&tv[1], &ov[b]);
                    br_copy(&tu[2], &ou[c]); br_copy(&tv[2], &ov[c]);
                    ok = pbt_live_lift_uv_poly(ctx, sc, &sh->nf, s, tu, tv, 3u, pid, src_solid, fi);
                    for (int k = 0; k < 3; k++) { br_clear(&tu[k]); br_clear(&tv[k]); }
                    for (u32 k = i; k + 1u < rem; k++) idx[k] = idx[k + 1u];
                    rem--;
                    clipped = true;
                    break;
                }
            }
            if (!clipped) ok = false;
        }
        if (ok && rem == 3u) {
            u32 a = idx[0], b = idx[1], c = idx[2];
            if (bsp_cross2d_rat_sgn(&ou[a], &ov[a], &ou[b], &ov[b], &ou[c], &ov[c]) > 0) {
                BrepBigRat tu[3], tv[3];
                for (int k = 0; k < 3; k++) { br_init(&tu[k]); br_init(&tv[k]); }
                br_copy(&tu[0], &ou[a]); br_copy(&tv[0], &ov[a]);
                br_copy(&tu[1], &ou[b]); br_copy(&tv[1], &ov[b]);
                br_copy(&tu[2], &ou[c]); br_copy(&tv[2], &ov[c]);
                ok = pbt_live_lift_uv_poly(ctx, sc, &sh->nf, s, tu, tv, 3u, pid, src_solid, fi);
                for (int k = 0; k < 3; k++) { br_clear(&tu[k]); br_clear(&tv[k]); }
            }
        }
        free(idx);
        for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
        free(ou); free(ov);
        if (!ok) return false;
    }
    return true;
}

/* Exact sign of plane at extreme ray (+inf, +inf^2, +inf^3): first nonzero among c, b, a. */
static int pbt_live_plane_extreme_sgn(const BrepPbtHomPlane *pl) {
    if (pl->c.len > 0ULL) return pl->c.neg ? -1 : 1;
    if (pl->b.len > 0ULL) return pl->b.neg ? -1 : 1;
    if (pl->a.len > 0ULL) return pl->a.neg ? -1 : 1;
    return 0;
}

/* Verify BSP evaluates to OUTSIDE (`solid == 0`) along exact extreme ray (+inf, +inf^2, +inf^3). */
static bool pbt_live_bsp_extreme_outside(const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                         const BrepPbtHomPlane *planes) {
    uint64_t idx = 0ULL;
    for (uint64_t step = 0ULL; step < n_nodes && idx < n_nodes; step++) {
        if (nodes[idx].is_leaf == 1ULL) return (nodes[idx].solid == 0ULL);
        int s = pbt_live_plane_extreme_sgn(&planes[nodes[idx].plane_id]);
        if (s == 0) return false;
        idx = (s < 0) ? nodes[idx].child_neg : nodes[idx].child_pos;
    }
    return false;
}

/* Verify BSP evaluates to OUTSIDE (`solid == 0`) at explicit point strictly outside shell AABB
 * using live verified `leanqbe_brep_pbt_eval_plane_hom` (fail-closed on any error). */
static bool pbt_live_bsp_aabb_ext_outside(BrepCtx *bctx, BrepPbtArena *arena,
                                          const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                          const BrepPbtHomPlane *planes,
                                          const BrepBigRat max_xyz[3], bool *need_grow) {
    BrepBigRat one, ex, ey, ez;
    br_init(&one); br_init(&ex); br_init(&ey); br_init(&ez);
    br_set_i64(&one, 1, 1);
    br_add(&ex, &max_xyz[0], &one);
    br_add(&ey, &max_xyz[1], &one);
    br_add(&ez, &max_xyz[2], &one);
    BrepPbtHomPt ext_pt;
    bool pushed = pbt_live_push_rat_pt(arena, &ex, &ey, &ez, &ext_pt);
    br_clear(&one); br_clear(&ex); br_clear(&ey); br_clear(&ez);
    if (!pushed) { if (need_grow) *need_grow = true; return false; }

    uint64_t idx = 0ULL;
    BrepPbtNum ev;
    for (uint64_t step = 0ULL; step < n_nodes && idx < n_nodes; step++) {
        if (nodes[idx].is_leaf == 1ULL) return (nodes[idx].solid == 0ULL);
        pbt_stat_x64(bctx, NULL);
        int64_t s = leanqbe_brep_pbt_eval_plane_hom(arena, &ext_pt, &planes[nodes[idx].plane_id], &ev);
        if (s == BREP_PBT_EVAL_CAP) { if (need_grow) *need_grow = true; return false; }
        if (s < -1LL || s > 1LL) return false;
        if (s == 0LL) {
            /* Infinitesimal (+eps, +eps^2, +eps^3) offset remains strictly outside AABB! */
            int es = pbt_live_plane_extreme_sgn(&planes[nodes[idx].plane_id]);
            if (es == 0) return false;
            idx = (es < 0) ? nodes[idx].child_neg : nodes[idx].child_pos;
        } else {
            idx = (s < 0LL) ? nodes[idx].child_neg : nodes[idx].child_pos;
        }
    }
    return false;
}

/* Recursively build an exact arbitrary-precision BSP tree from polygon list using
 * live verified `leanqbe_brep_pbt_sh_split_poly_hom`! Returns root node index or UINT64_MAX. */
static uint64_t pbt_live_build_bsp_rec(BrepCtx *bctx, BrepPbtCtx *pctx,
                                       const BrepPbtHomPlane *planes,
                                       const BrepPbtPoly *polys, uint64_t n_polys,
                                       BrepPbtBspNode *nodes, uint64_t *n_nodes, uint64_t max_nodes,
                                       uint64_t default_solid, u32 depth, bool *need_grow) {
    if (*n_nodes >= max_nodes) { if (need_grow) *need_grow = true; return UINT64_MAX; }
    if (depth > 128u) return UINT64_MAX;
    if (n_polys == 0ULL) {
        uint64_t id = (*n_nodes)++;
        nodes[id] = (BrepPbtBspNode){ 1ULL, default_solid, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
        return id;
    }
    uint64_t my_id = (*n_nodes)++;
    uint64_t split_pid = polys[0].plane_id;
    const BrepPbtHomPlane *spl = &planes[split_pid];

    BrepPbtPoly *neg_list = (BrepPbtPoly *)xcalloc(n_polys, sizeof(BrepPbtPoly));
    BrepPbtPoly *pos_list = (BrepPbtPoly *)xcalloc(n_polys, sizeof(BrepPbtPoly));
    uint64_t n_neg = 0ULL, n_pos = 0ULL;
    bool ok = true;

    for (uint64_t i = 1ULL; i < n_polys && ok; i++) {
        BrepPbtPoly pn, pp;
        pbt_stat_x64(bctx, NULL);
        uint64_t sr = leanqbe_brep_pbt_sh_split_poly_hom(pctx, &polys[i], spl, &pn, &pp);
        if (sr == BREP_PBT_SPLIT_BACK) {
            neg_list[n_neg++] = polys[i];
        } else if (sr == BREP_PBT_SPLIT_FRONT) {
            pos_list[n_pos++] = polys[i];
        } else if (sr == BREP_PBT_SPLIT_BOTH) {
            neg_list[n_neg++] = pn;
            pos_list[n_pos++] = pp;
        } else if (sr == BREP_PBT_SPLIT_COPLANAR) {
            /* Coplanar polygon lies on splitting plane; do not re-split */
        } else {
            if (sr == BREP_ERR_CAPACITY && need_grow) *need_grow = true;
            ok = false;
        }
    }

    uint64_t cn = UINT64_MAX, cp = UINT64_MAX;
    if (ok) {
        cn = pbt_live_build_bsp_rec(bctx, pctx, planes, neg_list, n_neg,
                                    nodes, n_nodes, max_nodes, 1ULL, depth + 1u, need_grow);
        if (cn != UINT64_MAX) {
            cp = pbt_live_build_bsp_rec(bctx, pctx, planes, pos_list, n_pos,
                                        nodes, n_nodes, max_nodes, 0ULL, depth + 1u, need_grow);
        }
    }
    free(neg_list);
    free(pos_list);
    if (!ok || cn == UINT64_MAX || cp == UINT64_MAX) return UINT64_MAX;
    nodes[my_id] = (BrepPbtBspNode){ 0ULL, 0ULL, split_pid, cn, cp, 0ULL, 0ULL, 0ULL };
    return my_id;
}

/* Fail-closed exact point-in-BSP side probe using live verified `eval_plane_hom` + `plane_dot_sgn`.
 * `probe_pos == false` probes immediately behind `poly_pl` (-N); `true` probes in front (+N). */
static bool pbt_live_probe_side_bsp(BrepCtx *bctx, BrepPbtArena *arena,
                                    const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                    const BrepPbtHomPlane *planes,
                                    const BrepPbtHomPt *pt, const BrepPbtHomPlane *poly_pl,
                                    bool probe_pos, uint64_t *solid_out, bool *need_grow) {
    uint64_t idx = 0ULL;
    BrepPbtNum ev;
    for (uint64_t step = 0ULL; step < n_nodes && idx < n_nodes; step++) {
        if (nodes[idx].is_leaf == 1ULL) {
            *solid_out = nodes[idx].solid;
            return (nodes[idx].solid <= 1ULL);
        }
        pbt_stat_x64(bctx, NULL);
        int64_t s = leanqbe_brep_pbt_eval_plane_hom(arena, pt, &planes[nodes[idx].plane_id], &ev);
        if (s == BREP_PBT_EVAL_CAP) { if (need_grow) *need_grow = true; return false; }
        if (s < -1LL || s > 1LL) return false;
        if (s < 0LL) {
            idx = nodes[idx].child_neg;
        } else if (s > 0LL) {
            idx = nodes[idx].child_pos;
        } else {
            pbt_stat_x64(bctx, NULL);
            int64_t ds = leanqbe_brep_pbt_plane_dot_sgn(arena, poly_pl, &planes[nodes[idx].plane_id]);
            if (ds == BREP_PBT_EVAL_CAP) { if (need_grow) *need_grow = true; return false; }
            if (ds < -1LL || ds > 1LL || ds == 0LL) return false;
            bool go_pos = (ds > 0LL) ? probe_pos : !probe_pos;
            idx = go_pos ? nodes[idx].child_pos : nodes[idx].child_neg;
        }
    }
    return false;
}

typedef struct {
    BrepPbtPoly *items;
    uint64_t     n;
    uint64_t     cap;
} PbtPolyList;

static bool pbt_plist_push(PbtPolyList *pl, const BrepPbtPoly *p) {
    if (pl->n >= pl->cap) {
        uint64_t nc = (pl->cap == 0ULL) ? 16ULL : (pl->cap * 2ULL);
        if (nc > 8192ULL) return false;
        pl->items = (BrepPbtPoly *)xrealloc(pl->items, (size_t)nc * sizeof(BrepPbtPoly));
        pl->cap = nc;
    }
    pl->items[pl->n++] = *p;
    return true;
}

/* Clip a polygon against ALL internal planes of `opp_nodes` (clipping sequentially against BOTH
 * `child_neg` AND `child_pos` on `BREP_PBT_SPLIT_COPLANAR` so no sub-piece ever spans deeper
 * planes!), collecting non-spanning sub-pieces in `out`. */
static bool pbt_live_clip_against_bsp_rec(BrepCtx *bctx, BrepPbtCtx *pctx,
                                          const BrepPbtBspNode *opp_nodes, uint64_t n_opp,
                                          const BrepPbtHomPlane *planes,
                                          const BrepPbtPoly *poly, uint64_t node_idx,
                                          PbtPolyList *out, u32 depth, bool *need_grow) {
    if (depth > 128u || node_idx >= n_opp) return false;
    if (opp_nodes[node_idx].is_leaf == 1ULL) return pbt_plist_push(out, poly);

    BrepPbtPoly pn, pp;
    pbt_stat_x64(bctx, NULL);
    uint64_t sr = leanqbe_brep_pbt_sh_split_poly_hom(
        pctx, poly, &planes[opp_nodes[node_idx].plane_id], &pn, &pp);
    if (sr == BREP_PBT_SPLIT_BACK) {
        return pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, poly,
                                             opp_nodes[node_idx].child_neg, out, depth + 1u, need_grow);
    } else if (sr == BREP_PBT_SPLIT_FRONT) {
        return pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, poly,
                                             opp_nodes[node_idx].child_pos, out, depth + 1u, need_grow);
    } else if (sr == BREP_PBT_SPLIT_BOTH) {
        return pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, &pn,
                                             opp_nodes[node_idx].child_neg, out, depth + 1u, need_grow) &&
               pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, &pp,
                                             opp_nodes[node_idx].child_pos, out, depth + 1u, need_grow);
    } else if (sr == BREP_PBT_SPLIT_COPLANAR) {
        /* Coplanar with splitting plane: clip sequentially against BOTH child_neg AND child_pos! */
        PbtPolyList tmp = { NULL, 0ULL, 0ULL };
        bool ok = pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, poly,
                                                opp_nodes[node_idx].child_neg, &tmp, depth + 1u,
                                                need_grow);
        for (uint64_t k = 0ULL; k < tmp.n && ok; k++) {
            ok = pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, &tmp.items[k],
                                               opp_nodes[node_idx].child_pos, out, depth + 1u,
                                               need_grow);
        }
        free(tmp.items);
        return ok;
    }
    if (sr == BREP_ERR_CAPACITY && need_grow) *need_grow = true;
    return false;
}

/* Cross-check every clipped sub-piece of every extracted input polygon has `sn == 1 && sp == 0`
 * in its own BSP! Clipping against `nodes` first guarantees no centroid ever lies on an
 * orthogonal internal splitting plane of a non-convex solid. */
static bool pbt_live_bsp_boundary_agrees(BrepCtx *bctx, BrepPbtCtx *pctx,
                                         const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                         const BrepPbtHomPlane *planes,
                                         const BrepPbtPoly *polys, uint64_t n_polys,
                                         bool *need_grow) {
    BrepBigRat sx, sy, sz, rx, ry, rz, rnv;
    br_init(&sx); br_init(&sy); br_init(&sz);
    br_init(&rx); br_init(&ry); br_init(&rz); br_init(&rnv);
    bool ok = true;
    for (uint64_t i = 0ULL; i < n_polys && ok; i++) {
        PbtPolyList pieces = { NULL, 0ULL, 0ULL };
        ok = pbt_live_clip_against_bsp_rec(bctx, pctx, nodes, n_nodes, planes,
                                           &polys[i], 0ULL, &pieces, 0u, need_grow) &&
             pieces.n > 0ULL;
        for (uint64_t pi = 0ULL; pi < pieces.n && ok; pi++) {
            const BrepPbtPoly *p = &pieces.items[pi];
            if (p->v_count < 3ULL) { ok = false; break; }
            br_set_i64(&sx, 0, 1); br_set_i64(&sy, 0, 1); br_set_i64(&sz, 0, 1);
            for (uint64_t k = 0ULL; k < p->v_count; k++) {
                pbt_live_hom_to_rat3(&rx, &ry, &rz, pctx->arena, &pctx->verts[p->v_start + k]);
                br_add(&sx, &sx, &rx); br_add(&sy, &sy, &ry); br_add(&sz, &sz, &rz);
            }
            br_set_i64(&rnv, (i64)p->v_count, 1);
            br_div(&sx, &sx, &rnv); br_div(&sy, &sy, &rnv); br_div(&sz, &sz, &rnv);
            BrepPbtHomPt hc;
            if (!pbt_live_push_rat_pt(pctx->arena, &sx, &sy, &sz, &hc)) {
                if (need_grow) *need_grow = true;
                ok = false;
                break;
            }
            uint64_t sn = 99ULL, sp = 99ULL;
            if (!pbt_live_probe_side_bsp(bctx, pctx->arena, nodes, n_nodes, planes,
                                         &hc, &planes[p->plane_id], false, &sn, need_grow) ||
                !pbt_live_probe_side_bsp(bctx, pctx->arena, nodes, n_nodes, planes,
                                         &hc, &planes[p->plane_id], true, &sp, need_grow) ||
                sn != 1ULL || sp != 0ULL) {
                ok = false;
            }
        }
        free(pieces.items);
    }
    br_clear(&sx); br_clear(&sy); br_clear(&sz);
    br_clear(&rx); br_clear(&ry); br_clear(&rz); br_clear(&rnv);
    return ok;
}

static bool pbt_live_should_keep_cls(uint64_t op_u64, u32 side, uint64_t sn, uint64_t sp) {
    if (sn != sp) {
        bool same_dir = (sn == 1ULL && sp == 0ULL);
        if (op_u64 == 0ULL) return (side == 0u && same_dir);  /* UNION */
        if (op_u64 == 1ULL) return (side == 0u && same_dir);  /* INTER */
        return (side == 0u && !same_dir);                     /* DIFF */
    }
    if (op_u64 == 0ULL) return (sn == 0ULL);
    if (op_u64 == 1ULL) return (sn == 1ULL);
    return (side == 0u) ? (sn == 0ULL) : (sn == 1ULL);
}

static void pbt_live_push_subface_wit(BrepBoolWitness *wit_out, const BrepNumField *nf,
                                      u32 side, u32 orig_fi, u32 sub_idx,
                                      bool kept, i32 out_orient, u32 out_fid,
                                      const BrepBigRat *wu, const BrepBigRat *wv,
                                      const BrepVec3Nf *P0, uint64_t sn, uint64_t sp,
                                      const BrepBigRat *us, const BrepBigRat *vs, u32 nv) {
    if (!wit_out) return;
    if (wit_out->n_subfaces == wit_out->cap_subfaces) {
        u32 nc = (wit_out->cap_subfaces == 0u) ? 32u : (wit_out->cap_subfaces * 2u);
        wit_out->subfaces = (BrepSubFaceWit *)xrealloc(
            wit_out->subfaces, (size_t)nc * sizeof(BrepSubFaceWit));
        wit_out->cap_subfaces = nc;
    }
    BrepSubFaceWit *sw = &wit_out->subfaces[wit_out->n_subfaces++];
    memset(sw, 0, sizeof(*sw));
    sw->origin_shell = side;
    sw->origin_face = orig_fi;
    sw->sub_idx = sub_idx;
    sw->kept = kept;
    sw->out_orient = out_orient;
    sw->out_face_id = out_fid;
    sw->pre_out_face_id = out_fid;
    br_init(&sw->wit_u); br_copy(&sw->wit_u, wu);
    br_init(&sw->wit_v); br_copy(&sw->wit_v, wv);
    v3_init(&sw->wit_pt3, 1u); v3_copy(&sw->wit_pt3, P0);
    if (sn != sp) {
        sw->is_coincident = true;
        sw->coinc_dot = (sn == 1ULL && sp == 0ULL) ? 1 : -1;
        sw->in_other = 0;
    } else {
        sw->is_coincident = false;
        sw->coinc_dot = 0;
        sw->in_other = (sn == 1ULL) ? 1 : 0;
    }
    sw->n_loops = 1u;
    sw->loops = (BrepUvLoop *)xcalloc(1u, sizeof(BrepUvLoop));
    uvloop_init(&sw->loops[0], false);
    for (u32 k = 0u; k < nv; k++) {
        u32 nk = (k + 1u) % nv;
        BrepUvSeg *de = uvloop_push(&sw->loops[0], 1u);
        de->kind = BREP_UV_SEG_LINE;
        ra_set_rat(&de->u0, nf, &us[k]);
        ra_set_rat(&de->v0, nf, &vs[k]);
        ra_set_rat(&de->u1, nf, &us[nk]);
        ra_set_rat(&de->v1, nf, &vs[nk]);
    }
}

/* Record ALL discarded sub-polygons of `poly` into `wit_out` (fail-closed on any probe/push error). */
static bool pbt_live_record_discarded_poly(BrepCtx *bctx, BrepPbtCtx *pctx,
                                           BrepBoolWitness *wit_out, const BrepShell *out_shell,
                                           const BrepShell *src_sh,
                                           const BrepPbtBspNode *opp_nodes, uint64_t n_opp,
                                           const BrepPbtHomPlane *planes,
                                           const BrepPbtPoly *poly, uint64_t op_u64, u32 side,
                                           u32 *sub_seq, bool *need_grow) {
    PbtPolyList pieces = { NULL, 0ULL, 0ULL };
    bool ok = pbt_live_clip_against_bsp_rec(bctx, pctx, opp_nodes, n_opp, planes, poly,
                                            0ULL, &pieces, 0u, need_grow);
    for (uint64_t pi = 0ULL; pi < pieces.n && ok; pi++) {
        const BrepPbtPoly *sp_poly = &pieces.items[pi];
        u32 orig_fi = (u32)sp_poly->face_id;
        const BrepFace *orig_f = &src_sh->faces[orig_fi];
        const BrepSurf *orig_s = &src_sh->surfs[orig_f->surf_id];
        u32 nv = (u32)sp_poly->v_count;
        BrepBigRat *us = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
        BrepBigRat *vs = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
        for (u32 k = 0u; k < nv; k++) { br_init(&us[k]); br_init(&vs[k]); }
        for (u32 k = 0u; k < nv && ok; k++) {
            BrepBigRat rx, ry, rz;
            br_init(&rx); br_init(&ry); br_init(&rz);
            pbt_live_hom_to_rat3(&rx, &ry, &rz, pctx->arena, &pctx->verts[sp_poly->v_start + k]);
            if (!bsp_plane_inverse_rat(&src_sh->nf, orig_s, &rx, &ry, &rz, &us[k], &vs[k]))
                ok = false;
            br_clear(&rx); br_clear(&ry); br_clear(&rz);
        }
        if (ok) {
            i32 asgn = poly2d_signed_area_sgn_rat(us, vs, nv);
            if (asgn != 0) {
                if (asgn < 0) {
                    for (u32 k = 0u; k < nv / 2u; k++) {
                        BrepBigRat tu, tv; br_init(&tu); br_init(&tv);
                        br_copy(&tu, &us[k]); br_copy(&us[k], &us[nv - 1u - k]); br_copy(&us[nv - 1u - k], &tu);
                        br_copy(&tv, &vs[k]); br_copy(&vs[k], &vs[nv - 1u - k]); br_copy(&vs[nv - 1u - k], &tv);
                        br_clear(&tu); br_clear(&tv);
                    }
                }
                BrepBigRat wu, wv, rnv; br_init(&wu); br_init(&wv); br_init(&rnv);
                br_set_i64(&wu, 0, 1); br_set_i64(&wv, 0, 1); br_set_i64(&rnv, (i64)nv, 1);
                for (u32 k = 0u; k < nv; k++) { br_add(&wu, &wu, &us[k]); br_add(&wv, &wv, &vs[k]); }
                br_div(&wu, &wu, &rnv); br_div(&wv, &wv, &rnv);
                BrepVec3Nf P0; v3_init(&P0, 1u);
                surf_eval_rat(&P0, &src_sh->nf, orig_s, &wu, &wv);
                BrepPbtHomPt hp0;
                uint64_t sn = 0ULL, sp = 0ULL;
                if (!pbt_live_push_rat_pt(pctx->arena, &P0.x.c[0], &P0.y.c[0], &P0.z.c[0], &hp0)) {
                    if (need_grow) *need_grow = true;
                    ok = false;
                } else if (!pbt_live_probe_side_bsp(bctx, pctx->arena, opp_nodes, n_opp, planes,
                                                    &hp0, &planes[sp_poly->plane_id], false,
                                                    &sn, need_grow) ||
                           !pbt_live_probe_side_bsp(bctx, pctx->arena, opp_nodes, n_opp, planes,
                                                    &hp0, &planes[sp_poly->plane_id], true,
                                                    &sp, need_grow)) {
                    ok = false;
                } else if (!pbt_live_should_keep_cls(op_u64, side, sn, sp)) {
                    pbt_live_push_subface_wit(wit_out, &out_shell->nf, side, orig_fi, (*sub_seq)++,
                                              false, orig_f->orient, UINT32_MAX,
                                              &wu, &wv, &P0, sn, sp, us, vs, nv);
                }
                v3_clear(&P0); br_clear(&wu); br_clear(&wv); br_clear(&rnv);
            }
        }
        for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
        free(us); free(vs);
    }
    free(pieces.items);
    return ok;
}

/* Certify coplanar internal seam cancellation on every surviving coplanar polygon group
 * via live verified `leanqbe_brep_pbt_cancel_coplanar_seams`. */
static bool pbt_live_verify_coplanar_seams(BrepCtx *bctx, BrepPbtCtx *pctx,
                                           const BrepPbtPoly *out_polys, uint64_t n_out,
                                           bool *need_grow) {
    if (n_out < 2ULL) return true;
    u8 *done = (u8 *)xcalloc(n_out, 1u);
    bool ok = true;
    for (uint64_t i = 0ULL; i < n_out && ok; i++) {
        if (done[i]) continue;
        uint64_t pid = out_polys[i].plane_id;
        uint64_t flp = out_polys[i].flipped;
        uint64_t grp_polys = 0ULL, grp_edges = 0ULL;
        for (uint64_t j = i; j < n_out; j++) {
            if (!done[j] && out_polys[j].plane_id == pid && out_polys[j].flipped == flp) {
                grp_polys++;
                grp_edges += out_polys[j].v_count;
            }
        }
        if (grp_polys < 2ULL || grp_edges == 0ULL) {
            done[i] = 1u;
            continue;
        }
        BrepPbtDirEdge *edges = (BrepPbtDirEdge *)xcalloc(grp_edges, sizeof(BrepPbtDirEdge));
        uint64_t ei = 0ULL;
        for (uint64_t j = i; j < n_out; j++) {
            if (!done[j] && out_polys[j].plane_id == pid && out_polys[j].flipped == flp) {
                done[j] = 1u;
                const BrepPbtPoly *p = &out_polys[j];
                for (uint64_t k = 0ULL; k < p->v_count; k++) {
                    uint64_t v0 = p->v_start + k;
                    uint64_t v1 = p->v_start + ((k + 1ULL) % p->v_count);
                    edges[ei++] = (BrepPbtDirEdge){ v0, v1, j, 0ULL };
                }
            }
        }
        pbt_stat_x64(bctx, NULL);
        uint64_t rc = leanqbe_brep_pbt_cancel_coplanar_seams(
            pctx->arena, pctx->verts, pctx->v_len, edges, ei);
        free(edges);
        if (rc == BREP_ERR_CAPACITY) {
            if (need_grow) *need_grow = true;
            ok = false;
        } else if (rc != BREP_OK) {
            ok = false;
        }
    }
    free(done);
    return ok;
}

#endif /* verified x64 declarations available */

/* ============================================================================
 * 5. Public Live Verified Total Polyhedral Boolean Entrypoints
 * ============================================================================ */

bool brep_boolean_exec_poly_bool_total(BrepCtx *ctx, BrepShell *out_shell,
                                       BrepBoolWitness *wit_out,
                                       const BrepShell *shA, const BrepShell *shB,
                                       u64 op_flags) {
    if (!brep_pbt_x64_available()) return false;
    if (!shA || !shB || !out_shell) return false;
    if (shA->nf.deg != 1u || shB->nf.deg != 1u) return false;
    if (op_flags < BREP_OP_UNION || op_flags > BREP_OP_DIFFERENCE) return false;

    /* [P0-2] Pre-flight exact rational signed volume check BEFORE invoking any x86-64 symbol
     * (guarantees 0 `pbt_calls` and fail-closed rejection on inverted/degenerate input shells!) */
    if (!pbt_live_shell_exact_vol_pos(shA) || !pbt_live_shell_exact_vol_pos(shB)) return false;

    if (wit_out) wit_out->op_flags = op_flags;

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    uint64_t op_u64 = (uint64_t)(op_flags - 1u); /* 0=UNION, 1=INTER, 2=DIFF */

    /* Bounded capacity-doubling retry (1x, 2x, 4x, 8x) on BREP_ERR_CAPACITY for deep chains */
    for (u32 attempt = 0u; attempt < 4u; attempt++) {
        uint64_t scale = 1ULL << attempt;
        const uint64_t LIMB_CAP  = 262144ULL * scale;
        const uint64_t VERT_CAP  = 16384ULL  * scale;
        const uint64_t EVAL_CAP  = 512ULL    * scale;
        const uint64_t PLANE_CAP = (uint64_t)(shA->n_faces + shB->n_faces + 8u) * scale;
        const uint64_t POLY_CAP  = 4096ULL   * scale;
        const uint64_t NODE_CAP  = 4096ULL   * scale;
        const uint64_t WORK_CAP  = 2048ULL   * scale;

        uint64_t *limbs = (uint64_t *)xcalloc(LIMB_CAP, sizeof(uint64_t));
        BrepPbtHomPt *verts = (BrepPbtHomPt *)xcalloc(VERT_CAP, sizeof(BrepPbtHomPt));
        BrepPbtNum *eval_buf = (BrepPbtNum *)xcalloc(EVAL_CAP, sizeof(BrepPbtNum));
        BrepPbtPoly poly_tmp[3];
        BrepPbtNum arena_tmp[8];
        BrepPbtArena arena = { limbs, 0ULL, LIMB_CAP, arena_tmp };
        BrepPbtCtx pctx = { &arena, verts, 0ULL, VERT_CAP, eval_buf, EVAL_CAP, poly_tmp, 0ULL };

        PbtLiveScene sc;
        memset(&sc, 0, sizeof(sc));
        sc.planes = (BrepPbtHomPlane *)xcalloc(PLANE_CAP, sizeof(BrepPbtHomPlane));
        sc.cap_planes = PLANE_CAP;
        sc.polys_a = (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly));
        sc.cap_a = POLY_CAP;
        sc.polys_b = (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly));
        sc.cap_b = POLY_CAP;
        for (int d = 0; d < 3; d++) { br_init(&sc.max_a[d]); br_init(&sc.max_b[d]); }

        BrepPbtBspNode *nodesA = (BrepPbtBspNode *)xcalloc(NODE_CAP, sizeof(BrepPbtBspNode));
        BrepPbtBspNode *nodesB = (BrepPbtBspNode *)xcalloc(NODE_CAP, sizeof(BrepPbtBspNode));
        BrepPbtWorkItem *work  = (BrepPbtWorkItem *)xcalloc(WORK_CAP, sizeof(BrepPbtWorkItem));
        BrepPbtPoly *out_polys = (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly));
        uint64_t n_nodesA = 0ULL, n_nodesB = 0ULL;

        bool ok = pbt_live_extract_shell(&pctx, &sc, shA, 0ULL) &&
                  pbt_live_extract_shell(&pctx, &sc, shB, 1ULL) &&
                  sc.n_a > 0ULL && sc.n_b > 0ULL && sc.has_a && sc.has_b;

        /* 1. Build & certify exact arbitrary-precision BSP trees live on verified x86-64 */
        if (ok) {
            uint64_t rA = pbt_live_build_bsp_rec(ctx, &pctx, sc.planes, sc.polys_a, sc.n_a,
                                                 nodesA, &n_nodesA, NODE_CAP, 0ULL, 0u,
                                                 &sc.need_grow);
            uint64_t rB = (rA == 0ULL)
                ? pbt_live_build_bsp_rec(ctx, &pctx, sc.planes, sc.polys_b, sc.n_b,
                                         nodesB, &n_nodesB, NODE_CAP, 0ULL, 0u, &sc.need_grow)
                : UINT64_MAX;
            ok = (rA == 0ULL && rB == 0ULL);
        }
        if (ok) {
            pbt_stat_x64(ctx, NULL);
            uint64_t wfA = leanqbe_brep_pbt_check_bsp_wf(nodesA, n_nodesA, sc.planes, sc.n_planes);
            pbt_stat_x64(ctx, NULL);
            uint64_t wfB = leanqbe_brep_pbt_check_bsp_wf(nodesB, n_nodesB, sc.planes, sc.n_planes);
            ok = (wfA == BREP_OK && wfB == BREP_OK);
        }
        /* [P0-2] Certify bounded exteriority (+inf,+inf^2,+inf^3 + AABB exterior) & input
         * boundary agreement (sn == 1 && sp == 0 on every input polygon centroid)! */
        if (ok) {
            ok = pbt_live_bsp_extreme_outside(nodesA, n_nodesA, sc.planes) &&
                 pbt_live_bsp_extreme_outside(nodesB, n_nodesB, sc.planes) &&
                 pbt_live_bsp_aabb_ext_outside(ctx, &arena, nodesA, n_nodesA, sc.planes,
                                               sc.max_a, &sc.need_grow) &&
                 pbt_live_bsp_aabb_ext_outside(ctx, &arena, nodesB, n_nodesB, sc.planes,
                                               sc.max_b, &sc.need_grow) &&
                 pbt_live_bsp_boundary_agrees(ctx, &pctx, nodesA, n_nodesA, sc.planes,
                                              sc.polys_a, sc.n_a, &sc.need_grow) &&
                 pbt_live_bsp_boundary_agrees(ctx, &pctx, nodesB, n_nodesB, sc.planes,
                                              sc.polys_b, sc.n_b, &sc.need_grow);
        }

        /* 2. Total verified BSP face filtering — ZERO SPLIT_NEEDED, ZERO 2^18 cap! */
        BrepPbtPolyBuf out_buf = { out_polys, POLY_CAP, 0ULL, 0ULL };
        if (ok) {
            BrepPbtBspView viewB = { nodesB, n_nodesB, sc.planes, sc.n_planes, work, WORK_CAP };
            for (uint64_t i = 0ULL; i < sc.n_a && ok; i++) {
                pbt_stat_x64(ctx, NULL);
                uint64_t frc = leanqbe_brep_pbt_filter_poly_in_bsp(&pctx, &viewB, &sc.polys_a[i],
                                                                   op_u64, &out_buf);
                if (frc == BREP_ERR_CAPACITY) { sc.need_grow = true; ok = false; }
                else if (frc != BREP_OK) ok = false;
            }
            BrepPbtBspView viewA = { nodesA, n_nodesA, sc.planes, sc.n_planes, work, WORK_CAP };
            for (uint64_t i = 0ULL; i < sc.n_b && ok; i++) {
                pbt_stat_x64(ctx, NULL);
                uint64_t frc = leanqbe_brep_pbt_filter_poly_in_bsp(&pctx, &viewA, &sc.polys_b[i],
                                                                   op_u64, &out_buf);
                if (frc == BREP_ERR_CAPACITY) { sc.need_grow = true; ok = false; }
                else if (frc != BREP_OK) ok = false;
            }
        }

        /* 2b. Certify exact coplanar internal seam cancellation live on verified x86-64 */
        if (ok) {
            ok = pbt_live_verify_coplanar_seams(ctx, &pctx, out_polys, out_buf.count,
                                                &sc.need_grow);
        }

        /* 3. Assemble surviving exact homogeneous polygons into out_shell + BrepBoolWitness */
        if (ok) {
            if (wit_out) wit_out->kind = WIT_FULL_DUAL_PARTITION;
            const BrepShell *shs[2] = { shA, shB };
            u32 *surf_map[2];
            surf_map[0] = (u32 *)xcalloc(shA->n_surfs ? shA->n_surfs : 1u, sizeof(u32));
            surf_map[1] = (u32 *)xcalloc(shB->n_surfs ? shB->n_surfs : 1u, sizeof(u32));
            for (u32 s = 0u; s < shA->n_surfs; s++) surf_map[0][s] = UINT32_MAX;
            for (u32 s = 0u; s < shB->n_surfs; s++) surf_map[1][s] = UINT32_MAX;

            for (uint64_t i = 0ULL; i < out_buf.count && ok; i++) {
                const BrepPbtPoly *p = &out_polys[i];
                u32 side = (u32)p->src_solid;
                u32 orig_fi = (u32)p->face_id;
                const BrepShell *src_sh = shs[side];
                const BrepFace *orig_f = &src_sh->faces[orig_fi];
                const BrepSurf *orig_s = &src_sh->surfs[orig_f->surf_id];
                u32 nv = (u32)p->v_count;

                BrepBigRat *us = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
                BrepBigRat *vs = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
                for (u32 k = 0u; k < nv; k++) { br_init(&us[k]); br_init(&vs[k]); }
                for (u32 k = 0u; k < nv && ok; k++) {
                    BrepBigRat rx, ry, rz;
                    br_init(&rx); br_init(&ry); br_init(&rz);
                    pbt_live_hom_to_rat3(&rx, &ry, &rz, &arena, &verts[p->v_start + k]);
                    if (!bsp_plane_inverse_rat(&src_sh->nf, orig_s, &rx, &ry, &rz, &us[k], &vs[k]))
                        ok = false;
                    br_clear(&rx); br_clear(&ry); br_clear(&rz);
                }
                if (!ok) {
                    for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
                    free(us); free(vs);
                    break;
                }
                i32 asgn = poly2d_signed_area_sgn_rat(us, vs, nv);
                if (asgn == 0) {
                    for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
                    free(us); free(vs);
                    continue;
                }
                if (asgn < 0) {
                    for (u32 k = 0u; k < nv / 2u; k++) {
                        BrepBigRat tu, tv; br_init(&tu); br_init(&tv);
                        br_copy(&tu, &us[k]); br_copy(&us[k], &us[nv - 1u - k]); br_copy(&us[nv - 1u - k], &tu);
                        br_copy(&tv, &vs[k]); br_copy(&vs[k], &vs[nv - 1u - k]); br_copy(&vs[nv - 1u - k], &tv);
                        br_clear(&tu); br_clear(&tv);
                    }
                }

                BrepBigRat wu, wv, rnv; br_init(&wu); br_init(&wv); br_init(&rnv);
                br_set_i64(&wu, 0, 1); br_set_i64(&wv, 0, 1); br_set_i64(&rnv, (i64)nv, 1);
                for (u32 k = 0u; k < nv; k++) { br_add(&wu, &wu, &us[k]); br_add(&wv, &wv, &vs[k]); }
                br_div(&wu, &wu, &rnv); br_div(&wv, &wv, &rnv);
                BrepVec3Nf P0; v3_init(&P0, 1u);
                surf_eval_rat(&P0, &src_sh->nf, orig_s, &wu, &wv);

                i32 out_orient = p->flipped ? -orig_f->orient : orig_f->orient;
                u32 dsid = surf_map[side][orig_f->surf_id];
                if (dsid == UINT32_MAX) {
                    BrepSurf *ds = NULL;
                    dsid = shell_add_surf(out_shell, &ds);
                    surf_copy(ds, orig_s);
                    surf_map[side][orig_f->surf_id] = dsid;
                }
                BrepFace *df = NULL;
                u32 out_fid = shell_add_face(out_shell, &df);
                df->surf_id = dsid;
                df->orient = out_orient;
                df->origin_shell = side;
                df->origin_face = orig_fi;
                df->user_face_entity = orig_f->user_face_entity;
                df->user_color = orig_f->user_color;
                df->user_tag = orig_f->user_tag;
                br_copy(&df->wit_u, &wu);
                br_copy(&df->wit_v, &wv);
                v3_copy(&df->wit_pt3, &P0);
                BrepUvLoop *dl = face_push_loop(df, false);
                for (u32 k = 0u; k < nv; k++) {
                    u32 nk = (k + 1u) % nv;
                    BrepUvSeg *de = uvloop_push(dl, 1u);
                    de->kind = BREP_UV_SEG_LINE;
                    ra_set_rat(&de->u0, &out_shell->nf, &us[k]);
                    ra_set_rat(&de->v0, &out_shell->nf, &vs[k]);
                    ra_set_rat(&de->u1, &out_shell->nf, &us[nk]);
                    ra_set_rat(&de->v1, &out_shell->nf, &vs[nk]);
                }

                if (wit_out) {
                    BrepPbtHomPt hp0;
                    uint64_t sn = 0ULL, sp = 0ULL;
                    const BrepPbtBspNode *opp_n = (side == 0u) ? nodesB : nodesA;
                    uint64_t opp_cnt = (side == 0u) ? n_nodesB : n_nodesA;
                    if (!pbt_live_push_rat_pt(&arena, &P0.x.c[0], &P0.y.c[0], &P0.z.c[0], &hp0)) {
                        sc.need_grow = true;
                        ok = false;
                    } else if (!pbt_live_probe_side_bsp(ctx, &arena, opp_n, opp_cnt, sc.planes,
                                                        &hp0, &sc.planes[p->plane_id], false,
                                                        &sn, &sc.need_grow) ||
                               !pbt_live_probe_side_bsp(ctx, &arena, opp_n, opp_cnt, sc.planes,
                                                        &hp0, &sc.planes[p->plane_id], true,
                                                        &sp, &sc.need_grow)) {
                        ok = false;
                    } else {
                        pbt_live_push_subface_wit(wit_out, &out_shell->nf, side, orig_fi, (u32)i,
                                                  true, out_orient, out_fid,
                                                  &wu, &wv, &P0, sn, sp, us, vs, nv);
                    }
                }

                v3_clear(&P0); br_clear(&wu); br_clear(&wv); br_clear(&rnv);
                for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
                free(us); free(vs);
            }
            if (ok && wit_out) {
                u32 sub_seq = (u32)out_buf.count;
                for (uint64_t i = 0ULL; i < sc.n_a && ok; i++) {
                    ok = pbt_live_record_discarded_poly(ctx, &pctx, wit_out, out_shell, shA,
                                                        nodesB, n_nodesB, sc.planes, &sc.polys_a[i],
                                                        op_u64, 0u, &sub_seq, &sc.need_grow);
                }
                for (uint64_t i = 0ULL; i < sc.n_b && ok; i++) {
                    ok = pbt_live_record_discarded_poly(ctx, &pctx, wit_out, out_shell, shB,
                                                        nodesA, n_nodesA, sc.planes, &sc.polys_b[i],
                                                        op_u64, 1u, &sub_seq, &sc.need_grow);
                }
            }
            free(surf_map[0]);
            free(surf_map[1]);
        }

        bool retry_grow = (!ok && sc.need_grow && attempt + 1u < 4u);
        for (int d = 0; d < 3; d++) { br_clear(&sc.max_a[d]); br_clear(&sc.max_b[d]); }
        free(out_polys); free(work); free(nodesA); free(nodesB);
        free(sc.planes); free(sc.polys_a); free(sc.polys_b);
        free(eval_buf); free(verts); free(limbs);

        if (!ok) {
            brep_shell_free(out_shell);
            brep_shell_init(out_shell, BREP_NF_Q);
            if (wit_out) {
                brep_witness_free(wit_out);
                brep_witness_init(wit_out);
                wit_out->op_flags = op_flags;
            }
            if (retry_grow) continue;
            return false;
        }

        if (wit_out) wit_out->n_pre_merge_faces = out_shell->n_faces;
        shell_merge_coplanar_planar_faces(ctx, out_shell, wit_out);
        if (brep_shell_finalize_pbt_ctx(ctx, out_shell) != BREP_OK) {
            brep_shell_free(out_shell);
            brep_shell_init(out_shell, BREP_NF_Q);
            if (wit_out) {
                brep_witness_free(wit_out);
                brep_witness_init(wit_out);
                wit_out->op_flags = op_flags;
            }
            return false;
        }

        __atomic_fetch_add(&g_live_pbt_fastpath_hits, 1ULL, __ATOMIC_RELAXED);
        return true;
    }
    return false;
#else
    (void)ctx; (void)wit_out;
    return false;
#endif
}

static bool brep_boolean_try_poly_bool_total_fastpath(BrepCtx *ctx, BrepShell *out_shell,
                                                      BrepBoolWitness *wit_out,
                                                      const BrepShell *shA, const BrepShell *shB,
                                                      u64 op_flags) {
    return brep_boolean_exec_poly_bool_total(ctx, out_shell, wit_out, shA, shB, op_flags);
}

#endif /* BREP_POLY_BOOL_TOTAL_LIVE_INC */
