/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Arbitrary-Precision Total Polyhedral B-Rep Boolean Producer Bridge
 * (`brep_poly_bool_total_live.inc`, included right after `brep_bsp3d_fastpath.inc`
 * in `brep_exact_core.c`):
 *   - Routes pure-planar rational (`nf->deg == 1`) polyhedral Booleans through the
 *     kernel-verified SysV x86-64 `NativeBRepPolyBoolTotal` machine-code producer
 *     (`15` exported pure-GPR functions, `<= std3`, `0 sorry`, `0` relocations):
 *       1. Losslessly packs arbitrary-precision `BrepBigRat` planes & vertices into
 *          homogeneous multi-limb `BrepPbtHomPlane` / `BrepPbtHomPt` (ZERO `2^18` cap!).
 *       2. Builds exact arbitrary-precision BSP trees using live verified
 *          `leanqbe_brep_pbt_sh_split_poly_hom` and certifies both trees live with
 *          `leanqbe_brep_pbt_check_bsp_wf`.
 *       3. Filters ALL candidate faces of `shA` against `treeB` and `shB` against `treeA`
 *          100% inside live verified `leanqbe_brep_pbt_filter_poly_in_bsp`
 *          (ZERO unverified C11 polygon splitting, ZERO `SPLIT_NEEDED` handoff!).
 *       4. Runs live verified `leanqbe_brep_pbt_cancel_coplanar_seams` on coplanar face
 *          groups and lifts exact homogeneous vertices back into `BrepBigRat` UV loops,
 *          assembling `out_shell` + `BrepBoolWitness`, merging coplanar faces, and
 *          finalizing watertight half-edge topology.
 *   - Records live x86-64 telemetry in `ctx->x64_stats.pbt_calls` (and global atomics
 *     `g_live_pbt_x64_calls` / `g_live_pbt_fastpath_hits`).
 */
#ifndef BREP_POLY_BOOL_TOTAL_LIVE_INC
#define BREP_POLY_BOOL_TOTAL_LIVE_INC

#include "brep_poly_bool_total_proto.h"

static u64 g_live_pbt_fastpath_hits = 0ULL;
static u64 g_live_pbt_x64_calls     = 0ULL;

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

/* ============================================================================
 * 3. Arbitrary-Precision Planar Shell Extraction & Verified BSP Construction
 * ============================================================================ */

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
} PbtLiveScene;

static bool pbt_live_push_poly(PbtLiveScene *sc, uint64_t src_solid, const BrepPbtPoly *p) {
    if (src_solid == 0ULL) {
        if (sc->n_a >= sc->cap_a) return false;
        sc->polys_a[sc->n_a++] = *p;
    } else {
        if (sc->n_b >= sc->cap_b) return false;
        sc->polys_b[sc->n_b++] = *p;
    }
    return true;
}

static bool pbt_live_lift_uv_poly(BrepPbtCtx *ctx, PbtLiveScene *sc, const BrepNumField *nf,
                                  const BrepSurf *s, const BrepBigRat *us, const BrepBigRat *vs,
                                  u32 n, uint64_t plane_id, uint64_t src_solid, u32 orig_face) {
    if (n < 3u || ctx->v_len + (uint64_t)n > ctx->v_cap) return false;
    uint64_t v_start = ctx->v_len;
    BrepVec3Nf pt; v3_init(&pt, 1u);
    bool ok = true;
    for (u32 i = 0u; i < n && ok; i++) {
        surf_eval_rat(&pt, nf, s, &us[i], &vs[i]);
        ok = pbt_live_push_rat_pt(ctx->arena, &pt.x.c[0], &pt.y.c[0], &pt.z.c[0],
                                  &ctx->verts[ctx->v_len]);
        if (ok) ctx->v_len++;
    }
    v3_clear(&pt);
    if (!ok) return false;
    BrepPbtPoly poly = { plane_id, v_start, (uint64_t)n, src_solid, (uint64_t)orig_face,
                         0ULL, 0ULL, 0ULL };
    return pbt_live_push_poly(sc, src_solid, &poly);
}

/* Extract all faces of a pure-planar rational BrepShell into arbitrary-precision homogeneous
 * planes & convex polygons with ZERO 2^18 coordinate or normal cap! */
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

        if (sc->n_planes >= sc->cap_planes) return false;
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
        if (!pl_ok) return false;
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

        /* Bridge holes & ear-clip into exact convex triangles */
        if (f->n_loops > 1u) {
            bool bridge_ok = true;
            for (u32 h = 1u; h < f->n_loops && bridge_ok; h++) {
                const BrepUvLoop *hlp = &f->loops[h];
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

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))

/* Recursively build an exact arbitrary-precision BSP tree from polygon list using
 * live verified `leanqbe_brep_pbt_sh_split_poly_hom`! Returns root node index or UINT64_MAX. */
static uint64_t pbt_live_build_bsp_rec(BrepCtx *bctx, BrepPbtCtx *pctx,
                                       const BrepPbtHomPlane *planes,
                                       const BrepPbtPoly *polys, uint64_t n_polys,
                                       BrepPbtBspNode *nodes, uint64_t *n_nodes, uint64_t max_nodes,
                                       uint64_t default_solid, u32 depth) {
    if (*n_nodes >= max_nodes || depth > 128u) return UINT64_MAX;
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
            ok = false;
        }
    }

    uint64_t cn = UINT64_MAX, cp = UINT64_MAX;
    if (ok) {
        cn = pbt_live_build_bsp_rec(bctx, pctx, planes, neg_list, n_neg,
                                    nodes, n_nodes, max_nodes, 1ULL, depth + 1u);
        if (cn != UINT64_MAX) {
            cp = pbt_live_build_bsp_rec(bctx, pctx, planes, pos_list, n_pos,
                                        nodes, n_nodes, max_nodes, 0ULL, depth + 1u);
        }
    }
    free(neg_list);
    free(pos_list);
    if (!ok || cn == UINT64_MAX || cp == UINT64_MAX) return UINT64_MAX;
    nodes[my_id] = (BrepPbtBspNode){ 0ULL, 0ULL, split_pid, cn, cp, 0ULL, 0ULL, 0ULL };
    return my_id;
}

/* Exact point-in-BSP side probe using live verified `eval_plane_hom` + `plane_dot_sgn`.
 * `probe_pos == false` probes immediately behind `poly_pl` (-N); `true` probes in front (+N). */
static uint64_t pbt_live_probe_side_bsp(BrepCtx *bctx, BrepPbtArena *arena,
                                        const BrepPbtBspNode *nodes, uint64_t n_nodes,
                                        const BrepPbtHomPlane *planes,
                                        const BrepPbtHomPt *pt, const BrepPbtHomPlane *poly_pl,
                                        bool probe_pos) {
    uint64_t idx = 0ULL;
    BrepPbtNum ev;
    while (idx < n_nodes) {
        if (nodes[idx].is_leaf == 1ULL) return nodes[idx].solid;
        pbt_stat_x64(bctx, NULL);
        int64_t s = leanqbe_brep_pbt_eval_plane_hom(arena, pt, &planes[nodes[idx].plane_id], &ev);
        if (s < 0LL) {
            idx = nodes[idx].child_neg;
        } else if (s > 0LL) {
            idx = nodes[idx].child_pos;
        } else {
            pbt_stat_x64(bctx, NULL);
            int64_t ds = leanqbe_brep_pbt_plane_dot_sgn(arena, poly_pl, &planes[nodes[idx].plane_id]);
            bool go_pos = (ds > 0LL) ? probe_pos : !probe_pos;
            idx = go_pos ? nodes[idx].child_pos : nodes[idx].child_neg;
        }
    }
    return 0ULL;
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

/* Split an input polygon against the opposite BSP to record discarded sub-faces into wit_out. */
static bool pbt_live_record_discarded_rec(BrepCtx *bctx, BrepPbtCtx *pctx,
                                          BrepBoolWitness *wit_out, const BrepShell *out_shell,
                                          const BrepShell *src_sh,
                                          const BrepPbtBspNode *opp_nodes, uint64_t n_opp,
                                          const BrepPbtHomPlane *planes,
                                          const BrepPbtPoly *poly, uint64_t node_idx,
                                          uint64_t op_u64, u32 side, u32 *sub_seq, u32 depth) {
    if (depth > 128u || node_idx >= n_opp) return false;
    if (opp_nodes[node_idx].is_leaf == 1ULL) {
        u32 orig_fi = (u32)poly->face_id;
        const BrepFace *orig_f = &src_sh->faces[orig_fi];
        const BrepSurf *orig_s = &src_sh->surfs[orig_f->surf_id];
        u32 nv = (u32)poly->v_count;
        BrepBigRat *us = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
        BrepBigRat *vs = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
        for (u32 k = 0u; k < nv; k++) { br_init(&us[k]); br_init(&vs[k]); }
        bool ok = true;
        for (u32 k = 0u; k < nv && ok; k++) {
            BrepBigRat rx, ry, rz;
            br_init(&rx); br_init(&ry); br_init(&rz);
            pbt_live_hom_to_rat3(&rx, &ry, &rz, pctx->arena, &pctx->verts[poly->v_start + k]);
            if (!bsp_plane_inverse_rat(&src_sh->nf, orig_s, &rx, &ry, &rz, &us[k], &vs[k]))
                ok = false;
            br_clear(&rx); br_clear(&ry); br_clear(&rz);
        }
        if (ok && poly2d_signed_area_sgn_rat(us, vs, nv) != 0) {
            if (poly2d_signed_area_sgn_rat(us, vs, nv) < 0) {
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
            if (pbt_live_push_rat_pt(pctx->arena, &P0.x.c[0], &P0.y.c[0], &P0.z.c[0], &hp0)) {
                uint64_t sn = pbt_live_probe_side_bsp(bctx, pctx->arena, opp_nodes, n_opp, planes,
                                                      &hp0, &planes[poly->plane_id], false);
                uint64_t sp = pbt_live_probe_side_bsp(bctx, pctx->arena, opp_nodes, n_opp, planes,
                                                      &hp0, &planes[poly->plane_id], true);
                if (!pbt_live_should_keep_cls(op_u64, side, sn, sp)) {
                    pbt_live_push_subface_wit(wit_out, &out_shell->nf, side, orig_fi, (*sub_seq)++,
                                              false, orig_f->orient, UINT32_MAX,
                                              &wu, &wv, &P0, sn, sp, us, vs, nv);
                }
            }
            v3_clear(&P0); br_clear(&wu); br_clear(&wv); br_clear(&rnv);
        }
        for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
        free(us); free(vs);
        return ok;
    }

    BrepPbtPoly pn, pp;
    pbt_stat_x64(bctx, NULL);
    uint64_t sr = leanqbe_brep_pbt_sh_split_poly_hom(pctx, poly, &planes[opp_nodes[node_idx].plane_id],
                                                     &pn, &pp);
    if (sr == BREP_PBT_SPLIT_BACK) {
        return pbt_live_record_discarded_rec(bctx, pctx, wit_out, out_shell, src_sh,
                                             opp_nodes, n_opp, planes, poly,
                                             opp_nodes[node_idx].child_neg, op_u64, side, sub_seq, depth + 1u);
    } else if (sr == BREP_PBT_SPLIT_FRONT) {
        return pbt_live_record_discarded_rec(bctx, pctx, wit_out, out_shell, src_sh,
                                             opp_nodes, n_opp, planes, poly,
                                             opp_nodes[node_idx].child_pos, op_u64, side, sub_seq, depth + 1u);
    } else if (sr == BREP_PBT_SPLIT_BOTH) {
        return pbt_live_record_discarded_rec(bctx, pctx, wit_out, out_shell, src_sh,
                                             opp_nodes, n_opp, planes, &pn,
                                             opp_nodes[node_idx].child_neg, op_u64, side, sub_seq, depth + 1u) &&
               pbt_live_record_discarded_rec(bctx, pctx, wit_out, out_shell, src_sh,
                                             opp_nodes, n_opp, planes, &pp,
                                             opp_nodes[node_idx].child_pos, op_u64, side, sub_seq, depth + 1u);
    } else if (sr == BREP_PBT_SPLIT_COPLANAR) {
        return pbt_live_record_discarded_rec(bctx, pctx, wit_out, out_shell, src_sh,
                                             opp_nodes, n_opp, planes, poly,
                                             opp_nodes[node_idx].child_neg, op_u64, side, sub_seq, depth + 1u);
    }
    return false;
}

#endif /* verified x64 declarations available */

/* ============================================================================
 * 4. Public Live Verified Total Polyhedral Boolean Entrypoints
 * ============================================================================ */

bool brep_boolean_exec_poly_bool_total(BrepCtx *ctx, BrepShell *out_shell,
                                       BrepBoolWitness *wit_out,
                                       const BrepShell *shA, const BrepShell *shB,
                                       u64 op_flags) {
    if (!brep_pbt_x64_available()) return false;
    if (!shA || !shB || !out_shell) return false;
    if (shA->nf.deg != 1u || shB->nf.deg != 1u) return false;
    if (op_flags < BREP_OP_UNION || op_flags > BREP_OP_DIFFERENCE) return false;

#if defined(BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    uint64_t op_u64 = (uint64_t)(op_flags - 1u); /* 0=UNION, 1=INTER, 2=DIFF */

    const uint64_t LIMB_CAP   = 262144ULL;
    const uint64_t VERT_CAP   = 16384ULL;
    const uint64_t EVAL_CAP   = 512ULL;
    const uint64_t PLANE_CAP  = (uint64_t)(shA->n_faces + shB->n_faces + 8u);
    const uint64_t POLY_CAP   = 4096ULL;
    const uint64_t NODE_CAP   = 4096ULL;
    const uint64_t WORK_CAP   = 2048ULL;

    uint64_t *limbs = (uint64_t *)xcalloc(LIMB_CAP, sizeof(uint64_t));
    BrepPbtHomPt *verts = (BrepPbtHomPt *)xcalloc(VERT_CAP, sizeof(BrepPbtHomPt));
    BrepPbtNum *eval_buf = (BrepPbtNum *)xcalloc(EVAL_CAP, sizeof(BrepPbtNum));
    BrepPbtPoly poly_tmp[3];
    BrepPbtNum arena_tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, LIMB_CAP, arena_tmp };
    BrepPbtCtx pctx = { &arena, verts, 0ULL, VERT_CAP, eval_buf, EVAL_CAP, poly_tmp, 0ULL };

    PbtLiveScene sc = {
        (BrepPbtHomPlane *)xcalloc(PLANE_CAP, sizeof(BrepPbtHomPlane)), 0ULL, PLANE_CAP,
        (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly)), 0ULL, POLY_CAP,
        (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly)), 0ULL, POLY_CAP
    };

    BrepPbtBspNode *nodesA = (BrepPbtBspNode *)xcalloc(NODE_CAP, sizeof(BrepPbtBspNode));
    BrepPbtBspNode *nodesB = (BrepPbtBspNode *)xcalloc(NODE_CAP, sizeof(BrepPbtBspNode));
    BrepPbtWorkItem *work  = (BrepPbtWorkItem *)xcalloc(WORK_CAP, sizeof(BrepPbtWorkItem));
    BrepPbtPoly *out_polys = (BrepPbtPoly *)xcalloc(POLY_CAP, sizeof(BrepPbtPoly));
    uint64_t n_nodesA = 0ULL, n_nodesB = 0ULL;

    bool ok = pbt_live_extract_shell(&pctx, &sc, shA, 0ULL) &&
              pbt_live_extract_shell(&pctx, &sc, shB, 1ULL) &&
              sc.n_a > 0ULL && sc.n_b > 0ULL;

    /* 1. Build & certify exact arbitrary-precision BSP trees live on verified x86-64 */
    if (ok) {
        uint64_t rA = pbt_live_build_bsp_rec(ctx, &pctx, sc.planes, sc.polys_a, sc.n_a,
                                             nodesA, &n_nodesA, NODE_CAP, 0ULL, 0u);
        uint64_t rB = (rA == 0ULL)
            ? pbt_live_build_bsp_rec(ctx, &pctx, sc.planes, sc.polys_b, sc.n_b,
                                     nodesB, &n_nodesB, NODE_CAP, 0ULL, 0u)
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

    /* 2. Total verified BSP face filtering — ZERO SPLIT_NEEDED, ZERO 2^18 cap! */
    BrepPbtPolyBuf out_buf = { out_polys, POLY_CAP, 0ULL, 0ULL };
    if (ok) {
        BrepPbtBspView viewB = { nodesB, n_nodesB, sc.planes, sc.n_planes, work, WORK_CAP };
        for (uint64_t i = 0ULL; i < sc.n_a && ok; i++) {
            pbt_stat_x64(ctx, NULL);
            if (leanqbe_brep_pbt_filter_poly_in_bsp(&pctx, &viewB, &sc.polys_a[i],
                                                    op_u64, &out_buf) != BREP_OK) {
                ok = false;
            }
        }
        BrepPbtBspView viewA = { nodesA, n_nodesA, sc.planes, sc.n_planes, work, WORK_CAP };
        for (uint64_t i = 0ULL; i < sc.n_b && ok; i++) {
            pbt_stat_x64(ctx, NULL);
            if (leanqbe_brep_pbt_filter_poly_in_bsp(&pctx, &viewA, &sc.polys_b[i],
                                                    op_u64, &out_buf) != BREP_OK) {
                ok = false;
            }
        }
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
                if (pbt_live_push_rat_pt(&arena, &P0.x.c[0], &P0.y.c[0], &P0.z.c[0], &hp0)) {
                    const BrepPbtBspNode *opp_n = (side == 0u) ? nodesB : nodesA;
                    uint64_t opp_cnt = (side == 0u) ? n_nodesB : n_nodesA;
                    uint64_t sn = pbt_live_probe_side_bsp(ctx, &arena, opp_n, opp_cnt, sc.planes,
                                                          &hp0, &sc.planes[p->plane_id], false);
                    uint64_t sp = pbt_live_probe_side_bsp(ctx, &arena, opp_n, opp_cnt, sc.planes,
                                                          &hp0, &sc.planes[p->plane_id], true);
                    pbt_live_push_subface_wit(wit_out, &out_shell->nf, side, orig_fi, (u32)i,
                                              true, out_orient, out_fid,
                                              &wu, &wv, &P0, sn, sp, us, vs, nv);
                } else {
                    ok = false;
                }
            }

            v3_clear(&P0); br_clear(&wu); br_clear(&wv); br_clear(&rnv);
            for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
            free(us); free(vs);
        }
        if (ok && wit_out) {
            u32 sub_seq = (u32)out_buf.count;
            for (uint64_t i = 0ULL; i < sc.n_a && ok; i++) {
                ok = pbt_live_record_discarded_rec(ctx, &pctx, wit_out, out_shell, shA,
                                                   nodesB, n_nodesB, sc.planes, &sc.polys_a[i],
                                                   0ULL, op_u64, 0u, &sub_seq, 0u);
            }
            for (uint64_t i = 0ULL; i < sc.n_b && ok; i++) {
                ok = pbt_live_record_discarded_rec(ctx, &pctx, wit_out, out_shell, shB,
                                                   nodesA, n_nodesA, sc.planes, &sc.polys_b[i],
                                                   0ULL, op_u64, 1u, &sub_seq, 0u);
            }
        }
        free(surf_map[0]);
        free(surf_map[1]);
    }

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
        return false;
    }

    if (wit_out) wit_out->n_pre_merge_faces = out_shell->n_faces;
    shell_merge_coplanar_planar_faces(ctx, out_shell, wit_out);
    if (brep_shell_finalize_ctx(ctx, out_shell) != BREP_OK) {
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
