/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Pure-Planar CSG Fast-Path Routed Through Verified Total `NativeBRepBsp3D`
 * (`brep_bsp3d_fastpath.inc`, included right before `brep_boolean_exec` in `brep_exact_core.c`):
 *   - Routes eligible pure-planar rational (`nf->deg == 1`) polyhedral solids through the
 *     kernel-verified SysV x86-64 `NativeBRepBsp3D` machine-code producer:
 *       1. Builds exact integer topological-DAG BSP trees `treeA`, `treeB` (convex O(F)
 *          chain OR exact recursive rational BSP for non-convex/holed polyhedra like L-shapes,
 *          notched cubes, hollow cavities, and chained CSG solids).
 *       2. Certifies both trees via live verified `leanqbe_brep_bsp3d_check_tree_wf` +
 *          `leanqbe_brep_bsp3d_prune_inplace` + exact per-face `+-eps*n` agreement check.
 *       3. Executes verified total `leanqbe_brep_bsp3d_boolean_merge` + `prune_inplace`.
 *       4. Clips candidate convex sub-polygons in exact `Q^3` against opposite splitting planes,
 *          validates every polygon via live `leanqbe_brep_bsp3d_check_poly_wf`, and filters ALL
 *          faces through live verified `leanqbe_brep_bsp3d_filter_faces` (exact coplanar
 *          tie-breaking & automatic DIFF cavity-wall flip; ZERO unverified face decisions!).
 *       5. Assembles surviving faces into `out_shell` + `BrepBoolWitness`, runs exact coplanar
 *          planar merging & `brep_shell_finalize_ctx` for watertight half-edge sewing.
 *   - Also exposes `bsp3d_build_shell_tree` for live verified `leanqbe_brep_bsp3d_point_in_tree`
 *     point-in-solid probes inside `brep_cert_live_rays.inc` and disjoint-box cross-verification!
 */
#ifndef BREP_BSP3D_FASTPATH_INC
#define BREP_BSP3D_FASTPATH_INC

/* Forward references to live-bridge telemetry atomics defined in brep_cert_live_uv.inc */
static u64 g_live_bsp3d_fastpath_hits;
static u64 g_live_bsp3d_x64_calls;

/* ============================================================================
 * 1. Exact Pure-C11 Parity Mirrors of NativeBRepBsp3D (used ONLY when unlinked)
 * ============================================================================ */

static i64 c11_bsp3d_eval_plane(const BrepBsp3DNode *nd, i64 x, i64 y, i64 z) {
    i64 a = nd->a, b = nd->b, c = nd->c, d = nd->d;
    if (((u64)a + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)b + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)c + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)a | (u64)b | (u64)c) == 0ULL) return BREP_BSP3D_EVAL_ERR;
    if (((u64)d + BREP_BSP3D_PLANE_D_BOUND_U) > BREP_BSP3D_PLANE_D_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)x + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)y + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    if (((u64)z + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_BSP3D_EVAL_ERR;
    i64 val = a * x + b * y + c * z + d;
    return (val < 0LL) ? -1LL : ((val > 0LL) ? 1LL : 0LL);
}

static u64 c11_bsp3d_check_tree_wf(const BrepBsp3DNode *nodes, u64 n_nodes) {
    if (!nodes || n_nodes == 0ULL || n_nodes > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    for (u64 i = 0ULL; i < n_nodes; i++) {
        if (nodes[i].is_leaf == 1ULL) {
            if (nodes[i].solid > 1ULL || nodes[i].child_neg != 0ULL || nodes[i].child_pos != 0ULL)
                return BREP_ERR_CERT_FAIL;
        } else {
            if (nodes[i].is_leaf != 0ULL || nodes[i].solid != 0ULL) return BREP_ERR_CERT_FAIL;
            if (nodes[i].child_neg <= i || nodes[i].child_neg >= n_nodes ||
                nodes[i].child_pos <= i || nodes[i].child_pos >= n_nodes) return BREP_ERR_CERT_FAIL;
            if (c11_bsp3d_eval_plane(&nodes[i], 0LL, 0LL, 0LL) == BREP_BSP3D_EVAL_ERR)
                return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

static u64 c11_bsp3d_point_in_tree(const BrepBsp3DNode *nodes, u64 n_nodes, i64 x, i64 y, i64 z) {
    if (c11_bsp3d_check_tree_wf(nodes, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
    if (((u64)x + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U ||
        ((u64)y + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U ||
        ((u64)z + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U) return BREP_ERR_CERT_FAIL;
    u64 idx = 0ULL;
    while (idx < n_nodes) {
        if (nodes[idx].is_leaf == 1ULL) return nodes[idx].solid;
        i64 s = c11_bsp3d_eval_plane(&nodes[idx], x, y, z);
        if (s == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
        if (s == 0LL) return BREP_BSP3D_ON_BNDRY;
        idx = (s < 0LL) ? nodes[idx].child_neg : nodes[idx].child_pos;
    }
    return BREP_ERR_CERT_FAIL;
}

static u64 c11_bsp3d_prune_inplace(BrepBsp3DNode *nodes, u64 n_nodes) {
    if (!nodes || n_nodes == 0ULL) return 0ULL;
    for (u64 rem = n_nodes; rem > 0ULL; rem--) {
        u64 i = rem - 1ULL;
        if (nodes[i].is_leaf != 0ULL) continue;
        i64 pa = nodes[i].a, pb = nodes[i].b, pc = nodes[i].c, pd = nodes[i].d;
        u64 cn = nodes[i].child_neg, cp = nodes[i].child_pos;
        if (nodes[cn].is_leaf == 0ULL) {
            if (nodes[cn].a == pa && nodes[cn].b == pb && nodes[cn].c == pc && nodes[cn].d == pd)
                cn = nodes[cn].child_neg;
            else if (nodes[cn].a == -pa && nodes[cn].b == -pb && nodes[cn].c == -pc && nodes[cn].d == -pd)
                cn = nodes[cn].child_pos;
        }
        if (nodes[cp].is_leaf == 0ULL) {
            if (nodes[cp].a == pa && nodes[cp].b == pb && nodes[cp].c == pc && nodes[cp].d == pd)
                cp = nodes[cp].child_pos;
            else if (nodes[cp].a == -pa && nodes[cp].b == -pb && nodes[cp].c == -pc && nodes[cp].d == -pd)
                cp = nodes[cp].child_neg;
        }
        if (nodes[cn].is_leaf == 1ULL && nodes[cp].is_leaf == 1ULL && nodes[cn].solid == nodes[cp].solid) {
            u64 s = nodes[cn].solid;
            nodes[i] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, s, 0ULL, 0ULL };
        } else {
            nodes[i].child_neg = cn;
            nodes[i].child_pos = cp;
        }
    }
    return (nodes[0].is_leaf == 1ULL) ? 1ULL : n_nodes;
}

static u64 c11_bsp3d_boolean_merge(const BrepBsp3DNode *a, u64 n_a,
                                   const BrepBsp3DNode *b, u64 n_b,
                                   u64 op, BrepBsp3DBuf *out) {
    if (!out || !out->nodes || op > BREP_BSP3D_OP_DIFF) return BREP_ERR_CERT_FAIL;
    if (c11_bsp3d_check_tree_wf(a, n_a) != BREP_OK || c11_bsp3d_check_tree_wf(b, n_b) != BREP_OK)
        return BREP_ERR_CERT_FAIL;
    u64 total = n_a + n_b;
    if (total > BREP_BSP3D_MAX_COUNT || total > out->cap) return BREP_ERR_CAPACITY;
    BrepBsp3DNode b0 = b[0];
    if (b0.is_leaf == 1ULL) {
        if (op == BREP_BSP3D_OP_DIFF) b0.solid = 1ULL - b0.solid;
        b0.child_neg = 0ULL; b0.child_pos = 0ULL;
    } else {
        b0.child_neg = n_a + b0.child_neg;
        b0.child_pos = n_a + b0.child_pos;
    }
    for (u64 i = 0ULL; i < n_a; i++) {
        bool graft = (a[i].is_leaf == 1ULL) &&
                     ((op == BREP_BSP3D_OP_UNION) ? (a[i].solid == 0ULL) : (a[i].solid == 1ULL));
        out->nodes[i] = graft ? b0 : a[i];
    }
    for (u64 j = 0ULL; j < n_b; j++) {
        BrepBsp3DNode nd = b[j];
        if (nd.is_leaf == 1ULL) {
            if (op == BREP_BSP3D_OP_DIFF) nd.solid = 1ULL - nd.solid;
            nd.child_neg = 0ULL; nd.child_pos = 0ULL;
        } else {
            nd.child_neg = n_a + nd.child_neg;
            nd.child_pos = n_a + nd.child_pos;
        }
        out->nodes[n_a + j] = nd;
    }
    out->count = c11_bsp3d_prune_inplace(out->nodes, total);
    return BREP_OK;
}

static u64 c11_bsp3d_check_poly_wf(const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts, u64 n_verts) {
    if (!poly || !verts || n_verts > BREP_BSP3D_MAX_COUNT) return BREP_ERR_CERT_FAIL;
    if (poly->v_count < 3ULL || poly->v_start > n_verts || poly->v_count > n_verts - poly->v_start)
        return BREP_ERR_CERT_FAIL;
    BrepBsp3DNode tmp = { poly->a, poly->b, poly->c, poly->d, 0ULL, 0ULL, 0ULL, 0ULL };
    if (c11_bsp3d_eval_plane(&tmp, 0LL, 0LL, 0LL) == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
    for (u64 k = 0ULL; k < poly->v_count; k++) {
        const BrepBsp3DVert *v = &verts[poly->v_start + k];
        if (((u64)v->x + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U ||
            ((u64)v->y + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U ||
            ((u64)v->z + BREP_BSP3D_COORD_BOUND_U) > BREP_BSP3D_COORD_SPAN_U)
            return BREP_ERR_CERT_FAIL;
    }
    return BREP_OK;
}

static u64 c11_bsp3d_classify_poly(const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts,
                                   u64 n_verts, const BrepBsp3DNode *plane_nd) {
    if (c11_bsp3d_check_poly_wf(poly, verts, n_verts) != BREP_OK) return BREP_ERR_CERT_FAIL;
    if (c11_bsp3d_eval_plane(plane_nd, 0LL, 0LL, 0LL) == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
    bool has_neg = false, has_pos = false;
    for (u64 k = 0ULL; k < poly->v_count; k++) {
        const BrepBsp3DVert *v = &verts[poly->v_start + k];
        i64 s = c11_bsp3d_eval_plane(plane_nd, v->x, v->y, v->z);
        if (s == BREP_BSP3D_EVAL_ERR) return BREP_ERR_CERT_FAIL;
        if (s < 0LL) has_neg = true;
        else if (s > 0LL) has_pos = true;
    }
    if (has_neg && has_pos) return BREP_BSP3D_POLY_SPANNING;
    if (has_neg) return BREP_BSP3D_POLY_BACK;
    if (has_pos) return BREP_BSP3D_POLY_FRONT;
    i64 dot = poly->a * plane_nd->a + poly->b * plane_nd->b + poly->c * plane_nd->c;
    if (dot > 0LL) return BREP_BSP3D_POLY_COPLANAR_SAME;
    if (dot < 0LL) return BREP_BSP3D_POLY_COPLANAR_OPP;
    return BREP_ERR_CERT_FAIL;
}

static u64 c11_bsp3d_classify_poly_sided(const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts,
                                         u64 n_verts, const BrepBsp3DNode *tree, u64 n_nodes,
                                         u64 probe_sign) {
    if (c11_bsp3d_check_poly_wf(poly, verts, n_verts) != BREP_OK) return BREP_ERR_CERT_FAIL;
    u64 idx = 0ULL;
    while (idx < n_nodes) {
        if (tree[idx].is_leaf == 1ULL) return tree[idx].solid;
        u64 side = c11_bsp3d_classify_poly(poly, verts, n_verts, &tree[idx]);
        if (side == BREP_BSP3D_POLY_BACK) idx = tree[idx].child_neg;
        else if (side == BREP_BSP3D_POLY_FRONT) idx = tree[idx].child_pos;
        else if (side == BREP_BSP3D_POLY_COPLANAR_SAME)
            idx = (probe_sign == 0ULL) ? tree[idx].child_neg : tree[idx].child_pos;
        else if (side == BREP_BSP3D_POLY_COPLANAR_OPP)
            idx = (probe_sign == 0ULL) ? tree[idx].child_pos : tree[idx].child_neg;
        else if (side == BREP_BSP3D_POLY_SPANNING) return BREP_BSP3D_FACE_SPLIT_NEEDED;
        else return BREP_ERR_CERT_FAIL;
    }
    return BREP_ERR_CERT_FAIL;
}

static u64 c11_bsp3d_classify_poly_in_tree(const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts,
                                           u64 n_verts, const BrepBsp3DNode *tree, u64 n_nodes, u64 op) {
    if (op > BREP_BSP3D_OP_DIFF || !poly || poly->src_solid > 1ULL) return BREP_ERR_CERT_FAIL;
    if (c11_bsp3d_check_tree_wf(tree, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
    if (poly->src_solid == 0ULL) {
        if (op == BREP_BSP3D_OP_UNION) {
            u64 sp = c11_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 1ULL);
            return (sp == 0ULL) ? BREP_BSP3D_FACE_KEEP : ((sp == 1ULL) ? BREP_BSP3D_FACE_DISCARD : sp);
        }
        u64 sn = c11_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 0ULL);
        if (op == BREP_BSP3D_OP_INTER)
            return (sn == 1ULL) ? BREP_BSP3D_FACE_KEEP : ((sn == 0ULL) ? BREP_BSP3D_FACE_DISCARD : sn);
        return (sn == 0ULL) ? BREP_BSP3D_FACE_KEEP : ((sn == 1ULL) ? BREP_BSP3D_FACE_DISCARD : sn);
    }
    u64 sn = c11_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 0ULL);
    if (sn >= 2ULL) return sn;
    u64 sp = c11_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, 1ULL);
    if (sp >= 2ULL) return sp;
    if (op == BREP_BSP3D_OP_UNION)
        return (sn == 0ULL && sp == 0ULL) ? BREP_BSP3D_FACE_KEEP : BREP_BSP3D_FACE_DISCARD;
    return (sn == 1ULL && sp == 1ULL) ? BREP_BSP3D_FACE_KEEP : BREP_BSP3D_FACE_DISCARD;
}

static u64 c11_bsp3d_filter_faces(const BrepBsp3DPolySet *src, const BrepBsp3DNode *tree,
                                  u64 n_nodes, u64 op, BrepBsp3DPolyBuf *out) {
    if (!src || !out || !out->polys || op > BREP_BSP3D_OP_DIFF) return BREP_ERR_CERT_FAIL;
    if (c11_bsp3d_check_tree_wf(tree, n_nodes) != BREP_OK) return BREP_ERR_CERT_FAIL;
    u64 kept = 0ULL, splits = 0ULL;
    for (u64 i = 0ULL; i < src->n_polys; i++) {
        u64 cls = c11_bsp3d_classify_poly_in_tree(&src->polys[i], src->verts, src->n_verts,
                                                  tree, n_nodes, op);
        if (cls == BREP_ERR_CERT_FAIL) return BREP_ERR_CERT_FAIL;
        if (cls == BREP_BSP3D_FACE_KEEP) {
            if (kept >= out->cap) return BREP_ERR_CAPACITY;
            BrepBsp3DPoly p = src->polys[i];
            if (op == BREP_BSP3D_OP_DIFF && p.src_solid == 1ULL) {
                p.a = -p.a; p.b = -p.b; p.c = -p.c; p.d = -p.d;
            }
            out->polys[kept++] = p;
        } else if (cls == BREP_BSP3D_FACE_SPLIT_NEEDED) {
            splits++;
        }
    }
    out->count = kept;
    out->splits = splits;
    return BREP_OK;
}

/* ============================================================================
 * 2. Live Kernel-Verified SysV x86-64 Dispatch Wrappers + Telemetry
 * ============================================================================ */

static inline bool bsp3d_x64_available(void) {
#if defined(BREP_LINK_VERIFIED_X64_BSP3D)
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_bsp3d_boolean_merge != NULL &&
            leanqbe_brep_bsp3d_filter_faces != NULL &&
            leanqbe_brep_bsp3d_check_tree_wf != NULL &&
            leanqbe_brep_bsp3d_point_in_tree != NULL &&
            leanqbe_brep_bsp3d_prune_inplace != NULL &&
            leanqbe_brep_bsp3d_check_poly_wf != NULL &&
            leanqbe_brep_bsp3d_classify_poly != NULL);
#else
    return false;
#endif
}

static inline void bsp3d_stat_x64(BrepCtx *ctx, BrepCertReport *rep, u32 fn_id) {
    __atomic_fetch_add(&g_live_bsp3d_x64_calls, 1ULL, __ATOMIC_RELAXED);
    if (rep) rep->live_bridge.bsp3d_x64_calls++;
#ifdef BREP_LINK_VERIFIED_X64
    x64_stats_record_rep(ctx, rep, fn_id, BREP_X64_MOD_BSP3D);
#else
    (void)ctx; (void)fn_id;
#endif
}

static u64 bsp3d_live_check_tree_wf(BrepCtx *ctx, BrepCertReport *rep,
                                    const BrepBsp3DNode *nodes, u64 n_nodes) {
    if (!nodes) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_CHECK_TREE_WF);
        return leanqbe_brep_bsp3d_check_tree_wf(nodes, n_nodes);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_check_tree_wf(nodes, n_nodes);
}

static u64 bsp3d_live_point_in_tree(BrepCtx *ctx, BrepCertReport *rep,
                                    const BrepBsp3DNode *nodes, u64 n_nodes, i64 x, i64 y, i64 z) {
    if (!nodes) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_POINT_IN_TREE);
        return leanqbe_brep_bsp3d_point_in_tree(nodes, n_nodes, x, y, z);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_point_in_tree(nodes, n_nodes, x, y, z);
}

static u64 bsp3d_live_prune_inplace(BrepCtx *ctx, BrepCertReport *rep,
                                    BrepBsp3DNode *nodes, u64 n_nodes) {
    if (!nodes) return 0ULL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_PRUNE_INPLACE);
        return leanqbe_brep_bsp3d_prune_inplace(nodes, n_nodes);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_prune_inplace(nodes, n_nodes);
}

static u64 bsp3d_live_boolean_merge(BrepCtx *ctx, BrepCertReport *rep,
                                    const BrepBsp3DNode *a, u64 n_a,
                                    const BrepBsp3DNode *b, u64 n_b,
                                    u64 op, BrepBsp3DBuf *out) {
    if (!a || !b || !out || !out->nodes) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_BOOLEAN_MERGE);
        return leanqbe_brep_bsp3d_boolean_merge(a, n_a, b, n_b, op, out);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_boolean_merge(a, n_a, b, n_b, op, out);
}

static u64 bsp3d_live_check_poly_wf(BrepCtx *ctx, BrepCertReport *rep,
                                    const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts, u64 n_verts) {
    if (!poly || !verts) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_CHECK_POLY_WF);
        return leanqbe_brep_bsp3d_check_poly_wf(poly, verts, n_verts);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_check_poly_wf(poly, verts, n_verts);
}

static u64 bsp3d_live_classify_poly(BrepCtx *ctx, BrepCertReport *rep,
                                    const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts,
                                    u64 n_verts, const BrepBsp3DNode *plane_nd) {
    if (!poly || !verts || !plane_nd) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_CLASSIFY_POLY);
        return leanqbe_brep_bsp3d_classify_poly(poly, verts, n_verts, plane_nd);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_classify_poly(poly, verts, n_verts, plane_nd);
}

static u64 bsp3d_live_filter_faces(BrepCtx *ctx, BrepCertReport *rep,
                                   const BrepBsp3DPolySet *src, const BrepBsp3DNode *tree,
                                   u64 n_nodes, u64 op, BrepBsp3DPolyBuf *out) {
    if (!src || !tree || !out || !out->polys) return BREP_ERR_CERT_FAIL;
#if defined(BREP_LINK_VERIFIED_X64_BSP3D) || \
    (defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__)))
    if (bsp3d_x64_available()) {
        bsp3d_stat_x64(ctx, rep, BREP_X64_FN_BSP3D_FILTER_FACES);
        return leanqbe_brep_bsp3d_filter_faces(src, tree, n_nodes, op, out);
    }
#endif
    (void)ctx; (void)rep;
    return c11_bsp3d_filter_faces(src, tree, n_nodes, op, out);
}

/* ============================================================================
 * 3. Exact Rational Convex-Polygon Extraction, Hole-Bridging, & BSP Construction
 * ============================================================================ */

typedef struct {
    BrepBigRat *x, *y, *z;
    u32         n;
    i64         a, b, c;      /* exact primitive outward integer normal */
    BrepBigRat  d_rat;        /* exact rational offset: a*x + b*y + c*z + d_rat == 0 */
    u32         src_solid;    /* 0 = A, 1 = B */
    u32         orig_face;
} BspRatPoly;

typedef struct {
    BspRatPoly *items;
    u32         n;
    u32         cap;
} BspRatPolyList;

static void bsp_rpoly_init(BspRatPoly *p, u32 n) {
    memset(p, 0, sizeof(*p));
    p->n = n;
    p->x = (BrepBigRat *)xcalloc(n ? n : 1u, sizeof(BrepBigRat));
    p->y = (BrepBigRat *)xcalloc(n ? n : 1u, sizeof(BrepBigRat));
    p->z = (BrepBigRat *)xcalloc(n ? n : 1u, sizeof(BrepBigRat));
    for (u32 i = 0; i < n; i++) { br_init(&p->x[i]); br_init(&p->y[i]); br_init(&p->z[i]); }
    br_init(&p->d_rat);
}

static void bsp_rpoly_clear(BspRatPoly *p) {
    if (!p) return;
    for (u32 i = 0; i < p->n; i++) { br_clear(&p->x[i]); br_clear(&p->y[i]); br_clear(&p->z[i]); }
    free(p->x); free(p->y); free(p->z);
    br_clear(&p->d_rat);
    memset(p, 0, sizeof(*p));
}

static void bsp_rpoly_copy(BspRatPoly *dst, const BspRatPoly *src) {
    bsp_rpoly_init(dst, src->n);
    for (u32 i = 0; i < src->n; i++) {
        br_copy(&dst->x[i], &src->x[i]);
        br_copy(&dst->y[i], &src->y[i]);
        br_copy(&dst->z[i], &src->z[i]);
    }
    dst->a = src->a; dst->b = src->b; dst->c = src->c;
    br_copy(&dst->d_rat, &src->d_rat);
    dst->src_solid = src->src_solid;
    dst->orig_face = src->orig_face;
}

static void bsp_rplist_clear(BspRatPolyList *L) {
    for (u32 i = 0; i < L->n; i++) bsp_rpoly_clear(&L->items[i]);
    free(L->items);
    L->items = NULL; L->n = 0u; L->cap = 0u;
}

static BspRatPoly *bsp_rplist_push_empty(BspRatPolyList *L) {
    if (L->n == L->cap) {
        u32 nc = L->cap ? (L->cap * 2u) : 16u;
        L->items = (BspRatPoly *)xrealloc(L->items, (size_t)nc * sizeof(BspRatPoly));
        L->cap = nc;
    }
    BspRatPoly *p = &L->items[L->n++];
    memset(p, 0, sizeof(*p));
    return p;
}

static bool bsp_rat_to_scaled_i64(const BrepBigRat *r, u64 scale_D, i64 bound, i64 *out) {
    u64 nk = 0ULL, dk = 0ULL;
    if (!bi_fits_u64(&r->num, &nk) || !bi_fits_u64(&r->den, &dk) || dk == 0ULL) return false;
    if ((scale_D % dk) != 0ULL) return false;
    __uint128_t sv = (__uint128_t)nk * (__uint128_t)(scale_D / dk);
    if (sv > (__uint128_t)bound) return false;
    *out = (r->num.sign < 0) ? -(i64)sv : (i64)sv;
    return true;
}

static bool bsp_lcm_accum_rat(u64 *lcm, const BrepBigRat *r, u64 max_lcm) {
    u64 dk = 0ULL;
    if (!bi_fits_u64(&r->den, &dk) || dk == 0ULL) return false;
    u64 g = u64_gcd(*lcm, dk);
    __uint128_t nl = (__uint128_t)(*lcm / g) * (__uint128_t)dk;
    if (nl > max_lcm) return false;
    *lcm = (u64)nl;
    return true;
}

/* Exact rational 2D cross product sign (b-a) x (c-a) */
static i32 bsp_cross2d_rat_sgn(const BrepBigRat *ax, const BrepBigRat *ay,
                               const BrepBigRat *bx, const BrepBigRat *by,
                               const BrepBigRat *cx, const BrepBigRat *cy) {
    BrepBigRat dx1, dy1, dx2, dy2, p1, p2, det;
    br_init(&dx1); br_init(&dy1); br_init(&dx2); br_init(&dy2);
    br_init(&p1);  br_init(&p2);  br_init(&det);
    br_sub(&dx1, bx, ax); br_sub(&dy1, by, ay);
    br_sub(&dx2, cx, ax); br_sub(&dy2, cy, ay);
    br_mul(&p1, &dx1, &dy2); br_mul(&p2, &dy1, &dx2);
    br_sub(&det, &p1, &p2);
    i32 s = det.num.sign;
    br_clear(&dx1); br_clear(&dy1); br_clear(&dx2); br_clear(&dy2);
    br_clear(&p1);  br_clear(&p2);  br_clear(&det);
    return s;
}

/* Exact rational point-in-triangle test (including boundary/edges) for ear clipping */
static bool bsp_pt_in_tri_rat(const BrepBigRat *px, const BrepBigRat *py,
                              const BrepBigRat *ax, const BrepBigRat *ay,
                              const BrepBigRat *bx, const BrepBigRat *by,
                              const BrepBigRat *cx, const BrepBigRat *cy) {
    i32 c1 = bsp_cross2d_rat_sgn(ax, ay, bx, by, px, py);
    i32 c2 = bsp_cross2d_rat_sgn(bx, by, cx, cy, px, py);
    i32 c3 = bsp_cross2d_rat_sgn(cx, cy, ax, ay, px, py);
    return (c1 >= 0 && c2 >= 0 && c3 >= 0);
}

/* Exact rational 2D vertex-cone interior test for bridging holes into a CCW polygon with zero-area cuts */
static bool bsp_pt_in_cone_rat(const BrepBigRat *px, const BrepBigRat *py,
                               const BrepBigRat *cx, const BrepBigRat *cy,
                               const BrepBigRat *nx, const BrepBigRat *ny,
                               const BrepBigRat *mx, const BrepBigRat *my) {
    i32 turn = bsp_cross2d_rat_sgn(px, py, cx, cy, nx, ny);
    i32 cin  = bsp_cross2d_rat_sgn(px, py, cx, cy, mx, my);
    i32 cout = bsp_cross2d_rat_sgn(cx, cy, nx, ny, mx, my);
    if (turn > 0) return (cin > 0 && cout > 0);
    if (turn < 0) return (cin > 0 || cout > 0);
    BrepBigRat d1x, d1y, d2x, d2y, dot, t1, t2;
    br_init(&d1x); br_init(&d1y); br_init(&d2x); br_init(&d2y);
    br_init(&dot); br_init(&t1);  br_init(&t2);
    br_sub(&d1x, cx, px); br_sub(&d1y, cy, py);
    br_sub(&d2x, nx, cx); br_sub(&d2y, ny, cy);
    br_mul(&t1, &d1x, &d2x); br_mul(&t2, &d1y, &d2y); br_add(&dot, &t1, &t2);
    bool ge0 = (dot.num.sign >= 0);
    br_clear(&d1x); br_clear(&d1y); br_clear(&d2x); br_clear(&d2y);
    br_clear(&dot); br_clear(&t1);  br_clear(&t2);
    if (ge0) return (cin > 0);
    return true;
}

/* Exact rational Eberly rightmost-vertex hole bridging in Q^2 (zero new vertices!) */
static bool bsp_bridge_hole_rat(BrepBigRat **ou_p, BrepBigRat **ov_p, u32 *no_p,
                                const BrepBigRat *hu, const BrepBigRat *hv, u32 nh) {
    BrepBigRat *ou = *ou_p, *ov = *ov_p;
    u32 no = *no_p;
    if (no < 3u || nh < 3u) return false;

    /* 1. Rightmost vertex M of hole */
    u32 mi = 0u;
    for (u32 i = 1u; i < nh; i++) {
        i32 cu = br_cmp(&hu[i], &hu[mi]);
        if (cu > 0 || (cu == 0 && br_cmp(&hv[i], &hv[mi]) > 0)) mi = i;
    }
    const BrepBigRat *Mu = &hu[mi], *Mv = &hv[mi];

    /* 2. Cast exact +u ray from M to find closest visible hit on outer CCW loop */
    bool have_hit = false, hit_is_vert = false;
    BrepBigRat best_ix; br_init(&best_ix);
    u32 best_v = UINT32_MAX, best_e = UINT32_MAX;

    for (u32 i = 0u; i < no; i++) {
        u32 j = (i + 1u) % no;
        i32 c0 = br_cmp(&ov[i], Mv), c1 = br_cmp(&ov[j], Mv);
        if (c0 < 0 && c1 > 0) {
            /* Strictly upward crossing: ix = ou[i] + (ou[j]-ou[i])*(Mv-ov[i])/(ov[j]-ov[i]) */
            BrepBigRat du, dv, dm, t, ix;
            br_init(&du); br_init(&dv); br_init(&dm); br_init(&t); br_init(&ix);
            br_sub(&du, &ou[j], &ou[i]); br_sub(&dv, &ov[j], &ov[i]);
            br_sub(&dm, Mv, &ov[i]);
            br_mul(&t, &du, &dm); br_div(&t, &t, &dv); br_add(&ix, &ou[i], &t);
            if (br_cmp(&ix, Mu) >= 0 && (!have_hit || br_cmp(&ix, &best_ix) < 0)) {
                br_copy(&best_ix, &ix);
                have_hit = true; hit_is_vert = false; best_e = i;
            }
            br_clear(&du); br_clear(&dv); br_clear(&dm); br_clear(&t); br_clear(&ix);
        } else if (c0 == 0 && br_cmp(&ou[i], Mu) >= 0) {
            u32 pi = (i == 0u) ? (no - 1u) : (i - 1u);
            if (bsp_pt_in_cone_rat(&ou[pi], &ov[pi], &ou[i], &ov[i], &ou[j], &ov[j], Mu, Mv)) {
                if (!have_hit || br_cmp(&ou[i], &best_ix) <= 0) {
                    br_copy(&best_ix, &ou[i]);
                    have_hit = true; hit_is_vert = true; best_v = i;
                }
            }
        }
    }
    if (!have_hit) { br_clear(&best_ix); return false; }

    u32 vis_idx = UINT32_MAX;
    if (hit_is_vert) {
        vis_idx = best_v;
    } else {
        /* Candidate P = rightmost endpoint of hit edge best_e; check reflex vertices inside tri(M, I, P) */
        u32 e0 = best_e, e1 = (best_e + 1u) % no;
        u32 P = (br_cmp(&ou[e0], &ou[e1]) >= 0) ? e0 : e1;
        vis_idx = P;
        bool best_in_tri = false;
        BrepBigRat best_slope, best_dx; br_init(&best_slope); br_init(&best_dx);
        for (u32 i = 0u; i < no; i++) {
            if (i == P) continue;
            u32 pi = (i == 0u) ? (no - 1u) : (i - 1u);
            u32 ni = (i + 1u) % no;
            if (bsp_cross2d_rat_sgn(&ou[pi], &ov[pi], &ou[i], &ov[i], &ou[ni], &ov[ni]) >= 0) continue;
            /* Check if vertex i lies inside triangle (M, (best_ix, Mv), P) */
            bool in_t = (br_cmp(&ov[P], Mv) >= 0)
                ? bsp_pt_in_tri_rat(&ou[i], &ov[i], Mu, Mv, &best_ix, Mv, &ou[P], &ov[P])
                : bsp_pt_in_tri_rat(&ou[i], &ov[i], Mu, Mv, &ou[P], &ov[P], &best_ix, Mv);
            if (!in_t) continue;
            BrepBigRat dx, dy, ady, sl;
            br_init(&dx); br_init(&dy); br_init(&ady); br_init(&sl);
            br_sub(&dx, &ou[i], Mu); br_sub(&dy, &ov[i], Mv);
            if (dx.num.sign > 0) {
                if (dy.num.sign < 0) br_neg(&ady, &dy); else br_copy(&ady, &dy);
                br_div(&sl, &ady, &dx);
                i32 cmp_sl = best_in_tri ? br_cmp(&sl, &best_slope) : -1;
                if (!best_in_tri || cmp_sl < 0 || (cmp_sl == 0 && br_cmp(&dx, &best_dx) < 0)) {
                    br_copy(&best_slope, &sl);
                    br_copy(&best_dx, &dx);
                    best_in_tri = true;
                    vis_idx = i;
                }
            }
            br_clear(&dx); br_clear(&dy); br_clear(&ady); br_clear(&sl);
        }
        br_clear(&best_slope); br_clear(&best_dx);
    }
    br_clear(&best_ix);
    if (vis_idx >= no) return false;

    /* 3. Splice hole into outer at vis_idx <-> mi */
    u32 new_n = no + nh + 2u;
    BrepBigRat *nu = (BrepBigRat *)xcalloc(new_n, sizeof(BrepBigRat));
    BrepBigRat *nv = (BrepBigRat *)xcalloc(new_n, sizeof(BrepBigRat));
    for (u32 i = 0u; i < new_n; i++) { br_init(&nu[i]); br_init(&nv[i]); }
    u32 w = 0u;
    for (u32 i = 0u; i <= vis_idx; i++) { br_copy(&nu[w], &ou[i]); br_copy(&nv[w], &ov[i]); w++; }
    for (u32 k = 0u; k <= nh; k++) {
        u32 hi = (mi + k) % nh;
        br_copy(&nu[w], &hu[hi]); br_copy(&nv[w], &hv[hi]); w++;
    }
    for (u32 i = vis_idx; i < no; i++) { br_copy(&nu[w], &ou[i]); br_copy(&nv[w], &ov[i]); w++; }

    for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
    free(ou); free(ov);
    *ou_p = nu; *ov_p = nv; *no_p = new_n;
    return true;
}

static bool bsp_lift_uv_poly_to_rpoly(BspRatPoly *dst, const BrepNumField *nf, const BrepSurf *s,
                                      const BrepBigRat *us, const BrepBigRat *vs, u32 n,
                                      i64 a, i64 b, i64 c, const BrepBigRat *d_rat,
                                      u32 src_solid, u32 orig_face) {
    bsp_rpoly_init(dst, n);
    dst->a = a; dst->b = b; dst->c = c;
    br_copy(&dst->d_rat, d_rat);
    dst->src_solid = src_solid;
    dst->orig_face = orig_face;
    BrepVec3Nf pt; v3_init(&pt, 1u);
    for (u32 i = 0u; i < n; i++) {
        surf_eval_rat(&pt, nf, s, &us[i], &vs[i]);
        br_copy(&dst->x[i], &pt.x.c[0]);
        br_copy(&dst->y[i], &pt.y.c[0]);
        br_copy(&dst->z[i], &pt.z.c[0]);
    }
    v3_clear(&pt);
    return true;
}

/* Decompose a rational planar BrepFace (convex, concave, OR multi-hole!) into exact convex
 * BspRatPoly pieces with ZERO new vertices and ZERO floating-point tolerance! */
static bool bsp_extract_face_convex_polys(const BrepShell *sh, u32 fi, u32 src_solid,
                                          BspRatPolyList *out) {
    const BrepFace *f = &sh->faces[fi];
    if (f->surf_id >= sh->n_surfs || f->n_loops == 0u || !f->loops) return false;
    const BrepSurf *s = &sh->surfs[f->surf_id];
    if (s->kind != BREP_SURF_PLANE) return false;

    /* Check all segments are pure rational LINEs */
    for (u32 l = 0u; l < f->n_loops; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        if (lp->n_segs < 3u || !lp->segs) return false;
        for (u32 i = 0u; i < lp->n_segs; i++) {
            const BrepUvSeg *e = &lp->segs[i];
            if (e->kind != BREP_UV_SEG_LINE ||
                !e->u0.is_nf || !e->v0.is_nf || !e->u1.is_nf || !e->v1.is_nf) return false;
        }
    }

    /* Compute primitive exact integer outward normal (a, b, c) and exact rational d_rat */
    BrepVec3Nf nrm; v3_init(&nrm, 1u);
    surf_outward_normal_nf(&nrm, &sh->nf, s, f->orient, &f->wit_pt3);
    u64 nlcm = 1ULL;
    if (!bsp_lcm_accum_rat(&nlcm, &nrm.x.c[0], 1ULL << 40) ||
        !bsp_lcm_accum_rat(&nlcm, &nrm.y.c[0], 1ULL << 40) ||
        !bsp_lcm_accum_rat(&nlcm, &nrm.z.c[0], 1ULL << 40)) {
        v3_clear(&nrm); return false;
    }
    i64 na = 0, nb = 0, nc = 0;
    if (!bsp_rat_to_scaled_i64(&nrm.x.c[0], nlcm, (1LL << 58), &na) ||
        !bsp_rat_to_scaled_i64(&nrm.y.c[0], nlcm, (1LL << 58), &nb) ||
        !bsp_rat_to_scaled_i64(&nrm.z.c[0], nlcm, (1LL << 58), &nc)) {
        v3_clear(&nrm); return false;
    }
    v3_clear(&nrm);
    if (na == 0 && nb == 0 && nc == 0) return false;
    u64 g = u64_gcd(u64_gcd((u64)(na < 0 ? -na : na), (u64)(nb < 0 ? -nb : nb)),
                    (u64)(nc < 0 ? -nc : nc));
    if (g > 1ULL) { na /= (i64)g; nb /= (i64)g; nc /= (i64)g; }
    if (na < -BREP_BSP3D_COORD_BOUND || na > BREP_BSP3D_COORD_BOUND ||
        nb < -BREP_BSP3D_COORD_BOUND || nb > BREP_BSP3D_COORD_BOUND ||
        nc < -BREP_BSP3D_COORD_BOUND || nc > BREP_BSP3D_COORD_BOUND) return false;

    BrepBigRat ra, rb, rc, tx, ty, tz, dot, d_rat;
    br_init(&ra); br_init(&rb); br_init(&rc);
    br_init(&tx); br_init(&ty); br_init(&tz); br_init(&dot); br_init(&d_rat);
    br_set_i64(&ra, na, 1); br_set_i64(&rb, nb, 1); br_set_i64(&rc, nc, 1);
    br_mul(&tx, &ra, &s->origin.x.c[0]);
    br_mul(&ty, &rb, &s->origin.y.c[0]);
    br_mul(&tz, &rc, &s->origin.z.c[0]);
    br_add(&dot, &tx, &ty); br_add(&dot, &dot, &tz);
    br_neg(&d_rat, &dot);
    br_clear(&ra); br_clear(&rb); br_clear(&rc);
    br_clear(&tx); br_clear(&ty); br_clear(&tz); br_clear(&dot);

    /* Extract outer loop UV vertices */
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
        free(ou); free(ov); br_clear(&d_rat);
        return false;
    }

    /* Fast path: 0 holes and already convex! */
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
            BspRatPoly *dst = bsp_rplist_push_empty(out);
            bsp_lift_uv_poly_to_rpoly(dst, &sh->nf, s, ou, ov, no, na, nb, nc, &d_rat, src_solid, fi);
            for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
            free(ou); free(ov); br_clear(&d_rat);
            return true;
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
            free(ou); free(ov); br_clear(&d_rat);
            return false;
        }
    }

    /* Exact rational ear-clipping triangulation of simple (possibly bridged) CCW polygon! */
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
                /* Drop degenerate collinear vertex without emitting zero-area tri */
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
                /* Skip duplicate bridge vertices coinciding with a, b, or c */
                if ((br_cmp(&ou[v], &ou[a]) == 0 && br_cmp(&ov[v], &ov[a]) == 0) ||
                    (br_cmp(&ou[v], &ou[b]) == 0 && br_cmp(&ov[v], &ov[b]) == 0) ||
                    (br_cmp(&ou[v], &ou[c]) == 0 && br_cmp(&ov[v], &ov[c]) == 0)) continue;
                if (bsp_pt_in_tri_rat(&ou[v], &ov[v], &ou[a], &ov[a], &ou[b], &ov[b], &ou[c], &ov[c])) {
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
                BspRatPoly *dst = bsp_rplist_push_empty(out);
                bsp_lift_uv_poly_to_rpoly(dst, &sh->nf, s, tu, tv, 3u, na, nb, nc, &d_rat, src_solid, fi);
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
            BspRatPoly *dst = bsp_rplist_push_empty(out);
            bsp_lift_uv_poly_to_rpoly(dst, &sh->nf, s, tu, tv, 3u, na, nb, nc, &d_rat, src_solid, fi);
            for (int k = 0; k < 3; k++) { br_clear(&tu[k]); br_clear(&tv[k]); }
        }
    }

    free(idx);
    for (u32 i = 0u; i < no; i++) { br_clear(&ou[i]); br_clear(&ov[i]); }
    free(ou); free(ov); br_clear(&d_rat);
    return ok;
}

/* Exact rational evaluation a*x + b*y + c*z + d_rat */
static void bsp_eval_plane_rat(BrepBigRat *out, i64 a, i64 b, i64 c, const BrepBigRat *d_rat,
                               const BrepBigRat *x, const BrepBigRat *y, const BrepBigRat *z) {
    BrepBigRat ra, rb, rc, tx, ty, tz;
    br_init(&ra); br_init(&rb); br_init(&rc); br_init(&tx); br_init(&ty); br_init(&tz);
    br_set_i64(&ra, a, 1); br_set_i64(&rb, b, 1); br_set_i64(&rc, c, 1);
    br_mul(&tx, &ra, x); br_mul(&ty, &rb, y); br_mul(&tz, &rc, z);
    br_add(out, &tx, &ty); br_add(out, out, &tz); br_add(out, out, d_rat);
    br_clear(&ra); br_clear(&rb); br_clear(&rc); br_clear(&tx); br_clear(&ty); br_clear(&tz);
}

/* Exact rational Sutherland-Hodgman split of convex polygon P against plane (a,b,c,d_rat):
 * Returns: 0=BACK, 1=FRONT, 2=COPLANAR_SAME, 3=COPLANAR_OPP, 4=SPANNING (populates neg_out, pos_out). */
static u32 bsp_split_rpoly_plane(const BspRatPoly *P, i64 a, i64 b, i64 c, const BrepBigRat *d_rat,
                                 BspRatPoly *neg_out, BspRatPoly *pos_out) {
    u32 n = P->n;
    BrepBigRat *vals = (BrepBigRat *)xcalloc(n, sizeof(BrepBigRat));
    int *sgns = (int *)xcalloc(n, sizeof(int));
    bool has_neg = false, has_pos = false;
    for (u32 i = 0u; i < n; i++) {
        br_init(&vals[i]);
        bsp_eval_plane_rat(&vals[i], a, b, c, d_rat, &P->x[i], &P->y[i], &P->z[i]);
        sgns[i] = vals[i].num.sign;
        if (sgns[i] < 0) has_neg = true;
        else if (sgns[i] > 0) has_pos = true;
    }
    u32 res = 0u;
    if (!has_neg && !has_pos) {
        i64 dot = P->a * a + P->b * b + P->c * c;
        res = (dot >= 0LL) ? 2u : 3u;
    } else if (!has_pos) {
        res = 0u;
    } else if (!has_neg) {
        res = 1u;
    } else {
        res = 4u;
        u32 cap = n + 4u;
        BrepBigRat *nx = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        BrepBigRat *ny = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        BrepBigRat *nz = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        BrepBigRat *px = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        BrepBigRat *py = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        BrepBigRat *pz = (BrepBigRat *)xcalloc(cap, sizeof(BrepBigRat));
        for (u32 k = 0u; k < cap; k++) {
            br_init(&nx[k]); br_init(&ny[k]); br_init(&nz[k]);
            br_init(&px[k]); br_init(&py[k]); br_init(&pz[k]);
        }
        u32 nn = 0u, np = 0u;
        for (u32 i = 0u; i < n; i++) {
            u32 j = (i + 1u) % n;
            if (sgns[i] <= 0) {
                br_copy(&nx[nn], &P->x[i]); br_copy(&ny[nn], &P->y[i]); br_copy(&nz[nn], &P->z[i]); nn++;
            }
            if (sgns[i] >= 0) {
                br_copy(&px[np], &P->x[i]); br_copy(&py[np], &P->y[i]); br_copy(&pz[np], &P->z[i]); np++;
            }
            if ((sgns[i] < 0 && sgns[j] > 0) || (sgns[i] > 0 && sgns[j] < 0)) {
                /* Exact edge split: t = vals[i] / (vals[i] - vals[j]) in (0, 1) */
                BrepBigRat den, t, dx, dy, dz, ix, iy, iz;
                br_init(&den); br_init(&t); br_init(&dx); br_init(&dy); br_init(&dz);
                br_init(&ix);  br_init(&iy); br_init(&iz);
                br_sub(&den, &vals[i], &vals[j]);
                br_div(&t, &vals[i], &den);
                br_sub(&dx, &P->x[j], &P->x[i]); br_mul(&dx, &dx, &t); br_add(&ix, &P->x[i], &dx);
                br_sub(&dy, &P->y[j], &P->y[i]); br_mul(&dy, &dy, &t); br_add(&iy, &P->y[i], &dy);
                br_sub(&dz, &P->z[j], &P->z[i]); br_mul(&dz, &dz, &t); br_add(&iz, &P->z[i], &dz);
                br_copy(&nx[nn], &ix); br_copy(&ny[nn], &iy); br_copy(&nz[nn], &iz); nn++;
                br_copy(&px[np], &ix); br_copy(&py[np], &iy); br_copy(&pz[np], &iz); np++;
                br_clear(&den); br_clear(&t); br_clear(&dx); br_clear(&dy); br_clear(&dz);
                br_clear(&ix);  br_clear(&iy); br_clear(&iz);
            }
        }
        if (neg_out) {
            bsp_rpoly_init(neg_out, nn);
            for (u32 k = 0u; k < nn; k++) {
                br_copy(&neg_out->x[k], &nx[k]); br_copy(&neg_out->y[k], &ny[k]); br_copy(&neg_out->z[k], &nz[k]);
            }
            neg_out->a = P->a; neg_out->b = P->b; neg_out->c = P->c;
            br_copy(&neg_out->d_rat, &P->d_rat);
            neg_out->src_solid = P->src_solid; neg_out->orig_face = P->orig_face;
        }
        if (pos_out) {
            bsp_rpoly_init(pos_out, np);
            for (u32 k = 0u; k < np; k++) {
                br_copy(&pos_out->x[k], &px[k]); br_copy(&pos_out->y[k], &py[k]); br_copy(&pos_out->z[k], &pz[k]);
            }
            pos_out->a = P->a; pos_out->b = P->b; pos_out->c = P->c;
            br_copy(&pos_out->d_rat, &P->d_rat);
            pos_out->src_solid = P->src_solid; pos_out->orig_face = P->orig_face;
        }
        for (u32 k = 0u; k < cap; k++) {
            br_clear(&nx[k]); br_clear(&ny[k]); br_clear(&nz[k]);
            br_clear(&px[k]); br_clear(&py[k]); br_clear(&pz[k]);
        }
        free(nx); free(ny); free(nz); free(px); free(py); free(pz);
    }
    for (u32 i = 0u; i < n; i++) br_clear(&vals[i]);
    free(vals); free(sgns);
    return res;
}

typedef struct {
    BrepBsp3DNode *nodes;
    u32            n;
    u32            cap;
    u64            scale_D;
    bool           ok;
} Bsp3DTreeBuilder;

static u32 bsp3d_tb_alloc_node(Bsp3DTreeBuilder *tb) {
    if (!tb->ok || tb->n >= tb->cap) { tb->ok = false; return 0u; }
    u32 idx = tb->n++;
    memset(&tb->nodes[idx], 0, sizeof(BrepBsp3DNode));
    return idx;
}

static u32 bsp3d_build_rec(Bsp3DTreeBuilder *tb, const BspRatPoly *polys, u32 n_polys,
                           u64 default_solid, u32 depth) {
    if (!tb->ok || depth > 64u) { tb->ok = false; return 0u; }
    if (n_polys == 0u) {
        u32 idx = bsp3d_tb_alloc_node(tb);
        if (tb->ok) tb->nodes[idx] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, default_solid, 0ULL, 0ULL };
        return idx;
    }

    /* Pick splitter minimizing polygon splits (preferring axis-aligned planes on tie) */
    u32 best_i = 0u, best_score = UINT32_MAX;
    u32 probe_lim = (n_polys < 32u) ? n_polys : 32u;
    for (u32 i = 0u; i < probe_lim; i++) {
        u32 splits = 0u;
        for (u32 j = 0u; j < n_polys; j++) {
            if (j == i) continue;
            if (bsp_split_rpoly_plane(&polys[j], polys[i].a, polys[i].b, polys[i].c,
                                      &polys[i].d_rat, NULL, NULL) == 4u) splits++;
        }
        u32 non_axis = ((polys[i].a != 0) + (polys[i].b != 0) + (polys[i].c != 0) > 1) ? 1u : 0u;
        u32 score = splits * 4u + non_axis;
        if (score < best_score) { best_score = score; best_i = i; if (score == 0u) break; }
    }

    i64 pa = polys[best_i].a, pb = polys[best_i].b, pc = polys[best_i].c;
    BrepBigRat pd_rat; br_init(&pd_rat); br_copy(&pd_rat, &polys[best_i].d_rat);
    i64 pd_i = 0;
    if (!bsp_rat_to_scaled_i64(&pd_rat, tb->scale_D, BREP_BSP3D_PLANE_D_BOUND, &pd_i)) {
        br_clear(&pd_rat);
        tb->ok = false;
        return 0u;
    }

    BspRatPolyList neg_l = { NULL, 0u, 0u }, pos_l = { NULL, 0u, 0u };
    for (u32 j = 0u; j < n_polys; j++) {
        BspRatPoly np, pp;
        memset(&np, 0, sizeof(np)); memset(&pp, 0, sizeof(pp));
        u32 cls = bsp_split_rpoly_plane(&polys[j], pa, pb, pc, &pd_rat, &np, &pp);
        if (cls == 0u) {
            bsp_rpoly_copy(bsp_rplist_push_empty(&neg_l), &polys[j]);
        } else if (cls == 1u) {
            bsp_rpoly_copy(bsp_rplist_push_empty(&pos_l), &polys[j]);
        } else if (cls == 4u) {
            *bsp_rplist_push_empty(&neg_l) = np;
            *bsp_rplist_push_empty(&pos_l) = pp;
        }
        /* Coplanar faces (cls == 2 or 3) lie ON this splitting plane and are consumed here. */
    }
    br_clear(&pd_rat);

    /* Allocate internal node FIRST (pre-order => child_neg > my_idx, child_pos > my_idx!) */
    u32 my_idx = bsp3d_tb_alloc_node(tb);
    u32 cn = bsp3d_build_rec(tb, neg_l.items, neg_l.n, 1ULL, depth + 1u);
    u32 cp = bsp3d_build_rec(tb, pos_l.items, pos_l.n, 0ULL, depth + 1u);
    bsp_rplist_clear(&neg_l);
    bsp_rplist_clear(&pos_l);

    if (tb->ok) {
        tb->nodes[my_idx] = (BrepBsp3DNode){ pa, pb, pc, pd_i, 0ULL, 0ULL, (u64)cn, (u64)cp };
    }
    return my_idx;
}

/* Reusable helper: build & certify a NativeBRepBsp3D tree + convex polygon list for a pure-planar
 * rational BrepShell at a given integer coordinate scale D.
 * Also certifies exact agreement on EVERY face of sh (fail-closed if any face disagrees!). */
typedef struct {
    BrepBsp3DNode *nodes;
    u64            n_nodes;
    u64            scale_D;
    BspRatPolyList polys;
} Bsp3DShellTree;

static void bsp3d_shell_tree_clear(Bsp3DShellTree *st) {
    if (!st) return;
    free(st->nodes);
    bsp_rplist_clear(&st->polys);
    memset(st, 0, sizeof(*st));
}

/* Two-sided tree classification of a non-spanning integer polygon using live bsp3d_live_classify_poly! */
static bool bsp3d_poly_two_sided_in_tree(BrepCtx *ctx, BrepCertReport *rep,
                                         const BrepBsp3DPoly *poly, const BrepBsp3DVert *verts,
                                         u64 n_verts, const BrepBsp3DNode *tree, u64 n_nodes,
                                         u64 *sn_out, u64 *sp_out) {
    for (u64 ps = 0ULL; ps < 2ULL; ps++) {
        u64 idx = 0ULL, res = BREP_ERR_CERT_FAIL;
        while (idx < n_nodes) {
            if (tree[idx].is_leaf == 1ULL) { res = tree[idx].solid; break; }
            u64 side = bsp3d_live_classify_poly(ctx, rep, poly, verts, n_verts, &tree[idx]);
            if (side == BREP_BSP3D_POLY_BACK) idx = tree[idx].child_neg;
            else if (side == BREP_BSP3D_POLY_FRONT) idx = tree[idx].child_pos;
            else if (side == BREP_BSP3D_POLY_COPLANAR_SAME)
                idx = (ps == 0ULL) ? tree[idx].child_neg : tree[idx].child_pos;
            else if (side == BREP_BSP3D_POLY_COPLANAR_OPP)
                idx = (ps == 0ULL) ? tree[idx].child_pos : tree[idx].child_neg;
            else return false;
        }
        if (res > 1ULL) return false;
        if (ps == 0ULL) *sn_out = res; else *sp_out = res;
    }
    return true;
}

static bool bsp3d_extract_shell_polys_and_lcm(const BrepShell *sh, u32 src_solid,
                                              BspRatPolyList *polys_out, u64 *lcm_io) {
    if (!sh || sh->nf.deg != 1u || sh->n_faces < 4u || sh->n_faces > 128u ||
        sh->n_sheets == 0u || !sh->faces || !sh->surfs) return false;
    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        if (!bsp_extract_face_convex_polys(sh, fi, src_solid, polys_out)) return false;
    }
    for (u32 i = 0u; i < polys_out->n; i++) {
        const BspRatPoly *p = &polys_out->items[i];
        if (!bsp_lcm_accum_rat(lcm_io, &p->d_rat, (u64)BREP_BSP3D_COORD_BOUND)) return false;
        for (u32 k = 0u; k < p->n; k++) {
            if (!bsp_lcm_accum_rat(lcm_io, &p->x[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(lcm_io, &p->y[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(lcm_io, &p->z[k], (u64)BREP_BSP3D_COORD_BOUND)) return false;
        }
    }
    /* Verify every vertex fits within |X,Y,Z| <= 2^18 and plane d fits |d| <= 2^38 at scale *lcm_io */
    for (u32 i = 0u; i < polys_out->n; i++) {
        const BspRatPoly *p = &polys_out->items[i];
        i64 tmp = 0;
        if (!bsp_rat_to_scaled_i64(&p->d_rat, *lcm_io, BREP_BSP3D_PLANE_D_BOUND, &tmp)) return false;
        for (u32 k = 0u; k < p->n; k++) {
            if (!bsp_rat_to_scaled_i64(&p->x[k], *lcm_io, BREP_BSP3D_COORD_BOUND, &tmp) ||
                !bsp_rat_to_scaled_i64(&p->y[k], *lcm_io, BREP_BSP3D_COORD_BOUND, &tmp) ||
                !bsp_rat_to_scaled_i64(&p->z[k], *lcm_io, BREP_BSP3D_COORD_BOUND, &tmp)) return false;
        }
    }
    return (polys_out->n >= 4u);
}

/* Clip a single BspRatPoly against all internal planes of tree[] (producing non-spanning pieces) */
static bool bsp3d_clip_rpoly_against_tree(const BspRatPoly *P, const BrepBsp3DNode *tree, u64 n_nodes,
                                          u64 tree_D, u64 idx, BspRatPolyList *out, u32 depth) {
    if (depth > 64u || out->n > 2048u || idx >= n_nodes) return false;
    if (tree[idx].is_leaf == 1ULL) {
        bsp_rpoly_copy(bsp_rplist_push_empty(out), P);
        return true;
    }
    BrepBigRat d_rat, rD; br_init(&d_rat); br_init(&rD);
    br_set_i64(&d_rat, tree[idx].d, 1); br_set_i64(&rD, (i64)tree_D, 1);
    br_div(&d_rat, &d_rat, &rD);
    BspRatPoly np, pp; memset(&np, 0, sizeof(np)); memset(&pp, 0, sizeof(pp));
    u32 cls = bsp_split_rpoly_plane(P, tree[idx].a, tree[idx].b, tree[idx].c, &d_rat, &np, &pp);
    br_clear(&d_rat); br_clear(&rD);

    bool ok = true;
    if (cls == 0u) {
        ok = bsp3d_clip_rpoly_against_tree(P, tree, n_nodes, tree_D, tree[idx].child_neg, out, depth + 1u);
    } else if (cls == 1u) {
        ok = bsp3d_clip_rpoly_against_tree(P, tree, n_nodes, tree_D, tree[idx].child_pos, out, depth + 1u);
    } else if (cls == 2u || cls == 3u) {
        /* Coplanar with splitting plane: clip against BOTH subtrees so pieces never span deeper planes! */
        BspRatPolyList tmp = { NULL, 0u, 0u };
        ok = bsp3d_clip_rpoly_against_tree(P, tree, n_nodes, tree_D, tree[idx].child_neg, &tmp, depth + 1u);
        for (u32 k = 0u; k < tmp.n && ok; k++) {
            ok = bsp3d_clip_rpoly_against_tree(&tmp.items[k], tree, n_nodes, tree_D,
                                               tree[idx].child_pos, out, depth + 1u);
        }
        bsp_rplist_clear(&tmp);
    } else if (cls == 4u) {
        ok = bsp3d_clip_rpoly_against_tree(&np, tree, n_nodes, tree_D, tree[idx].child_neg, out, depth + 1u) &&
             bsp3d_clip_rpoly_against_tree(&pp, tree, n_nodes, tree_D, tree[idx].child_pos, out, depth + 1u);
        bsp_rpoly_clear(&np);
        bsp_rpoly_clear(&pp);
    }
    return ok;
}

static bool bsp3d_build_and_certify_tree(BrepCtx *ctx, BrepCertReport *rep,
                                         const BspRatPolyList *polys, u64 scale_D,
                                         BrepBsp3DNode **nodes_out, u64 *n_nodes_out) {
    /* 1. Fast convex-solid detection (every face plane has all vertices <= 0!) */
    bool is_convex = true;
    for (u32 i = 0u; i < polys->n && is_convex; i++) {
        const BspRatPoly *pi = &polys->items[i];
        for (u32 j = 0u; j < polys->n && is_convex; j++) {
            if (j == i) continue;
            u32 cls = bsp_split_rpoly_plane(&polys->items[j], pi->a, pi->b, pi->c, &pi->d_rat, NULL, NULL);
            if (cls == 1u || cls == 4u || cls == 3u) is_convex = false;
        }
    }

    BrepBsp3DNode *nodes = NULL;
    u64 n_nodes = 0ULL;

    if (is_convex) {
        /* Deduplicate unique planes and build linear convex half-space chain of length k + 2 */
        BrepBsp3DNode *uniq = (BrepBsp3DNode *)xcalloc(polys->n + 2u, sizeof(BrepBsp3DNode));
        u32 nu = 0u;
        bool conv_ok = true;
        for (u32 i = 0u; i < polys->n && conv_ok; i++) {
            i64 pd = 0;
            if (!bsp_rat_to_scaled_i64(&polys->items[i].d_rat, scale_D, BREP_BSP3D_PLANE_D_BOUND, &pd)) {
                conv_ok = false; break;
            }
            bool dup = false;
            for (u32 k = 0u; k < nu; k++) {
                if (uniq[k].a == polys->items[i].a && uniq[k].b == polys->items[i].b &&
                    uniq[k].c == polys->items[i].c && uniq[k].d == pd) { dup = true; break; }
            }
            if (!dup) {
                uniq[nu++] = (BrepBsp3DNode){
                    polys->items[i].a, polys->items[i].b, polys->items[i].c, pd, 0ULL, 0ULL, 0ULL, 0ULL
                };
            }
        }
        if (!conv_ok || nu < 4u) { free(uniq); return false; }
        for (u32 k = 0u; k < nu; k++) {
            uniq[k].child_neg = (u64)(k + 1u);
            uniq[k].child_pos = (u64)(nu + 1u);
        }
        uniq[nu]      = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 1ULL, 0ULL, 0ULL }; /* IN */
        uniq[nu + 1u] = (BrepBsp3DNode){ 0, 0, 0, 0, 1ULL, 0ULL, 0ULL, 0ULL }; /* OUT */
        nodes = uniq;
        n_nodes = (u64)(nu + 2u);
    } else {
        Bsp3DTreeBuilder tb;
        tb.cap = 1024u;
        tb.nodes = (BrepBsp3DNode *)xcalloc(tb.cap, sizeof(BrepBsp3DNode));
        tb.n = 0u;
        tb.scale_D = scale_D;
        tb.ok = true;
        (void)bsp3d_build_rec(&tb, polys->items, polys->n, 0ULL, 0u);
        if (!tb.ok || tb.n == 0u) { free(tb.nodes); return false; }
        nodes = tb.nodes;
        n_nodes = (u64)tb.n;
    }

    /* Certify WF + prune live on NativeBRepBsp3D! */
    if (bsp3d_live_check_tree_wf(ctx, rep, nodes, n_nodes) != BREP_OK) {
        free(nodes); return false;
    }
    n_nodes = bsp3d_live_prune_inplace(ctx, rep, nodes, n_nodes);
    if (bsp3d_live_check_tree_wf(ctx, rep, nodes, n_nodes) != BREP_OK) {
        free(nodes); return false;
    }

    /* [P1-1] Bounded-solid exterior check (rejects inverted-shell complement BSP trees!):
     *   1. Walk extreme ray (+inf, +inf^2, +inf^3) in `nodes[]`: for every non-degenerate plane
     *      (a, b, c, d), lim_{t->+inf} (a*t + b*t^2 + c*t^3 + d) has strict sign equal to the first
     *      non-zero component of (c, b, a). A bounded solid MUST reach an OUT (0) leaf!
     *   2. Also probe an explicit exterior integer point strictly outside the scaled vertex AABB
     *      via live verified `bsp3d_live_point_in_tree` whenever within +-2^18! */
    {
        u64 cur = 0ULL;
        u64 steps = 0ULL;
        bool ext_ray_ok = false;
        while (cur < n_nodes && steps <= n_nodes) {
            if (nodes[cur].is_leaf != 0ULL) {
                ext_ray_ok = (nodes[cur].solid == 0ULL);
                break;
            }
            i64 sgn_inf = (nodes[cur].c != 0) ? nodes[cur].c
                        : ((nodes[cur].b != 0) ? nodes[cur].b : nodes[cur].a);
            if (sgn_inf == 0) break;
            cur = (sgn_inf > 0) ? nodes[cur].child_pos : nodes[cur].child_neg;
            steps++;
        }
        if (!ext_ray_ok) { free(nodes); return false; }

        i64 min_x = BREP_BSP3D_COORD_BOUND, max_x = -BREP_BSP3D_COORD_BOUND;
        i64 min_y = BREP_BSP3D_COORD_BOUND, max_y = -BREP_BSP3D_COORD_BOUND;
        i64 min_z = BREP_BSP3D_COORD_BOUND, max_z = -BREP_BSP3D_COORD_BOUND;
        bool have_aabb = false;
        for (u32 i = 0u; i < polys->n; i++) {
            for (u32 k = 0u; k < polys->items[i].n; k++) {
                i64 vx = 0, vy = 0, vz = 0;
                if (bsp_rat_to_scaled_i64(&polys->items[i].x[k], scale_D, BREP_BSP3D_COORD_BOUND, &vx) &&
                    bsp_rat_to_scaled_i64(&polys->items[i].y[k], scale_D, BREP_BSP3D_COORD_BOUND, &vy) &&
                    bsp_rat_to_scaled_i64(&polys->items[i].z[k], scale_D, BREP_BSP3D_COORD_BOUND, &vz)) {
                    if (!have_aabb) {
                        min_x = max_x = vx; min_y = max_y = vy; min_z = max_z = vz;
                        have_aabb = true;
                    } else {
                        if (vx < min_x) min_x = vx;
                        if (vx > max_x) max_x = vx;
                        if (vy < min_y) min_y = vy;
                        if (vy > max_y) max_y = vy;
                        if (vz < min_z) min_z = vz;
                        if (vz > max_z) max_z = vz;
                    }
                }
            }
        }
        if (have_aabb) {
            static const i64 offs[4][3] = { {1, 1, 1}, {1, 2, 3}, {3, 1, 2}, {2, 3, 1} };
            bool ext_probe_checked = false;
            bool ext_probe_out = false;
            for (int oi = 0; oi < 4; oi++) {
                i64 ox = offs[oi][0], oy = offs[oi][1], oz = offs[oi][2];
                i64 ex = (max_x <= BREP_BSP3D_COORD_BOUND - ox) ? (max_x + ox)
                       : ((min_x >= -BREP_BSP3D_COORD_BOUND + ox) ? (min_x - ox) : 0);
                i64 ey = (max_y <= BREP_BSP3D_COORD_BOUND - oy) ? (max_y + oy)
                       : ((min_y >= -BREP_BSP3D_COORD_BOUND + oy) ? (min_y - oy) : 0);
                i64 ez = (max_z <= BREP_BSP3D_COORD_BOUND - oz) ? (max_z + oz)
                       : ((min_z >= -BREP_BSP3D_COORD_BOUND + oz) ? (min_z - oz) : 0);
                bool strictly_out = (ex > max_x || ex < min_x || ey > max_y || ey < min_y || ez > max_z || ez < min_z);
                if (!strictly_out) continue;
                ext_probe_checked = true;
                u64 cls = bsp3d_live_point_in_tree(ctx, rep, nodes, n_nodes, ex, ey, ez);
                if (cls == BREP_BSP3D_IN) { free(nodes); return false; }
                if (cls == BREP_BSP3D_OUT) { ext_probe_out = true; break; }
            }
            if (ext_probe_checked && !ext_probe_out) { free(nodes); return false; }
        }
    }

    /* Cross-verify EVERY boundary polygon of the shell has sn == IN (1) and sp == OUT (0) in tree! */
    BspRatPolyList clipped = { NULL, 0u, 0u };
    bool clip_ok = true;
    for (u32 i = 0u; i < polys->n && clip_ok; i++) {
        if (!bsp3d_clip_rpoly_against_tree(&polys->items[i], nodes, n_nodes, scale_D, 0ULL, &clipped, 0u))
            clip_ok = false;
    }
    u64 v_scale = scale_D;
    for (u32 i = 0u; i < clipped.n && clip_ok; i++) {
        for (u32 k = 0u; k < clipped.items[i].n && clip_ok; k++) {
            if (!bsp_lcm_accum_rat(&v_scale, &clipped.items[i].x[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&v_scale, &clipped.items[i].y[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&v_scale, &clipped.items[i].z[k], (u64)BREP_BSP3D_COORD_BOUND))
                clip_ok = false;
        }
    }
    if (!clip_ok || clipped.n == 0u) {
        bsp_rplist_clear(&clipped); free(nodes); return false;
    }

    u64 mult = v_scale / scale_D;
    BrepBsp3DNode *v_tree = (BrepBsp3DNode *)xcalloc(n_nodes, sizeof(BrepBsp3DNode));
    bool agree_ok = true;
    for (u64 i = 0ULL; i < n_nodes && agree_ok; i++) {
        v_tree[i] = nodes[i];
        if (v_tree[i].is_leaf == 0ULL) {
            __int128 sd = (__int128)v_tree[i].d * (__int128)mult;
            if (sd < -BREP_BSP3D_PLANE_D_BOUND || sd > BREP_BSP3D_PLANE_D_BOUND) agree_ok = false;
            else v_tree[i].d = (i64)sd;
        }
    }
    for (u32 i = 0u; i < clipped.n && agree_ok; i++) {
        const BspRatPoly *p = &clipped.items[i];
        BrepBsp3DVert *vs = (BrepBsp3DVert *)xcalloc(p->n, sizeof(BrepBsp3DVert));
        i64 pd = 0;
        if (!bsp_rat_to_scaled_i64(&p->d_rat, v_scale, BREP_BSP3D_PLANE_D_BOUND, &pd)) agree_ok = false;
        for (u32 k = 0u; k < p->n && agree_ok; k++) {
            vs[k].pad = 0ULL;
            if (!bsp_rat_to_scaled_i64(&p->x[k], v_scale, BREP_BSP3D_COORD_BOUND, &vs[k].x) ||
                !bsp_rat_to_scaled_i64(&p->y[k], v_scale, BREP_BSP3D_COORD_BOUND, &vs[k].y) ||
                !bsp_rat_to_scaled_i64(&p->z[k], v_scale, BREP_BSP3D_COORD_BOUND, &vs[k].z)) agree_ok = false;
        }
        BrepBsp3DPoly bp = { p->a, p->b, p->c, pd, 0ULL, (u64)p->n, 0ULL, (u64)p->orig_face };
        u64 sn = 0ULL, sp = 0ULL;
        if (agree_ok) {
            if (bsp3d_live_check_poly_wf(ctx, rep, &bp, vs, (u64)p->n) != BREP_OK ||
                !bsp3d_poly_two_sided_in_tree(ctx, rep, &bp, vs, (u64)p->n, v_tree, n_nodes, &sn, &sp) ||
                sn != 1ULL || sp != 0ULL) {
                agree_ok = false;
            }
        }
        free(vs);
    }
    free(v_tree);
    bsp_rplist_clear(&clipped);
    if (!agree_ok) { free(nodes); return false; }

    *nodes_out = nodes;
    *n_nodes_out = n_nodes;
    return true;
}

static bool bsp3d_build_shell_tree(BrepCtx *ctx, BrepCertReport *rep, const BrepShell *sh,
                                   Bsp3DShellTree *out) {
    memset(out, 0, sizeof(*out));
    u64 lcm = 1ULL;
    if (!bsp3d_extract_shell_polys_and_lcm(sh, 0u, &out->polys, &lcm)) {
        bsp3d_shell_tree_clear(out);
        return false;
    }
    if (!bsp3d_build_and_certify_tree(ctx, rep, &out->polys, lcm, &out->nodes, &out->n_nodes)) {
        bsp3d_shell_tree_clear(out);
        return false;
    }
    out->scale_D = lcm;
    return true;
}

/* Query exact point-in-solid via verified NativeBRepBsp3D point_in_tree when point fits 2^18!
 * Returns: 1 (IN), 0 (OUT), -1 (ON_BOUNDARY or overflow -> caller falls back cleanly). */
static i32 bsp3d_query_point_in_shell_tree(BrepCtx *ctx, BrepCertReport *rep,
                                           const Bsp3DShellTree *st, const BrepVec3Nf *pt) {
    if (!st || !st->nodes || st->n_nodes == 0ULL || !pt ||
        pt->x.deg != 1u || pt->y.deg != 1u || pt->z.deg != 1u) return -1;
    u64 q_scale = st->scale_D;
    if (!bsp_lcm_accum_rat(&q_scale, &pt->x.c[0], (u64)BREP_BSP3D_COORD_BOUND) ||
        !bsp_lcm_accum_rat(&q_scale, &pt->y.c[0], (u64)BREP_BSP3D_COORD_BOUND) ||
        !bsp_lcm_accum_rat(&q_scale, &pt->z.c[0], (u64)BREP_BSP3D_COORD_BOUND)) return -1;
    i64 px = 0, py = 0, pz = 0;
    if (!bsp_rat_to_scaled_i64(&pt->x.c[0], q_scale, BREP_BSP3D_COORD_BOUND, &px) ||
        !bsp_rat_to_scaled_i64(&pt->y.c[0], q_scale, BREP_BSP3D_COORD_BOUND, &py) ||
        !bsp_rat_to_scaled_i64(&pt->z.c[0], q_scale, BREP_BSP3D_COORD_BOUND, &pz)) return -1;

    u64 mult = q_scale / st->scale_D;
    const BrepBsp3DNode *use_tree = st->nodes;
    BrepBsp3DNode *scaled = NULL;
    if (mult > 1ULL) {
        scaled = (BrepBsp3DNode *)xcalloc(st->n_nodes, sizeof(BrepBsp3DNode));
        for (u64 i = 0ULL; i < st->n_nodes; i++) {
            scaled[i] = st->nodes[i];
            if (scaled[i].is_leaf == 0ULL) {
                __int128 sd = (__int128)scaled[i].d * (__int128)mult;
                if (sd < -BREP_BSP3D_PLANE_D_BOUND || sd > BREP_BSP3D_PLANE_D_BOUND) {
                    free(scaled);
                    return -1;
                }
                scaled[i].d = (i64)sd;
            }
        }
        use_tree = scaled;
    }
    u64 cls = bsp3d_live_point_in_tree(ctx, rep, use_tree, st->n_nodes, px, py, pz);
    free(scaled);
    if (cls == BREP_BSP3D_IN)  return 1;
    if (cls == BREP_BSP3D_OUT) return 0;
    return -1;
}

/* ============================================================================
 * 4. Live Pure-Planar CSG Fast-Path Entrypoint (called from brep_boolean_exec)
 * ============================================================================ */

/* Map 3D rational point P on plane s back to exact (u, v) in Q^2 via exact 2x2 Cramer solve. */
static bool bsp_plane_inverse_rat(const BrepNumField *nf, const BrepSurf *s,
                                  const BrepBigRat *px, const BrepBigRat *py, const BrepBigRat *pz,
                                  BrepBigRat *u_out, BrepBigRat *v_out) {
    BrepVec3Nf Q, dp; v3_init(&Q, 1u); v3_init(&dp, 1u);
    br_copy(&Q.x.c[0], px); br_copy(&Q.y.c[0], py); br_copy(&Q.z.c[0], pz);
    v3_sub(&dp, nf, &Q, &s->origin);
    BrepNfElem u11, u12, u22, b1, b2, det, t1, t2, un, vn;
    nfe_init(&u11, 1u); nfe_init(&u12, 1u); nfe_init(&u22, 1u);
    nfe_init(&b1, 1u);  nfe_init(&b2, 1u);  nfe_init(&det, 1u);
    nfe_init(&t1, 1u);  nfe_init(&t2, 1u);  nfe_init(&un, 1u); nfe_init(&vn, 1u);
    v3_dot(&u11, nf, &s->e1, &s->e1); v3_dot(&u12, nf, &s->e1, &s->e2); v3_dot(&u22, nf, &s->e2, &s->e2);
    v3_dot(&b1, nf, &dp, &s->e1);     v3_dot(&b2, nf, &dp, &s->e2);
    nfe_mul(&t1, nf, &u11, &u22); nfe_mul(&t2, nf, &u12, &u12); nfe_sub(&det, nf, &t1, &t2);
    bool ok = !nfe_is_zero(&det);
    if (ok) {
        nfe_mul(&t1, nf, &b1, &u22); nfe_mul(&t2, nf, &b2, &u12);
        nfe_sub(&un, nf, &t1, &t2);  nfe_div(&un, nf, &un, &det);
        nfe_mul(&t1, nf, &u11, &b2); nfe_mul(&t2, nf, &u12, &b1);
        nfe_sub(&vn, nf, &t1, &t2);  nfe_div(&vn, nf, &vn, &det);
        br_copy(u_out, &un.c[0]);
        br_copy(v_out, &vn.c[0]);
    }
    nfe_clear(&u11); nfe_clear(&u12); nfe_clear(&u22);
    nfe_clear(&b1);  nfe_clear(&b2);  nfe_clear(&det);
    nfe_clear(&t1);  nfe_clear(&t2);  nfe_clear(&un); nfe_clear(&vn);
    v3_clear(&Q); v3_clear(&dp);
    return ok;
}

/* Cross-verify disjoint planar shells on NativeBRepBsp3D (keeps WIT_DISJOINT_BVH_CERT fast path!). */
static void bsp3d_cross_verify_disjoint_planar(BrepCtx *ctx, const BrepShell *shA, const BrepShell *shB,
                                               u64 op_flags) {
    if (shA->nf.deg != 1u || shB->nf.deg != 1u ||
        shA->n_faces > 32u || shB->n_faces > 32u ||
        op_flags < 1ULL || op_flags > 3ULL) return;
    u64 lcm = 1ULL;
    BspRatPolyList pA = { NULL, 0u, 0u }, pB = { NULL, 0u, 0u };
    if (!bsp3d_extract_shell_polys_and_lcm(shA, 0u, &pA, &lcm) ||
        !bsp3d_extract_shell_polys_and_lcm(shB, 1u, &pB, &lcm)) {
        bsp_rplist_clear(&pA); bsp_rplist_clear(&pB);
        return;
    }
    BrepBsp3DNode *tA = NULL, *tB = NULL;
    u64 nA = 0ULL, nB = 0ULL;
    if (bsp3d_build_and_certify_tree(ctx, NULL, &pA, lcm, &tA, &nA) &&
        bsp3d_build_and_certify_tree(ctx, NULL, &pB, lcm, &tB, &nB)) {
        u64 bsp_op = op_flags - 1ULL;
        BrepBsp3DNode *m_nodes = (BrepBsp3DNode *)xcalloc(nA + nB + 2ULL, sizeof(BrepBsp3DNode));
        BrepBsp3DBuf mbuf = { m_nodes, nA + nB + 2ULL, 0ULL, 0ULL };
        if (bsp3d_live_boolean_merge(ctx, NULL, tA, nA, tB, nB, bsp_op, &mbuf) == BREP_OK &&
            bsp3d_live_check_tree_wf(ctx, NULL, mbuf.nodes, mbuf.count) == BREP_OK) {
            __atomic_fetch_add(&g_live_bsp3d_fastpath_hits, 1ULL, __ATOMIC_RELAXED);
        }
        free(m_nodes);
    }
    free(tA); free(tB);
    bsp_rplist_clear(&pA); bsp_rplist_clear(&pB);
}

/* Full Live Pure-Planar CSG Fast-Path through verified total NativeBRepBsp3D!
 * Returns true iff the Boolean was executed & assembled completely through NativeBRepBsp3D.
 * On any ineligible input (curved surface, deg > 1, overflow > 2^18, capacity), returns false
 * leaving out_shell & wit_out clean so brep_boolean_exec falls back seamlessly. */
static bool brep_boolean_try_bsp3d_fastpath(BrepCtx *ctx, BrepShell *out_shell,
                                            BrepBoolWitness *wit_out,
                                            const BrepShell *shA, const BrepShell *shB,
                                            u64 op_flags) {
    if (!shA || !shB || !out_shell || op_flags < 1ULL || op_flags > 3ULL) return false;
    if (shA->nf.deg != 1u || shB->nf.deg != 1u) return false;

    u64 bsp_op = op_flags - 1ULL; /* 0=UNION, 1=INTER, 2=DIFF */
    u64 lcm = 1ULL;
    BspRatPolyList pA = { NULL, 0u, 0u }, pB = { NULL, 0u, 0u };
    if (!bsp3d_extract_shell_polys_and_lcm(shA, 0u, &pA, &lcm) ||
        !bsp3d_extract_shell_polys_and_lcm(shB, 1u, &pB, &lcm)) {
        bsp_rplist_clear(&pA); bsp_rplist_clear(&pB);
        return false;
    }

    /* 1. Build & certify both integer BSP trees live via NativeBRepBsp3D */
    BrepBsp3DNode *tA = NULL, *tB = NULL;
    u64 nA = 0ULL, nB = 0ULL;
    if (!bsp3d_build_and_certify_tree(ctx, NULL, &pA, lcm, &tA, &nA) ||
        !bsp3d_build_and_certify_tree(ctx, NULL, &pB, lcm, &tB, &nB)) {
        free(tA); free(tB);
        bsp_rplist_clear(&pA); bsp_rplist_clear(&pB);
        return false;
    }

    /* 2. Execute verified total linear-space Boolean merge + prune live on NativeBRepBsp3D! */
    BrepBsp3DNode *tC_nodes = (BrepBsp3DNode *)xcalloc(nA + nB + 2ULL, sizeof(BrepBsp3DNode));
    BrepBsp3DBuf tC_buf = { tC_nodes, nA + nB + 2ULL, 0ULL, 0ULL };
    if (bsp3d_live_boolean_merge(ctx, NULL, tA, nA, tB, nB, bsp_op, &tC_buf) != BREP_OK ||
        bsp3d_live_check_tree_wf(ctx, NULL, tC_buf.nodes, tC_buf.count) != BREP_OK) {
        free(tC_nodes); free(tA); free(tB);
        bsp_rplist_clear(&pA); bsp_rplist_clear(&pB);
        return false;
    }
    tC_buf.count = bsp3d_live_prune_inplace(ctx, NULL, tC_buf.nodes, tC_buf.count);
    free(tC_nodes);

    /* 3. Clip candidate faces of A against tree B and B against tree A in exact Q^3 */
    BspRatPolyList cA = { NULL, 0u, 0u }, cB = { NULL, 0u, 0u };
    bool clip_ok = true;
    for (u32 i = 0u; i < pA.n && clip_ok; i++) {
        if (!bsp3d_clip_rpoly_against_tree(&pA.items[i], tB, nB, lcm, 0ULL, &cA, 0u)) clip_ok = false;
    }
    for (u32 i = 0u; i < pB.n && clip_ok; i++) {
        if (!bsp3d_clip_rpoly_against_tree(&pB.items[i], tA, nA, lcm, 0ULL, &cB, 0u)) clip_ok = false;
    }
    bsp_rplist_clear(&pA);
    bsp_rplist_clear(&pB);

    /* Clear unified denominator D_clip across all clipped vertices and rescale trees */
    u64 D_clip = lcm;
    for (u32 i = 0u; i < cA.n && clip_ok; i++) {
        for (u32 k = 0u; k < cA.items[i].n && clip_ok; k++) {
            if (!bsp_lcm_accum_rat(&D_clip, &cA.items[i].x[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&D_clip, &cA.items[i].y[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&D_clip, &cA.items[i].z[k], (u64)BREP_BSP3D_COORD_BOUND)) clip_ok = false;
        }
    }
    for (u32 i = 0u; i < cB.n && clip_ok; i++) {
        for (u32 k = 0u; k < cB.items[i].n && clip_ok; k++) {
            if (!bsp_lcm_accum_rat(&D_clip, &cB.items[i].x[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&D_clip, &cB.items[i].y[k], (u64)BREP_BSP3D_COORD_BOUND) ||
                !bsp_lcm_accum_rat(&D_clip, &cB.items[i].z[k], (u64)BREP_BSP3D_COORD_BOUND)) clip_ok = false;
        }
    }
    if (!clip_ok || cA.n == 0u || cB.n == 0u) {
        free(tA); free(tB); bsp_rplist_clear(&cA); bsp_rplist_clear(&cB);
        return false;
    }

    u64 mult = D_clip / lcm;
    for (u64 i = 0ULL; i < nA && clip_ok; i++) {
        if (tA[i].is_leaf == 0ULL) {
            __int128 sd = (__int128)tA[i].d * (__int128)mult;
            if (sd < -BREP_BSP3D_PLANE_D_BOUND || sd > BREP_BSP3D_PLANE_D_BOUND) clip_ok = false;
            else tA[i].d = (i64)sd;
        }
    }
    for (u64 i = 0ULL; i < nB && clip_ok; i++) {
        if (tB[i].is_leaf == 0ULL) {
            __int128 sd = (__int128)tB[i].d * (__int128)mult;
            if (sd < -BREP_BSP3D_PLANE_D_BOUND || sd > BREP_BSP3D_PLANE_D_BOUND) clip_ok = false;
            else tB[i].d = (i64)sd;
        }
    }
    if (!clip_ok ||
        bsp3d_live_check_tree_wf(ctx, NULL, tA, nA) != BREP_OK ||
        bsp3d_live_check_tree_wf(ctx, NULL, tB, nB) != BREP_OK) {
        free(tA); free(tB); bsp_rplist_clear(&cA); bsp_rplist_clear(&cB);
        return false;
    }

    /* 4. Pack exact integer polygons & filter ALL faces live via verified NativeBRepBsp3D! */
    u64 tot_vA = 0ULL, tot_vB = 0ULL;
    for (u32 i = 0u; i < cA.n; i++) tot_vA += cA.items[i].n;
    for (u32 i = 0u; i < cB.n; i++) tot_vB += cB.items[i].n;

    BrepBsp3DPoly *bpA = (BrepBsp3DPoly *)xcalloc(cA.n, sizeof(BrepBsp3DPoly));
    BrepBsp3DVert *bvA = (BrepBsp3DVert *)xcalloc(tot_vA ? tot_vA : 1ULL, sizeof(BrepBsp3DVert));
    BrepBsp3DPoly *bpB = (BrepBsp3DPoly *)xcalloc(cB.n, sizeof(BrepBsp3DPoly));
    BrepBsp3DVert *bvB = (BrepBsp3DVert *)xcalloc(tot_vB ? tot_vB : 1ULL, sizeof(BrepBsp3DVert));
    BrepBsp3DPoly *keptA = (BrepBsp3DPoly *)xcalloc(cA.n, sizeof(BrepBsp3DPoly));
    BrepBsp3DPoly *keptB = (BrepBsp3DPoly *)xcalloc(cB.n, sizeof(BrepBsp3DPoly));
    u8 *is_keptA = (u8 *)xcalloc(cA.n, 1u);
    u8 *is_keptB = (u8 *)xcalloc(cB.n, 1u);
    u64 *snA = (u64 *)xcalloc(cA.n, sizeof(u64));
    u64 *spA = (u64 *)xcalloc(cA.n, sizeof(u64));
    u64 *snB = (u64 *)xcalloc(cB.n, sizeof(u64));
    u64 *spB = (u64 *)xcalloc(cB.n, sizeof(u64));

    bool pack_ok = true;
    u64 voff = 0ULL;
    for (u32 i = 0u; i < cA.n && pack_ok; i++) {
        i64 pd = 0;
        if (!bsp_rat_to_scaled_i64(&cA.items[i].d_rat, D_clip, BREP_BSP3D_PLANE_D_BOUND, &pd)) pack_ok = false;
        bpA[i] = (BrepBsp3DPoly){ cA.items[i].a, cA.items[i].b, cA.items[i].c, pd,
                                  voff, (u64)cA.items[i].n, 0ULL, (u64)i };
        for (u32 k = 0u; k < cA.items[i].n && pack_ok; k++) {
            bvA[voff].pad = 0ULL;
            if (!bsp_rat_to_scaled_i64(&cA.items[i].x[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvA[voff].x) ||
                !bsp_rat_to_scaled_i64(&cA.items[i].y[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvA[voff].y) ||
                !bsp_rat_to_scaled_i64(&cA.items[i].z[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvA[voff].z))
                pack_ok = false;
            voff++;
        }
        if (pack_ok && bsp3d_live_check_poly_wf(ctx, NULL, &bpA[i], bvA, tot_vA) != BREP_OK) pack_ok = false;
        if (pack_ok && !bsp3d_poly_two_sided_in_tree(ctx, NULL, &bpA[i], bvA, tot_vA, tB, nB, &snA[i], &spA[i]))
            pack_ok = false;
    }
    voff = 0ULL;
    for (u32 i = 0u; i < cB.n && pack_ok; i++) {
        i64 pd = 0;
        if (!bsp_rat_to_scaled_i64(&cB.items[i].d_rat, D_clip, BREP_BSP3D_PLANE_D_BOUND, &pd)) pack_ok = false;
        bpB[i] = (BrepBsp3DPoly){ cB.items[i].a, cB.items[i].b, cB.items[i].c, pd,
                                  voff, (u64)cB.items[i].n, 1ULL, (u64)i };
        for (u32 k = 0u; k < cB.items[i].n && pack_ok; k++) {
            bvB[voff].pad = 0ULL;
            if (!bsp_rat_to_scaled_i64(&cB.items[i].x[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvB[voff].x) ||
                !bsp_rat_to_scaled_i64(&cB.items[i].y[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvB[voff].y) ||
                !bsp_rat_to_scaled_i64(&cB.items[i].z[k], D_clip, BREP_BSP3D_COORD_BOUND, &bvB[voff].z))
                pack_ok = false;
            voff++;
        }
        if (pack_ok && bsp3d_live_check_poly_wf(ctx, NULL, &bpB[i], bvB, tot_vB) != BREP_OK) pack_ok = false;
        if (pack_ok && !bsp3d_poly_two_sided_in_tree(ctx, NULL, &bpB[i], bvB, tot_vB, tA, nA, &snB[i], &spB[i]))
            pack_ok = false;
    }

    BrepBsp3DPolySet setA = { bpA, (u64)cA.n, bvA, tot_vA };
    BrepBsp3DPolySet setB = { bpB, (u64)cB.n, bvB, tot_vB };
    BrepBsp3DPolyBuf bufA = { keptA, (u64)cA.n, 0ULL, 0ULL };
    BrepBsp3DPolyBuf bufB = { keptB, (u64)cB.n, 0ULL, 0ULL };

    if (pack_ok) {
        if (bsp3d_live_filter_faces(ctx, NULL, &setA, tB, nB, bsp_op, &bufA) != BREP_OK ||
            bsp3d_live_filter_faces(ctx, NULL, &setB, tA, nA, bsp_op, &bufB) != BREP_OK ||
            bufA.splits != 0ULL || bufB.splits != 0ULL) {
            pack_ok = false;
        }
    }
    if (pack_ok) {
        for (u64 k = 0ULL; k < bufA.count; k++) is_keptA[keptA[k].face_id] = 1u;
        for (u64 k = 0ULL; k < bufB.count; k++) is_keptB[keptB[k].face_id] = 1u;
    }

    free(bpA); free(bvA); free(bpB); free(bvB); free(keptA); free(keptB);
    free(tA); free(tB);

    if (!pack_ok) {
        free(is_keptA); free(is_keptB); free(snA); free(spA); free(snB); free(spB);
        bsp_rplist_clear(&cA); bsp_rplist_clear(&cB);
        return false;
    }

    /* 5. Assemble surviving faces + complete BrepBoolWitness into out_shell! */
    if (wit_out) wit_out->kind = WIT_FULL_DUAL_PARTITION;
    const BrepShell *shs[2] = { shA, shB };
    const BspRatPolyList *cls_l[2] = { &cA, &cB };
    const u8 *kept_arr[2] = { is_keptA, is_keptB };
    const u64 *sn_arr[2] = { snA, snB };
    const u64 *sp_arr[2] = { spA, spB };

    bool asm_ok = true;
    for (u32 side = 0u; side < 2u && asm_ok; side++) {
        const BrepShell *src_sh = shs[side];
        const BspRatPolyList *L = cls_l[side];
        u32 *surf_map = (u32 *)xcalloc(src_sh->n_surfs ? src_sh->n_surfs : 1u, sizeof(u32));
        for (u32 s = 0u; s < src_sh->n_surfs; s++) surf_map[s] = UINT32_MAX;

        for (u32 i = 0u; i < L->n && asm_ok; i++) {
            const BspRatPoly *p = &L->items[i];
            const BrepFace *orig_f = &src_sh->faces[p->orig_face];
            const BrepSurf *orig_s = &src_sh->surfs[orig_f->surf_id];

            u32 nv = p->n;
            BrepBigRat *us = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
            BrepBigRat *vs = (BrepBigRat *)xcalloc(nv, sizeof(BrepBigRat));
            for (u32 k = 0u; k < nv; k++) { br_init(&us[k]); br_init(&vs[k]); }
            for (u32 k = 0u; k < nv && asm_ok; k++) {
                if (!bsp_plane_inverse_rat(&src_sh->nf, orig_s, &p->x[k], &p->y[k], &p->z[k], &us[k], &vs[k]))
                    asm_ok = false;
            }
            if (!asm_ok) {
                for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
                free(us); free(vs);
                break;
            }
            /* Ensure strict CCW UV orientation (matching BrepFace convention!) */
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

            /* Exact rational interior witness = centroid of convex polygon (always strictly inside!) */
            BrepBigRat wu, wv, rnv; br_init(&wu); br_init(&wv); br_init(&rnv);
            br_set_i64(&wu, 0, 1); br_set_i64(&wv, 0, 1); br_set_i64(&rnv, (i64)nv, 1);
            for (u32 k = 0u; k < nv; k++) { br_add(&wu, &wu, &us[k]); br_add(&wv, &wv, &vs[k]); }
            br_div(&wu, &wu, &rnv); br_div(&wv, &wv, &rnv);
            BrepVec3Nf P0; v3_init(&P0, 1u);
            surf_eval_rat(&P0, &src_sh->nf, orig_s, &wu, &wv);

            bool keep = (kept_arr[side][i] != 0u);
            bool flip = (keep && op_flags == BREP_OP_DIFFERENCE && side == 1u);
            i32 out_orient = flip ? -orig_f->orient : orig_f->orient;

            u32 out_fid = UINT32_MAX;
            if (keep) {
                u32 dsid = surf_map[orig_f->surf_id];
                if (dsid == UINT32_MAX) {
                    BrepSurf *ds = NULL;
                    dsid = shell_add_surf(out_shell, &ds);
                    surf_copy(ds, orig_s);
                    surf_map[orig_f->surf_id] = dsid;
                }
                BrepFace *df = NULL;
                out_fid = shell_add_face(out_shell, &df);
                df->surf_id = dsid;
                df->orient = out_orient;
                df->origin_shell = side;
                df->origin_face = p->orig_face;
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
            }

            if (wit_out) {
                if (wit_out->n_subfaces == wit_out->cap_subfaces) {
                    u32 nc = (wit_out->cap_subfaces == 0u) ? 32u : (wit_out->cap_subfaces * 2u);
                    wit_out->subfaces = (BrepSubFaceWit *)xrealloc(
                        wit_out->subfaces, (size_t)nc * sizeof(BrepSubFaceWit));
                    wit_out->cap_subfaces = nc;
                }
                BrepSubFaceWit *sw = &wit_out->subfaces[wit_out->n_subfaces++];
                memset(sw, 0, sizeof(*sw));
                sw->origin_shell = side;
                sw->origin_face = p->orig_face;
                sw->sub_idx = i;
                sw->kept = keep;
                sw->out_orient = out_orient;
                sw->out_face_id = out_fid;
                sw->pre_out_face_id = out_fid;
                br_init(&sw->wit_u); br_copy(&sw->wit_u, &wu);
                br_init(&sw->wit_v); br_copy(&sw->wit_v, &wv);
                v3_init(&sw->wit_pt3, 1u); v3_copy(&sw->wit_pt3, &P0);
                u64 sn = sn_arr[side][i], sp = sp_arr[side][i];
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
                    ra_set_rat(&de->u0, &out_shell->nf, &us[k]);
                    ra_set_rat(&de->v0, &out_shell->nf, &vs[k]);
                    ra_set_rat(&de->u1, &out_shell->nf, &us[nk]);
                    ra_set_rat(&de->v1, &out_shell->nf, &vs[nk]);
                }
            }

            v3_clear(&P0); br_clear(&wu); br_clear(&wv); br_clear(&rnv);
            for (u32 k = 0u; k < nv; k++) { br_clear(&us[k]); br_clear(&vs[k]); }
            free(us); free(vs);
        }
        free(surf_map);
    }

    free(is_keptA); free(is_keptB); free(snA); free(spA); free(snB); free(spB);
    bsp_rplist_clear(&cA); bsp_rplist_clear(&cB);

    if (!asm_ok) {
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

    __atomic_fetch_add(&g_live_bsp3d_fastpath_hits, 1ULL, __ATOMIC_RELAXED);
    return true;
}

#endif /* BREP_BSP3D_FASTPATH_INC */
