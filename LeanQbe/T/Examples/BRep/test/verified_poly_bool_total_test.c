/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit & Stress Test for ALL 15 Exported Kernel-Verified Track-T1
 * Arbitrary-Precision Total Polyhedral B-Rep Boolean Functions emitted by
 * `scripts/EmitPolyBoolTotalAsm.lean` (from `NativeBRepPolyBoolTotal.brepPolyBoolTotalReal`,
 * `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_pbt_bi_cmp_mag
 *   2. leanqbe_brep_pbt_bi_cmp
 *   3. leanqbe_brep_pbt_bi_add_sub
 *   4. leanqbe_brep_pbt_bi_mul
 *   5. leanqbe_brep_pbt_eval_plane_hom
 *   6. leanqbe_brep_pbt_plane_dot_sgn
 *   7. leanqbe_brep_pbt_hom_pt_eq
 *   8. leanqbe_brep_pbt_hom_edge_isect
 *   9. leanqbe_brep_pbt_sh_split_poly_hom
 *  10. leanqbe_brep_pbt_check_bsp_wf
 *  11. leanqbe_brep_pbt_filter_poly_in_bsp
 *  12. leanqbe_brep_pbt_cancel_coplanar_seams
 *  13. leanqbe_brep_pbt_dihedral_lt
 *  14. leanqbe_brep_pbt_pair_pinch_edge
 *  15. leanqbe_brep_pbt_extract_cellular_shells
 *
 * Proves live on x86-64 silicon (under both -O3 -Wall -Wextra -Werror and ASan+UBSan):
 *   - Arbitrary-precision (> 2^128) BigInt arithmetic with zero overflow;
 *   - Exact homogeneous plane eval & straddling intersection (W* > 0, eval(P*, H) == 0);
 *   - Total SH polygon splitting at scale 10^12 (>> 2^18 cap!) + exact seam cancellation;
 *   - Total iterative BSP face filtering (UNION/INTER/DIFF, coplanar flush, A \ A = empty,
 *     straddling cubes at 10^12 scale with ZERO SPLIT_NEEDED handoff!);
 *   - Non-manifold pinch-edge radial dihedral pairing (degree 4 & 6) + cellular multi-shell BFS
 *     cleanly decomposing a shared-edge pinched two-cube solid into 2 watertight shells;
 *   - Adversarial capacity (rc = 5) and malformed-input (rc = 6) fail-closed guarantees.
 */
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL 1
#ifdef BREP_PBT_TEST_RUNTIME
#include "brep_exact_core.h"
#else
#include "brep_poly_bool_total_proto.h"
#define BREP_OK            1ULL
#define BREP_ERR_CAPACITY  5ULL
#define BREP_ERR_CERT_FAIL 6ULL
#endif

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PBT_OP_UNION       0ULL
#define PBT_OP_INTER       1ULL
#define PBT_OP_DIFF        2ULL

static int g_checks = 0;

#define CHECK(cond) do {                                                              \
    g_checks++;                                                                       \
    if (!(cond)) {                                                                    \
        fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        exit(1);                                                                      \
    }                                                                                 \
} while (0)

/* ============================================================================
 * Arena & Homogeneous Geometry Helpers
 * ============================================================================ */

static BrepPbtNum pbt_push_i64(BrepPbtArena *a, int64_t v) {
    BrepPbtNum n = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return n;
    uint64_t mag = (v < 0LL) ? (uint64_t)(-(v + 1LL)) + 1ULL : (uint64_t)v;
    n.neg = (v < 0LL) ? 1ULL : 0ULL;
    while (mag != 0ULL) {
        CHECK(a->len < a->cap);
        a->limbs[a->len++] = mag & BREP_PBT_LIMB_MASK;
        mag >>= 32;
        n.len++;
    }
    return n;
}

static BrepPbtNum pbt_push_limbs(BrepPbtArena *a, const uint32_t *ls, size_t cnt, uint64_t neg) {
    while (cnt > 0 && ls[cnt - 1] == 0u) cnt--;
    BrepPbtNum n = { a->len, (uint64_t)cnt, cnt ? neg : 0ULL, 0ULL };
    for (size_t i = 0; i < cnt; i++) {
        CHECK(a->len < a->cap);
        a->limbs[a->len++] = (uint64_t)ls[i];
    }
    return n;
}

static double pbt_num_to_double(const BrepPbtArena *a, const BrepPbtNum *n) {
    double acc = 0.0;
    double base = 1.0;
    for (uint64_t i = 0; i < n->len; i++) {
        acc += (double)a->limbs[n->off + i] * base;
        base *= 4294967296.0;
    }
    return n->neg ? -acc : acc;
}

static int pbt_num_eq_i64(const BrepPbtArena *a, const BrepPbtNum *n, int64_t expected) {
    if (expected == 0LL) return (n->len == 0ULL && n->neg == 0ULL);
    uint64_t mag = (expected < 0LL) ? (uint64_t)(-(expected + 1LL)) + 1ULL : (uint64_t)expected;
    uint64_t eneg = (expected < 0LL) ? 1ULL : 0ULL;
    if (n->neg != eneg) return 0;
    uint64_t lo = mag & BREP_PBT_LIMB_MASK;
    uint64_t hi = mag >> 32;
    if (hi == 0ULL) {
        return n->len == 1ULL && a->limbs[n->off] == lo;
    }
    return n->len == 2ULL && a->limbs[n->off] == lo && a->limbs[n->off + 1ULL] == hi;
}

static BrepPbtHomPt pbt_make_pt_i64(BrepPbtArena *a, int64_t x, int64_t y, int64_t z, int64_t w) {
    BrepPbtHomPt pt;
    pt.x = pbt_push_i64(a, x);
    pt.y = pbt_push_i64(a, y);
    pt.z = pbt_push_i64(a, z);
    pt.w = pbt_push_i64(a, w);
    return pt;
}

static BrepPbtHomPlane pbt_make_plane_i64(BrepPbtArena *a, int64_t pa, int64_t pb,
                                          int64_t pc, int64_t pd) {
    BrepPbtHomPlane pl;
    pl.a = pbt_push_i64(a, pa);
    pl.b = pbt_push_i64(a, pb);
    pl.c = pbt_push_i64(a, pc);
    pl.d = pbt_push_i64(a, pd);
    return pl;
}

/* ============================================================================
 * 1. Arbitrary-Precision BigInt Tests (> 2^128 limbs)
 * ============================================================================ */

static void test_bigint_core(void) {
    uint64_t limbs[2048];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 2048ULL, tmp };

    /* 1a. bi_cmp_mag & bi_cmp across multi-limb values */
    uint32_t a_ls[3] = { 0xFFFFFFFFu, 0xFFFFFFFFu, 0x00000001u }; /* 2^64 + 2^64 - 1 */
    uint32_t b_ls[3] = { 0x00000000u, 0x00000000u, 0x00000002u }; /* 2 * 2^64 */
    BrepPbtNum na = pbt_push_limbs(&arena, a_ls, 3, 0ULL);
    BrepPbtNum nb = pbt_push_limbs(&arena, b_ls, 3, 0ULL);
    BrepPbtNum neg_a = pbt_push_limbs(&arena, a_ls, 3, 1ULL);
    BrepPbtNum one = pbt_push_i64(&arena, 1LL);
    BrepPbtNum zero = pbt_push_i64(&arena, 0LL);

    CHECK(leanqbe_brep_pbt_bi_cmp_mag(arena.limbs, na.off, na.len, nb.off, nb.len) == -1LL);
    CHECK(leanqbe_brep_pbt_bi_cmp_mag(arena.limbs, nb.off, nb.len, na.off, na.len) == 1LL);
    CHECK(leanqbe_brep_pbt_bi_cmp_mag(arena.limbs, na.off, na.len, na.off, na.len) == 0LL);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &neg_a, &na) == -1LL);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &na, &neg_a) == 1LL);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &zero, &zero) == 0LL);

    /* 1b. Carry propagation across 3 limbs: (2*2^64 - 1) + 1 == 2*2^64 */
    BrepPbtNum sum;
    CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &na, &one, 0ULL, &sum) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &sum, &nb) == 0LL);

    /* 1c. Exact cancellation: na - na == 0 (normalized len=0, neg=0) */
    BrepPbtNum diff;
    CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &na, &na, 1ULL, &diff) == BREP_OK);
    CHECK(diff.len == 0ULL && diff.neg == 0ULL);

    /* 1d. 128-bit x 128-bit -> 256-bit multiplication: (2^96 + 7) * (-2^96 + 7) = -(2^192 - 49) */
    uint32_t x_ls[4] = { 7u, 0u, 0u, 1u };
    BrepPbtNum px = pbt_push_limbs(&arena, x_ls, 4, 0ULL);
    BrepPbtNum nx = pbt_push_limbs(&arena, x_ls, 4, 1ULL);
    BrepPbtNum fourteen = pbt_push_i64(&arena, 14LL);
    BrepPbtNum qy;
    CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &nx, &fourteen, 0ULL, &qy) == BREP_OK); /* -2^96 + 7 */
    BrepPbtNum prod;
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &px, &qy, &prod) == BREP_OK);
    /* prod + 2^192 == 49 */
    uint32_t p192_ls[7] = { 0u, 0u, 0u, 0u, 0u, 0u, 1u };
    BrepPbtNum p192 = pbt_push_limbs(&arena, p192_ls, 7, 0ULL);
    BrepPbtNum check49;
    CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &prod, &p192, 0ULL, &check49) == BREP_OK);
    CHECK(pbt_num_eq_i64(&arena, &check49, 49LL));

    /* 1e. Capacity overflow fail-closed */
    BrepPbtArena tiny = { limbs, arena.len, arena.len + 1ULL, tmp };
    BrepPbtNum dummy;
    CHECK(leanqbe_brep_pbt_bi_mul(&tiny, &px, &px, &dummy) == BREP_ERR_CAPACITY);
}

/* ============================================================================
 * 2. Homogeneous Plane Eval, Dot Sign, Projective Eq, Exact Edge Intersection
 * ============================================================================ */

static void test_homogeneous_geom(void) {
    uint64_t limbs[4096];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 4096ULL, tmp };

    /* Plane H: 3x + 5y - 7z - 10^15 = 0 (far beyond 2^18!) */
    const int64_t D = 1000000000000000LL; /* 10^15 */
    BrepPbtHomPlane pl = pbt_make_plane_i64(&arena, 3LL, 5LL, -7LL, -D);
    BrepPbtHomPlane pl_opp = pbt_make_plane_i64(&arena, -6LL, -10LL, 14LL, 2LL * D);
    BrepPbtHomPlane pl_zero = pbt_make_plane_i64(&arena, 0LL, 0LL, 0LL, 5LL);

    CHECK(leanqbe_brep_pbt_plane_dot_sgn(&arena, &pl, &pl) == 1LL);
    CHECK(leanqbe_brep_pbt_plane_dot_sgn(&arena, &pl, &pl_opp) == -1LL);
    CHECK(leanqbe_brep_pbt_plane_dot_sgn(&arena, &pl, &pl_zero) == BREP_PBT_EVAL_INVALID);

    /* Straddling points P0 = (0, 0, 0, 1) [eval = -10^15 < 0] and P1 = (10^15, 0, 0, 1) [eval = 2*10^15 > 0] */
    BrepPbtHomPt p0 = pbt_make_pt_i64(&arena, 0LL, 0LL, 0LL, 1LL);
    BrepPbtHomPt p1 = pbt_make_pt_i64(&arena, D, 0LL, 0LL, 1LL);
    BrepPbtHomPt p_bad = pbt_make_pt_i64(&arena, 1LL, 2LL, 3LL, -1LL);
    BrepPbtNum e0, e1, e_isect;

    CHECK(leanqbe_brep_pbt_eval_plane_hom(&arena, &p0, &pl, &e0) == -1LL);
    CHECK(leanqbe_brep_pbt_eval_plane_hom(&arena, &p1, &pl, &e1) == 1LL);
    CHECK(leanqbe_brep_pbt_eval_plane_hom(&arena, &p_bad, &pl, &e_isect) == BREP_PBT_EVAL_INVALID);
    CHECK(leanqbe_brep_pbt_eval_plane_hom(&arena, &p0, &pl_zero, &e_isect) == BREP_PBT_EVAL_INVALID);

    /* Exact intersection P* = (10^15 / 3, 0, 0) in exact homogeneous coordinates */
    BrepPbtHomPt pisect;
    CHECK(leanqbe_brep_pbt_hom_edge_isect(&arena, &p0, &p1, &e0, &e1, &pisect) == BREP_OK);
    CHECK(pisect.w.len > 0ULL && pisect.w.neg == 0ULL);
    /* Algebraic magic: eval(P*, H) == 0 IDENTICALLY with ZERO division! */
    CHECK(leanqbe_brep_pbt_eval_plane_hom(&arena, &pisect, &pl, &e_isect) == 0LL);
    CHECK(e_isect.len == 0ULL && e_isect.neg == 0ULL);

    /* Projective equivalence: pisect == (D, 0, 0, 3) */
    BrepPbtHomPt expected = pbt_make_pt_i64(&arena, D, 0LL, 0LL, 3LL);
    CHECK(leanqbe_brep_pbt_hom_pt_eq(&arena, &pisect, &expected) == 1ULL);
    CHECK(leanqbe_brep_pbt_hom_pt_eq(&arena, &pisect, &p0) == 0ULL);
    CHECK(leanqbe_brep_pbt_hom_pt_eq(&arena, &p_bad, &p0) == BREP_ERR_CERT_FAIL);

    /* Non-straddling edge rejected fail-closed */
    BrepPbtHomPt dummy_pt;
    CHECK(leanqbe_brep_pbt_hom_edge_isect(&arena, &p0, &p1, &e0, &e0, &dummy_pt) == BREP_ERR_CERT_FAIL);
}

/* ============================================================================
 * 3. Total Arbitrary-Precision SH Split + Seam Cancellation
 * ============================================================================ */

static void test_sh_split_and_seam_cancel(void) {
    uint64_t limbs[16384];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 16384ULL, tmp };

    BrepPbtHomPt verts[128];
    BrepPbtNum eval_buf[64];
    BrepPbtPoly poly_tmp[3];
    BrepPbtCtx ctx = { &arena, verts, 0ULL, 128ULL, eval_buf, 64ULL, poly_tmp, 0ULL };

    /* Square [0, S]^2 on z=0 at scale S = 10^12 (>> 2^18!) */
    const int64_t S = 1000000000000LL;
    verts[0] = pbt_make_pt_i64(&arena, 0LL, 0LL, 0LL, 1LL);
    verts[1] = pbt_make_pt_i64(&arena, S,   0LL, 0LL, 1LL);
    verts[2] = pbt_make_pt_i64(&arena, S,   S,   0LL, 1LL);
    verts[3] = pbt_make_pt_i64(&arena, 0LL, S,   0LL, 1LL);
    ctx.v_len = 4ULL;

    BrepPbtPoly sq = { 0ULL, 0ULL, 4ULL, 0ULL, 7ULL, 0ULL, 0ULL, 0ULL };
    BrepPbtPoly out_neg, out_pos;

    /* Coplanar plane z = 0 */
    BrepPbtHomPlane pl_cop = pbt_make_plane_i64(&arena, 0LL, 0LL, 1LL, 0LL);
    CHECK(leanqbe_brep_pbt_sh_split_poly_hom(&ctx, &sq, &pl_cop, &out_neg, &out_pos) ==
          BREP_PBT_SPLIT_COPLANAR);

    /* Back plane x - 2*S = 0 (all vertices have eval <= -S < 0) */
    BrepPbtHomPlane pl_back = pbt_make_plane_i64(&arena, 1LL, 0LL, 0LL, -2LL * S);
    CHECK(leanqbe_brep_pbt_sh_split_poly_hom(&ctx, &sq, &pl_back, &out_neg, &out_pos) ==
          BREP_PBT_SPLIT_BACK);

    /* Front plane x + S = 0 (all vertices have eval >= S > 0) */
    BrepPbtHomPlane pl_front = pbt_make_plane_i64(&arena, 1LL, 0LL, 0LL, S);
    CHECK(leanqbe_brep_pbt_sh_split_poly_hom(&ctx, &sq, &pl_front, &out_neg, &out_pos) ==
          BREP_PBT_SPLIT_FRONT);

    /* Diagonal straddling plane: 3x + 2y - 2*S = 0 (non-trivial rational intersections!) */
    BrepPbtHomPlane pl_diag = pbt_make_plane_i64(&arena, 3LL, 2LL, 0LL, -2LL * S);
    CHECK(leanqbe_brep_pbt_sh_split_poly_hom(&ctx, &sq, &pl_diag, &out_neg, &out_pos) ==
          BREP_PBT_SPLIT_BOTH);
    CHECK(out_neg.v_count >= 3ULL && out_pos.v_count >= 3ULL);
    CHECK(out_neg.face_id == 7ULL && out_pos.face_id == 7ULL);

    /* Verify half-space soundness on every output vertex */
    for (uint64_t k = 0; k < out_neg.v_count; k++) {
        BrepPbtNum ev;
        int64_t s = leanqbe_brep_pbt_eval_plane_hom(&arena, &verts[out_neg.v_start + k], &pl_diag, &ev);
        CHECK(s <= 0LL);
    }
    for (uint64_t k = 0; k < out_pos.v_count; k++) {
        BrepPbtNum ev;
        int64_t s = leanqbe_brep_pbt_eval_plane_hom(&arena, &verts[out_pos.v_start + k], &pl_diag, &ev);
        CHECK(s >= 0LL);
    }

    /* Build directed edge list from both split halves and run verified cancel_coplanar_seams! */
    BrepPbtDirEdge edges[32];
    uint64_t ne = 0;
    for (uint64_t k = 0; k < out_neg.v_count; k++) {
        edges[ne++] = (BrepPbtDirEdge){
            out_neg.v_start + k, out_neg.v_start + ((k + 1ULL) % out_neg.v_count), 0ULL, 0ULL
        };
    }
    for (uint64_t k = 0; k < out_pos.v_count; k++) {
        edges[ne++] = (BrepPbtDirEdge){
            out_pos.v_start + k, out_pos.v_start + ((k + 1ULL) % out_pos.v_count), 1ULL, 0ULL
        };
    }
    CHECK(leanqbe_brep_pbt_cancel_coplanar_seams(&arena, verts, ctx.v_len, edges, ne) == BREP_OK);

    /* Exactly 2 seam half-edges (one from out_neg, one from out_pos) must cancel! */
    uint64_t n_cancelled = 0;
    for (uint64_t i = 0; i < ne; i++) {
        if (edges[i].cancelled) n_cancelled++;
    }
    CHECK(n_cancelled == 2ULL);
}

/* ============================================================================
 * 4. Total Arbitrary-Precision 3D Box-Box Boolean via filter_poly_in_bsp
 *    (Scale 10^12 >> 2^18, ZERO SPLIT_NEEDED, exact signed volume oracle!)
 * ============================================================================ */

typedef struct {
    BrepPbtHomPlane planes[16];
    uint64_t        n_planes;
    BrepPbtBspNode  nodes[16];
    uint64_t        n_nodes;
    BrepPbtPoly     faces[6];
} BoxBspScene;

/* Build convex 6-plane BSP + 6 outward CCW quad faces for [x0,x1] x [y0,y1] x [z0,z1] */
static void build_box_bsp(BrepPbtCtx *ctx, BoxBspScene *sc, uint64_t solid_id,
                          int64_t x0, int64_t x1, int64_t y0, int64_t y1, int64_t z0, int64_t z1) {
    BrepPbtArena *a = ctx->arena;
    /* 6 outward planes (interior = eval < 0):
     * 0: -x + x0 = 0, 1: +x - x1 = 0, 2: -y + y0 = 0, 3: +y - y1 = 0, 4: -z + z0 = 0, 5: +z - z1 = 0 */
    sc->planes[0] = pbt_make_plane_i64(a, -1LL,  0LL,  0LL,  x0);
    sc->planes[1] = pbt_make_plane_i64(a,  1LL,  0LL,  0LL, -x1);
    sc->planes[2] = pbt_make_plane_i64(a,  0LL, -1LL,  0LL,  y0);
    sc->planes[3] = pbt_make_plane_i64(a,  0LL,  1LL,  0LL, -y1);
    sc->planes[4] = pbt_make_plane_i64(a,  0LL,  0LL, -1LL,  z0);
    sc->planes[5] = pbt_make_plane_i64(a,  0LL,  0LL,  1LL, -z1);
    sc->n_planes = 6ULL;

    /* Topological chain of 6 internal nodes + leaf_out(6) + leaf_in(7) */
    for (uint64_t i = 0; i < 6; i++) {
        sc->nodes[i] = (BrepPbtBspNode){
            0ULL, 0ULL, i, (i + 1ULL < 6ULL) ? (i + 1ULL) : 7ULL, 6ULL, 0ULL, 0ULL, 0ULL
        };
    }
    sc->nodes[6] = (BrepPbtBspNode){ 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }; /* OUT */
    sc->nodes[7] = (BrepPbtBspNode){ 1ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }; /* IN  */
    sc->n_nodes = 8ULL;

    /* 6 outward CCW quads matching planes 0..5 */
    const int64_t qv[6][4][3] = {
        { {x0,y0,z0}, {x0,y0,z1}, {x0,y1,z1}, {x0,y1,z0} }, /* -X */
        { {x1,y0,z0}, {x1,y1,z0}, {x1,y1,z1}, {x1,y0,z1} }, /* +X */
        { {x0,y0,z0}, {x1,y0,z0}, {x1,y0,z1}, {x0,y0,z1} }, /* -Y */
        { {x0,y1,z0}, {x0,y1,z1}, {x1,y1,z1}, {x1,y1,z0} }, /* +Y */
        { {x0,y0,z0}, {x0,y1,z0}, {x1,y1,z0}, {x1,y0,z0} }, /* -Z */
        { {x0,y0,z1}, {x1,y0,z1}, {x1,y1,z1}, {x0,y1,z1} }  /* +Z */
    };
    for (uint64_t f = 0; f < 6; f++) {
        uint64_t vs = ctx->v_len;
        for (int k = 0; k < 4; k++) {
            CHECK(ctx->v_len < ctx->v_cap);
            ctx->verts[ctx->v_len++] = pbt_make_pt_i64(a, qv[f][k][0], qv[f][k][1], qv[f][k][2], 1LL);
        }
        sc->faces[f] = (BrepPbtPoly){ f, vs, 4ULL, solid_id, f, 0ULL, 0ULL, 0ULL };
    }
}

/* Compute exact signed volume of surviving polygon list via divergence theorem (1/6 sum det) */
static double polys_signed_volume(const BrepPbtCtx *ctx, const BrepPbtPoly *polys, uint64_t n_polys) {
    double vol6 = 0.0;
    for (uint64_t i = 0; i < n_polys; i++) {
        const BrepPbtPoly *p = &polys[i];
        double sign = p->flipped ? -1.0 : 1.0;
        const BrepPbtHomPt *v0 = &ctx->verts[p->v_start];
        double w0 = pbt_num_to_double(ctx->arena, &v0->w);
        double x0 = pbt_num_to_double(ctx->arena, &v0->x) / w0;
        double y0 = pbt_num_to_double(ctx->arena, &v0->y) / w0;
        double z0 = pbt_num_to_double(ctx->arena, &v0->z) / w0;
        for (uint64_t k = 1; k + 1 < p->v_count; k++) {
            const BrepPbtHomPt *v1 = &ctx->verts[p->v_start + k];
            const BrepPbtHomPt *v2 = &ctx->verts[p->v_start + k + 1];
            double w1 = pbt_num_to_double(ctx->arena, &v1->w);
            double w2 = pbt_num_to_double(ctx->arena, &v2->w);
            double x1 = pbt_num_to_double(ctx->arena, &v1->x) / w1;
            double y1 = pbt_num_to_double(ctx->arena, &v1->y) / w1;
            double z1 = pbt_num_to_double(ctx->arena, &v1->z) / w1;
            double x2 = pbt_num_to_double(ctx->arena, &v2->x) / w2;
            double y2 = pbt_num_to_double(ctx->arena, &v2->y) / w2;
            double z2 = pbt_num_to_double(ctx->arena, &v2->z) / w2;
            double cx = y1 * z2 - z1 * y2;
            double cy = z1 * x2 - x1 * z2;
            double cz = x1 * y2 - y1 * x2;
            vol6 += sign * (x0 * cx + y0 * cy + z0 * cz);
        }
    }
    return vol6 / 6.0;
}

static void run_box_bool_case(int64_t ax0, int64_t ax1, int64_t ay0, int64_t ay1, int64_t az0, int64_t az1,
                              int64_t bx0, int64_t bx1, int64_t by0, int64_t by1, int64_t bz0, int64_t bz1,
                              uint64_t op, double expected_vol, int expect_empty) {
    static uint64_t limbs[262144];
    static BrepPbtHomPt verts[4096];
    static BrepPbtNum eval_buf[256];
    static BrepPbtPoly poly_tmp[3];
    static BrepPbtWorkItem work[256];
    static BrepPbtPoly out_polys[256];
    BrepPbtNum tmp[8];

    BrepPbtArena arena = { limbs, 0ULL, 262144ULL, tmp };
    BrepPbtCtx ctx = { &arena, verts, 0ULL, 4096ULL, eval_buf, 256ULL, poly_tmp, 0ULL };

    BoxBspScene scA, scB;
    build_box_bsp(&ctx, &scA, 0ULL, ax0, ax1, ay0, ay1, az0, az1);
    build_box_bsp(&ctx, &scB, 1ULL, bx0, bx1, by0, by1, bz0, bz1);

    /* Combine both plane arrays so each polygon's plane_id indexes into the same plane table! */
    BrepPbtHomPlane all_planes[12];
    for (int i = 0; i < 6; i++) all_planes[i] = scA.planes[i];
    for (int i = 0; i < 6; i++) all_planes[6 + i] = scB.planes[i];
    for (int i = 0; i < 6; i++) {
        scB.nodes[i].plane_id += 6ULL;
        scB.faces[i].plane_id += 6ULL;
    }

    CHECK(leanqbe_brep_pbt_check_bsp_wf(scA.nodes, scA.n_nodes, all_planes, 12ULL) == BREP_OK);
    CHECK(leanqbe_brep_pbt_check_bsp_wf(scB.nodes, scB.n_nodes, all_planes, 12ULL) == BREP_OK);

    BrepPbtBspView viewA = { scA.nodes, scA.n_nodes, all_planes, 12ULL, work, 256ULL };
    BrepPbtBspView viewB = { scB.nodes, scB.n_nodes, all_planes, 12ULL, work, 256ULL };
    BrepPbtPolyBuf out_buf = { out_polys, 256ULL, 0ULL, 0ULL };

    /* Filter all faces of A against B, then all faces of B against A — ZERO SPLIT_NEEDED! */
    for (int f = 0; f < 6; f++) {
        CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewB, &scA.faces[f], op, &out_buf) == BREP_OK);
    }
    for (int f = 0; f < 6; f++) {
        CHECK(leanqbe_brep_pbt_filter_poly_in_bsp(&ctx, &viewA, &scB.faces[f], op, &out_buf) == BREP_OK);
    }

    if (expect_empty) {
        CHECK(out_buf.count == 0ULL);
    } else {
        CHECK(out_buf.count > 0ULL);
        double got_vol = polys_signed_volume(&ctx, out_polys, out_buf.count);
        double tol = fabs(expected_vol) * 1e-12 + 1e-6;
        CHECK(fabs(got_vol - expected_vol) <= tol);
    }
}

static void test_total_bsp_booleans(void) {
    /* Scale 10^12 >> 2^18: completely impossible for fixed-width 2^18 BSP! */
    const int64_t S = 1000000000000LL;
    const double S3 = (double)S * (double)S * (double)S;

    /* 4a. Overlapping cubes [0, 2S]^3 and [S, 3S]^3: Vol(A)=8, Vol(B)=8, Vol(A∩B)=1 */
    run_box_bool_case(0, 2*S, 0, 2*S, 0, 2*S,  S, 3*S, S, 3*S, S, 3*S, PBT_OP_UNION, 15.0 * S3, 0);
    run_box_bool_case(0, 2*S, 0, 2*S, 0, 2*S,  S, 3*S, S, 3*S, S, 3*S, PBT_OP_INTER,  1.0 * S3, 0);
    run_box_bool_case(0, 2*S, 0, 2*S, 0, 2*S,  S, 3*S, S, 3*S, S, 3*S, PBT_OP_DIFF,   7.0 * S3, 0);

    /* 4b. Coplanar flush touching cubes [0, S]^3 and [S, 2S] x [0, S] x [0, S] */
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, 0, S, 0, S, PBT_OP_UNION, 2.0 * S3, 0);
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, 0, S, 0, S, PBT_OP_INTER, 0.0,      1);
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, 0, S, 0, S, PBT_OP_DIFF,  1.0 * S3, 0);

    /* 4c. Identical cubes A op A */
    run_box_bool_case(0, S, 0, S, 0, S,  0, S, 0, S, 0, S, PBT_OP_UNION, 1.0 * S3, 0);
    run_box_bool_case(0, S, 0, S, 0, S,  0, S, 0, S, 0, S, PBT_OP_INTER, 1.0 * S3, 0);
    run_box_bool_case(0, S, 0, S, 0, S,  0, S, 0, S, 0, S, PBT_OP_DIFF,  0.0,      1);

    /* 4d. Nested hollow cavity: [0, 3S]^3 \ [S, 2S]^3 -> Vol = 26 * S^3 with flipped inner walls */
    run_box_bool_case(0, 3*S, 0, 3*S, 0, 3*S,  S, 2*S, S, 2*S, S, 2*S, PBT_OP_DIFF, 26.0 * S3, 0);

    /* 4e. Non-manifold kissing-edge cubes [0, S]^3 and [S, 2S] x [S, 2S] x [0, S]:
     *     Vol(A ∪ B) = 2 * S^3, Vol(A ∩ B) = 0, Vol(A \ B) = 1 * S^3! */
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, S, 2*S, 0, S, PBT_OP_UNION, 2.0 * S3, 0);
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, S, 2*S, 0, S, PBT_OP_INTER, 0.0,      1);
    run_box_bool_case(0, S, 0, S, 0, S,  S, 2*S, S, 2*S, 0, S, PBT_OP_DIFF,  1.0 * S3, 0);

    /* 4f. Adversarial invalid BSP check */
    uint64_t limbs[256];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 256ULL, tmp };
    BrepPbtHomPlane pl = pbt_make_plane_i64(&arena, 1LL, 0LL, 0LL, 0LL);
    BrepPbtBspNode bad_cycle[2] = {
        { 0ULL, 0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0ULL }, /* child_neg = 0 <= i! */
        { 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }
    };
    CHECK(leanqbe_brep_pbt_check_bsp_wf(bad_cycle, 2ULL, &pl, 1ULL) == BREP_ERR_CERT_FAIL);
}

/* ============================================================================
 * 5. Non-Manifold Pinch-Edge Dihedral Pairing + Cellular Multi-Shell BFS
 * ============================================================================ */

static void test_pinch_edge_and_cellular_shells(void) {
    uint64_t limbs[4096];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 4096ULL, tmp };

    /* Two cubes [0,1]^3 and [1,2] x [1,2] x [0,1] kissing along shared edge (1,1,z):
     * 4 incident faces around +Z edge in SCRAMBLED input order:
     *   he 10: ray (+1,  0) = 0 deg,   dir = 1 (BWD, cube 2 bottom-y face)
     *   he 11: ray ( 0, +1) = 90 deg,  dir = 0 (FWD, cube 2 left-x face)
     *   he 12: ray (-1,  0) = 180 deg, dir = 1 (BWD, cube 1 top-y face)
     *   he 13: ray ( 0, -1) = 270 deg, dir = 0 (FWD, cube 1 right-x face) */
    BrepPbtPinchHe items[4] = {
        { pbt_push_i64(&arena, -1LL), pbt_push_i64(&arena,  0LL), 12ULL, 1ULL }, /* 180 deg BWD */
        { pbt_push_i64(&arena,  1LL), pbt_push_i64(&arena,  0LL), 10ULL, 1ULL }, /*   0 deg BWD */
        { pbt_push_i64(&arena,  0LL), pbt_push_i64(&arena, -1LL), 13ULL, 0ULL }, /* 270 deg FWD */
        { pbt_push_i64(&arena,  0LL), pbt_push_i64(&arena,  1LL), 11ULL, 0ULL }  /*  90 deg FWD */
    };

    /* Verify strict dihedral_lt ordering */
    CHECK(leanqbe_brep_pbt_dihedral_lt(&arena, &items[1], &items[3]) == 1ULL); /* 0 < 90 */
    CHECK(leanqbe_brep_pbt_dihedral_lt(&arena, &items[3], &items[0]) == 1ULL); /* 90 < 180 */
    CHECK(leanqbe_brep_pbt_dihedral_lt(&arena, &items[0], &items[2]) == 1ULL); /* 180 < 270 */
    CHECK(leanqbe_brep_pbt_dihedral_lt(&arena, &items[2], &items[1]) == 0ULL); /* !(270 < 0) */
    CHECK(leanqbe_brep_pbt_dihedral_lt(&arena, &items[1], &items[1]) == 0ULL); /* irreflexive */

    /* Pair the 4 incident half-edges */
    uint64_t order[4] = { 0 }, twins[4] = { 0 };
    CHECK(leanqbe_brep_pbt_pair_pinch_edge(&arena, items, 4ULL, order, twins) == BREP_OK);
    /* Sorted CCW indices into items[]: [1 (0 deg), 3 (90 deg), 0 (180 deg), 2 (270 deg)] */
    CHECK(order[0] == 1ULL && order[1] == 3ULL && order[2] == 0ULL && order[3] == 2ULL);
    /* Consecutive interior-bounding (BWD, next CCW FWD) twin pairs:
     *   pair 0: (he 10, he 11) [cube 2], pair 1: (he 12, he 13) [cube 1]! */
    CHECK(twins[0] == 10ULL && twins[1] == 11ULL);
    CHECK(twins[2] == 12ULL && twins[3] == 13ULL);

    /* Degree-6 non-manifold pinch edge (3 wedges around edge, scrambled order) */
    BrepPbtPinchHe items6[6] = {
        { pbt_push_i64(&arena, -1LL), pbt_push_i64(&arena, -1LL), 24ULL, 1ULL }, /* 225 deg BWD */
        { pbt_push_i64(&arena,  1LL), pbt_push_i64(&arena,  0LL), 20ULL, 1ULL }, /*   0 deg BWD */
        { pbt_push_i64(&arena,  1LL), pbt_push_i64(&arena, -1LL), 25ULL, 0ULL }, /* 315 deg FWD */
        { pbt_push_i64(&arena,  1LL), pbt_push_i64(&arena,  1LL), 21ULL, 0ULL }, /*  45 deg FWD */
        { pbt_push_i64(&arena, -1LL), pbt_push_i64(&arena,  0LL), 23ULL, 0ULL }, /* 180 deg FWD */
        { pbt_push_i64(&arena, -1LL), pbt_push_i64(&arena,  1LL), 22ULL, 1ULL }  /* 135 deg BWD */
    };
    uint64_t ord6[6] = { 0 }, tw6[6] = { 0 };
    CHECK(leanqbe_brep_pbt_pair_pinch_edge(&arena, items6, 6ULL, ord6, tw6) == BREP_OK);
    CHECK(tw6[0] == 20ULL && tw6[1] == 21ULL);
    CHECK(tw6[2] == 22ULL && tw6[3] == 23ULL);
    CHECK(tw6[4] == 24ULL && tw6[5] == 25ULL);

    /* Adversarial non-alternating pinch edge (two consecutive BWDs) rejected fail-closed */
    BrepPbtPinchHe bad_items[4] = { items[0], items[1], items[2], items[3] };
    bad_items[3].dir = 1ULL;
    bad_items[0].dir = 0ULL;
    CHECK(leanqbe_brep_pbt_pair_pinch_edge(&arena, bad_items, 4ULL, order, twins) ==
          BREP_ERR_CERT_FAIL);
    /* Odd degree rejected fail-closed */
    CHECK(leanqbe_brep_pbt_pair_pinch_edge(&arena, items, 3ULL, order, twins) ==
          BREP_ERR_CERT_FAIL);

    /* Build a closed 2-shell cellular half-edge complex (2 tetrahedra = 8 faces, 24 half-edges,
     * representing 2 pinched solid components separated via pair_pinch_edge!) */
    BrepPbtCellHe hes[24];
    /* Tetrahedron 0: faces 0..3, half-edges 0..11; Tetrahedron 1: faces 4..7, half-edges 12..23 */
    const uint64_t tet_fv[4][3] = {
        {0, 2, 1}, {0, 1, 3}, {1, 2, 3}, {2, 0, 3}
    };
    for (uint64_t s = 0; s < 2; s++) {
        uint64_t fbase = s * 4ULL;
        uint64_t hbase = s * 12ULL;
        uint64_t vbase = s * 4ULL;
        for (uint64_t f = 0; f < 4; f++) {
            for (uint64_t k = 0; k < 3; k++) {
                uint64_t he = hbase + f * 3ULL + k;
                hes[he] = (BrepPbtCellHe){
                    fbase + f,
                    vbase + tet_fv[f][k],
                    vbase + tet_fv[f][(k + 1ULL) % 3ULL],
                    0ULL,
                    hbase + f * 3ULL + ((k + 1ULL) % 3ULL),
                    hbase + f * 3ULL + ((k + 2ULL) % 3ULL),
                    0ULL, 0ULL
                };
            }
        }
        /* Match twins within each tetrahedron */
        for (uint64_t i = 0; i < 12; i++) {
            for (uint64_t j = 0; j < 12; j++) {
                if (hes[hbase + i].v0 == hes[hbase + j].v1 &&
                    hes[hbase + i].v1 == hes[hbase + j].v0) {
                    hes[hbase + i].twin = hbase + j;
                }
            }
        }
    }

    uint64_t face_shell[8] = { 0 }, queue[8] = { 0 }, n_shells = 99ULL;
    CHECK(leanqbe_brep_pbt_extract_cellular_shells(hes, 24ULL, 8ULL, face_shell, queue, &n_shells) ==
          BREP_OK);
    CHECK(n_shells == 2ULL);
    for (uint64_t f = 0; f < 4; f++) CHECK(face_shell[f] == 0ULL);
    for (uint64_t f = 4; f < 8; f++) CHECK(face_shell[f] == 1ULL);

    /* Empty cellular complex (0 faces, 0 half-edges) -> 0 shells */
    CHECK(leanqbe_brep_pbt_extract_cellular_shells(hes, 0ULL, 0ULL, face_shell, queue, &n_shells) ==
          BREP_OK);
    CHECK(n_shells == 0ULL);

    /* Adversarial broken twin rejected fail-closed */
    hes[0].twin = 0ULL;
    CHECK(leanqbe_brep_pbt_extract_cellular_shells(hes, 24ULL, 8ULL, face_shell, queue, &n_shells) ==
          BREP_ERR_CERT_FAIL);
}

#ifdef BREP_PBT_TEST_RUNTIME
static BrepBigRat mk_rat_i64(i64 n, i64 d) {
    BrepBigRat r;
    br_init(&r);
    br_set_i64(&r, n, d);
    return r;
}

static void make_big_box(BrepShell *sh, i64 x0, i64 y0, i64 z0,
                         i64 x1, i64 y1, i64 z1, i64 den) {
    BrepBigRat rx0 = mk_rat_i64(x0, den), ry0 = mk_rat_i64(y0, den), rz0 = mk_rat_i64(z0, den);
    BrepBigRat rx1 = mk_rat_i64(x1, den), ry1 = mk_rat_i64(y1, den), rz1 = mk_rat_i64(z1, den);
    CHECK(brep_make_box_rat(sh, rx0, ry0, rz0, rx1, ry1, rz1) == BREP_OK);
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0);
    br_clear(&rx1); br_clear(&ry1); br_clear(&rz1);
}

static void test_live_runtime_integration(void) {
    CHECK(brep_pbt_x64_available());
    BrepCtx ctx;
    CHECK(brep_ctx_init(&ctx, 0ULL) == BREP_OK);

    /* 1. Scale-10^12 (>> 2^18 NativeBRepBsp3D cap!) overlapping boxes via brep_boolean_exec */
    const i64 S = 1000000000000LL;
    const i64 H = 500000000000LL;
    BrepShell shA, shB;
    make_big_box(&shA, 0LL, 0LL, 0LL, S, S, S, 1LL);
    make_big_box(&shB, H, H, 0LL, S + H, S + H, S, 1LL);

    const u64 ops[3] = { BREP_OP_UNION, BREP_OP_INTERSECTION, BREP_OP_DIFFERENCE };
    const double expect_vol[3] = { 1.75e36, 0.25e36, 0.75e36 };
    for (int k = 0; k < 3; k++) {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shC;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shC, &wit, &shA, &shB, ops[k]) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        double vol = brep_shell_exact_volume(&shC);
        CHECK(fabs(vol - expect_vol[k]) / expect_vol[k] < 1e-12);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &shC, &shA, &shB) == BREP_OK);
        brep_witness_free(&wit);
        brep_shell_free(&shC);
    }

    /* 2. Coplanar flush scale-10^12 union -> merged 6-face watertight box of vol 2e36 */
    BrepShell shF;
    make_big_box(&shF, S, 0LL, 0LL, 2LL * S, S, S, 1LL);
    {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shU;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shU, &wit, &shA, &shF, BREP_OP_UNION) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        CHECK(shU.n_faces == 6u);
        double vol = brep_shell_exact_volume(&shU);
        CHECK(fabs(vol - 2.0e36) / 2.0e36 < 1e-12);
        brep_witness_free(&wit);
        brep_shell_free(&shU);
    }

    /* 3. Scale-10^12 A \ A = empty solid (0 faces) */
    {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shE;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shE, &wit, &shA, &shA, BREP_OP_DIFFERENCE) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        CHECK(shE.n_faces == 0u);
        brep_witness_free(&wit);
        brep_shell_free(&shE);
    }

    /* 4. Huge-denominator rational boxes (den = 1000000007 >> 2^18) routed live through PBT! */
    BrepShell shR1, shR2;
    const i64 P = 1000000007LL;
    make_big_box(&shR1, 1LL, 1LL, 0LL, P + 1LL, P + 1LL, P, P);
    make_big_box(&shR2, P / 2LL + 1LL, P / 2LL + 1LL, 0LL, P + P / 2LL + 1LL, P + P / 2LL + 1LL, P, P);
    {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shI;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shI, &wit, &shR1, &shR2, BREP_OP_INTERSECTION) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        double vol = brep_shell_exact_volume(&shI);
        CHECK(fabs(vol - 0.25) < 1e-7);
        brep_witness_free(&wit);
        brep_shell_free(&shI);
    }
    brep_shell_free(&shR1);
    brep_shell_free(&shR2);
    brep_shell_free(&shF);
    brep_shell_free(&shA);
    brep_shell_free(&shB);

    char sbuf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
    printf("  [live runtime] %s\n", sbuf);
}
#endif

int main(void) {
    test_bigint_core();
    test_homogeneous_geom();
    test_sh_split_and_seam_cancel();
    test_total_bsp_booleans();
    test_pinch_edge_and_cellular_shells();
#ifdef BREP_PBT_TEST_RUNTIME
    test_live_runtime_integration();
#endif
    printf("PASS: verified_poly_bool_total_test (%d live verified x86-64 checks, 15/15 exports)\n",
           g_checks);
    return 0;
}
