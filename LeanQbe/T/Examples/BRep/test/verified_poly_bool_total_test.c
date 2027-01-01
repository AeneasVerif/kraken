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
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#if defined(BREP_PBT_TEST_RUNTIME)
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL 1
#include "brep_exact_core.h"
#ifdef BREP_PBT_TEST_HAS_MINK_STEP
#include "brep_minkowski.h"
#endif
#elif defined(BREP_PBT_TEST_WEAK_LINK)
#include "brep_exact_core.h"
#else
#define BREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL 1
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
#include <sys/mman.h>
#include <unistd.h>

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

#ifndef BREP_PBT_TEST_WEAK_LINK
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

/* ============================================================================
 * 6. Stage P1b: Multi-Limb Exact DivExact / GCD / Mid-BSP Homogeneous Reduction
 * ============================================================================ */

static void test_midbsp_gcd_and_hom_reduce(void) {
    uint64_t limbs[32768];
    BrepPbtNum tmp[8];
    BrepPbtArena arena = { limbs, 0ULL, 32768ULL, tmp };

    /* 6a. Multi-limb (>128-bit) exact division & fail-closed non-divisible/zero */
    uint32_t g_ls[4] = { 17u, 0u, 0u, 1u };    /* g = 2^96 + 17 (4 limbs!) */
    uint32_t f1_ls[3] = { 3u, 0u, 2u };        /* f1 = 2^65 + 3 (coprime to f2) */
    uint32_t f2_ls[3] = { 5u, 0u, 2u };        /* f2 = 2^65 + 5 */
    BrepPbtNum ng  = pbt_push_limbs(&arena, g_ls, 4, 0ULL);
    BrepPbtNum nf1 = pbt_push_limbs(&arena, f1_ls, 3, 0ULL);
    BrepPbtNum nf2 = pbt_push_limbs(&arena, f2_ls, 3, 0ULL);
    BrepPbtNum n0  = pbt_push_i64(&arena, 0LL);
    BrepPbtNum n1  = pbt_push_i64(&arena, 1LL);

    BrepPbtNum na, nb, q, na_plus1;
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &nf1, &na) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &nf2, &nb) == BREP_OK);
    CHECK(na.len >= 6ULL && nb.len >= 6ULL);

    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &na, &ng, &q) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &q, &nf1) == 0LL);
    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &n0, &ng, &q) == BREP_OK);
    CHECK(q.len == 0ULL && q.neg == 0ULL);

    /* Signed exact division: (-na) / ng == -nf1, (-na) / (-ng) == +nf1 */
    BrepPbtNum neg_na = na; neg_na.neg = 1ULL;
    BrepPbtNum neg_ng = ng; neg_ng.neg = 1ULL;
    BrepPbtNum neg_f1 = nf1; neg_f1.neg = 1ULL;
    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &neg_na, &ng, &q) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &q, &neg_f1) == 0LL);
    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &neg_na, &neg_ng, &q) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &q, &nf1) == 0LL);

    /* Fail-closed non-divisible & div-by-zero */
    CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &na, &n1, 0ULL, &na_plus1) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &na_plus1, &ng, &q) == BREP_ERR_CERT_FAIL);
    CHECK(leanqbe_brep_pbt_bi_divexact(&arena, &na, &n0, &q) == BREP_ERR_CERT_FAIL);

    /* 6b. Multi-limb (>160-bit) Euclidean GCD + 0-edge + 2-limb u64 fast-path + Fibonacci */
    BrepPbtNum g_out;
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &na, &nb, &g_out) == BREP_OK);
    CHECK(g_out.neg == 0ULL);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &g_out, &ng) == 0LL);

    /* Signed & zero cases */
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &neg_na, &nb, &g_out) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &g_out, &ng) == 0LL);
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &n0, &n0, &g_out) == BREP_OK);
    CHECK(g_out.len == 0ULL && g_out.neg == 0ULL);
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &n0, &neg_ng, &g_out) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_cmp(arena.limbs, &g_out, &ng) == 0LL);

    /* 2-limb u64 fast-path: gcd(3 * 2^50, 5 * 2^50) == 2^50 */
    BrepPbtNum u64_a = pbt_push_i64(&arena, 3LL * (1LL << 50));
    BrepPbtNum u64_b = pbt_push_i64(&arena, 5LL * (1LL << 50));
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &u64_a, &u64_b, &g_out) == BREP_OK);
    CHECK(pbt_num_eq_i64(&arena, &g_out, 1LL << 50));

    /* Multi-limb consecutive Fibonacci (worst-case Euclidean steps, F_140 & F_141 -> gcd = 1) */
    BrepPbtNum fib_a = pbt_push_i64(&arena, 1LL);
    BrepPbtNum fib_b = pbt_push_i64(&arena, 1LL);
    for (int k = 0; k < 140; k++) {
        BrepPbtNum fib_c;
        CHECK(leanqbe_brep_pbt_bi_add_sub(&arena, &fib_a, &fib_b, 0ULL, &fib_c) == BREP_OK);
        fib_a = fib_b;
        fib_b = fib_c;
    }
    CHECK(fib_b.len >= 3ULL);
    CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &fib_b, &fib_a, &g_out) == BREP_OK);
    CHECK(pbt_num_eq_i64(&arena, &g_out, 1LL));

    /* 6c. brep_pbt_reduce_hom_pt: multi-limb lowest-terms + w=1 fast path + fail-closed w<=0 */
    BrepPbtNum c_m7  = pbt_push_i64(&arena, -7LL);
    BrepPbtNum c_13  = pbt_push_i64(&arena, 13LL);
    BrepPbtNum c_m19 = pbt_push_i64(&arena, -19LL);
    BrepPbtNum c_23  = pbt_push_i64(&arena, 23LL);
    BrepPbtHomPt pt_big, pt_orig;
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &c_m7,  &pt_big.x) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &c_13,  &pt_big.y) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &c_m19, &pt_big.z) == BREP_OK);
    CHECK(leanqbe_brep_pbt_bi_mul(&arena, &ng, &c_23,  &pt_big.w) == BREP_OK);
    pt_orig = pt_big;
    CHECK(leanqbe_brep_pbt_reduce_hom_pt(&arena, &pt_big) == BREP_OK);
    CHECK(pbt_num_eq_i64(&arena, &pt_big.x, -7LL));
    CHECK(pbt_num_eq_i64(&arena, &pt_big.y, 13LL));
    CHECK(pbt_num_eq_i64(&arena, &pt_big.z, -19LL));
    CHECK(pbt_num_eq_i64(&arena, &pt_big.w, 23LL));
    CHECK(leanqbe_brep_pbt_hom_pt_eq(&arena, &pt_orig, &pt_big) == 1LL);

    /* w = 1 fast-path allocates 0 limbs */
    BrepPbtHomPt pt_w1 = pbt_make_pt_i64(&arena, 12LL, -18LL, 24LL, 1LL);
    uint64_t len_before = arena.len;
    CHECK(leanqbe_brep_pbt_reduce_hom_pt(&arena, &pt_w1) == BREP_OK);
    CHECK(arena.len == len_before);

    /* Fail-closed w == 0 and w < 0 */
    BrepPbtHomPt pt_w0 = pbt_make_pt_i64(&arena, 2LL, 4LL, 6LL, 0LL);
    BrepPbtHomPt pt_wn = pbt_make_pt_i64(&arena, 2LL, 4LL, 6LL, -4LL);
    CHECK(leanqbe_brep_pbt_reduce_hom_pt(&arena, &pt_w0) == BREP_ERR_CERT_FAIL);
    CHECK(leanqbe_brep_pbt_reduce_hom_pt(&arena, &pt_wn) == BREP_ERR_CERT_FAIL);

    /* Capacity exhaustion returns BREP_ERR_CAPACITY cleanly */
    uint64_t tiny_limbs[8];
    BrepPbtNum tiny_tmp[8];
    BrepPbtArena tiny = { tiny_limbs, 0ULL, 8ULL, tiny_tmp };
    BrepPbtHomPt pt_tiny = pbt_make_pt_i64(&tiny, 12LL, 18LL, 24LL, 6LL);
    CHECK(tiny.len == 4ULL);
    CHECK(leanqbe_brep_pbt_reduce_hom_pt(&tiny, &pt_tiny) == BREP_ERR_CAPACITY);

    /* 6d. 4-step chained oblique prism clipping via sh_split_poly_hom with mid-BSP GCD reduction */
    BrepPbtHomPt verts[128];
    BrepPbtNum evals[128];
    BrepPbtPoly poly_tmp[2];
    BrepPbtCtx shctx = { &arena, verts, 4ULL, 128ULL, evals, 128ULL, poly_tmp, 0ULL };
    /* Start with non-reduced square [0, 10]^2 in z=0 scaled by 1000 */
    verts[0] = pbt_make_pt_i64(&arena,     0LL,     0LL, 0LL, 1000LL);
    verts[1] = pbt_make_pt_i64(&arena, 10000LL,     0LL, 0LL, 1000LL);
    verts[2] = pbt_make_pt_i64(&arena, 10000LL, 10000LL, 0LL, 1000LL);
    verts[3] = pbt_make_pt_i64(&arena,     0LL, 10000LL, 0LL, 1000LL);
    BrepPbtPoly cur = { 0ULL, 0ULL, 4ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL };
    /* 4 oblique planes with deliberate 1000x common factors: clip to interior octagon-like region */
    const int64_t planes_i64[4][4] = {
        {  3000LL,  1000LL, 0LL, -25000LL }, /* 3x + y <= 25 */
        {  1000LL,  3000LL, 0LL, -25000LL }, /* x + 3y <= 25 */
        { -3000LL, -1000LL, 0LL,   5000LL }, /* 3x + y >= 5  */
        { -1000LL, -3000LL, 0LL,   5000LL }  /* x + 3y >= 5  */
    };
    for (int step = 0; step < 4; step++) {
        BrepPbtHomPlane pl = pbt_make_plane_i64(&arena, planes_i64[step][0], planes_i64[step][1],
                                                planes_i64[step][2], planes_i64[step][3]);
        BrepPbtPoly out_neg, out_pos;
        uint64_t prev_v = shctx.v_len;
        CHECK(leanqbe_brep_pbt_sh_split_poly_hom(&shctx, &cur, &pl, &out_neg, &out_pos) ==
              BREP_PBT_SPLIT_BOTH);
        CHECK(out_neg.v_count >= 3ULL);
        /* Verify EVERY newly minted vertex in out_neg is in exact lowest terms (gcd == 1) & <=1 limb! */
        for (uint64_t k = 0; k < out_neg.v_count; k++) {
            const BrepPbtHomPt *vp = &verts[out_neg.v_start + k];
            CHECK(vp->w.len > 0ULL && vp->w.neg == 0ULL);
            if (out_neg.v_start + k >= prev_v) {
                BrepPbtNum g1, g2, g3;
                CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &vp->w, &vp->x, &g1) == BREP_OK);
                CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &g1, &vp->y, &g2) == BREP_OK);
                CHECK(leanqbe_brep_pbt_bi_gcd(&arena, &g2, &vp->z, &g3) == BREP_OK);
                /* Copied original vertices still had w=1000; intersection vertices have gcd==1 & w.len<=1 */
                if (!pbt_num_eq_i64(&arena, &vp->w, 1000LL)) {
                    CHECK(pbt_num_eq_i64(&arena, &g3, 1LL));
                    CHECK(vp->w.len == 1ULL);
                }
            }
        }
        cur = out_neg;
    }
    CHECK(cur.v_count == 6ULL); /* Exact hexagon with 2nd-gen oblique-on-oblique vertices (25/4,25/4) & (5/4,5/4)! */
    int found_25_4 = 0, found_5_4 = 0;
    for (uint64_t k = 0; k < cur.v_count; k++) {
        const BrepPbtHomPt *vp = &verts[cur.v_start + k];
        if (pbt_num_eq_i64(&arena, &vp->x, 25LL) && pbt_num_eq_i64(&arena, &vp->y, 25LL) &&
            pbt_num_eq_i64(&arena, &vp->z, 0LL) && pbt_num_eq_i64(&arena, &vp->w, 4LL))
            found_25_4++;
        if (pbt_num_eq_i64(&arena, &vp->x, 5LL) && pbt_num_eq_i64(&arena, &vp->y, 5LL) &&
            pbt_num_eq_i64(&arena, &vp->z, 0LL) && pbt_num_eq_i64(&arena, &vp->w, 4LL))
            found_5_4++;
    }
    CHECK(found_25_4 == 1 && found_5_4 == 1);
}

/* ============================================================================
 * 7. Stage P1b: Arbitrary-Depth Shell Nesting Forest & Parity-Depth Booleans
 *    + mprotect(PROT_NONE) Hardware Guard-Page Hardening
 * ============================================================================ */

static void *alloc_guarded_tail(size_t bytes, size_t *out_map_sz, void **out_base) {
    long psz = sysconf(_SC_PAGESIZE);
    CHECK(psz > 0);
    size_t page = (size_t)psz;
    size_t data_pages = (bytes + page - 1u) / page;
    if (data_pages == 0u) data_pages = 1u;
    size_t total = (data_pages + 1u) * page;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(base != MAP_FAILED);
    CHECK(mprotect((char *)base + data_pages * page, page, PROT_NONE) == 0);
    *out_map_sz = total;
    *out_base = base;
    /* Place buffer flush against the trailing PROT_NONE guard page! */
    return (char *)base + data_pages * page - bytes;
}

static void test_arbitrary_depth_nesting_and_bool_mask(void) {
    /* 7a. Depth-4 concentric forest: 0 (outer, +1) > 1 (cavity, -1) > 2 (island, +1) > 3 (sub-cavity, -1) */
    const int64_t vol4[4] = { 1LL, -1LL, 1LL, -1LL };
    const uint64_t cont4[16] = {
        0ULL, 1ULL, 1ULL, 1ULL,
        0ULL, 0ULL, 1ULL, 1ULL,
        0ULL, 0ULL, 0ULL, 1ULL,
        0ULL, 0ULL, 0ULL, 0ULL
    };
    uint64_t par4[4], dep4[4];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4, cont4, par4, dep4) == BREP_OK);
    CHECK(par4[0] == BREP_PBT_NO_PARENT && dep4[0] == 0ULL);
    CHECK(par4[1] == 0ULL && dep4[1] == 1ULL);
    CHECK(par4[2] == 1ULL && dep4[2] == 2ULL);
    CHECK(par4[3] == 2ULL && dep4[3] == 3ULL);

    /* 7b. Permuted order: [sub-cavity(0), island(1), cavity(2), outer(3)] -> exact unique parents! */
    const int64_t vol4p[4] = { -1LL, 1LL, -1LL, 1LL };
    const uint64_t cont4p[16] = {
        0ULL, 0ULL, 0ULL, 0ULL,
        1ULL, 0ULL, 0ULL, 0ULL,
        1ULL, 1ULL, 0ULL, 0ULL,
        1ULL, 1ULL, 1ULL, 0ULL
    };
    uint64_t par4p[4], dep4p[4];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4p, cont4p, par4p, dep4p) == BREP_OK);
    CHECK(par4p[3] == BREP_PBT_NO_PARENT && dep4p[3] == 0ULL);
    CHECK(par4p[2] == 3ULL && dep4p[2] == 1ULL);
    CHECK(par4p[1] == 2ULL && dep4p[1] == 2ULL);
    CHECK(par4p[0] == 1ULL && dep4p[0] == 3ULL);

    /* 7c. Depth-6 multi-root forest (7 shells: depth 0..5 chain + standalone root 6) */
    const int64_t vol7[7] = { 1LL, -1LL, 1LL, -1LL, 1LL, -1LL, 1LL };
    uint64_t cont7[49];
    memset(cont7, 0, sizeof(cont7));
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++)
            cont7[i * 7 + j] = 1ULL;
    uint64_t par7[7], dep7[7];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(7ULL, vol7, cont7, par7, dep7) == BREP_OK);
    CHECK(par7[0] == BREP_PBT_NO_PARENT && dep7[0] == 0ULL);
    for (uint64_t i = 1; i < 6; i++) CHECK(par7[i] == i - 1ULL && dep7[i] == i);
    CHECK(par7[6] == BREP_PBT_NO_PARENT && dep7[6] == 0ULL);

    /* Empty forest (n = 0) succeeds */
    CHECK(leanqbe_brep_pbt_build_nesting_tree(0ULL, vol4, cont4, par4, dep4) == BREP_OK);

    /* 7d. Adversarial fail-closed nesting inputs (all MUST return BREP_ERR_CERT_FAIL = 6) */
    /* (i) Un-nested negative root cavity */
    const int64_t bad_root_neg[1] = { -1LL };
    const uint64_t cont1[1] = { 0ULL };
    uint64_t par1[1], dep1[1];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(1ULL, bad_root_neg, cont1, par1, dep1) ==
          BREP_ERR_CERT_FAIL);

    /* (ii) Wrong sign parity at depth 3 (sub-cavity marked +1 instead of -1) */
    int64_t bad_par[4] = { 1LL, -1LL, 1LL, 1LL };
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, bad_par, cont4, par4, dep4) ==
          BREP_ERR_CERT_FAIL);

    /* (iii) Self-loop contains[1,1] = 1 */
    uint64_t bad_c[16];
    memcpy(bad_c, cont4, sizeof(cont4));
    bad_c[1 * 4 + 1] = 1ULL;
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4, bad_c, par4, dep4) == BREP_ERR_CERT_FAIL);

    /* (iv) 2-cycle: contains[0,1] = contains[1,0] = 1 */
    memcpy(bad_c, cont4, sizeof(cont4));
    bad_c[1 * 4 + 0] = 1ULL;
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4, bad_c, par4, dep4) == BREP_ERR_CERT_FAIL);

    /* (v) Non-transitive: 0>1, 1>2, NOT 0>2 */
    memcpy(bad_c, cont4, sizeof(cont4));
    bad_c[0 * 4 + 2] = 0ULL;
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4, bad_c, par4, dep4) == BREP_ERR_CERT_FAIL);

    /* (vi) Non-tree diamond (overlapping parents 0>2 and 1>2 with neither 0>1 nor 1>0) */
    const int64_t vol3[3] = { 1LL, 1LL, 1LL };
    const uint64_t diamond[9] = {
        0ULL, 0ULL, 1ULL,
        0ULL, 0ULL, 1ULL,
        0ULL, 0ULL, 0ULL
    };
    uint64_t par3[3], dep3[3];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(3ULL, vol3, diamond, par3, dep3) == BREP_ERR_CERT_FAIL);

    /* (vii) Non-binary entry & n > BREP_PBT_NEST_MAX_SHELLS */
    memcpy(bad_c, cont4, sizeof(cont4));
    bad_c[0 * 4 + 1] = 2ULL;
    CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, vol4, bad_c, par4, dep4) == BREP_ERR_CERT_FAIL);
    CHECK(leanqbe_brep_pbt_build_nesting_tree(BREP_PBT_NEST_MAX_SHELLS + 1ULL, vol4, cont4,
                                              par4, dep4) == BREP_ERR_CERT_FAIL);

    /* 7e. Depth-4 solid A x Depth-2 solid B across ALL 5x3 strata and ALL 3 Boolean ops */
    const int64_t volB[2] = { 1LL, -1LL };
    const uint64_t contB[4] = { 0ULL, 1ULL, 0ULL, 0ULL };
    uint64_t parB[2], depB[2];
    CHECK(leanqbe_brep_pbt_build_nesting_tree(2ULL, volB, contB, parB, depB) == BREP_OK);

    const uint64_t strataA[5][4] = {
        { 0ULL, 0ULL, 0ULL, 0ULL }, /* depth 0: outside -> inA = 0 */
        { 1ULL, 0ULL, 0ULL, 0ULL }, /* depth 1: outer   -> inA = 1 */
        { 1ULL, 1ULL, 0ULL, 0ULL }, /* depth 2: cavity  -> inA = 0 */
        { 1ULL, 1ULL, 1ULL, 0ULL }, /* depth 3: island  -> inA = 1 */
        { 1ULL, 1ULL, 1ULL, 1ULL }  /* depth 4: sub-cav -> inA = 0 */
    };
    const uint64_t expInA[5] = { 0ULL, 1ULL, 0ULL, 1ULL, 0ULL };
    const uint64_t strataB[3][2] = {
        { 0ULL, 0ULL }, /* outside -> inB = 0 */
        { 1ULL, 0ULL }, /* outerB  -> inB = 1 */
        { 1ULL, 1ULL }  /* cavB    -> inB = 0 */
    };
    const uint64_t expInB[3] = { 0ULL, 1ULL, 0ULL };

    for (int sa = 0; sa < 5; sa++) {
        for (int sb = 0; sb < 3; sb++) {
            BrepPbtNestForestView fvA = { par4, dep4, strataA[sa], 4ULL };
            BrepPbtNestForestView fvB = { parB, depB, strataB[sb], 2ULL };
            for (uint64_t op = 0ULL; op <= 2ULL; op++) {
                BrepPbtNestedBoolOut out;
                uint64_t flA[4], flB[2];
                CHECK(leanqbe_brep_pbt_eval_nested_bool_mask(&fvA, &fvB, op, &out, flA, flB) ==
                      BREP_OK);
                uint64_t ia = expInA[sa], ib = expInB[sb];
                uint64_t ir = (op == 0ULL) ? (ia | ib) :
                              (op == 1ULL) ? (ia & ib) : (ia & (1ULL - ib));
                uint64_t survA = (op == 1ULL) ? ib : (1ULL - ib);
                uint64_t survB = (op == 0ULL) ? (1ULL - ia) : ia;
                uint64_t flipB = (op == 2ULL) ? 1ULL : 0ULL;
                CHECK(out.in_solid_A == ia && out.in_solid_B == ib && out.in_result == ir);
                CHECK(out.survive_A_at_cell == survA && out.survive_B_at_cell == survB &&
                      out.flip_B_op == flipB);
                for (int i = 0; i < 4; i++) {
                    uint64_t exp_fl = survA | ((dep4[i] & 1ULL) << 1ULL) | (strataA[sa][i] << 2ULL);
                    CHECK(flA[i] == exp_fl);
                }
                for (int j = 0; j < 2; j++) {
                    uint64_t flp = (depB[j] ^ flipB) & 1ULL;
                    uint64_t exp_fl = survB | (flp << 1ULL) | (strataB[sb][j] << 2ULL);
                    CHECK(flB[j] == exp_fl);
                }
            }
        }
    }

    /* 7f. Adversarial fail-closed eval_nested_bool_mask tests */
    {
        BrepPbtNestedBoolOut out;
        uint64_t flA[4], flB[2];
        /* Non-upward-closed membership (inside cavity without outer!) */
        const uint64_t bad_mem[4] = { 0ULL, 1ULL, 0ULL, 0ULL };
        BrepPbtNestForestView fvBad = { par4, dep4, bad_mem, 4ULL };
        BrepPbtNestForestView fvOkB = { parB, depB, strataB[0], 2ULL };
        CHECK(leanqbe_brep_pbt_eval_nested_bool_mask(&fvBad, &fvOkB, 0ULL, &out, flA, flB) ==
              BREP_ERR_CERT_FAIL);

        /* Two active shells at the same depth (disjoint siblings both active!) */
        const uint64_t par2r[2] = { BREP_PBT_NO_PARENT, BREP_PBT_NO_PARENT };
        const uint64_t dep2r[2] = { 0ULL, 0ULL };
        const uint64_t both_in[2] = { 1ULL, 1ULL };
        BrepPbtNestForestView fvSib = { par2r, dep2r, both_in, 2ULL };
        CHECK(leanqbe_brep_pbt_eval_nested_bool_mask(&fvSib, &fvOkB, 0ULL, &out, flA, flB) ==
              BREP_ERR_CERT_FAIL);

        /* Bad op = 3 */
        BrepPbtNestForestView fvOkA = { par4, dep4, strataA[3], 4ULL };
        CHECK(leanqbe_brep_pbt_eval_nested_bool_mask(&fvOkA, &fvOkB, 3ULL, &out, flA, flB) ==
              BREP_ERR_CERT_FAIL);
    }

    /* 7g. mprotect(PROT_NONE) hardware guard-page bounds verification on live x86-64 */
    {
        size_t sz_v, sz_c, sz_p, sz_d, sz_o, sz_fa, sz_fb;
        void *b_v, *b_c, *b_p, *b_d, *b_o, *b_fa, *b_fb;
        int64_t *gv = (int64_t *)alloc_guarded_tail(4 * sizeof(int64_t), &sz_v, &b_v);
        uint64_t *gc = (uint64_t *)alloc_guarded_tail(16 * sizeof(uint64_t), &sz_c, &b_c);
        uint64_t *gp = (uint64_t *)alloc_guarded_tail(4 * sizeof(uint64_t), &sz_p, &b_p);
        uint64_t *gd = (uint64_t *)alloc_guarded_tail(4 * sizeof(uint64_t), &sz_d, &b_d);
        BrepPbtNestedBoolOut *go = (BrepPbtNestedBoolOut *)alloc_guarded_tail(
            sizeof(BrepPbtNestedBoolOut), &sz_o, &b_o);
        uint64_t *gfa = (uint64_t *)alloc_guarded_tail(4 * sizeof(uint64_t), &sz_fa, &b_fa);
        uint64_t *gfb = (uint64_t *)alloc_guarded_tail(2 * sizeof(uint64_t), &sz_fb, &b_fb);

        memcpy(gv, vol4, sizeof(vol4));
        memcpy(gc, cont4, sizeof(cont4));
        CHECK(leanqbe_brep_pbt_build_nesting_tree(4ULL, gv, gc, gp, gd) == BREP_OK);
        CHECK(gp[3] == 2ULL && gd[3] == 3ULL);

        BrepPbtNestForestView fvA = { gp, gd, strataA[3], 4ULL };
        BrepPbtNestForestView fvB = { parB, depB, strataB[1], 2ULL };
        CHECK(leanqbe_brep_pbt_eval_nested_bool_mask(&fvA, &fvB, PBT_OP_DIFF, go, gfa, gfb) ==
              BREP_OK);
        CHECK(go->in_solid_A == 1ULL && go->in_solid_B == 1ULL && go->in_result == 0ULL);
        CHECK(go->flip_B_op == 1ULL && gfb[0] == (1ULL | (1ULL << 1ULL) | (1ULL << 2ULL)) &&
              gfb[1] == (1ULL | (0ULL << 1ULL) | (0ULL << 2ULL)));

        CHECK(munmap(b_v, sz_v) == 0 && munmap(b_c, sz_c) == 0 && munmap(b_p, sz_p) == 0 &&
              munmap(b_d, sz_d) == 0 && munmap(b_o, sz_o) == 0 && munmap(b_fa, sz_fa) == 0 &&
              munmap(b_fb, sz_fb) == 0);
    }
}
#endif /* !BREP_PBT_TEST_WEAK_LINK */

#if defined(BREP_PBT_TEST_RUNTIME) || defined(BREP_PBT_TEST_WEAK_LINK)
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

static u32 count_cross_shell_twins(const BrepShell *sh) {
    u32 bad = 0u;
    for (u32 h = 0u; h < sh->n_hes; h++) {
        u32 tw = sh->hes[h].twin_he;
        if (tw >= sh->n_hes) { bad++; continue; }
        u32 s0 = sh->faces[sh->hes[h].face_id].sheet_id;
        u32 s1 = sh->faces[sh->hes[tw].face_id].sheet_id;
        if (s0 != s1) bad++;
    }
    return bad;
}
#endif

#ifdef BREP_PBT_TEST_WEAK_LINK
static void test_weak_link_fallback(void) {
    /* [P2-2] Without verified_brep_poly_bool_total_x64.o linked, weak symbols resolve to NULL:
     * brep_pbt_x64_available() MUST return false cleanly with 0 NULL-pointer crashes,
     * and brep_boolean_exec on edge-pinch cubes STILL produces 2 disjoint sheets & 0 cross twins! */
    CHECK(!brep_pbt_x64_available());
    BrepCtx ctx;
    CHECK(brep_ctx_init(&ctx, 0ULL) == BREP_OK);
    BrepShell shA, shB, shC;
    make_big_box(&shA, 0, 0, 0, 1, 1, 1, 1);
    make_big_box(&shB, 1, 1, 0, 2, 2, 1, 1);
    BrepBoolWitness wit;
    brep_shell_init(&shC, BREP_NF_Q);
    brep_witness_init(&wit);
    CHECK(!brep_boolean_exec_poly_bool_total(&ctx, &shC, &wit, &shA, &shB, BREP_OP_UNION));
    CHECK(ctx.x64_stats.pbt_calls == 0ULL);
    brep_witness_free(&wit);
    brep_shell_free(&shC);

    CHECK(brep_boolean_exec(&ctx, &shC, &wit, &shA, &shB, BREP_OP_UNION) == BREP_OK);
    CHECK(shC.n_sheets == 2u);
    CHECK(count_cross_shell_twins(&shC) == 0u);
    CHECK(fabs(brep_shell_exact_volume(&shC) - 2.0) < 1e-9);
    BrepCertReport rep;
    CHECK(brep_cert_check(&ctx, &rep, &wit, &shC, &shA, &shB) == BREP_OK);
    brep_witness_free(&wit);
    brep_shell_free(&shC);
    brep_shell_free(&shA);
    brep_shell_free(&shB);
}
#endif

#ifdef BREP_PBT_TEST_RUNTIME
typedef struct {
    char   name[64];
    char   path[512];
    double expected_vol;
    int    expected_solids;
    double rel_tol;
    bool   bop_check;
} PbtStepCase;

static PbtStepCase g_pbt_steps[32];
static int g_n_pbt_steps = 0;

static u32 count_substr_in_file(const char *path, const char *needle) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0u;
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (sz <= 0) { fclose(fp); return 0u; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return 0u; }
    size_t nr = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    buf[nr] = '\0';
    u32 cnt = 0u;
    const char *p = buf;
    size_t nlen = strlen(needle);
    while ((p = strstr(p, needle)) != NULL) { cnt++; p += nlen; }
    free(buf);
    return cnt;
}

static void record_step_case(const BrepShell *sh, const char *step_dir, const char *name,
                             double exp_vol, int exp_solids, double rel_tol,
                             bool use_void_exp, bool bop_check) {
    if (!step_dir || step_dir[0] == '\0') return;
    char spath[512];
    snprintf(spath, sizeof(spath), "%s/%s.step", step_dir, name);
#ifdef BREP_PBT_TEST_HAS_MINK_STEP
    if (use_void_exp) {
        CHECK(brep_minkowski_export_step_ap214(sh, spath, name) == BREP_OK);
    } else {
        CHECK(brep_export_step_ap214(sh, spath, name) == BREP_OK);
    }
#else
    (void)use_void_exp;
    CHECK(brep_export_step_ap214(sh, spath, name) == BREP_OK);
#endif
    BrepStepVerifyReport srep;
    CHECK(brep_verify_step_watertight(spath, sh, &srep) == BREP_OK && srep.ok);
    if (!use_void_exp) {
        CHECK(count_substr_in_file(spath, "MANIFOLD_SOLID_BREP(") == (u32)exp_solids);
    } else {
        CHECK(count_substr_in_file(spath, "BREP_WITH_VOIDS(") == 1u);
    }
    if (g_n_pbt_steps < 32) {
        PbtStepCase *sc = &g_pbt_steps[g_n_pbt_steps++];
        snprintf(sc->name, sizeof(sc->name), "%s", name);
        snprintf(sc->path, sizeof(sc->path), "%s", spath);
        sc->expected_vol = exp_vol;
        sc->expected_solids = exp_solids;
        sc->rel_tol = rel_tol;
        sc->bop_check = bop_check;
    }
}

static void write_pbt_manifest(const char *step_dir) {
    if (!step_dir || step_dir[0] == '\0' || g_n_pbt_steps == 0) return;
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
    FILE *fp = fopen(mpath, "w");
    CHECK(fp != NULL);
    fprintf(fp, "{\n  \"cases\": [\n");
    for (int i = 0; i < g_n_pbt_steps; i++) {
        fprintf(fp,
                "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12g, "
                "\"expected_solids\": %d, \"rel_tol\": %.3g, \"bop_check\": %s}%s\n",
                g_pbt_steps[i].name, g_pbt_steps[i].path, g_pbt_steps[i].expected_vol,
                g_pbt_steps[i].expected_solids, g_pbt_steps[i].rel_tol,
                g_pbt_steps[i].bop_check ? "true" : "false",
                (i + 1 < g_n_pbt_steps) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

static void uv_loop_signed_area2_rat(BrepBigRat *out, const BrepUvLoop *lp) {
    br_set_i64(out, 0, 1);
    BrepBigRat t0, t1;
    br_init(&t0); br_init(&t1);
    for (u32 i = 0u; i < lp->n_segs; i++) {
        const BrepUvSeg *e = &lp->segs[i];
        br_mul(&t0, &e->u0.val.c[0], &e->v1.val.c[0]);
        br_mul(&t1, &e->u1.val.c[0], &e->v0.val.c[0]);
        br_sub(&t0, &t0, &t1);
        br_add(out, out, &t0);
    }
    br_clear(&t0); br_clear(&t1);
}

static void make_scaled_tri_prism(BrepShell *sh, const BrepBigRat *S,
                                  i64 x0n, i64 x0d, i64 y0n, i64 y0d,
                                  i64 x1n, i64 x1d, i64 y1n, i64 y1d,
                                  i64 x2n, i64 x2d, i64 y2n, i64 y2d,
                                  i64 z0n, i64 z0d, i64 z1n, i64 z1d) {
    BrepBigRat xs[3], ys[3], z0, z1, f;
    br_init(&f); br_init(&z0); br_init(&z1);
    const i64 xn[3] = { x0n, x1n, x2n }, xd[3] = { x0d, x1d, x2d };
    const i64 yn[3] = { y0n, y1n, y2n }, yd[3] = { y0d, y1d, y2d };
    for (int i = 0; i < 3; i++) {
        br_init(&xs[i]); br_init(&ys[i]);
        br_set_i64(&f, xn[i], xd[i]); br_mul(&xs[i], S, &f);
        br_set_i64(&f, yn[i], yd[i]); br_mul(&ys[i], S, &f);
    }
    br_set_i64(&f, z0n, z0d); br_mul(&z0, S, &f);
    br_set_i64(&f, z1n, z1d); br_mul(&z1, S, &f);
    CHECK(brep_make_extruded_poly_z_rat(sh, xs, ys, 3u, z0, z1) == BREP_OK);
    for (int i = 0; i < 3; i++) { br_clear(&xs[i]); br_clear(&ys[i]); }
    br_clear(&z0); br_clear(&z1); br_clear(&f);
}

static void run_chained_4step_oblique(BrepCtx *ctx, const BrepBigRat *S,
                                      const char *step_dir, const char *step_name) {
    BrepBigRat z0 = mk_rat_i64(0, 1);
    BrepShell cur;
    CHECK(brep_make_box_rat(&cur, z0, z0, z0, *S, *S, *S) == BREP_OK);
    br_clear(&z0);

    BrepShell cuts[4];
    /* 4 pairwise interior-disjoint oblique cuts (non-axis planes x+y, y-x, x+y, 2x-3y):
     *   Cut 0: (+X,+Y) triangle (1/2,1),(1,1/2),(1,1), z in [0,1]   -> -1/8 S^3
     *   Cut 1: (-X,+Y) triangle (0,1/2),(0,1),(1/2,1), z in [0,1]   -> -1/8 S^3
     *   Cut 2: (-X,-Y) triangle (0,0),(1/2,0),(0,1/2), z in [0,1/2] -> -1/16 S^3
     *   Cut 3: (+X,-Y) triangle (1/2,0),(1,0),(1,1/3), z in [1/4,1] -> -1/16 S^3
     * Final exact volume = (5/8) * S^3 = 0.625 * S^3! */
    make_scaled_tri_prism(&cuts[0], S, 1,2, 1,1,  1,1, 1,2,  1,1, 1,1,  0,1, 1,1);
    make_scaled_tri_prism(&cuts[1], S, 0,1, 1,2,  1,2, 1,1,  0,1, 1,1,  0,1, 1,1);
    make_scaled_tri_prism(&cuts[2], S, 0,1, 0,1,  1,2, 0,1,  0,1, 1,2,  0,1, 1,2);
    make_scaled_tri_prism(&cuts[3], S, 1,2, 0,1,  1,1, 0,1,  1,1, 1,3,  1,4, 1,1);

    for (int k = 0; k < 4; k++) {
        u64 pbt_before = ctx->x64_stats.pbt_calls;
        BrepShell nxt;
        BrepBoolWitness wit;
        brep_shell_init(&nxt, BREP_NF_Q);
        brep_witness_init(&wit);
        CHECK(brep_boolean_exec_poly_bool_total(ctx, &nxt, &wit, &cur, &cuts[k],
                                                BREP_OP_DIFFERENCE));
        CHECK(ctx->x64_stats.pbt_calls > pbt_before);
        CHECK(count_cross_shell_twins(&nxt) == 0u);
        BrepCertReport rep;
        CHECK(brep_cert_check(ctx, &rep, &wit, &nxt, &cur, &cuts[k]) == BREP_OK);
        brep_witness_free(&wit);
        brep_shell_free(&cur);
        brep_shell_free(&cuts[k]);
        cur = nxt;
    }

    double sd = br_to_double(S);
    double exp_vol = 0.625 * sd * sd * sd;
    double got_vol = brep_shell_exact_volume(&cur);
    CHECK(fabs(got_vol - exp_vol) / exp_vol < 1e-11);
    CHECK(cur.n_sheets == 1u);
    if (step_name) record_step_case(&cur, step_dir, step_name, exp_vol, 1, 1e-5, false, true);
    brep_shell_free(&cur);
}

static void test_live_runtime_integration(const char *step_dir) {
    CHECK(brep_pbt_x64_available());
    BrepCtx ctx;
    CHECK(brep_ctx_init(&ctx, 0ULL) == BREP_OK);

    /* R1. Scale-10^12 (>> 2^18 NativeBRepBsp3D cap!) overlapping boxes via brep_boolean_exec */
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
        CHECK(count_cross_shell_twins(&shC) == 0u);
        double vol = brep_shell_exact_volume(&shC);
        CHECK(fabs(vol - expect_vol[k]) / expect_vol[k] < 1e-12);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &shC, &shA, &shB) == BREP_OK);
        brep_witness_free(&wit);
        brep_shell_free(&shC);
    }

    /* R2. Coplanar flush scale-10^12 union -> merged 6-face watertight box of vol 2e36 */
    BrepShell shF;
    make_big_box(&shF, S, 0LL, 0LL, 2LL * S, S, S, 1LL);
    {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shU;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shU, &wit, &shA, &shF, BREP_OP_UNION) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        CHECK(shU.n_faces == 6u);
        CHECK(fabs(brep_shell_exact_volume(&shU) - 2.0e36) / 2.0e36 < 1e-12);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &shU, &shA, &shF) == BREP_OK);
        brep_witness_free(&wit);
        brep_shell_free(&shU);
    }

    /* R3. Scale-10^12 A \ A = empty solid (0 faces) */
    {
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        BrepShell shE;
        BrepBoolWitness wit;
        CHECK(brep_boolean_exec(&ctx, &shE, &wit, &shA, &shA, BREP_OP_DIFFERENCE) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        CHECK(shE.n_faces == 0u);
        CHECK(shE.n_sheets == 0u);
        brep_witness_free(&wit);
        brep_shell_free(&shE);
    }

    /* R4. Huge-denominator rational boxes (den = 1000000007 >> 2^18) routed live through PBT! */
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
        CHECK(fabs(brep_shell_exact_volume(&shI) - 0.25) < 1e-7);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &shI, &shR1, &shR2) == BREP_OK);
        record_step_case(&shI, step_dir, "pbt_large_den_inter", 0.25, 1, 1e-4, false, true);
        brep_witness_free(&wit);
        brep_shell_free(&shI);
    }
    brep_shell_free(&shR1);
    brep_shell_free(&shR2);
    brep_shell_free(&shF);
    brep_shell_free(&shA);
    brep_shell_free(&shB);

    /* R5 [P0-3]. Edge-pinch union [0,1]^3 U [1,2]x[1,2]x[0,1]: MUST yield n_sheets == 2,
     * 0 cross-shell twins, brep_cert_check == BREP_OK, AND 2 valid MANIFOLD_SOLID_BREPs in STEP! */
    {
        BrepShell c1, c2, cu;
        make_big_box(&c1, 0, 0, 0, 1, 1, 1, 1);
        make_big_box(&c2, 1, 1, 0, 2, 2, 1, 1);
        BrepBoolWitness wit;
        brep_shell_init(&cu, BREP_NF_Q); brep_witness_init(&wit);
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &cu, &wit, &c1, &c2, BREP_OP_UNION));
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        CHECK(cu.n_sheets == 2u);
        CHECK(count_cross_shell_twins(&cu) == 0u);
        CHECK(fabs(brep_shell_exact_volume(&cu) - 2.0) < 1e-9);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &cu, &c1, &c2) == BREP_OK);
        /* Compound of 2 kissing solids: each individual solid is BRepCheck+BOPCheck=OK, while
         * compound-level OCCT BOPCheck flags inter-solid edge contact by design. */
        record_step_case(&cu, step_dir, "pbt_edge_pinch_union", 2.0, 2, 1e-5, false, false);
        brep_witness_free(&wit);
        brep_shell_free(&cu);

        /* Also verify via top-level brep_boolean_exec */
        CHECK(brep_boolean_exec(&ctx, &cu, &wit, &c1, &c2, BREP_OP_UNION) == BREP_OK);
        CHECK(cu.n_sheets == 2u);
        CHECK(count_cross_shell_twins(&cu) == 0u);
        CHECK(brep_cert_check(&ctx, &rep, &wit, &cu, &c1, &c2) == BREP_OK);
        brep_witness_free(&wit);
        brep_shell_free(&cu);
        brep_shell_free(&c1); brep_shell_free(&c2);
    }

    /* R6 [P0-3]. Vertex-pinch union [0,1]^3 U [1,2]^3: n_sheets == 2, 0 cross-shell twins */
    {
        BrepShell c1, c2, cu;
        make_big_box(&c1, 0, 0, 0, 1, 1, 1, 1);
        make_big_box(&c2, 1, 1, 1, 2, 2, 2, 1);
        BrepBoolWitness wit;
        brep_shell_init(&cu, BREP_NF_Q); brep_witness_init(&wit);
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &cu, &wit, &c1, &c2, BREP_OP_UNION));
        CHECK(cu.n_sheets == 2u);
        CHECK(count_cross_shell_twins(&cu) == 0u);
        CHECK(fabs(brep_shell_exact_volume(&cu) - 2.0) < 1e-9);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &cu, &c1, &c2) == BREP_OK);
        record_step_case(&cu, step_dir, "pbt_vertex_pinch_union", 2.0, 2, 1e-5, false, false);
        brep_witness_free(&wit);
        brep_shell_free(&cu);
        brep_shell_free(&c1); brep_shell_free(&c2);
    }

    /* R7. Hollow nested void [0,10]^3 \ [2,8]^3 -> vol 784, n_sheets == 2, BREP_WITH_VOIDS STEP */
    {
        BrepShell outer, inner, hol;
        make_big_box(&outer, 0, 0, 0, 10, 10, 10, 1);
        make_big_box(&inner, 2, 2, 2,  8,  8,  8, 1);
        BrepBoolWitness wit;
        brep_shell_init(&hol, BREP_NF_Q); brep_witness_init(&wit);
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &hol, &wit, &outer, &inner,
                                                BREP_OP_DIFFERENCE));
        CHECK(hol.n_sheets == 2u);
        CHECK(count_cross_shell_twins(&hol) == 0u);
        CHECK(fabs(brep_shell_exact_volume(&hol) - 784.0) < 1e-9);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &hol, &outer, &inner) == BREP_OK);
#ifdef BREP_PBT_TEST_HAS_MINK_STEP
        record_step_case(&hol, step_dir, "pbt_hollow_void", 784.0, 1, 1e-5, true, true);
#endif
        brep_witness_free(&wit);
        brep_shell_free(&hol);
        brep_shell_free(&outer); brep_shell_free(&inner);
    }

    /* R8. 10^-9 exact sliver ([0,1]^3 \ [0, 1 - 10^-9]x[0,1]^2) + FreeCAD 10^-3 thin-wall STEP */
    {
        const i64 G = 1000000000LL;
        BrepShell b1, b2, slv;
        make_big_box(&b1, 0, 0, 0, G, G, G, G);
        make_big_box(&b2, 0, 0, 0, G - 1LL, G, G, G);
        BrepBoolWitness wit;
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        CHECK(brep_boolean_exec(&ctx, &slv, &wit, &b1, &b2, BREP_OP_DIFFERENCE) == BREP_OK);
        CHECK(ctx.x64_stats.pbt_calls > pbt_before);
        /* Double-precision Gauss-Green on [1-1e-9, 1] subtracts O(1) terms (1 ULP ~ 1.1e-16);
         * check double volume within 1e-15 AND exact rational vertex thickness == 1/10^9! */
        CHECK(fabs(brep_shell_exact_volume(&slv) - 1e-9) < 1e-15);
        CHECK(slv.n_faces == 6u);
        BrepBigRat xmin, xmax, dx, exp_dx;
        br_init(&xmin); br_init(&xmax); br_init(&dx); br_init(&exp_dx);
        br_set_i64(&exp_dx, 1, G);
        bool have_x = false;
        for (u32 vi = 0u; vi < slv.n_gverts; vi++) {
            CHECK(slv.gverts[vi].x.is_nf);
            const BrepBigRat *vx = &slv.gverts[vi].x.val.c[0];
            if (!have_x) { br_copy(&xmin, vx); br_copy(&xmax, vx); have_x = true; }
            else {
                if (br_cmp(vx, &xmin) < 0) br_copy(&xmin, vx);
                if (br_cmp(vx, &xmax) > 0) br_copy(&xmax, vx);
            }
        }
        CHECK(have_x);
        br_sub(&dx, &xmax, &xmin);
        CHECK(br_cmp(&dx, &exp_dx) == 0);
        br_clear(&xmin); br_clear(&xmax); br_clear(&dx); br_clear(&exp_dx);
        BrepCertReport rep;
        CHECK(brep_cert_check(&ctx, &rep, &wit, &slv, &b1, &b2) == BREP_OK);
        brep_witness_free(&wit); brep_shell_free(&slv);
        brep_shell_free(&b1); brep_shell_free(&b2);

        /* Thin 1e-3 mm sliver box (above OCCT 1e-7 confusion tol) exported to FreeCAD STEP */
        BrepShell s1, s2, s_out;
        make_big_box(&s1, 0, 0, 0, 1000, 1000, 1000, 1000);
        make_big_box(&s2, 0, 0, 0,  999, 1000, 1000, 1000);
        brep_shell_init(&s_out, BREP_NF_Q); brep_witness_init(&wit);
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &s_out, &wit, &s1, &s2, BREP_OP_DIFFERENCE));
        CHECK(fabs(brep_shell_exact_volume(&s_out) - 1e-3) < 1e-12);
        CHECK(brep_cert_check(&ctx, &rep, &wit, &s_out, &s1, &s2) == BREP_OK);
        record_step_case(&s_out, step_dir, "pbt_thin_sliver", 1e-3, 1, 1e-3, false, true);
        brep_witness_free(&wit); brep_shell_free(&s_out);
        brep_shell_free(&s1); brep_shell_free(&s2);
    }

    /* R9 [P1-2]. Chained 4-step oblique >2^64 (3-limb S = 2^66) cuts + mm-scale FreeCAD STEP */
    {
        BrepBigRat s3l, p33;
        br_init(&s3l); br_init(&p33);
        br_set_i64(&p33, 1LL << 33, 1);
        br_mul(&s3l, &p33, &p33); /* 2^66 = 73786976294838206464 (3 base-2^32 limbs!) */
        CHECK(s3l.num.len == 3u);
        run_chained_4step_oblique(&ctx, &s3l, NULL, NULL);
        br_clear(&s3l); br_clear(&p33);

        /* Large-coord scale 10^6 mm STEP + 16 mm chained 4-step oblique cuts STEP */
        BrepBigRat s16 = mk_rat_i64(16, 1);
        run_chained_4step_oblique(&ctx, &s16, step_dir, "pbt_chained_4step_oblique");
        br_clear(&s16);

        BrepShell lb1, lb2, lbu;
        make_big_box(&lb1, 0, 0, 0, 1000000, 1000000, 1000000, 1);
        make_big_box(&lb2, 500000, 500000, 0, 1500000, 1500000, 1000000, 1);
        BrepBoolWitness wit; BrepCertReport rep;
        CHECK(brep_boolean_exec(&ctx, &lbu, &wit, &lb1, &lb2, BREP_OP_UNION) == BREP_OK);
        CHECK(brep_cert_check(&ctx, &rep, &wit, &lbu, &lb1, &lb2) == BREP_OK);
        record_step_case(&lbu, step_dir, "pbt_large_coord_1e6_union", 1.75e18, 1, 1e-4, false, true);
        brep_witness_free(&wit); brep_shell_free(&lbu);
        brep_shell_free(&lb1); brep_shell_free(&lb2);
    }

    /* R10 [P1-1]. Unsorted 2-hole plate: force loops[1] (umax=2) BEFORE loops[2] (umax=6) */
    {
        BrepShell plate, h1, h2, p1, p2, cut, out;
        make_big_box(&plate, 0, 0, 0, 10, 10, 2, 1);
        make_big_box(&h1, 1, 2, -1, 2, 8, 3, 1); /* u_max = 2, vol = 12 */
        make_big_box(&h2, 4, 2, -1, 6, 8, 3, 1); /* u_max = 6, vol = 24 */
        BrepBoolWitness w1, w2, w3; BrepCertReport rep;
        CHECK(brep_boolean_exec(&ctx, &p1, &w1, &plate, &h1, BREP_OP_DIFFERENCE) == BREP_OK);
        CHECK(brep_boolean_exec(&ctx, &p2, &w2, &p1, &h2, BREP_OP_DIFFERENCE) == BREP_OK);
        brep_witness_free(&w1); brep_witness_free(&w2);
        brep_shell_free(&plate); brep_shell_free(&h1); brep_shell_free(&h2); brep_shell_free(&p1);

        /* Explicitly enforce unsorted hole order: loops[1] max_u < loops[2] max_u! */
        u32 n_2hole_faces = 0u;
        for (u32 fi = 0u; fi < p2.n_faces; fi++) {
            BrepFace *f = &p2.faces[fi];
            if (f->n_loops == 3u) {
                n_2hole_faces++;
                BrepBigRat umax1, umax2;
                br_init(&umax1); br_init(&umax2);
                br_copy(&umax1, &f->loops[1].segs[0].u0.val.c[0]);
                for (u32 i = 1u; i < f->loops[1].n_segs; i++)
                    if (br_cmp(&f->loops[1].segs[i].u0.val.c[0], &umax1) > 0)
                        br_copy(&umax1, &f->loops[1].segs[i].u0.val.c[0]);
                br_copy(&umax2, &f->loops[2].segs[0].u0.val.c[0]);
                for (u32 i = 1u; i < f->loops[2].n_segs; i++)
                    if (br_cmp(&f->loops[2].segs[i].u0.val.c[0], &umax2) > 0)
                        br_copy(&umax2, &f->loops[2].segs[i].u0.val.c[0]);
                if (br_cmp(&umax1, &umax2) > 0) {
                    BrepUvLoop tmp_lp = f->loops[1];
                    f->loops[1] = f->loops[2];
                    f->loops[2] = tmp_lp;
                }
                br_clear(&umax1); br_clear(&umax2);
            }
        }
        CHECK(n_2hole_faces == 2u);
        CHECK(brep_shell_finalize(&p2) == BREP_OK);

        make_big_box(&cut, 0, 0, 0, 10, 5, 2, 1); /* removes y in [0, 5] -> half of plate = 82! */
        brep_shell_init(&out, BREP_NF_Q); brep_witness_init(&w3);
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &out, &w3, &p2, &cut, BREP_OP_DIFFERENCE));
        CHECK(fabs(brep_shell_exact_volume(&out) - 82.0) < 1e-9);
        CHECK(brep_cert_check(&ctx, &rep, &w3, &out, &p2, &cut) == BREP_OK);
        record_step_case(&out, step_dir, "pbt_unsorted_2hole_plate", 82.0, 1, 1e-5, false, true);
        brep_witness_free(&w3); brep_shell_free(&out);
        brep_shell_free(&p2); brep_shell_free(&cut);
    }

    /* R11 [P0-2]. Inverted input shell MUST be rejected fail-closed with 0 pbt_calls! */
    {
        BrepShell invA, bB, outC;
        make_big_box(&invA, 1, 1, 1, 3, 3, 3, 1);
        make_big_box(&bB, 2, 2, 2, 4, 4, 4, 1);
        CHECK(brep_corrupt_invert_shell(&invA) == BREP_OK);
        BrepBoolWitness wit;
        brep_shell_init(&outC, BREP_NF_Q); brep_witness_init(&wit);
        u64 pbt_before = ctx.x64_stats.pbt_calls;
        CHECK(!brep_boolean_exec_poly_bool_total(&ctx, &outC, &wit, &invA, &bB, BREP_OP_UNION));
        CHECK(ctx.x64_stats.pbt_calls == pbt_before);
        CHECK(!brep_boolean_exec_poly_bool_total(&ctx, &outC, &wit, &bB, &invA, BREP_OP_UNION));
        CHECK(ctx.x64_stats.pbt_calls == pbt_before);
        brep_witness_free(&wit); brep_shell_free(&outC);
        brep_shell_free(&invA); brep_shell_free(&bB);
    }

    /* R12 [P0-4]. Split-root coplanar child_pos witness completeness: non-convex L-shape + box
     * whose coplanar face spans both child_neg and child_pos subtrees -> exact parent UV area sum! */
    {
        const i64 lxs[6] = { 0, 4, 4, 2, 2, 0 };
        const i64 lys[6] = { 0, 0, 2, 2, 4, 4 };
        BrepShell lsh, bx, out;
        CHECK(brep_make_extruded_poly_z_i64(&lsh, lxs, lys, 6u, 0, 2) == BREP_OK); /* vol 24 */
        make_big_box(&bx, 0, 1, 0, 4, 3, 2, 1); /* vol 16; overlap [0,2]x[1,3] + [2,4]x[1,2] = 12 */
        BrepBoolWitness wit; BrepCertReport rep;
        brep_shell_init(&out, BREP_NF_Q); brep_witness_init(&wit);
        CHECK(brep_boolean_exec_poly_bool_total(&ctx, &out, &wit, &lsh, &bx, BREP_OP_UNION));
        CHECK(fabs(brep_shell_exact_volume(&out) - 28.0) < 1e-9);
        CHECK(brep_cert_check(&ctx, &rep, &wit, &out, &lsh, &bx) == BREP_OK);

        /* Verify exact parent UV area conservation across ALL faces of shA and shB! */
        const BrepShell *shs[2] = { &lsh, &bx };
        for (u32 side = 0u; side < 2u; side++) {
            const BrepShell *src = shs[side];
            for (u32 fi = 0u; fi < src->n_faces; fi++) {
                BrepBigRat orig_a2, sum_a2, tmp_a2;
                br_init(&orig_a2); br_init(&sum_a2); br_init(&tmp_a2);
                br_set_i64(&orig_a2, 0, 1); br_set_i64(&sum_a2, 0, 1);
                for (u32 l = 0u; l < src->faces[fi].n_loops; l++) {
                    uv_loop_signed_area2_rat(&tmp_a2, &src->faces[fi].loops[l]);
                    br_add(&orig_a2, &orig_a2, &tmp_a2);
                }
                for (u32 si = 0u; si < wit.n_subfaces; si++) {
                    const BrepSubFaceWit *sw = &wit.subfaces[si];
                    if (sw->origin_shell != side || sw->origin_face != fi) continue;
                    uv_loop_signed_area2_rat(&tmp_a2, &sw->loops[0]);
                    CHECK(tmp_a2.num.sign > 0);
                    br_add(&sum_a2, &sum_a2, &tmp_a2);
                }
                CHECK(br_cmp(&sum_a2, &orig_a2) == 0);
                br_clear(&orig_a2); br_clear(&sum_a2); br_clear(&tmp_a2);
            }
        }
        record_step_case(&out, step_dir, "pbt_coplanar_lshape_union", 28.0, 1, 1e-5, false, true);
        brep_witness_free(&wit); brep_shell_free(&out);
        brep_shell_free(&lsh); brep_shell_free(&bx);
    }

    write_pbt_manifest(step_dir);

    char sbuf[512];
    brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
    printf("  [live runtime] %s\n", sbuf);
}
#endif

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) step_dir = argv[++i];
    }
#ifdef BREP_PBT_TEST_WEAK_LINK
    (void)step_dir;
    test_weak_link_fallback();
    printf("PASS: verified_poly_bool_total_weaklink_test (%d checks, 0 NULL-call crashes)\n",
           g_checks);
#else
    test_bigint_core();
    test_homogeneous_geom();
    test_sh_split_and_seam_cancel();
    test_total_bsp_booleans();
    test_pinch_edge_and_cellular_shells();
    test_midbsp_gcd_and_hom_reduce();
    test_arbitrary_depth_nesting_and_bool_mask();
#ifdef BREP_PBT_TEST_RUNTIME
    test_live_runtime_integration(step_dir);
#else
    (void)step_dir;
#endif
    printf("PASS: verified_poly_bool_total_test (%d live verified x86-64 checks, 20/20 exports)\n",
           g_checks);
#endif
    return 0;
}
