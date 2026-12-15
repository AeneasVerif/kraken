/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit Test for ALL 11 Kernel-Verified Phase-3b 2D Line+Conic DCEL
 * Arrangement & Coplanar Cap-Merge Checkers emitted by scripts/EmitBRepCertsAsm.lean
 * (--target dcel2d_cert, from NativeBRepDcel2D.brepDcel2DReal):
 *   1. leanqbe_brep_dcel2d_angle_lt
 *   2. leanqbe_brep_dcel2d_check_one_cycle
 *   3. leanqbe_brep_dcel2d_check_vertex_star
 *   4. leanqbe_brep_dcel2d_check_twins
 *   5. leanqbe_brep_dcel2d_check_cycles
 *   6. leanqbe_brep_dcel2d_check_cyclic_order
 *   7. leanqbe_brep_dcel2d_check_euler_components
 *   8. leanqbe_brep_dcel2d_check_merge_seams
 *   9. leanqbe_brep_dcel2d_check_coplanar_merge
 *  10. leanqbe_brep_dcel2d_check_face_cycles
 *  11. leanqbe_brep_dcel2d_check_all
 *
 * Exercises positive coplanar circular/elliptic cap-merge arrangements (UNION/INTER/DIFF,
 * disconnected conic hole, tangent curvature tie-breaking) AND adversarial Cond4 naked-HE,
 * inverted-winding, pure-line digon, duplicate-cycle, duplicate-star, bad-Euler, and
 * dropped-face-alias counterexamples live under -O3 and ASan+UBSan+LSan!
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BREP_OK            1ULL
#define BREP_ERR_CERT_FAIL 6ULL

#define BREP_OP_UNION 0ULL
#define BREP_OP_INTER 1ULL
#define BREP_OP_DIFF  2ULL

#define BREP_DCEL2D_HE_ACTIVE      1u
#define BREP_DCEL2D_HE_CONIC       2u
#define BREP_DCEL2D_HE_OUTER_CYCLE 4u
#define BREP_DCEL2D_HE_MERGED_SEAM 8u

#define BREP_DCEL2D_CYC_HAS_CONIC  1u
#define BREP_DCEL2D_CYC_UNBOUNDED  2u

typedef struct {
    uint32_t v_from;
    uint32_t v_to;
    uint32_t twin;
    uint32_t next;
    uint32_t prev;
    uint32_t face_id;
    uint32_t curve_id;
    uint32_t flags;
} BrepDcel2DHe;

_Static_assert(sizeof(BrepDcel2DHe) == 32, "BrepDcel2DHe must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DHe, v_from) == 0, "BrepDcel2DHe.v_from");
_Static_assert(offsetof(BrepDcel2DHe, v_to) == 4, "BrepDcel2DHe.v_to");
_Static_assert(offsetof(BrepDcel2DHe, twin) == 8, "BrepDcel2DHe.twin");
_Static_assert(offsetof(BrepDcel2DHe, next) == 12, "BrepDcel2DHe.next");
_Static_assert(offsetof(BrepDcel2DHe, prev) == 16, "BrepDcel2DHe.prev");
_Static_assert(offsetof(BrepDcel2DHe, face_id) == 20, "BrepDcel2DHe.face_id");
_Static_assert(offsetof(BrepDcel2DHe, curve_id) == 24, "BrepDcel2DHe.curve_id");
_Static_assert(offsetof(BrepDcel2DHe, flags) == 28, "BrepDcel2DHe.flags");

typedef struct {
    uint32_t face_id;
    uint32_t rep_he;
    uint32_t cycle_len;
    uint32_t orient;
    uint32_t enclosed_face;
    uint32_t flags;
    uint32_t he_offset;
    uint32_t comp_id;
} BrepDcel2DCycle;

_Static_assert(sizeof(BrepDcel2DCycle) == 32, "BrepDcel2DCycle must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DCycle, face_id) == 0, "BrepDcel2DCycle.face_id");
_Static_assert(offsetof(BrepDcel2DCycle, rep_he) == 4, "BrepDcel2DCycle.rep_he");
_Static_assert(offsetof(BrepDcel2DCycle, cycle_len) == 8, "BrepDcel2DCycle.cycle_len");
_Static_assert(offsetof(BrepDcel2DCycle, orient) == 12, "BrepDcel2DCycle.orient");
_Static_assert(offsetof(BrepDcel2DCycle, enclosed_face) == 16, "BrepDcel2DCycle.enclosed_face");
_Static_assert(offsetof(BrepDcel2DCycle, flags) == 20, "BrepDcel2DCycle.flags");
_Static_assert(offsetof(BrepDcel2DCycle, he_offset) == 24, "BrepDcel2DCycle.he_offset");
_Static_assert(offsetof(BrepDcel2DCycle, comp_id) == 28, "BrepDcel2DCycle.comp_id");

typedef struct {
    uint64_t vert_id;
    uint64_t he_id;
    uint64_t star_first;
    uint64_t star_deg;
    int64_t  tx;
    int64_t  ty;
    int64_t  kappa;
    uint64_t pad;
} BrepDcel2DStarEntry;

_Static_assert(sizeof(BrepDcel2DStarEntry) == 64, "BrepDcel2DStarEntry must be 64 bytes");
_Static_assert(offsetof(BrepDcel2DStarEntry, vert_id) == 0, "BrepDcel2DStarEntry.vert_id");
_Static_assert(offsetof(BrepDcel2DStarEntry, he_id) == 8, "BrepDcel2DStarEntry.he_id");
_Static_assert(offsetof(BrepDcel2DStarEntry, star_first) == 16, "BrepDcel2DStarEntry.star_first");
_Static_assert(offsetof(BrepDcel2DStarEntry, star_deg) == 24, "BrepDcel2DStarEntry.star_deg");
_Static_assert(offsetof(BrepDcel2DStarEntry, tx) == 32, "BrepDcel2DStarEntry.tx");
_Static_assert(offsetof(BrepDcel2DStarEntry, ty) == 40, "BrepDcel2DStarEntry.ty");
_Static_assert(offsetof(BrepDcel2DStarEntry, kappa) == 48, "BrepDcel2DStarEntry.kappa");
_Static_assert(offsetof(BrepDcel2DStarEntry, pad) == 56, "BrepDcel2DStarEntry.pad");

typedef struct {
    uint64_t n_verts;
    uint64_t n_he;
    uint64_t n_faces;
    uint64_t n_cycles;
    uint64_t n_components;
    uint64_t pad0;
    uint64_t pad1;
    uint64_t pad2;
} BrepDcel2DEuler;

_Static_assert(sizeof(BrepDcel2DEuler) == 64, "BrepDcel2DEuler must be 64 bytes");
_Static_assert(offsetof(BrepDcel2DEuler, n_verts) == 0, "BrepDcel2DEuler.n_verts");
_Static_assert(offsetof(BrepDcel2DEuler, n_he) == 8, "BrepDcel2DEuler.n_he");
_Static_assert(offsetof(BrepDcel2DEuler, n_faces) == 16, "BrepDcel2DEuler.n_faces");
_Static_assert(offsetof(BrepDcel2DEuler, n_cycles) == 24, "BrepDcel2DEuler.n_cycles");
_Static_assert(offsetof(BrepDcel2DEuler, n_components) == 32, "BrepDcel2DEuler.n_components");
_Static_assert(offsetof(BrepDcel2DEuler, pad0) == 40, "BrepDcel2DEuler.pad0");
_Static_assert(offsetof(BrepDcel2DEuler, pad1) == 48, "BrepDcel2DEuler.pad1");
_Static_assert(offsetof(BrepDcel2DEuler, pad2) == 56, "BrepDcel2DEuler.pad2");

typedef struct {
    uint32_t face_id;
    uint32_t in_a;
    uint32_t in_b;
    uint32_t kept;
    uint32_t merged_face_id;
    uint32_t is_unbounded;
    uint32_t surf_id;
    uint32_t orient_bit;
} BrepDcel2DMergeEntry;

_Static_assert(sizeof(BrepDcel2DMergeEntry) == 32, "BrepDcel2DMergeEntry must be 32 bytes");
_Static_assert(offsetof(BrepDcel2DMergeEntry, face_id) == 0, "BrepDcel2DMergeEntry.face_id");
_Static_assert(offsetof(BrepDcel2DMergeEntry, in_a) == 4, "BrepDcel2DMergeEntry.in_a");
_Static_assert(offsetof(BrepDcel2DMergeEntry, in_b) == 8, "BrepDcel2DMergeEntry.in_b");
_Static_assert(offsetof(BrepDcel2DMergeEntry, kept) == 12, "BrepDcel2DMergeEntry.kept");
_Static_assert(offsetof(BrepDcel2DMergeEntry, merged_face_id) == 16,
               "BrepDcel2DMergeEntry.merged_face_id");
_Static_assert(offsetof(BrepDcel2DMergeEntry, is_unbounded) == 20,
               "BrepDcel2DMergeEntry.is_unbounded");
_Static_assert(offsetof(BrepDcel2DMergeEntry, surf_id) == 24, "BrepDcel2DMergeEntry.surf_id");
_Static_assert(offsetof(BrepDcel2DMergeEntry, orient_bit) == 28,
               "BrepDcel2DMergeEntry.orient_bit");

extern uint64_t leanqbe_brep_dcel2d_angle_lt(const BrepDcel2DStarEntry *a,
                                             const BrepDcel2DStarEntry *b);
extern uint64_t leanqbe_brep_dcel2d_check_one_cycle(const BrepDcel2DHe *hes,
                                                    uint64_t n_he,
                                                    const BrepDcel2DCycle *cyc);
extern uint64_t leanqbe_brep_dcel2d_check_vertex_star(const BrepDcel2DHe *hes,
                                                      uint64_t n_he,
                                                      const BrepDcel2DStarEntry *stars,
                                                      uint64_t pos, uint64_t deg, uint64_t v);
extern uint64_t leanqbe_brep_dcel2d_check_twins(const BrepDcel2DHe *hes, uint64_t n_he,
                                                uint64_t n_verts, uint64_t n_faces);
extern uint64_t leanqbe_brep_dcel2d_check_cycles(const BrepDcel2DHe *hes, uint64_t n_he,
                                                 const BrepDcel2DCycle *cycles, uint64_t n_cycles,
                                                 uint64_t n_faces, uint64_t n_comp);
extern uint64_t leanqbe_brep_dcel2d_check_cyclic_order(const BrepDcel2DHe *hes, uint64_t n_he,
                                                       const BrepDcel2DStarEntry *stars,
                                                       uint64_t n_verts);
extern uint64_t leanqbe_brep_dcel2d_check_euler_components(const BrepDcel2DEuler *eu,
                                                           const BrepDcel2DCycle *cycles,
                                                           uint64_t n_cycles);
extern uint64_t leanqbe_brep_dcel2d_check_merge_seams(const BrepDcel2DMergeEntry *faces,
                                                      uint64_t n_faces,
                                                      const BrepDcel2DHe *hes, uint64_t n_he);
extern uint64_t leanqbe_brep_dcel2d_check_coplanar_merge(const BrepDcel2DMergeEntry *faces,
                                                         uint64_t n_faces,
                                                         const BrepDcel2DHe *hes, uint64_t n_he,
                                                         uint64_t op);
extern uint64_t leanqbe_brep_dcel2d_check_face_cycles(const BrepDcel2DCycle *cycles,
                                                      uint64_t n_cycles,
                                                      const BrepDcel2DMergeEntry *faces,
                                                      uint64_t n_faces);
extern uint64_t leanqbe_brep_dcel2d_check_all(const BrepDcel2DEuler *eu,
                                              const BrepDcel2DHe *hes,
                                              const BrepDcel2DCycle *cycles,
                                              const BrepDcel2DStarEntry *stars,
                                              const BrepDcel2DMergeEntry *faces,
                                              uint64_t op);

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *name) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", name);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", name);
    }
}

/* ============================================================================
 * 1. Exact CCW Cyclic Angle + Curvature Tie-Breaker Order (angle_lt)
 * ============================================================================ */
static void test_angle_lt(void) {
    printf("\n=== [1/4] brep_dcel2d_angle_lt (CCW half-plane + cross + kappa) ===\n");
    const BrepDcel2DStarEntry ring[8] = {
        { 0, 0, 0, 8,  1,  0, 0, 0 },
        { 0, 1, 0, 8,  1,  1, 0, 0 },
        { 0, 2, 0, 8,  0,  1, 0, 0 },
        { 0, 3, 0, 8, -1,  1, 0, 0 },
        { 0, 4, 0, 8, -1,  0, 0, 0 },
        { 0, 5, 0, 8, -1, -1, 0, 0 },
        { 0, 6, 0, 8,  0, -1, 0, 0 },
        { 0, 7, 0, 8,  1, -1, 0, 0 }
    };
    int all_strict = 1;
    for (int i = 0; i < 8; i++) {
        if (leanqbe_brep_dcel2d_angle_lt(&ring[i], &ring[i]) != 0ULL) all_strict = 0;
        for (int j = i + 1; j < 8; j++) {
            if (leanqbe_brep_dcel2d_angle_lt(&ring[i], &ring[j]) != 1ULL) all_strict = 0;
            if (leanqbe_brep_dcel2d_angle_lt(&ring[j], &ring[i]) != 0ULL) all_strict = 0;
        }
    }
    check(all_strict, "A1.1 8-direction CCW ring strict total order (irrefl + asymm + trans)");

    /* Tangent line + conics sharing tangent (1000, 500) with distinct signed curvatures */
    BrepDcel2DStarEntry c_neg  = { 0, 0, 0, 3, 1000, 500, -5, 0 };
    BrepDcel2DStarEntry c_line = { 0, 1, 0, 3, 2000, 1000, 0, 0 }; /* collinear 2x scaled */
    BrepDcel2DStarEntry c_pos  = { 0, 2, 0, 3, 1000, 500,  7, 0 };
    check(leanqbe_brep_dcel2d_angle_lt(&c_neg, &c_line) == 1ULL &&
          leanqbe_brep_dcel2d_angle_lt(&c_line, &c_pos) == 1ULL &&
          leanqbe_brep_dcel2d_angle_lt(&c_neg, &c_pos) == 1ULL &&
          leanqbe_brep_dcel2d_angle_lt(&c_pos, &c_neg) == 0ULL,
          "A1.2 tangent conics + line resolved strictly by signed curvature kappa (-5 < 0 < +7)");
}

/* ============================================================================
 * 2. Positive Coplanar Circular Cap Split & Merged via UNION/DIFF (V=2,E=3,F=3,C=1)
 * ============================================================================ */
static void test_circular_cap_merge(void) {
    printf("\n=== [2/4] Coplanar Circular Cap Split & Merge (UNION + DIFF + Adversarial) ===\n");
    const uint32_t fl_conic_in  = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_CONIC |
                                  BREP_DCEL2D_HE_OUTER_CYCLE;
    const uint32_t fl_conic_out = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_CONIC;
    const uint32_t fl_seam      = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_OUTER_CYCLE |
                                  BREP_DCEL2D_HE_MERGED_SEAM;

    BrepDcel2DEuler eu = { 2, 6, 3, 3, 1, 0, 0, 0 };
    BrepDcel2DHe hes[6] = {
        /* 0: v0->v1 lower arc, face 1 (bottom half-disk) */
        { 0, 1, 1, 4, 4, 1, 10, fl_conic_in },
        /* 1: v1->v0 lower arc twin, face 0 (unbounded) */
        { 1, 0, 0, 3, 3, 0, 10, fl_conic_out },
        /* 2: v1->v0 upper arc, face 2 (top half-disk) */
        { 1, 0, 3, 5, 5, 2, 11, fl_conic_in },
        /* 3: v0->v1 upper arc twin, face 0 (unbounded) */
        { 0, 1, 2, 1, 1, 0, 11, fl_conic_out },
        /* 4: v1->v0 horizontal chord, face 1 (MERGED_SEAM) */
        { 1, 0, 5, 0, 0, 1, 12, fl_seam },
        /* 5: v0->v1 horizontal chord twin, face 2 (MERGED_SEAM) */
        { 0, 1, 4, 2, 2, 2, 12, fl_seam }
    };
    BrepDcel2DCycle cycles[3] = {
        /* rep_he strictly sorted: 0 < 1 < 2 */
        { 1, 0, 2, 1, 1, BREP_DCEL2D_CYC_HAS_CONIC, 0, 0 },
        { 0, 1, 2, 0, 0, BREP_DCEL2D_CYC_HAS_CONIC | BREP_DCEL2D_CYC_UNBOUNDED, 2, 0 },
        { 2, 2, 2, 1, 2, BREP_DCEL2D_CYC_HAS_CONIC, 4, 0 }
    };
    BrepDcel2DStarEntry stars[6] = {
        /* v0: HE 5 (+1,0), HE 3 (0,+1), HE 0 (0,-1) */
        { 0, 5, 0, 3,  1,  0, 0, 0 },
        { 0, 3, 0, 3,  0,  1, 0, 0 },
        { 0, 0, 0, 3,  0, -1, 0, 0 },
        /* v1: HE 2 (0,+1), HE 4 (-1,0), HE 1 (0,-1) */
        { 1, 2, 3, 3,  0,  1, 0, 0 },
        { 1, 4, 3, 3, -1,  0, 0, 0 },
        { 1, 1, 3, 3,  0, -1, 0, 0 }
    };
    /* UNION of bottom half-disk (A) and top half-disk (B) merged into canonical face 1 */
    BrepDcel2DMergeEntry faces[3] = {
        { 0, 0, 0, 0, 0, 1, 42, 0 },
        { 1, 1, 0, 1, 1, 0, 42, 0 },
        { 2, 0, 1, 1, 1, 0, 42, 0 }
    };

    check(leanqbe_brep_dcel2d_check_one_cycle(hes, 6, &cycles[0]) == 1ULL &&
          leanqbe_brep_dcel2d_check_one_cycle(hes, 6, &cycles[1]) == 1ULL &&
          leanqbe_brep_dcel2d_check_one_cycle(hes, 6, &cycles[2]) == 1ULL,
          "C2.1 check_one_cycle accepts all 3 conic-digon cycles");
    check(leanqbe_brep_dcel2d_check_vertex_star(hes, 6, stars, 0, 3, 0) == 1ULL &&
          leanqbe_brep_dcel2d_check_vertex_star(hes, 6, stars, 3, 3, 1) == 1ULL,
          "C2.2 check_vertex_star accepts both degree-3 CCW conic+chord stars");
    check(leanqbe_brep_dcel2d_check_twins(hes, 6, 2, 3) == BREP_OK,
          "C2.3 check_twins accepts 6-HE circular cap split");
    check(leanqbe_brep_dcel2d_check_cycles(hes, 6, cycles, 3, 3, 1) == BREP_OK,
          "C2.4 check_cycles accepts sorted canonical-min 3-cycle partition");
    check(leanqbe_brep_dcel2d_check_cyclic_order(hes, 6, stars, 2) == BREP_OK,
          "C2.5 check_cyclic_order accepts full 6-HE vertex-star bijection");
    check(leanqbe_brep_dcel2d_check_euler_components(&eu, cycles, 3) == BREP_OK,
          "C2.6 check_euler_components verifies V=2,E=3,F=3,C=1 (V-E+F=1+C)");
    check(leanqbe_brep_dcel2d_check_merge_seams(faces, 3, hes, 6) == BREP_OK,
          "C2.7 check_merge_seams verifies symmetric chord MERGED_SEAM cancellation");
    check(leanqbe_brep_dcel2d_check_coplanar_merge(faces, 3, hes, 6, BREP_OP_UNION) == BREP_OK,
          "C2.8 check_coplanar_merge accepts UNION coplanar circular cap merge");
    check(leanqbe_brep_dcel2d_check_face_cycles(cycles, 3, faces, 3) == BREP_OK,
          "C2.8b check_face_cycles verifies 1-to-1 bounded-face <-> CCW cycle bijection");
    check(leanqbe_brep_dcel2d_check_all(&eu, hes, cycles, stars, faces, BREP_OP_UNION) == BREP_OK,
          "C2.9 check_all accepts full coplanar circular cap UNION arrangement");

    /* Verify DIFF (A \ B) keeps only face 1, drops face 2, and unmarks chord seam */
    BrepDcel2DHe hes_diff[6];
    BrepDcel2DMergeEntry faces_diff[3];
    memcpy(hes_diff, hes, sizeof(hes));
    memcpy(faces_diff, faces, sizeof(faces));
    hes_diff[4].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    hes_diff[5].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    faces_diff[2].kept = 0;
    faces_diff[2].merged_face_id = 2;
    check(leanqbe_brep_dcel2d_check_all(&eu, hes_diff, cycles, stars, faces_diff,
                                        BREP_OP_DIFF) == BREP_OK,
          "C2.10 check_all accepts DIFF circular cap without seam merge");

    /* --- Adversarial Counterexamples --- */
    BrepDcel2DHe bad_hes[6];
    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[5].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM; /* Cond4 asymmetric naked seam! */
    check(leanqbe_brep_dcel2d_check_twins(bad_hes, 6, 2, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_merge_seams(faces, 3, bad_hes, 6) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, bad_hes, cycles, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-1 [Cond4 naked HE] rejects asymmetric MERGED_SEAM flag");

    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[4].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    bad_hes[5].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM; /* Missing seam cancellation on merged faces */
    check(leanqbe_brep_dcel2d_check_merge_seams(faces, 3, bad_hes, 6) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, bad_hes, cycles, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-2 rejects uncancelled interior seam between merged surviving faces");

    BrepDcel2DMergeEntry bad_faces[3];
    memcpy(bad_faces, faces, sizeof(faces));
    bad_faces[0].merged_face_id = 1; /* Dropped unbounded face aliases surviving face 1! */
    check(leanqbe_brep_dcel2d_check_coplanar_merge(bad_faces, 3, hes, 6,
                                                   BREP_OP_UNION) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, hes, cycles, stars, bad_faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-3 rejects dropped face aliasing surviving merged_face_id");

    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[1].twin = 2; /* Broken twin involution */
    check(leanqbe_brep_dcel2d_check_twins(bad_hes, 6, 2, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, bad_hes, cycles, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-4 rejects broken twin involution");

    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[0].flags &= ~BREP_DCEL2D_HE_CONIC; /* Pure-line 2-edge digon cheat! */
    bad_hes[1].flags &= ~BREP_DCEL2D_HE_CONIC;
    check(leanqbe_brep_dcel2d_check_one_cycle(bad_hes, 6, &cycles[0]) == 0ULL &&
          leanqbe_brep_dcel2d_check_cycles(bad_hes, 6, cycles, 3, 3, 1) == BREP_ERR_CERT_FAIL,
          "ADV-5 rejects pure-line 2-edge digon cycle (violates >=3 line rule)");

    BrepDcel2DCycle bad_cyc[3];
    memcpy(bad_cyc, cycles, sizeof(cycles));
    bad_cyc[2] = cycles[0];
    bad_cyc[2].he_offset = 4; /* Duplicate cycle covering orbit 0 twice */
    check(leanqbe_brep_dcel2d_check_cycles(hes, 6, bad_cyc, 3, 3, 1) == BREP_ERR_CERT_FAIL,
          "ADV-6 rejects duplicate cycle covering same orbit twice");

    BrepDcel2DStarEntry bad_stars[6];
    memcpy(bad_stars, stars, sizeof(stars));
    bad_stars[1] = stars[0]; /* Swap/invert CCW order at v0 */
    bad_stars[0] = stars[1];
    check(leanqbe_brep_dcel2d_check_vertex_star(hes, 6, bad_stars, 0, 3, 0) == 0ULL &&
          leanqbe_brep_dcel2d_check_cyclic_order(hes, 6, bad_stars, 2) == BREP_ERR_CERT_FAIL,
          "ADV-7 rejects inverted CCW vertex star / broken rotation");

    BrepDcel2DEuler bad_eu = eu;
    bad_eu.n_components = 2; /* Breaks V - E + F = 1 + C */
    check(leanqbe_brep_dcel2d_check_euler_components(&bad_eu, cycles, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&bad_eu, hes, cycles, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-8 rejects violated planar Euler-Poincare V - E + F != 1 + C");

    memcpy(bad_faces, faces, sizeof(faces));
    bad_faces[0].in_a = 1;
    bad_faces[0].kept = 1; /* Unbounded face illegally kept */
    check(leanqbe_brep_dcel2d_check_coplanar_merge(bad_faces, 3, hes, 6,
                                                   BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-9 rejects unbounded face marked kept=1");

    /* --- 1P Adversarial Review Exploits (EXPLOIT-1..4 + P2-2 flag spoofs) --- */

    /* EXPLOIT-1: swap is_unbounded between face 0 and face 1 to illegally keep unbounded face 0 */
    BrepDcel2DMergeEntry exp1_faces[3] = {
        { 0, 1, 0, 1, 0, 0, 42, 0 },
        { 1, 0, 0, 0, 1, 1, 42, 0 },
        { 2, 0, 1, 1, 2, 0, 42, 0 }
    };
    BrepDcel2DHe exp1_hes[6];
    memcpy(exp1_hes, hes, sizeof(hes));
    exp1_hes[4].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    exp1_hes[5].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    check(leanqbe_brep_dcel2d_check_face_cycles(cycles, 3, exp1_faces, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, exp1_hes, cycles, stars, exp1_faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "EXPLOIT-1 [P1-1] rejects swapping is_unbounded between face 0 and face 1");

    /* EXPLOIT-2: assign two CCW cycles to same face_id (1), leaving phantom face 2 with 0 HEs */
    BrepDcel2DHe exp2_hes[6];
    BrepDcel2DCycle exp2_cyc[3];
    memcpy(exp2_hes, hes, sizeof(hes));
    memcpy(exp2_cyc, cycles, sizeof(cycles));
    exp2_hes[2].face_id = 1;
    exp2_hes[5].face_id = 1;
    exp2_hes[4].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    exp2_hes[5].flags &= ~BREP_DCEL2D_HE_MERGED_SEAM;
    exp2_cyc[2].face_id = 1;
    exp2_cyc[2].enclosed_face = 1;
    check(leanqbe_brep_dcel2d_check_face_cycles(exp2_cyc, 3, faces, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, exp2_hes, exp2_cyc, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "EXPLOIT-2 [P1-1] rejects duplicate CCW face_id leaving phantom face 2");

    /* EXPLOIT-3: clear CYC_UNBOUNDED on all cycles (disguising unbounded CW cycle as hole) */
    BrepDcel2DCycle exp3_cyc[3];
    memcpy(exp3_cyc, cycles, sizeof(cycles));
    exp3_cyc[1].flags &= ~BREP_DCEL2D_CYC_UNBOUNDED;
    exp3_cyc[1].enclosed_face = 1;
    check(leanqbe_brep_dcel2d_check_face_cycles(exp3_cyc, 3, faces, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, hes, exp3_cyc, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "EXPLOIT-3 [P1-1] rejects clearing CYC_UNBOUNDED on all cycles");

    /* EXPLOIT-4: invert orient between unbounded face 0 (orient=1) and bounded face 1 (orient=0) */
    BrepDcel2DHe exp4_hes[6];
    BrepDcel2DCycle exp4_cyc[3];
    memcpy(exp4_hes, hes, sizeof(hes));
    memcpy(exp4_cyc, cycles, sizeof(cycles));
    exp4_hes[0].flags &= ~BREP_DCEL2D_HE_OUTER_CYCLE;
    exp4_hes[4].flags &= ~BREP_DCEL2D_HE_OUTER_CYCLE;
    exp4_hes[1].flags |= BREP_DCEL2D_HE_OUTER_CYCLE;
    exp4_hes[3].flags |= BREP_DCEL2D_HE_OUTER_CYCLE;
    exp4_cyc[0].orient = 0;
    exp4_cyc[0].flags |= BREP_DCEL2D_CYC_UNBOUNDED;
    exp4_cyc[1].orient = 1;
    exp4_cyc[1].flags &= ~BREP_DCEL2D_CYC_UNBOUNDED;
    check(leanqbe_brep_dcel2d_check_face_cycles(exp4_cyc, 3, faces, 3) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, exp4_hes, exp4_cyc, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "EXPLOIT-4 [P1-1] rejects inverted orient between unbounded and bounded faces");

    /* P2-2a: spoof CYC_HAS_CONIC cleared on a conic cycle */
    BrepDcel2DCycle bad_conic_cyc[3];
    memcpy(bad_conic_cyc, cycles, sizeof(cycles));
    bad_conic_cyc[0].flags &= ~BREP_DCEL2D_CYC_HAS_CONIC;
    check(leanqbe_brep_dcel2d_check_one_cycle(hes, 6, &bad_conic_cyc[0]) == 0ULL &&
          leanqbe_brep_dcel2d_check_all(&eu, hes, bad_conic_cyc, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-10 [P2-2] rejects spoofed CYC_HAS_CONIC flag on conic cycle");

    /* P2-2b: spoof HE_OUTER_CYCLE mismatch against cycle orient */
    memcpy(bad_hes, hes, sizeof(hes));
    bad_hes[0].flags &= ~BREP_DCEL2D_HE_OUTER_CYCLE;
    check(leanqbe_brep_dcel2d_check_one_cycle(bad_hes, 6, &cycles[0]) == 0ULL &&
          leanqbe_brep_dcel2d_check_all(&eu, bad_hes, cycles, stars, faces,
                                        BREP_OP_UNION) == BREP_ERR_CERT_FAIL,
          "ADV-11 [P2-2] rejects HE_OUTER_CYCLE flag mismatching cycle orient");
}

/* ============================================================================
 * 3. Positive Annular Planar Cap with Disconnected Elliptic Hole (C=2, V=6, E=6, F=3)
 * ============================================================================ */
static void test_annular_elliptic_hole(void) {
    printf("\n=== [3/4] Annular Planar Cap with Disconnected Elliptic Hole (C=2, DIFF) ===\n");
    const uint32_t fl_line_in  = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_OUTER_CYCLE;
    const uint32_t fl_line_out = BREP_DCEL2D_HE_ACTIVE;
    const uint32_t fl_ell_in   = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_CONIC |
                                 BREP_DCEL2D_HE_OUTER_CYCLE;
    const uint32_t fl_ell_hole = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_CONIC;

    BrepDcel2DEuler eu = { 6, 12, 3, 4, 2, 0, 0, 0 };
    /* Outer square v0=(0,0), v1=(10,0), v2=(10,10), v3=(0,10)
     * Inner CCW cycle (face 1): 0->1->2->3 (HEs 0,1,2,3)
     * Outer CW cycle (face 0 unbounded): 4<-5<-6<-7 -> next: 4->7->6->5->4
     * Inner ellipse hole v4=(3,5), v5=(7,5):
     *   CCW face 2 (removed bore): HE 8 (4->5 bottom arc), HE 9 (5->4 top arc)
     *   CW hole of face 1:         HE 10 (5->4 bottom twin), HE 11 (4->5 top twin) */
    BrepDcel2DHe hes[12] = {
        { 0, 1, 4,  1,  3, 1, 1, fl_line_in },
        { 1, 2, 5,  2,  0, 1, 2, fl_line_in },
        { 2, 3, 6,  3,  1, 1, 3, fl_line_in },
        { 3, 0, 7,  0,  2, 1, 4, fl_line_in },
        { 1, 0, 0,  7,  5, 0, 1, fl_line_out },
        { 2, 1, 1,  4,  6, 0, 2, fl_line_out },
        { 3, 2, 2,  5,  7, 0, 3, fl_line_out },
        { 0, 3, 3,  6,  4, 0, 4, fl_line_out },
        { 4, 5, 10, 9,  9, 2, 5, fl_ell_in },
        { 5, 4, 11, 8,  8, 2, 6, fl_ell_in },
        { 5, 4, 8,  11, 11, 1, 5, fl_ell_hole },
        { 4, 5, 9,  10, 10, 1, 6, fl_ell_hole }
    };
    BrepDcel2DCycle cycles[4] = {
        /* rep_he strictly sorted: 0 < 4 < 8 < 10 */
        { 1, 0,  4, 1, 1, 0, 0, 0 },
        { 0, 4,  4, 0, 0, BREP_DCEL2D_CYC_UNBOUNDED, 4, 0 },
        { 2, 8,  2, 1, 2, BREP_DCEL2D_CYC_HAS_CONIC, 8, 1 },
        { 1, 10, 2, 0, 2, BREP_DCEL2D_CYC_HAS_CONIC, 10, 1 }
    };
    BrepDcel2DStarEntry stars[12] = {
        /* v0=(0,0): HE 0 (+1,0), HE 7 (0,+1); prev[0]=3=twin[7], prev[7]=4=twin[0] */
        { 0, 0, 0, 2,  1,  0, 0, 0 },
        { 0, 7, 0, 2,  0,  1, 0, 0 },
        /* v1=(10,0): HE 1 (0,+1), HE 4 (-1,0); prev[1]=0=twin[4], prev[4]=5=twin[1] */
        { 1, 1, 2, 2,  0,  1, 0, 0 },
        { 1, 4, 2, 2, -1,  0, 0, 0 },
        /* v2=(10,10): HE 2 (-1,0), HE 5 (0,-1); prev[2]=1=twin[5], prev[5]=6=twin[2] */
        { 2, 2, 4, 2, -1,  0, 0, 0 },
        { 2, 5, 4, 2,  0, -1, 0, 0 },
        /* v3=(0,10): HE 6 (+1,0), HE 3 (0,-1); prev[6]=7=twin[3], prev[3]=2=twin[6] */
        { 3, 6, 6, 2,  1,  0, 0, 0 },
        { 3, 3, 6, 2,  0, -1, 0, 0 },
        /* v4=(3,5): HE 11 (0,+1), HE 8 (0,-1); prev[11]=10=twin[8], prev[8]=9=twin[11] */
        { 4, 11, 8, 2, 0,  1, 0, 0 },
        { 4,  8, 8, 2, 0, -1, 0, 0 },
        /* v5=(7,5): HE 9 (0,+1), HE 10 (0,-1); prev[9]=8=twin[10], prev[10]=11=twin[9] */
        { 5,  9, 10, 2, 0,  1, 0, 0 },
        { 5, 10, 10, 2, 0, -1, 0, 0 }
    };
    /* DIFF: A = square (faces 1,2), B = tilted-cylinder elliptic bore (face 2) -> keeps face 1! */
    BrepDcel2DMergeEntry faces[3] = {
        { 0, 0, 0, 0, 0, 1, 7, 1 },
        { 1, 1, 0, 1, 1, 0, 7, 1 },
        { 2, 1, 1, 0, 2, 0, 7, 1 }
    };

    check(leanqbe_brep_dcel2d_check_all(&eu, hes, cycles, stars, faces, BREP_OP_DIFF) == BREP_OK,
          "H3.1 check_all accepts C=2 planar cap with disconnected tilted-cylinder elliptic hole");

    /* Adversarial: INTER (keeps only elliptic bore face 2, drops annular face 1) */
    BrepDcel2DMergeEntry faces_inter[3] = {
        { 0, 0, 0, 0, 0, 1, 7, 1 },
        { 1, 1, 0, 0, 1, 0, 7, 1 },
        { 2, 1, 1, 1, 2, 0, 7, 1 }
    };
    check(leanqbe_brep_dcel2d_check_all(&eu, hes, cycles, stars, faces_inter,
                                        BREP_OP_INTER) == BREP_OK,
          "H3.2 check_all accepts INTER selecting inner elliptic bore face 2");

    /* P1-2: wrong enclosed_face on hole cycle (claims face 0 instead of twin face 2) */
    BrepDcel2DCycle bad_hole_cyc[4];
    memcpy(bad_hole_cyc, cycles, sizeof(cycles));
    bad_hole_cyc[3].enclosed_face = 0;
    check(leanqbe_brep_dcel2d_check_cycles(hes, 12, bad_hole_cyc, 4, 3, 2) == BREP_ERR_CERT_FAIL &&
          leanqbe_brep_dcel2d_check_all(&eu, hes, bad_hole_cyc, stars, faces,
                                        BREP_OP_DIFF) == BREP_ERR_CERT_FAIL,
          "H3.3 [P1-2] rejects hole cycle with enclosed_face != hes[hes[rep_he].twin].face_id");

    /* P2-2: spoofed CYC_HAS_CONIC set on pure-line square outer cycle 0 */
    BrepDcel2DCycle bad_line_cyc[4];
    memcpy(bad_line_cyc, cycles, sizeof(cycles));
    bad_line_cyc[0].flags |= BREP_DCEL2D_CYC_HAS_CONIC;
    check(leanqbe_brep_dcel2d_check_one_cycle(hes, 12, &bad_line_cyc[0]) == 0ULL &&
          leanqbe_brep_dcel2d_check_all(&eu, hes, bad_line_cyc, stars, faces,
                                        BREP_OP_DIFF) == BREP_ERR_CERT_FAIL,
          "H3.4 [P2-2] rejects spoofed CYC_HAS_CONIC set on pure-line outer cycle");
}

/* ============================================================================
 * 4. Adversarial Sub-Star Duplicate-HE Cheat (1P Anti-Pinch Regression)
 * ============================================================================ */
static void test_substar_duplicate_he_rejection(void) {
    printf("\n=== [4/4] Adversarial 1P Sub-Star Duplicate-HE Anti-Pinch Test ===\n");
    /* Construct a degree-2 star [he0, he1] and try to cheat by passing a 4-entry star
     * [he0, he1, he0, he1] with 4 strictly increasing angles! */
    const uint32_t fl = BREP_DCEL2D_HE_ACTIVE | BREP_DCEL2D_HE_CONIC;
    BrepDcel2DHe hes[4] = {
        { 0, 1, 2, 3, 3, 0, 1, fl },
        { 0, 1, 3, 2, 2, 1, 2, fl },
        { 1, 0, 0, 1, 1, 1, 1, fl },
        { 1, 0, 1, 0, 0, 0, 2, fl }
    };
    /* Notice prev[0]=3=twin[1] and prev[1]=2=twin[0]: [0,1,0,1] satisfies prev==twin EVERYWHERE! */
    BrepDcel2DStarEntry cheat_star[4] = {
        { 0, 0, 0, 4,  1,  0, 0, 0 },
        { 0, 1, 0, 4,  0,  1, 0, 0 },
        { 0, 0, 0, 4, -1,  0, 0, 0 }, /* duplicate he0! */
        { 0, 1, 0, 4,  0, -1, 0, 0 }  /* duplicate he1! */
    };
    check(leanqbe_brep_dcel2d_check_vertex_star(hes, 4, cheat_star, 0, 4, 0) == 0ULL,
          "P4.1 [1P anti-repeat] check_vertex_star REJECTS [he0, he1, he0, he1] duplicate sub-star");
}

int main(void) {
    printf("=== LeanQbe Phase-3b 2D Line+Conic DCEL Live Verified x86-64 Silicon Suite (11/11 Symbols) ===\n");
    test_angle_lt();
    test_circular_cap_merge();
    test_annular_elliptic_hole();
    test_substar_duplicate_he_rejection();
    printf("\n===========================================================================\n");
    printf("SUMMARY (11/11 Live Verified x86-64 Dcel2D Symbols): %d / %d PASS\n",
           g_pass, g_pass + g_fail);
    printf("===========================================================================\n");
    return (g_fail == 0) ? 0 : 1;
}
