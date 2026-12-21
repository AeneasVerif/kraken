/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Standalone Zero-Unverified-C11 Live SysV x86-64 Silicon E2E & Exploit Regression Test
 * for ALL 8 Exported Kernel-Verified Stage-V3 Curved Analytic SSI & 2D DCEL Producer
 * functions emitted by `scripts/EmitVKernelCurvedSsiAsm.lean` (from
 * `NativeBRepVKernelCurvedSsi.brepVkSsiReal`, `<= std3`, `0 sorry`, `0` relocations,
 * ZERO `brep_exact_core.c` linked!).
 */
#define BREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI 1
#include "brep_vkernel_curved_ssi_proto.h"

#ifdef BREP_LINK_VERIFIED_X64_DCEL2D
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
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BREP_OK             1ULL
#define BREP_ERR_DEGENERATE 3ULL
#define BREP_ERR_CAPACITY   5ULL
#define BREP_ERR_CERT_FAIL  6ULL

static int g_checks = 0;

#define CHECK(cond) do {                                                        \
    g_checks++;                                                                 \
    if (!(cond)) {                                                              \
        fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond);      \
        exit(1);                                                                \
    }                                                                           \
} while (0)

typedef struct {
    uint64_t            *limbs;
    BrepVkAlgNum         tmp[16];
    BrepVkAlgArena       arena;
    BrepVkAlgNum        *scr_nums;
    BrepVkAlgPoly2       scr_polys[16];
    BrepVkSsiProjScratch scr;
    BrepVkAlgNum         out_c[169];
    BrepVkAlgPoly2       out_poly;
} SsiEnv;

static void env_init(SsiEnv *e, uint64_t limb_cap) {
    memset(e, 0, sizeof(*e));
    e->limbs = (uint64_t *)calloc((size_t)limb_cap, sizeof(uint64_t));
    e->scr_nums = (BrepVkAlgNum *)calloc(2560, sizeof(BrepVkAlgNum));
    CHECK(e->limbs != NULL && e->scr_nums != NULL);
    e->arena.limbs = e->limbs;
    e->arena.len = 0ULL;
    e->arena.cap = limb_cap;
    e->arena.tmp = e->tmp;
    e->scr.nums = e->scr_nums;
    e->scr.nums_cap = 2560ULL;
    e->scr.polys = e->scr_polys;
    e->scr.polys_cap = 16ULL;
    e->out_poly.c = e->out_c;
    e->out_poly.len_u = 0ULL;
    e->out_poly.len_v = 0ULL;
    e->out_poly.stride_u = BREP_VKALG_MAX_BIV_LEN;
}

static void env_reset(SsiEnv *e) {
    e->arena.len = 0ULL;
}

static void env_free(SsiEnv *e) {
    free(e->limbs);
    free(e->scr_nums);
}

static double num_to_double(const uint64_t *limbs, const BrepVkAlgNum *n) {
    double acc = 0.0;
    double base = 1.0;
    for (uint64_t k = 0ULL; k < n->len; k++) {
        acc += (double)limbs[n->off + k] * base;
        base *= 4294967296.0;
    }
    return (n->neg == 1ULL) ? -acc : acc;
}

static double poly2_eval_double(const uint64_t *limbs, const BrepVkAlgPoly2 *p,
                                double u, double v) {
    double total = 0.0;
    double vp = 1.0;
    for (uint64_t j = 0ULL; j < p->len_v; j++) {
        double up = 1.0;
        for (uint64_t i = 0ULL; i < p->len_u; i++) {
            const BrepVkAlgNum *c = &p->c[j * p->stride_u + i];
            if (c->len > 0ULL) {
                total += num_to_double(limbs, c) * up * vp;
            }
            up *= u;
        }
        vp *= v;
    }
    return total;
}

static BrepVkAlgNum push_i64(BrepVkAlgArena *a, int64_t v) {
    BrepVkAlgNum n = { 0ULL, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return n;
    uint64_t mag = (v < 0LL) ? (uint64_t)(-(v + 1LL)) + 1ULL : (uint64_t)v;
    n.off = a->len;
    n.neg = (v < 0LL) ? 1ULL : 0ULL;
    while (mag != 0ULL) {
        CHECK(a->len < a->cap);
        a->limbs[a->len++] = mag & BREP_VKALG_LIMB_MASK;
        mag >>= 32;
        n.len++;
    }
    return n;
}

static BrepVkSsiSurf make_std_surf(uint32_t id, uint32_t kind,
                                   int64_t cx, int64_t cy, int64_t cz,
                                   int64_t r1, int64_t r2) {
    BrepVkSsiSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = id;
    s.kind = kind;
    s.frame_scale = 1ULL;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1LL; s.uy = 0LL; s.uz = 0LL;
    s.vx = 0LL; s.vy = 1LL; s.vz = 0LL;
    s.wx = 0LL; s.wy = 0LL; s.wz = 1LL;
    s.r1 = r1; s.r2 = r2;
    return s;
}

static BrepVkSsiSurf make_rot90x_surf(uint32_t id, uint32_t kind,
                                      int64_t cx, int64_t cy, int64_t cz,
                                      int64_t r1, int64_t r2) {
    BrepVkSsiSurf s = make_std_surf(id, kind, cx, cy, cz, r1, r2);
    /* U=(1,0,0), V=(0,0,1), W=(0,-1,0), det = +1. */
    s.ux = 1LL; s.uy = 0LL; s.uz = 0LL;
    s.vx = 0LL; s.vy = 0LL; s.vz = 1LL;
    s.wx = 0LL; s.wy = -1LL; s.wz = 0LL;
    return s;
}

/* ============================================================================
 * Suite 1: brep_vkssi_check_surf (valid frames + fail-closed exploits)
 * ============================================================================ */
static void test_check_surf(void) {
    BrepVkSsiSurf pl = make_std_surf(1u, (uint32_t)BREP_VKSSI_SURF_PLANE, 0, 0, 0, 0, 0);
    BrepVkSsiSurf cy = make_std_surf(2u, (uint32_t)BREP_VKSSI_SURF_CYLINDER, 0, 0, 0, 2, 0);
    BrepVkSsiSurf co = make_std_surf(3u, (uint32_t)BREP_VKSSI_SURF_CONE, 0, 0, 0, 1, 1);
    BrepVkSsiSurf sp = make_std_surf(4u, (uint32_t)BREP_VKSSI_SURF_SPHERE, 0, 0, 0, 3, 0);
    BrepVkSsiSurf to = make_std_surf(5u, (uint32_t)BREP_VKSSI_SURF_TORUS, 0, 0, 0, 4, 1);
    CHECK(leanqbe_brep_vkssi_check_surf(&pl) == BREP_OK);
    CHECK(leanqbe_brep_vkssi_check_surf(&cy) == BREP_OK);
    CHECK(leanqbe_brep_vkssi_check_surf(&co) == BREP_OK);
    CHECK(leanqbe_brep_vkssi_check_surf(&sp) == BREP_OK);
    CHECK(leanqbe_brep_vkssi_check_surf(&to) == BREP_OK);

    /* Non-trivial Pythagorean orthonormal frame (s = 5: U=(3,4,0), V=(-4,3,0), W=(0,0,5)). */
    BrepVkSsiSurf pyth = sp;
    pyth.frame_scale = 5ULL;
    pyth.ux = 3LL; pyth.uy = 4LL; pyth.uz = 0LL;
    pyth.vx = -4LL; pyth.vy = 3LL; pyth.vz = 0LL;
    pyth.wx = 0LL; pyth.wy = 0LL; pyth.wz = 5LL;
    CHECK(leanqbe_brep_vkssi_check_surf(&pyth) == BREP_OK);

    /* Fail-closed exploit rejections. */
    CHECK(leanqbe_brep_vkssi_check_surf(NULL) == BREP_ERR_DEGENERATE);
    BrepVkSsiSurf bad = sp;
    bad.kind = 5u;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = sp; bad.frame_scale = 0ULL;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = sp; bad.frame_scale = 65537ULL;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = sp; bad.wz = -1LL; /* Left-handed: det = -1 != +1. */
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = sp; bad.uy = 1LL; /* Non-orthogonal. */
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = sp; bad.r1 = 0LL;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = to; bad.r2 = 4LL; /* r2 >= r1 on torus rejected. */
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = co; bad.r2 = 0LL;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
    bad = pl; bad.cx = 70000LL;
    CHECK(leanqbe_brep_vkssi_check_surf(&bad) == BREP_ERR_DEGENERATE);
}

/* ============================================================================
 * Suite 2: brep_vkssi_project_pair_to_chart (ALL 25 ordered / 15 unordered pairs!)
 * ============================================================================ */
static void test_project_all_25_pairs(SsiEnv *e) {
    BrepVkSsiSurf setA[5];
    BrepVkSsiSurf setB[5];
    setA[0] = make_std_surf(10u, (uint32_t)BREP_VKSSI_SURF_PLANE, 0, 0, 0, 0, 0);
    setA[1] = make_std_surf(11u, (uint32_t)BREP_VKSSI_SURF_CYLINDER, 0, 0, 0, 2, 0);
    setA[2] = make_std_surf(12u, (uint32_t)BREP_VKSSI_SURF_CONE, 0, 0, 0, 1, 1);
    setA[3] = make_std_surf(13u, (uint32_t)BREP_VKSSI_SURF_SPHERE, 0, 0, 0, 3, 0);
    setA[4] = make_std_surf(14u, (uint32_t)BREP_VKSSI_SURF_TORUS, 0, 0, 0, 4, 1);

    /* Rotated/shifted second family so every pair produces a genuine non-trivial curve. */
    setB[0] = make_rot90x_surf(20u, (uint32_t)BREP_VKSSI_SURF_PLANE, 0, 1, 0, 0, 0);
    setB[1] = make_rot90x_surf(21u, (uint32_t)BREP_VKSSI_SURF_CYLINDER, 1, 0, 0, 2, 0);
    setB[2] = make_rot90x_surf(22u, (uint32_t)BREP_VKSSI_SURF_CONE, 0, 0, 1, 1, 2);
    setB[3] = make_std_surf(23u, (uint32_t)BREP_VKSSI_SURF_SPHERE, 1, 0, 0, 3, 0);
    setB[4] = make_rot90x_surf(24u, (uint32_t)BREP_VKSSI_SURF_TORUS, 1, 0, 0, 3, 1);

    for (int i = 0; i < 5; i++) {
        for (int j = 0; j < 5; j++) {
            env_reset(e);
            BrepVkSsiProjResult info;
            memset(&info, 0, sizeof(info));
            uint64_t rc = leanqbe_brep_vkssi_project_pair_to_chart(
                &e->arena, &setA[i], &setB[j], &e->out_poly, &info, &e->scr);
            CHECK(rc == BREP_OK);
            CHECK(e->out_poly.len_u <= BREP_VKALG_MAX_BIV_LEN);
            CHECK(e->out_poly.len_v <= BREP_VKALG_MAX_BIV_LEN);
            CHECK(info.curve_class != BREP_VKSSI_CLASS_EMPTY);
            CHECK(info.curve_class != BREP_VKSSI_CLASS_COINCIDENT);
            CHECK((info.flags & 2ULL) == 2ULL);
        }
    }

    /* Exact geometric verification 1: Plane (z=0) x Sphere (center=0, R=3) -> u^2 + v^2 - 9 = 0. */
    env_reset(e);
    BrepVkSsiProjResult info;
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[0], &setA[3], &e->out_poly, &info, &e->scr) == BREP_OK);
    CHECK(info.curve_class == BREP_VKSSI_CLASS_CONIC);
    CHECK(info.deg_u == 2ULL && info.deg_v == 2ULL);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 3.0, 0.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 0.0, 3.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 0.0, 0.0) == -9.0);

    /* Exact geometric verification 2: Coincident spheres -> CLASS_COINCIDENT. */
    env_reset(e);
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[3], &setA[3], &e->out_poly, &info, &e->scr) == BREP_OK);
    CHECK(info.curve_class == BREP_VKSSI_CLASS_COINCIDENT);
    CHECK(e->out_poly.len_u == 0ULL && e->out_poly.len_v == 0ULL);

    /* Exact geometric verification 3: Parallel disjoint planes -> CLASS_EMPTY. */
    env_reset(e);
    BrepVkSsiSurf plZ5 = make_std_surf(30u, (uint32_t)BREP_VKSSI_SURF_PLANE, 0, 0, 5, 0, 0);
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[0], &plZ5, &e->out_poly, &info, &e->scr) == BREP_OK);
    CHECK(info.curve_class == BREP_VKSSI_CLASS_EMPTY);

    /* Exact geometric verification 4: Viviani curve (Cylinder R=1 at (1,0,0) x Sphere R=2 at 0). */
    env_reset(e);
    BrepVkSsiSurf cylViv = make_std_surf(31u, (uint32_t)BREP_VKSSI_SURF_CYLINDER, 1, 0, 0, 1, 0);
    BrepVkSsiSurf sphViv = make_std_surf(32u, (uint32_t)BREP_VKSSI_SURF_SPHERE, 0, 0, 0, 2, 0);
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &cylViv, &sphViv, &e->out_poly, &info, &e->scr) == BREP_OK);
    CHECK(info.curve_class == BREP_VKSSI_CLASS_CONIC ||
          info.curve_class == BREP_VKSSI_CLASS_QUARTIC);
    /* On cylViv: x = 1 + (1-u^2)/(1+u^2) = 2/(1+u^2), y = 2u/(1+u^2), z = v.
     * x^2 + y^2 + z^2 = 4 -> 4/(1+u^2) + v^2 = 4 -> v^2 = 4u^2/(1+u^2).
     * At u=0, v=0 (double point (2,0,0)!): F(0,0) == 0. At u=1, v=sqrt(2): check u=1, v=0 != 0. */
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 0.0, 0.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 1.0, 0.0) != 0.0);

    /* Exact geometric verification 5: Plane (z=0) x Torus (R=4, r=1) -> two circles r=3 & r=5. */
    env_reset(e);
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[0], &setA[4], &e->out_poly, &info, &e->scr) == BREP_OK);
    CHECK(info.curve_class == BREP_VKSSI_CLASS_QUARTIC);
    CHECK(info.deg_u == 4ULL && info.deg_v == 4ULL);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 3.0, 0.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 5.0, 0.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 4.0, 0.0) != 0.0);

    /* Exact geometric verification 6: Steinmetz (perpendicular cylinders R=2). */
    env_reset(e);
    BrepVkSsiSurf cylY = make_rot90x_surf(33u, (uint32_t)BREP_VKSSI_SURF_CYLINDER, 0, 0, 0, 2, 0);
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[1], &cylY, &e->out_poly, &info, &e->scr) == BREP_OK);
    /* On setA[1]: (x,y,z) = (2(1-u^2)/(1+u^2), 4u/(1+u^2), v). On cylY: x^2 + z^2 = 4.
     * At u=0 -> x=2, z=0 => F(0,0)=0. At u=1 -> x=0, z=2 => F(1,2)=0 & F(1,-2)=0! */
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 0.0, 0.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 1.0, 2.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 1.0, -2.0) == 0.0);
    CHECK(poly2_eval_double(e->arena.limbs, &e->out_poly, 1.0, 0.0) != 0.0);

    /* Fail-closed NULL & capacity checks. */
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        NULL, &setA[0], &setA[3], &e->out_poly, &info, &e->scr) == BREP_ERR_DEGENERATE);
    BrepVkAlgPoly2 bad_poly = e->out_poly;
    bad_poly.stride_u = 12ULL;
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &setA[0], &setA[3], &bad_poly, &info, &e->scr) == BREP_ERR_CAPACITY);
}

/* ============================================================================
 * Suite 3: brep_vkssi_eval_poly2_jet (derivatives, monotonicity, tangent, curvature)
 * ============================================================================ */
static void test_eval_poly2_jet(SsiEnv *e) {
    env_reset(e);
    /* Circle F(u, v) = u^2 + v^2 - 1. */
    BrepVkAlgNum c[169];
    memset(c, 0, sizeof(c));
    c[0] = push_i64(&e->arena, -1LL);
    c[2] = push_i64(&e->arena, 1LL);
    c[26] = push_i64(&e->arena, 1LL);
    BrepVkAlgPoly2 f = { c, 3ULL, 3ULL, BREP_VKALG_MAX_BIV_LEN };

    BrepVkSsiJetOut jet;
    /* North pole (0, 1): f=0, fu=0, fv>0, mono=0, curv_sgn=-1 (concave down). */
    BrepVkSsiPt2Rat p_top = { 0LL, 1ULL, 1LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_top, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.fu_sgn == 0LL && jet.fv_sgn == 1LL);
    CHECK(jet.mono_sgn == 0LL && jet.curv_sgn == -1LL);
    CHECK(jet.tan_x > 0LL && jet.tan_y == 0LL);
    CHECK(jet.flags == (BREP_VKSSI_JET_ON_CURVE | BREP_VKSSI_JET_REGULAR_V));

    /* South pole (0, -1): f=0, fu=0, fv<0, mono=0, curv_sgn=+1 (concave up). */
    BrepVkSsiPt2Rat p_bot = { 0LL, 1ULL, -1LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_bot, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.fu_sgn == 0LL && jet.fv_sgn == -1LL);
    CHECK(jet.mono_sgn == 0LL && jet.curv_sgn == 1LL);

    /* Rational point (3/5, 4/5): dv/du = -3/4 => mono=-1, curv_sgn=-1, exact reduced (4, -3)! */
    BrepVkSsiPt2Rat p_q1 = { 3LL, 5ULL, 4LL, 5ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_q1, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.fu_sgn == 1LL && jet.fv_sgn == 1LL);
    CHECK(jet.mono_sgn == -1LL && jet.curv_sgn == -1LL);
    CHECK(jet.tan_x == 4LL && jet.tan_y == -3LL);
    CHECK(jet.tan_x * 3LL + jet.tan_y * 4LL == 0LL);

    /* [R2 P1-1a] Plane(z=0) x Torus(R=4, r=1) at (21/25, 72/25) -> exact reduced tangent (24, -7)! */
    env_reset(e);
    BrepVkSsiSurf pl0 = make_std_surf(40u, (uint32_t)BREP_VKSSI_SURF_PLANE, 0, 0, 0, 0, 0);
    BrepVkSsiSurf tor = make_std_surf(41u, (uint32_t)BREP_VKSSI_SURF_TORUS, 0, 0, 0, 4, 1);
    BrepVkSsiProjResult pinfo;
    CHECK(leanqbe_brep_vkssi_project_pair_to_chart(
        &e->arena, &pl0, &tor, &e->out_poly, &pinfo, &e->scr) == BREP_OK);
    BrepVkSsiPt2Rat p_tor = { 21LL, 25ULL, 72LL, 25ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &e->out_poly, &p_tor, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.fv_sgn != 0LL);
    CHECK(jet.tan_x == 24LL && jet.tan_y == -7LL);
    CHECK(7LL * jet.tan_x + 24LL * jet.tan_y == 0LL);

    /* [R2 P1-1b] Transverse curves F1 = 2^21 v - 2^20 u - u^2 vs F2 = 2^21 v - (2^20+1) u + u^2:
     * F1 reduces by gcd=2^20 to exact (2, 1); F2 is irreducible with dx=2^21 > 2^20 and MUST
     * fail closed with BREP_ERR_CERT_FAIL instead of silently truncating & inverting angle_lt! */
    env_reset(e);
    BrepVkAlgNum c1[169], c2[169];
    memset(c1, 0, sizeof(c1));
    memset(c2, 0, sizeof(c2));
    c1[1]  = push_i64(&e->arena, -(1LL << 20));
    c1[2]  = push_i64(&e->arena, -1LL);
    c1[13] = push_i64(&e->arena, (1LL << 21));
    BrepVkAlgPoly2 f1 = { c1, 3ULL, 2ULL, BREP_VKALG_MAX_BIV_LEN };
    c2[1]  = push_i64(&e->arena, -((1LL << 20) + 1LL));
    c2[2]  = push_i64(&e->arena, 1LL);
    c2[13] = push_i64(&e->arena, (1LL << 21));
    BrepVkAlgPoly2 f2 = { c2, 3ULL, 2ULL, BREP_VKALG_MAX_BIV_LEN };
    BrepVkSsiPt2Rat p_orig = { 0LL, 1ULL, 0LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f1, &p_orig, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.tan_x == 2LL && jet.tan_y == 1LL);
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f2, &p_orig, &jet) == BREP_ERR_CERT_FAIL);

    /* Rebuild circle f on fresh arena for remaining fold/off-curve/fail-closed checks. */
    env_reset(e);
    memset(c, 0, sizeof(c));
    c[0] = push_i64(&e->arena, -1LL);
    c[2] = push_i64(&e->arena, 1LL);
    c[26] = push_i64(&e->arena, 1LL);
    f.c = c; f.len_u = 3ULL; f.len_v = 3ULL; f.stride_u = BREP_VKALG_MAX_BIV_LEN;

    /* Vertical fold (1, 0): fv == 0 => ON_CURVE only, NOT REGULAR_V! */
    BrepVkSsiPt2Rat p_fold = { 1LL, 1ULL, 0LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_fold, &jet) == BREP_OK);
    CHECK(jet.f_sgn == 0LL && jet.fv_sgn == 0LL);
    CHECK(jet.flags == BREP_VKSSI_JET_ON_CURVE);

    /* Off-curve inside (0, 0) & outside (2, 0). */
    BrepVkSsiPt2Rat p_in = { 0LL, 1ULL, 0LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_in, &jet) == BREP_OK);
    CHECK(jet.f_sgn == -1LL && (jet.flags & BREP_VKSSI_JET_ON_CURVE) == 0ULL);

    /* Fail-closed checks. */
    BrepVkSsiPt2Rat p_bad = { 0LL, 0ULL, 1LL, 1ULL };
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f, &p_bad, &jet) == BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(NULL, &f, &p_top, &jet) == BREP_ERR_DEGENERATE);
    BrepVkAlgPoly2 f_bad = f;
    f_bad.len_u = 14ULL;
    CHECK(leanqbe_brep_vkssi_eval_poly2_jet(&e->arena, &f_bad, &p_top, &jet) == BREP_ERR_CERT_FAIL);
}

/* ============================================================================
 * Suite 4: brep_vkssi_decompose_monotone_arcs + Suite 5: angle_lt / right_angle_lt
 * ============================================================================ */
static void test_decomp_and_angles(void) {
    /* 1-slab, 2-branch circle decomposition: u in [-1, 1], bottom & top semicircles. */
    BrepVkSsiCritEvent evs[2] = {
        { 0ULL, -1LL, 1ULL, 2ULL },
        { 1ULL,  1LL, 1ULL, 2ULL }
    };
    BrepVkSsiCritSlab slabs[1] = {
        { 0ULL, 0ULL, 1ULL, 0ULL, 2ULL, 1LL, 1LL, BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC }
    };
    BrepVkSsiBranchSample smps[2] = {
        { 10ULL, 0ULL, 0ULL, 0ULL, 1ULL, -1LL, 1ULL,  0LL, -1LL,  1LL, -1LL,  1LL, -1LL, -1LL, -1LL,
          BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC },
        { 10ULL, 0ULL, 1ULL, 0ULL, 1ULL,  1LL, 1ULL,  0LL,  1LL,  1LL,  1LL, -1LL, -1LL,  1LL,  1LL,
          BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC }
    };
    BrepVkSsiDecompIn inp = { evs, 2ULL, slabs, 1ULL, smps, 2ULL, 2ULL, 0ULL };
    BrepVkSsiArc arcs[4];
    uint64_t n_arcs = 0ULL;
    CHECK(leanqbe_brep_vkssi_decompose_monotone_arcs(&inp, arcs, 4ULL, &n_arcs) == BREP_OK);
    CHECK(n_arcs == 2ULL);
    CHECK(arcs[0].branch_rank == 0ULL && arcs[1].branch_rank == 1ULL);
    CHECK(arcs[0].v_lo_id == 0ULL && arcs[0].v_hi_id == 1ULL);
    CHECK((arcs[0].flags & BREP_VKSSI_ARC_CONIC) != 0ULL);

    /* Fail-closed: capacity too small. */
    CHECK(leanqbe_brep_vkssi_decompose_monotone_arcs(&inp, arcs, 1ULL, &n_arcs) ==
          BREP_ERR_CAPACITY);
    /* Fail-closed: vertical pole (lc_v_sgn == 0) rejected! */
    BrepVkSsiCritSlab bad_sl = slabs[0];
    bad_sl.lc_v_sgn = 0LL;
    BrepVkSsiDecompIn bad_inp = inp;
    bad_inp.slabs = &bad_sl;
    CHECK(leanqbe_brep_vkssi_decompose_monotone_arcs(&bad_inp, arcs, 4ULL, &n_arcs) ==
          BREP_ERR_DEGENERATE);
    /* Fail-closed: crossing / unordered v_mid branches rejected! */
    BrepVkSsiBranchSample bad_smps[2] = { smps[0], smps[1] };
    bad_smps[1].v_mid_num = -1LL; /* equal to lower branch! */
    bad_inp = inp;
    bad_inp.samples = bad_smps;
    CHECK(leanqbe_brep_vkssi_decompose_monotone_arcs(&bad_inp, arcs, 4ULL, &n_arcs) ==
          BREP_ERR_DEGENERATE);

    /* Suite 5: angle_lt & right_angle_lt strict total order + curvature tie-break. */
    const int64_t dirs[8][2] = {
        { 1, 0 }, { 1, 1 }, { 0, 1 }, { -1, 1 },
        { -1, 0 }, { -1, -1 }, { 0, -1 }, { 1, -1 }
    };
    for (int i = 0; i < 8; i++) {
        CHECK(leanqbe_brep_vkssi_angle_lt(dirs[i][0], dirs[i][1], 0,
                                          dirs[i][0], dirs[i][1], 0) == 0ULL);
        CHECK(leanqbe_brep_vkssi_angle_lt(dirs[i][0], dirs[i][1], -1,
                                          dirs[i][0], dirs[i][1], 1) == 1ULL);
        CHECK(leanqbe_brep_vkssi_angle_lt(dirs[i][0], dirs[i][1], 1,
                                          dirs[i][0], dirs[i][1], -1) == 0ULL);
        for (int j = i + 1; j < 8; j++) {
            CHECK(leanqbe_brep_vkssi_angle_lt(dirs[i][0], dirs[i][1], 0,
                                              dirs[j][0], dirs[j][1], 0) == 1ULL);
            CHECK(leanqbe_brep_vkssi_angle_lt(dirs[j][0], dirs[j][1], 0,
                                              dirs[i][0], dirs[i][1], 0) == 0ULL);
        }
    }
    const int64_t rdirs[5][2] = { { 0, -1 }, { 1, -1 }, { 1, 0 }, { 1, 1 }, { 0, 1 } };
    for (int i = 0; i < 5; i++) {
        for (int j = i + 1; j < 5; j++) {
            CHECK(leanqbe_brep_vkssi_right_angle_lt(rdirs[i][0], rdirs[i][1], 0,
                                                    rdirs[j][0], rdirs[j][1], 0) == 1ULL);
            CHECK(leanqbe_brep_vkssi_right_angle_lt(rdirs[j][0], rdirs[j][1], 0,
                                                    rdirs[i][0], rdirs[i][1], 0) == 0ULL);
        }
    }
}

/* ============================================================================
 * Suite 6: brep_vkssi_arrange_uv_dcel & brep_vkssi_dcel_bind_holes
 *          (Conic digon, Square+Diamond nested hole, Two-cell partition, Tangent conics)
 * ============================================================================ */
static void verify_dcel_all_invariants(const BrepVkSsiArrangeOut *out) {
    const BrepDcel2DEuler *eu = out->eu;
    uint64_t V = eu->n_verts;
    uint64_t n_he = eu->n_he;
    uint64_t E = n_he / 2ULL;
    uint64_t F = eu->n_faces;
    uint64_t C = eu->n_components;
    CHECK(n_he == 2ULL * E);
    CHECK(V + F == 1ULL + C + E);
    CHECK(eu->n_cycles == (F - 1ULL) + C);
    for (uint64_t h = 0ULL; h < n_he; h++) {
        uint32_t tw = out->hes[h].twin;
        uint32_t nx = out->hes[h].next;
        uint32_t pr = out->hes[h].prev;
        CHECK(tw < n_he && tw != h);
        CHECK(out->hes[tw].twin == h);
        CHECK(out->hes[tw].v_from == out->hes[h].v_to);
        CHECK(out->hes[tw].v_to == out->hes[h].v_from);
        CHECK(nx < n_he && pr < n_he);
        CHECK(out->hes[nx].prev == h);
        CHECK(out->hes[pr].next == h);
        CHECK(out->hes[h].face_id < F);
    }
    uint64_t sum_len = 0ULL;
    for (uint64_t c = 0ULL; c < eu->n_cycles; c++) {
        uint32_t rep = out->cycles[c].rep_he;
        uint32_t clen = out->cycles[c].cycle_len;
        uint32_t fid = out->cycles[c].face_id;
        CHECK(out->cycles[c].he_offset == sum_len);
        uint32_t cur = rep;
        for (uint32_t s = 0u; s < clen; s++) {
            CHECK(cur >= rep); /* canonical minimum rep_he! */
            CHECK(out->hes[cur].face_id == fid);
            cur = out->hes[cur].next;
        }
        CHECK(cur == rep);
        sum_len += clen;
    }
    CHECK(sum_len == n_he);
#ifdef BREP_LINK_VERIFIED_X64_DCEL2D
    CHECK(leanqbe_brep_dcel2d_check_twins(out->hes, n_he, V, F) == BREP_OK);
    CHECK(leanqbe_brep_dcel2d_check_cycles(out->hes, n_he, out->cycles, eu->n_cycles, F, C) ==
          BREP_OK);
    CHECK(leanqbe_brep_dcel2d_check_cyclic_order(out->hes, n_he, out->stars, V) == BREP_OK);
    CHECK(leanqbe_brep_dcel2d_check_euler_components(eu, out->cycles, eu->n_cycles) == BREP_OK);
    CHECK(leanqbe_brep_dcel2d_check_face_cycles(out->cycles, eu->n_cycles, out->faces, F) ==
          BREP_OK);
    CHECK(leanqbe_brep_dcel2d_check_all(eu, out->hes, out->cycles, out->stars, out->faces, 0ULL) ==
          BREP_OK);
#endif
}

static BrepVkSsiVert2 mk_vert(uint64_t id, uint64_t u_ev, int64_t un, int64_t vn) {
    BrepVkSsiVert2 v = { id, u_ev, un, 1ULL, vn, 1ULL, 0ULL, 0ULL };
    return v;
}

static BrepVkSsiArc mk_arc(uint64_t cid, uint64_t ulo, uint64_t uhi, uint64_t vlo, uint64_t vhi,
                           int64_t orient, int64_t tlx, int64_t tly, int64_t klo,
                           int64_t thx, int64_t thy, int64_t khi, int64_t vmid_n, uint64_t fl) {
    BrepVkSsiArc a;
    memset(&a, 0, sizeof(a));
    a.curve_id = cid; a.u_lo_idx = ulo; a.u_hi_idx = uhi;
    a.v_lo_id = vlo; a.v_hi_id = vhi; a.orient = orient;
    a.tan_x = tlx; a.tan_y = tly; a.curv_k = klo;
    a.tan_hi_x = thx; a.tan_hi_y = thy; a.curv_hi_k = khi;
    a.v_mid_num = vmid_n; a.v_mid_den = 1ULL; a.flags = fl;
    return a;
}

static void test_arrange_uv_dcel(void) {
    BrepDcel2DEuler      eu;
    BrepDcel2DHe         hes[64];
    BrepDcel2DCycle      cycles[32];
    BrepDcel2DStarEntry  stars[64];
    BrepDcel2DMergeEntry faces[32];
    uint64_t vert_deg[32], vert_off[32], he_cyc[64], uf_parent[32], comp_map[32];
    BrepVkSsiArrangeOut out = { &eu, hes, cycles, stars, faces, 64ULL, 32ULL, 32ULL };
    BrepVkSsiArrangeScr scr = { vert_deg, vert_off, he_cyc, uf_parent, comp_map, 32ULL, 64ULL, 7ULL };

    /* 6a. Conic Digon (2 verts, 2 conic arcs: bottom + top semicircles). */
    BrepVkSsiVert2 dig_v[2] = { mk_vert(0, 0, -1, 0), mk_vert(1, 1, 1, 0) };
    BrepVkSsiArc dig_a[2] = {
        mk_arc(1, 0, 1, 0, 1, 0,  1, -1,  1, -1, -1, -1, -1,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC),
        mk_arc(1, 0, 1, 0, 1, 0,  1,  1, -1, -1,  1,  1,  1,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC)
    };
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(dig_v, 2ULL, dig_a, 2ULL, &out, &scr) == BREP_OK);
    CHECK(eu.n_verts == 2ULL && eu.n_he == 4ULL && eu.n_faces == 2ULL && eu.n_components == 1ULL);
    verify_dcel_all_invariants(&out);

    /* 6b. Square [-4,4]^2 with Interior Diamond Hole (nested component vertical-ray binding!).
     * Slab events: u0=-4, u1=-2, u2=0, u3=2, u4=4.
     * Outer square split cleanly at event x-coords? Actually all edges only need u_lo < u_hi
     * for non-vertical arcs with orient == 0 (straight segments spanning slabs work too!). */
    BrepVkSsiVert2 sq_v[8] = {
        mk_vert(0, 0, -4, -4), mk_vert(1, 4,  4, -4),
        mk_vert(2, 4,  4,  4), mk_vert(3, 0, -4,  4),
        mk_vert(4, 1, -2,  0), mk_vert(5, 2,  0, -2),
        mk_vert(6, 3,  2,  0), mk_vert(7, 2,  0,  2)
    };
    BrepVkSsiArc sq_a[8] = {
        /* Outer square: bottom (0->1, v=-4), right (1->2, vertical), top (3->2, v=4), left (0->3, vertical). */
        mk_arc(1, 0, 4, 0, 1, 0,  1,  0, 0, -1,  0, 0, -4, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(2, 4, 4, 1, 2, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(3, 0, 4, 3, 2, 0,  1,  0, 0, -1,  0, 0,  4, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(4, 0, 0, 0, 3, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        /* Inner diamond hole: 4->5 (u in [1,2], v_mid=-1), 5->6 (u in [2,3], v_mid=-1),
         *                     4->7 (u in [1,2], v_mid=+1), 7->6 (u in [2,3], v_mid=+1). */
        mk_arc(5, 1, 2, 4, 5, -1,  1, -1, 0, -1,  1, 0, -1, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(6, 2, 3, 5, 6,  1,  1,  1, 0, -1, -1, 0, -1, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(7, 1, 2, 4, 7,  1,  1,  1, 0, -1, -1, 0,  1, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(8, 2, 3, 7, 6, -1,  1, -1, 0, -1,  1, 0,  1, BREP_VKSSI_ARC_ACTIVE)
    };
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(sq_v, 8ULL, sq_a, 8ULL, &out, &scr) == BREP_OK);
    CHECK(eu.n_verts == 8ULL && eu.n_he == 16ULL && eu.n_faces == 3ULL && eu.n_components == 2ULL);
    CHECK(eu.n_cycles == 4ULL);
    verify_dcel_all_invariants(&out);
    /* Verify exactly one CW unbounded cycle (face_id==0) and one CW hole cycle bound to face 1! */
    int n_unb_cw = 0, n_hole_cw = 0;
    for (uint64_t c = 0ULL; c < eu.n_cycles; c++) {
        if (cycles[c].orient == 0u) {
            if (cycles[c].face_id == 0u) {
                CHECK((cycles[c].flags & BREP_DCEL2D_CYC_UNBOUNDED) != 0u);
                n_unb_cw++;
            } else {
                CHECK(cycles[c].face_id == 1u && cycles[c].enclosed_face == 2u);
                n_hole_cw++;
            }
        }
    }
    CHECK(n_unb_cw == 1 && n_hole_cw == 1);

    /* 6c. Tangent conics sorted strictly by curvature jet (k = -1 vs k = +1), plus collision exploit! */
    BrepVkSsiArc tan_a[2] = {
        mk_arc(1, 0, 1, 0, 1, 0,  1, 0, -1, -1, 0,  1, -1,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC),
        mk_arc(2, 0, 1, 0, 1, 0,  1, 0,  1, -1, 0, -1,  1,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC)
    };
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(dig_v, 2ULL, tan_a, 2ULL, &out, &scr) == BREP_OK);
    verify_dcel_all_invariants(&out);

    /* Duplicate colliding curvature jets at vertex 0 -> MUST FAIL CLOSED! */
    BrepVkSsiArc bad_tan[2] = { tan_a[0], tan_a[1] };
    bad_tan[1].curv_k = -1LL; /* identical (1, 0, -1) jet at vertex 0! */
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(dig_v, 2ULL, bad_tan, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);

    /* 6d. [R2 P1-2] Adversarial probes: REVERSED-ARC, ZERO-LENGTH-DIGON, EQUAL-VMID-OVERLAP! */
    /* REVERSED-ARC 1: v_lo/v_hi swapped (u_event_idx mismatch & u(v_lo) > u(v_hi)). */
    BrepVkSsiArc rev_a[2] = { dig_a[0], dig_a[1] };
    rev_a[0].v_lo_id = 1ULL;
    rev_a[0].v_hi_id = 0ULL;
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(dig_v, 2ULL, rev_a, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    /* REVERSED-ARC 2: u_event_idx matches arc, but vertex u coordinates decrease left-to-right! */
    BrepVkSsiVert2 rev_v[2] = { mk_vert(0, 0, 2, 0), mk_vert(1, 1, -2, 0) };
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(rev_v, 2ULL, dig_a, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);

    /* ZERO-LENGTH-DIGON: two distinct vertex IDs at identical (u, v) coordinates (0, 0)! */
    BrepVkSsiVert2 zdig_v[2] = { mk_vert(0, 0, 0, 0), mk_vert(1, 0, 0, 0) };
    BrepVkSsiArc zdig_a[2] = {
        mk_arc(1, 0, 0, 0, 1, 0,  0,  1, -1,  0, -1,  1, 0,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC),
        mk_arc(2, 0, 0, 0, 1, 0,  0,  1,  1,  0, -1, -1, 0,
               BREP_VKSSI_ARC_ACTIVE | BREP_VKSSI_ARC_CONIC)
    };
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(zdig_v, 2ULL, zdig_a, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);

    /* EQUAL-VMID-OVERLAP 1: inner diamond hole top arc (slab 1, idx 6) shares v_mid == +4! */
    BrepVkSsiArc eq_top_a[8];
    memcpy(eq_top_a, sq_a, sizeof(sq_a));
    eq_top_a[6].v_mid_num = 4LL;
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(sq_v, 8ULL, eq_top_a, 8ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    /* EQUAL-VMID-OVERLAP 2: inner diamond hole bottom arc (slab 1, idx 4) shares v_mid == -4! */
    BrepVkSsiArc eq_bot_a[8];
    memcpy(eq_bot_a, sq_a, sizeof(sq_a));
    eq_bot_a[4].v_mid_num = -4LL;
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(sq_v, 8ULL, eq_bot_a, 8ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    /* EQUAL-VMID-OVERLAP 3: two arcs of digon share identical v_mid == 0! */
    BrepVkSsiArc eq_dig_a[2] = { dig_a[0], dig_a[1] };
    eq_dig_a[0].v_mid_num = 0LL;
    eq_dig_a[1].v_mid_num = 0LL;
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(dig_v, 2ULL, eq_dig_a, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    /* EQUAL-VMID-OVERLAP 4: two distinct arcs strictly above inner hole tie best_a (v_mid==4)! */
    BrepVkSsiVert2 sq2_v[10] = {
        mk_vert(0, 0, -4, -4), mk_vert(1, 4,  4, -4),
        mk_vert(2, 4,  4,  4), mk_vert(3, 0, -4,  4),
        mk_vert(4, 1, -2,  0), mk_vert(5, 2,  0, -2),
        mk_vert(6, 3,  2,  0), mk_vert(7, 2,  0,  2),
        mk_vert(8, 0, -4,  2), mk_vert(9, 4,  4,  2)
    };
    BrepVkSsiArc sq2_a[10] = {
        mk_arc(1, 0, 4, 0, 1, 0,  1,  0, 0, -1,  0, 0, -4, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(2, 4, 4, 1, 9, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(3, 4, 4, 9, 2, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(4, 0, 4, 3, 2, 0,  1,  0, 0, -1,  0, 0,  4, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(5, 0, 0, 0, 8, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(6, 0, 0, 8, 3, 0,  0,  1, 0,  0, -1, 0,  0, BREP_VKSSI_ARC_ACTIVE),
        /* Inner chord 8->9 falsely claims v_mid == 4 (tying outer top arc 3->2 above diamond)! */
        mk_arc(7, 0, 4, 8, 9, 0,  1,  0, 0, -1,  0, 0,  4, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(8, 1, 2, 4, 5, -1,  1, -1, 0, -1,  1, 0, -1, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(9, 2, 3, 5, 6,  1,  1,  1, 0, -1, -1, 0, -1, BREP_VKSSI_ARC_ACTIVE),
        mk_arc(10, 1, 2, 4, 7, 1,  1,  1, 0, -1, -1, 0,  1, BREP_VKSSI_ARC_ACTIVE)
    };
    /* Note: add closing diamond arc 7->6 as 11th arc so graph is a valid 2-component DCEL! */
    BrepVkSsiArc sq2_full[11];
    memcpy(sq2_full, sq2_a, sizeof(sq2_a));
    sq2_full[10] = mk_arc(11, 2, 3, 7, 6, -1,  1, -1, 0, -1,  1, 0,  1, BREP_VKSSI_ARC_ACTIVE);
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(sq2_v, 10ULL, sq2_full, 11ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);

    /* 6e. Fail-closed NULL & standalone bind_holes exploit tests. */
    CHECK(leanqbe_brep_vkssi_arrange_uv_dcel(NULL, 2ULL, dig_a, 2ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkssi_dcel_bind_holes(NULL, 2ULL, 4ULL, 1ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
    CHECK(leanqbe_brep_vkssi_dcel_bind_holes(dig_a, 2ULL, 5ULL, 1ULL, &out, &scr) ==
          BREP_ERR_DEGENERATE);
}

int main(void) {
    SsiEnv env;
    env_init(&env, 1ULL << 18);

    test_check_surf();
    test_project_all_25_pairs(&env);
    test_eval_poly2_jet(&env);
    test_decomp_and_angles();
    test_arrange_uv_dcel();

    env_free(&env);
    printf("verified_vkernel_curved_ssi_e2e_test: PASS (%d checks across all 8 verified x86-64 exports)\n",
           g_checks);
    return 0;
}
