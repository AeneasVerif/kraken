/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 24 exported kernel-verified
 * SysV x86-64 Stage-V2 Unified Arena-Backed Exact Algebraic Runtime Engine functions
 * emitted by `scripts/EmitVKernelAlgAsm.lean` (from
 * `NativeBRepVKernelAlg.brepVKernelAlgReal`, `<= std3`, `0 sorry`, `0` relocations):
 *   1. leanqbe_brep_vkalg_bi_cmp_mag
 *   2. leanqbe_brep_vkalg_bi_cmp
 *   3. leanqbe_brep_vkalg_bi_add_sub
 *   4. leanqbe_brep_vkalg_bi_mul
 *   5. leanqbe_brep_vkalg_bi_gcd_u64
 *   6. leanqbe_brep_vkalg_bi_div_exact
 *   7. leanqbe_brep_vkalg_bi_gcd
 *   8. leanqbe_brep_vkalg_ball_eval_poly1
 *   9. leanqbe_brep_vkalg_poly1_eval_rat_sgn
 *  10. leanqbe_brep_vkalg_poly1_deriv
 *  11. leanqbe_brep_vkalg_poly1_pseudo_rem
 *  12. leanqbe_brep_vkalg_poly1_gcd_prs
 *  13. leanqbe_brep_vkalg_poly1_squarefree
 *  14. leanqbe_brep_vkalg_poly1_sturm_count
 *  15. leanqbe_brep_vkalg_algreal_refine
 *  16. leanqbe_brep_vkalg_algreal_cmp
 *  17. leanqbe_brep_vkalg_poly2_lc_v
 *  18. leanqbe_brep_vkalg_poly2_deriv_uv
 *  19. leanqbe_brep_vkalg_poly2_eval_u_rat
 *  20. leanqbe_brep_vkalg_poly2_resultant_v
 *  21. leanqbe_brep_vkalg_poly2_disc_v
 *  22. leanqbe_brep_vkalg_cert_curve_in_halfspace
 *  23. leanqbe_brep_vkalg_check_alg_curves_disjoint
 *  24. leanqbe_brep_vkalg_cyclotomic_cos_minpoly
 *
 * Caller Preconditions:
 * - Layer 1 `bi_*` entrypoints (`bi_cmp_mag`, `bi_cmp`, `bi_add_sub`, `bi_mul`, `bi_div_exact`,
 *   `bi_gcd`) require valid non-NULL pointers (validated by separation-logic ownership in
 *   `BRep/Spec/VKernelAlg.lean`; they do not perform runtime NULL checks). All higher-layer
 *   entrypoints (`ball_eval_poly1`, `poly1_*`, `algreal_*`, `poly2_*`, `cert_curve_in_halfspace`,
 *   `check_alg_curves_disjoint`, `cyclotomic_cos_minpoly`) check NULL pointers fail-closed and
 *   return `BREP_ERR_DEGENERATE = 3`.
 * - Output buffers must not alias input buffers; arena/scratch capacities must meet the
 *   `BREP_VKALG_SCR_*_MIN` minimums below.
 */
#ifndef LEANQBE_BREP_VKERNEL_ALG_PROTO_H
#define LEANQBE_BREP_VKERNEL_ALG_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_VKALG_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_VKALG_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* Exact bounds & status codes matching BRep/Src/VKernelAlgHeader.lean (ABI-locked). */
#define BREP_VKALG_MAX_COUNT      0x0FFFFFFFULL
#define BREP_VKALG_LIMB_MASK      0xFFFFFFFFULL
#define BREP_VKALG_LIMB_BASE      0x100000000ULL
#define BREP_VKALG_MAX_DEG        32ULL
#define BREP_VKALG_MAX_POLY1_LEN  33ULL
#define BREP_VKALG_MAX_BIV_DEG    12ULL
#define BREP_VKALG_MAX_BIV_LEN    13ULL
#define BREP_VKALG_MAX_SYLV_N     24ULL
#define BREP_VKALG_MAX_CYC_N      32ULL
#define BREP_VKALG_BALL_MANT_MAX  536870912ULL
#define BREP_VKALG_BALL_EXP_MAX   1000000LL

#define BREP_VKALG_SCR_NUMS_MIN   3584ULL
#define BREP_VKALG_SCR_POLYS_MIN  32ULL
#define BREP_VKALG_SCR_BIVS_MIN   8ULL
#define BREP_VKALG_SCR_RATS_MIN   16ULL

typedef struct {
    uint64_t off;
    uint64_t len;
    uint64_t neg;
    uint64_t pad;
} BrepVkAlgNum;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgNum) == 32, "BrepVkAlgNum must be 32 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgNum, off) == 0, "BrepVkAlgNum.off");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgNum, len) == 8, "BrepVkAlgNum.len");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgNum, neg) == 16, "BrepVkAlgNum.neg");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgNum, pad) == 24, "BrepVkAlgNum.pad");

typedef struct {
    uint64_t     *limbs;
    uint64_t      len;
    uint64_t      cap;
    BrepVkAlgNum *tmp;
} BrepVkAlgArena;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgArena) == 32, "BrepVkAlgArena must be 32 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgArena, limbs) == 0, "BrepVkAlgArena.limbs");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgArena, len) == 8, "BrepVkAlgArena.len");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgArena, cap) == 16, "BrepVkAlgArena.cap");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgArena, tmp) == 24, "BrepVkAlgArena.tmp");

typedef struct {
    int64_t  mid;
    uint64_t rad;
    int64_t  exp;
    uint64_t pad;
} BrepVkAlgBall;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgBall) == 32, "BrepVkAlgBall must be 32 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgBall, mid) == 0, "BrepVkAlgBall.mid");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgBall, rad) == 8, "BrepVkAlgBall.rad");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgBall, exp) == 16, "BrepVkAlgBall.exp");

typedef struct {
    BrepVkAlgNum num;
    BrepVkAlgNum den;
} BrepVkAlgRat;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgRat) == 64, "BrepVkAlgRat must be 64 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgRat, num) == 0, "BrepVkAlgRat.num");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgRat, den) == 32, "BrepVkAlgRat.den");

typedef struct {
    BrepVkAlgNum *c;
    uint64_t      len;
    uint64_t      cap;
    uint64_t      pad;
} BrepVkAlgPoly1;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgPoly1) == 32, "BrepVkAlgPoly1 must be 32 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly1, c) == 0, "BrepVkAlgPoly1.c");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly1, len) == 8, "BrepVkAlgPoly1.len");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly1, cap) == 16, "BrepVkAlgPoly1.cap");

typedef struct {
    BrepVkAlgPoly1 poly;
    BrepVkAlgRat   lo;
    BrepVkAlgRat   hi;
} BrepVkAlgReal;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgReal) == 160, "BrepVkAlgReal must be 160 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgReal, poly) == 0, "BrepVkAlgReal.poly");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgReal, lo) == 32, "BrepVkAlgReal.lo");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgReal, hi) == 96, "BrepVkAlgReal.hi");

typedef struct {
    BrepVkAlgNum *c;
    uint64_t      len_u;
    uint64_t      len_v;
    uint64_t      stride_u;
} BrepVkAlgPoly2;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgPoly2) == 32, "BrepVkAlgPoly2 must be 32 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly2, c) == 0, "BrepVkAlgPoly2.c");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly2, len_u) == 8, "BrepVkAlgPoly2.len_u");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly2, len_v) == 16, "BrepVkAlgPoly2.len_v");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgPoly2, stride_u) == 24, "BrepVkAlgPoly2.stride_u");

typedef struct {
    BrepVkAlgPoly2 curve;
    BrepVkAlgRat   u0;
    BrepVkAlgRat   u1;
} BrepVkAlgCurveSeg;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgCurveSeg) == 160, "BrepVkAlgCurveSeg must be 160 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCurveSeg, curve) == 0, "BrepVkAlgCurveSeg.curve");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCurveSeg, u0) == 32, "BrepVkAlgCurveSeg.u0");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCurveSeg, u1) == 96, "BrepVkAlgCurveSeg.u1");

typedef struct {
    BrepVkAlgNum a;
    BrepVkAlgNum b;
    BrepVkAlgNum c;
} BrepVkAlgLinHalf;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgLinHalf) == 96, "BrepVkAlgLinHalf must be 96 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgLinHalf, a) == 0, "BrepVkAlgLinHalf.a");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgLinHalf, b) == 32, "BrepVkAlgLinHalf.b");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgLinHalf, c) == 64, "BrepVkAlgLinHalf.c");

typedef struct {
    BrepVkAlgRat u_lo;
    BrepVkAlgRat u_hi;
} BrepVkAlgRatRange;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgRatRange) == 128, "BrepVkAlgRatRange must be 128 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgRatRange, u_lo) == 0, "BrepVkAlgRatRange.u_lo");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgRatRange, u_hi) == 64, "BrepVkAlgRatRange.u_hi");

typedef struct {
    BrepVkAlgPoly1 psi_2cos;
    BrepVkAlgRat   cos_lo;
    BrepVkAlgRat   cos_hi;
    BrepVkAlgRat   sin_lo;
    BrepVkAlgRat   sin_hi;
} BrepVkAlgCycloFrame;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgCycloFrame) == 288,
                         "BrepVkAlgCycloFrame must be 288 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCycloFrame, psi_2cos) == 0,
                         "BrepVkAlgCycloFrame.psi_2cos");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCycloFrame, cos_lo) == 32,
                         "BrepVkAlgCycloFrame.cos_lo");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgCycloFrame, sin_hi) == 224,
                         "BrepVkAlgCycloFrame.sin_hi");

typedef struct {
    BrepVkAlgNum   *poly_nums;
    uint64_t        poly_cap;
    BrepVkAlgPoly1 *polys;
    uint64_t        polys_cap;
    BrepVkAlgPoly2 *bivs;
    uint64_t        bivs_cap;
    BrepVkAlgRat   *rats;
    uint64_t        rats_cap;
} BrepVkAlgScratch;

BREP_VKALG_STATIC_ASSERT(sizeof(BrepVkAlgScratch) == 64, "BrepVkAlgScratch must be 64 bytes");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgScratch, poly_nums) == 0,
                         "BrepVkAlgScratch.poly_nums");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgScratch, polys) == 16, "BrepVkAlgScratch.polys");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgScratch, bivs) == 32, "BrepVkAlgScratch.bivs");
BREP_VKALG_STATIC_ASSERT(offsetof(BrepVkAlgScratch, rats) == 48, "BrepVkAlgScratch.rats");

#if defined(BREP_LINK_VERIFIED_X64_VKERNEL_ALG)
#define BREP_VKALG_DECL
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_VKALG_DECL __attribute__((weak))
#else
#define BREP_VKALG_DECL
#endif

BREP_VKALG_DECL int64_t leanqbe_brep_vkalg_bi_cmp_mag(
    const uint64_t *limbs, uint64_t off_a, uint64_t len_a, uint64_t off_b, uint64_t len_b);
BREP_VKALG_DECL int64_t leanqbe_brep_vkalg_bi_cmp(
    const uint64_t *limbs, const BrepVkAlgNum *a, const BrepVkAlgNum *b);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_bi_add_sub(
    BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b,
    uint64_t flip_b, BrepVkAlgNum *out);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_bi_mul(
    BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b, BrepVkAlgNum *out);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_bi_gcd_u64(uint64_t a, uint64_t b);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_bi_div_exact(
    BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b, BrepVkAlgNum *out_q);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_bi_gcd(
    BrepVkAlgArena *arena, const BrepVkAlgNum *a, const BrepVkAlgNum *b, BrepVkAlgNum *out_g);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_ball_eval_poly1(
    const uint64_t *limbs, const BrepVkAlgPoly1 *p, const BrepVkAlgBall *ball, int64_t *sgn_out);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_eval_rat_sgn(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p, const BrepVkAlgRat *x, int64_t *sgn_out);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_deriv(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p, BrepVkAlgPoly1 *out_dp);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_pseudo_rem(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *a, const BrepVkAlgPoly1 *b,
    BrepVkAlgPoly1 *out_r, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_gcd_prs(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *a, const BrepVkAlgPoly1 *b,
    BrepVkAlgPoly1 *out_g, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_squarefree(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p, BrepVkAlgPoly1 *out_sf, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly1_sturm_count(
    BrepVkAlgArena *arena, const BrepVkAlgPoly1 *p, const BrepVkAlgRat *a_rat,
    const BrepVkAlgRat *b_rat, uint64_t *count_out, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_algreal_refine(
    BrepVkAlgArena *arena, BrepVkAlgReal *x, uint64_t steps, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_algreal_cmp(
    BrepVkAlgArena *arena, const BrepVkAlgReal *a, const BrepVkAlgReal *b,
    int64_t *cmp_out, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly2_lc_v(
    const BrepVkAlgPoly2 *f, BrepVkAlgPoly1 *out_lc);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly2_deriv_uv(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, uint64_t axis, BrepVkAlgPoly2 *out_df);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly2_eval_u_rat(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, const BrepVkAlgRat *u_rat,
    BrepVkAlgPoly1 *out_pv, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly2_resultant_v(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, const BrepVkAlgPoly2 *g,
    BrepVkAlgPoly1 *out_res, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_poly2_disc_v(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, BrepVkAlgPoly1 *out_disc,
    BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_cert_curve_in_halfspace(
    BrepVkAlgArena *arena, const BrepVkAlgCurveSeg *seg, const BrepVkAlgLinHalf *lin,
    uint64_t *cert_out, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_check_alg_curves_disjoint(
    BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f, const BrepVkAlgPoly2 *g,
    const BrepVkAlgRatRange *range_u, uint64_t *disjoint_out, BrepVkAlgScratch *scr);
BREP_VKALG_DECL uint64_t leanqbe_brep_vkalg_cyclotomic_cos_minpoly(
    BrepVkAlgArena *arena, uint64_t n, BrepVkAlgCycloFrame *out_frame, BrepVkAlgScratch *scr);

#ifdef __cplusplus
}
#endif

#endif
