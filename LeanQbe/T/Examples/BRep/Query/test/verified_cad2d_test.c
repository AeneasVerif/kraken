/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 Silicon Unit Test for ALL 22 Kernel-Verified Phase-3d 2D Algebraic CAD &
 * AutoBarrier Certifier Functions emitted by scripts/EmitBRepCertsAsm.lean
 * (--target cad2d_cert, from Query.Amd64.NativeCad2DCert.bqCad2DCertReal):
 *   1.  leanqbe_bq_cad2d_div_floor_2s
 *   2.  leanqbe_bq_cad2d_div_ceil_2s
 *   3.  leanqbe_bq_cad2d_pow_nonneg_lo
 *   4.  leanqbe_bq_cad2d_pow_nonneg_hi
 *   5.  leanqbe_bq_cad2d_pow_lo
 *   6.  leanqbe_bq_cad2d_pow_hi
 *   7.  leanqbe_bq_cad2d_iv_mul_lo
 *   8.  leanqbe_bq_cad2d_iv_mul_hi
 *   9.  leanqbe_bq_cad2d_acc_lo_step
 *  10.  leanqbe_bq_cad2d_acc_hi_step
 *  11.  leanqbe_bq_cad2d_eval_biv_iv_core
 *  12.  leanqbe_bq_cad2d_eval_biv_iv
 *  13.  leanqbe_bq_cad2d_check_barriers
 *  14.  leanqbe_bq_cad2d_check_box_sign_inv
 *  15.  leanqbe_bq_cad2d_check_one_barrier_nz
 *  16.  leanqbe_bq_cad2d_check_root_span
 *  17.  leanqbe_bq_cad2d_check_one_fiber_span
 *  18.  leanqbe_bq_cad2d_check_fiber_lift
 *  19.  leanqbe_bq_cad2d_check_leaves_disjoint
 *  20.  leanqbe_bq_cad2d_check_invalid_leaf
 *  21.  leanqbe_bq_cad2d_check_quadtree_cover
 *  22.  leanqbe_bq_cad2d_check_all
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define BREP_OK            1ULL
#define BREP_ERR_CERT_FAIL 6ULL

#define CAD2D_MAX_DEG      8ULL
#define CAD2D_MAX_SHIFT    16ULL
#define CAD2D_MAX_TERMS    64ULL
#define CAD2D_MAX_BARRIERS 256ULL
#define CAD2D_MAX_POOL     4096ULL
#define CAD2D_MAX_SPANS    256ULL
#define CAD2D_MAX_LEAVES   256ULL

#define CAD2D_MAX_COEFF    268435456LL
#define CAD2D_MAX_IV       1073741824LL
#define CAD2D_MAX_PROD     1152921504606846976LL
#define CAD2D_MAX_ACC      2305843009213693952LL
#define CAD2D_IV_ERR       4611686018427387904LL

#define CAD2D_SIGN_POS     1LL
#define CAD2D_SIGN_NEG     (-1LL)
#define CAD2D_SIGN_INDET   0LL

#define CAD2D_SPAN_SECTOR  0ULL
#define CAD2D_SPAN_ROOT    1ULL

#define CAD2D_LEAF_INVALID     0ULL
#define CAD2D_LEAF_VALID       1ULL
#define CAD2D_LEAF_ALL_INVALID 2ULL

#define CAD2D_MODE_FIBER    1ULL
#define CAD2D_MODE_QUADTREE 2ULL
#define CAD2D_MODE_ALL      3ULL

typedef struct {
    int64_t  coeff;
    uint64_t ex;
    uint64_t ey;
    uint64_t pad;
} Cad2DTerm;

_Static_assert(sizeof(Cad2DTerm) == 32, "Cad2DTerm must be 32 bytes");
_Static_assert(offsetof(Cad2DTerm, coeff) == 0, "Cad2DTerm.coeff");
_Static_assert(offsetof(Cad2DTerm, ex) == 8, "Cad2DTerm.ex");
_Static_assert(offsetof(Cad2DTerm, ey) == 16, "Cad2DTerm.ey");
_Static_assert(offsetof(Cad2DTerm, pad) == 24, "Cad2DTerm.pad");

typedef struct {
    int64_t x_lo;
    int64_t x_hi;
    int64_t y_lo;
    int64_t y_hi;
} Cad2DBox;

_Static_assert(sizeof(Cad2DBox) == 32, "Cad2DBox must be 32 bytes");
_Static_assert(offsetof(Cad2DBox, x_lo) == 0, "Cad2DBox.x_lo");
_Static_assert(offsetof(Cad2DBox, x_hi) == 8, "Cad2DBox.x_hi");
_Static_assert(offsetof(Cad2DBox, y_lo) == 16, "Cad2DBox.y_lo");
_Static_assert(offsetof(Cad2DBox, y_hi) == 24, "Cad2DBox.y_hi");

typedef struct {
    uint64_t term_off;
    uint64_t term_len;
    int64_t  req_sign;
    uint64_t flags;
} Cad2DBarrier;

_Static_assert(sizeof(Cad2DBarrier) == 32, "Cad2DBarrier must be 32 bytes");
_Static_assert(offsetof(Cad2DBarrier, term_off) == 0, "Cad2DBarrier.term_off");
_Static_assert(offsetof(Cad2DBarrier, term_len) == 8, "Cad2DBarrier.term_len");
_Static_assert(offsetof(Cad2DBarrier, req_sign) == 16, "Cad2DBarrier.req_sign");
_Static_assert(offsetof(Cad2DBarrier, flags) == 24, "Cad2DBarrier.flags");

typedef struct {
    int64_t  x_sample;
    int64_t  y_dom_lo;
    int64_t  y_dom_hi;
    uint64_t scale_shift;
    uint64_t n_spans;
    uint64_t expected_roots;
    uint64_t pad0;
    uint64_t pad1;
} Cad2DFiberHdr;

_Static_assert(sizeof(Cad2DFiberHdr) == 64, "Cad2DFiberHdr must be 64 bytes");
_Static_assert(offsetof(Cad2DFiberHdr, x_sample) == 0, "Cad2DFiberHdr.x_sample");
_Static_assert(offsetof(Cad2DFiberHdr, y_dom_lo) == 8, "Cad2DFiberHdr.y_dom_lo");
_Static_assert(offsetof(Cad2DFiberHdr, y_dom_hi) == 16, "Cad2DFiberHdr.y_dom_hi");
_Static_assert(offsetof(Cad2DFiberHdr, scale_shift) == 24, "Cad2DFiberHdr.scale_shift");
_Static_assert(offsetof(Cad2DFiberHdr, n_spans) == 32, "Cad2DFiberHdr.n_spans");
_Static_assert(offsetof(Cad2DFiberHdr, expected_roots) == 40, "Cad2DFiberHdr.expected_roots");

typedef struct {
    int64_t  y_lo;
    int64_t  y_hi;
    uint64_t kind;
    uint64_t barrier_idx;
    int64_t  lo_sign;
    int64_t  hi_sign;
    uint64_t pad0;
    uint64_t pad1;
} Cad2DFiberSpan;

_Static_assert(sizeof(Cad2DFiberSpan) == 64, "Cad2DFiberSpan must be 64 bytes");
_Static_assert(offsetof(Cad2DFiberSpan, y_lo) == 0, "Cad2DFiberSpan.y_lo");
_Static_assert(offsetof(Cad2DFiberSpan, y_hi) == 8, "Cad2DFiberSpan.y_hi");
_Static_assert(offsetof(Cad2DFiberSpan, kind) == 16, "Cad2DFiberSpan.kind");
_Static_assert(offsetof(Cad2DFiberSpan, barrier_idx) == 24, "Cad2DFiberSpan.barrier_idx");
_Static_assert(offsetof(Cad2DFiberSpan, lo_sign) == 32, "Cad2DFiberSpan.lo_sign");
_Static_assert(offsetof(Cad2DFiberSpan, hi_sign) == 40, "Cad2DFiberSpan.hi_sign");

typedef struct {
    Cad2DBox target;
    uint64_t scale_shift;
    uint64_t n_leaves;
    uint64_t pad0;
    uint64_t pad1;
} Cad2DQuadHdr;

_Static_assert(sizeof(Cad2DQuadHdr) == 64, "Cad2DQuadHdr must be 64 bytes");
_Static_assert(offsetof(Cad2DQuadHdr, target) == 0, "Cad2DQuadHdr.target");
_Static_assert(offsetof(Cad2DQuadHdr, scale_shift) == 32, "Cad2DQuadHdr.scale_shift");
_Static_assert(offsetof(Cad2DQuadHdr, n_leaves) == 40, "Cad2DQuadHdr.n_leaves");

typedef struct {
    Cad2DBox box;
    int64_t  wit_x;
    int64_t  wit_y;
    uint64_t status;
    uint64_t wit_barrier;
} Cad2DQuadLeaf;

_Static_assert(sizeof(Cad2DQuadLeaf) == 64, "Cad2DQuadLeaf must be 64 bytes");
_Static_assert(offsetof(Cad2DQuadLeaf, box) == 0, "Cad2DQuadLeaf.box");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_x) == 32, "Cad2DQuadLeaf.wit_x");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_y) == 40, "Cad2DQuadLeaf.wit_y");
_Static_assert(offsetof(Cad2DQuadLeaf, status) == 48, "Cad2DQuadLeaf.status");
_Static_assert(offsetof(Cad2DQuadLeaf, wit_barrier) == 56, "Cad2DQuadLeaf.wit_barrier");

typedef struct {
    uint64_t      n_pool_terms;
    uint64_t      n_barriers;
    uint64_t      scale_shift;
    uint64_t      mode_flags;
    Cad2DFiberHdr fiber_hdr;
    Cad2DQuadHdr  quad_hdr;
} Cad2DCertHdr;

_Static_assert(sizeof(Cad2DCertHdr) == 160, "Cad2DCertHdr must be 160 bytes");
_Static_assert(offsetof(Cad2DCertHdr, n_pool_terms) == 0, "Cad2DCertHdr.n_pool_terms");
_Static_assert(offsetof(Cad2DCertHdr, n_barriers) == 8, "Cad2DCertHdr.n_barriers");
_Static_assert(offsetof(Cad2DCertHdr, scale_shift) == 16, "Cad2DCertHdr.scale_shift");
_Static_assert(offsetof(Cad2DCertHdr, mode_flags) == 24, "Cad2DCertHdr.mode_flags");
_Static_assert(offsetof(Cad2DCertHdr, fiber_hdr) == 32, "Cad2DCertHdr.fiber_hdr");
_Static_assert(offsetof(Cad2DCertHdr, quad_hdr) == 96, "Cad2DCertHdr.quad_hdr");

/* Verified SysV x86-64 exports from NativeCad2DCert.bqCad2DCertReal */
extern int64_t leanqbe_bq_cad2d_div_floor_2s(int64_t p, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_div_ceil_2s(int64_t p, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_pow_nonneg_lo(int64_t a, uint64_t e, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_pow_nonneg_hi(int64_t a, uint64_t e, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_pow_lo(int64_t lo, int64_t hi, uint64_t e, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_pow_hi(int64_t lo, int64_t hi, uint64_t e, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_iv_mul_lo(int64_t alo, int64_t ahi, int64_t blo,
                                          int64_t bhi, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_iv_mul_hi(int64_t alo, int64_t ahi, int64_t blo,
                                          int64_t bhi, uint64_t shift);
extern int64_t leanqbe_bq_cad2d_acc_lo_step(int64_t acc, int64_t c, int64_t mlo, int64_t mhi);
extern int64_t leanqbe_bq_cad2d_acc_hi_step(int64_t acc, int64_t c, int64_t mlo, int64_t mhi);
extern int64_t leanqbe_bq_cad2d_eval_biv_iv_core(const Cad2DTerm *terms, uint64_t packed,
                                                 int64_t x_lo, int64_t x_hi,
                                                 int64_t y_lo, int64_t y_hi);
extern int64_t leanqbe_bq_cad2d_eval_biv_iv(const Cad2DTerm *terms, uint64_t n_terms,
                                            const Cad2DBox *box, uint64_t shift);
extern uint64_t leanqbe_bq_cad2d_check_barriers(const Cad2DTerm *term_pool,
                                                uint64_t n_pool_terms,
                                                const Cad2DBarrier *barriers,
                                                uint64_t n_barriers);
extern uint64_t leanqbe_bq_cad2d_check_box_sign_inv(const Cad2DTerm *term_pool,
                                                    uint64_t n_pool_terms,
                                                    const Cad2DBarrier *barriers,
                                                    uint64_t n_barriers,
                                                    const Cad2DBox *box,
                                                    uint64_t shift);
extern uint64_t leanqbe_bq_cad2d_check_one_barrier_nz(const Cad2DTerm *term_pool,
                                                      uint64_t n_pool_terms,
                                                      const Cad2DBarrier *b,
                                                      const Cad2DFiberHdr *hdr,
                                                      const Cad2DFiberSpan *sp);
extern uint64_t leanqbe_bq_cad2d_check_root_span(const Cad2DTerm *term_pool,
                                                 uint64_t n_pool_terms,
                                                 const Cad2DBarrier *barriers,
                                                 uint64_t n_barriers,
                                                 const Cad2DFiberHdr *hdr,
                                                 const Cad2DFiberSpan *sp);
extern uint64_t leanqbe_bq_cad2d_check_one_fiber_span(const Cad2DTerm *term_pool,
                                                      uint64_t n_pool_terms,
                                                      const Cad2DBarrier *barriers,
                                                      uint64_t n_barriers,
                                                      const Cad2DFiberHdr *hdr,
                                                      const Cad2DFiberSpan *sp);
extern uint64_t leanqbe_bq_cad2d_check_fiber_lift(const Cad2DTerm *term_pool,
                                                  uint64_t n_pool_terms,
                                                  const Cad2DBarrier *barriers,
                                                  uint64_t n_barriers,
                                                  const Cad2DFiberHdr *hdr,
                                                  const Cad2DFiberSpan *spans);
extern uint64_t leanqbe_bq_cad2d_check_leaves_disjoint(const Cad2DQuadLeaf *leaves,
                                                       uint64_t n_leaves);
extern uint64_t leanqbe_bq_cad2d_check_invalid_leaf(const Cad2DTerm *term_pool,
                                                    uint64_t n_pool_terms,
                                                    const Cad2DBarrier *barriers,
                                                    uint64_t n_barriers,
                                                    const Cad2DQuadHdr *hdr,
                                                    const Cad2DQuadLeaf *lf);
extern uint64_t leanqbe_bq_cad2d_check_quadtree_cover(const Cad2DTerm *term_pool,
                                                      uint64_t n_pool_terms,
                                                      const Cad2DBarrier *barriers,
                                                      uint64_t n_barriers,
                                                      const Cad2DQuadHdr *hdr,
                                                      const Cad2DQuadLeaf *leaves);
extern uint64_t leanqbe_bq_cad2d_check_all(const Cad2DCertHdr *cert,
                                           const Cad2DTerm *term_pool,
                                           const Cad2DBarrier *barriers,
                                           const Cad2DFiberSpan *spans,
                                           const Cad2DQuadLeaf *leaves);

static int g_pass = 0;
static int g_fail = 0;

#define CHECK_EQ_I64(name, got, want) do { \
    int64_t _g = (got), _w = (want); \
    if (_g == _w) { \
        g_pass++; \
    } else { \
        fprintf(stderr, "FAIL [%s]: got %lld, want %lld\n", \
                (name), (long long)_g, (long long)_w); \
        g_fail++; \
    } \
} while (0)

#define CHECK_EQ_U64(name, got, want) do { \
    uint64_t _g = (got), _w = (want); \
    if (_g == _w) { \
        g_pass++; \
    } else { \
        fprintf(stderr, "FAIL [%s]: got %llu, want %llu\n", \
                (name), (unsigned long long)_g, (unsigned long long)_w); \
        g_fail++; \
    } \
} while (0)

static void test_dyadic_helpers(void) {
    /* Exact outward rounding for positive and negative numerators */
    CHECK_EQ_I64("div_floor_pos_exact", leanqbe_bq_cad2d_div_floor_2s(32, 4), 2);
    CHECK_EQ_I64("div_floor_pos_rem",   leanqbe_bq_cad2d_div_floor_2s(33, 4), 2);
    CHECK_EQ_I64("div_floor_neg_exact", leanqbe_bq_cad2d_div_floor_2s(-32, 4), -2);
    CHECK_EQ_I64("div_floor_neg_rem",   leanqbe_bq_cad2d_div_floor_2s(-33, 4), -3);
    CHECK_EQ_I64("div_floor_bad_shift", leanqbe_bq_cad2d_div_floor_2s(10, 17), CAD2D_IV_ERR);

    CHECK_EQ_I64("div_ceil_pos_exact",  leanqbe_bq_cad2d_div_ceil_2s(32, 4), 2);
    CHECK_EQ_I64("div_ceil_pos_rem",    leanqbe_bq_cad2d_div_ceil_2s(33, 4), 3);
    CHECK_EQ_I64("div_ceil_neg_exact",  leanqbe_bq_cad2d_div_ceil_2s(-32, 4), -2);
    CHECK_EQ_I64("div_ceil_neg_rem",    leanqbe_bq_cad2d_div_ceil_2s(-33, 4), -2);
    CHECK_EQ_I64("div_ceil_overflow",   leanqbe_bq_cad2d_div_ceil_2s(CAD2D_MAX_PROD + 1, 2),
                 CAD2D_IV_ERR);

    /* Powers at shift=4 (1.0 = 16): (3/2)^2 = 9/4 = 36/16; [-2, 3]^2 = [0, 9] = [0, 144] */
    CHECK_EQ_I64("pow_nonneg_lo_sq", leanqbe_bq_cad2d_pow_nonneg_lo(24, 2, 4), 36);
    CHECK_EQ_I64("pow_nonneg_hi_sq", leanqbe_bq_cad2d_pow_nonneg_hi(24, 2, 4), 36);
    CHECK_EQ_I64("pow_lo_straddle_even", leanqbe_bq_cad2d_pow_lo(-32, 48, 2, 4), 0);
    CHECK_EQ_I64("pow_hi_straddle_even", leanqbe_bq_cad2d_pow_hi(-32, 48, 2, 4), 144);
    CHECK_EQ_I64("pow_lo_straddle_odd",  leanqbe_bq_cad2d_pow_lo(-32, 16, 3, 4), -128);
    CHECK_EQ_I64("pow_hi_straddle_odd",  leanqbe_bq_cad2d_pow_hi(-32, 16, 3, 4), 16);
    CHECK_EQ_I64("pow_lo_deg9_err",      leanqbe_bq_cad2d_pow_lo(16, 16, 9, 4), CAD2D_IV_ERR);

    /* Interval multiplication: [-2, 3] * [-1, 4] = [-8, 12] -> [-128, 192] at shift=4 */
    CHECK_EQ_I64("iv_mul_lo", leanqbe_bq_cad2d_iv_mul_lo(-32, 48, -16, 64, 4), -128);
    CHECK_EQ_I64("iv_mul_hi", leanqbe_bq_cad2d_iv_mul_hi(-32, 48, -16, 64, 4), 192);

    /* Accumulation steps */
    CHECK_EQ_I64("acc_lo_pos", leanqbe_bq_cad2d_acc_lo_step(100, 3, -5, 7), 85);
    CHECK_EQ_I64("acc_lo_neg", leanqbe_bq_cad2d_acc_lo_step(100, -3, -5, 7), 79);
    CHECK_EQ_I64("acc_hi_pos", leanqbe_bq_cad2d_acc_hi_step(100, 3, -5, 7), 121);
    CHECK_EQ_I64("acc_hi_neg", leanqbe_bq_cad2d_acc_hi_step(100, -3, -5, 7), 115);
}

static void test_track1_flange_and_tripod_barriers(void) {
    /*
     * Track 1 AutoBarrier polynomials:
     *   b0 (flange deg-4 bolt-hole collision): 2*x^4 - 20*x^2 + 5
     *       roots at x^2 = 5 +/- 3*sqrt(10)/2 -> positive roots ~0.5065 and ~3.1214
     *   b1 (flange linear rim clearance): 2*x - 25 (root at x = 12.5)
     *   b2 (tripod_boss quadratic clearance): x^2 + 8*x - 112 (pos root sqrt(128)-4 ~ 7.3137)
     */
    const Cad2DTerm pool[8] = {
        /* b0: 2*x^4 - 20*x^2 + 5 (off 0, len 3) */
        {  2, 4, 0, 0 }, { -20, 2, 0, 0 }, { 5, 0, 0, 0 },
        /* b1: 2*x - 25 (off 3, len 2) */
        {  2, 1, 0, 0 }, { -25, 0, 0, 0 },
        /* b2: x^2 + 8*x - 112 (off 5, len 3) */
        {  1, 2, 0, 0 }, {   8, 1, 0, 0 }, { -112, 0, 0, 0 },
    };
    const Cad2DBarrier flange_bars_mid[2] = {
        { 0, 3, CAD2D_SIGN_NEG, 0 },
        { 3, 2, CAD2D_SIGN_NEG, 0 },
    };
    const Cad2DBarrier flange_bars_hi[2] = {
        { 0, 3, CAD2D_SIGN_POS, 0 },
        { 3, 2, CAD2D_SIGN_NEG, 0 },
    };
    const Cad2DBarrier tripod_bar_pos[1] = {
        { 5, 3, CAD2D_SIGN_POS, 0 },
    };

    CHECK_EQ_U64("track1_check_barriers_ok",
                 leanqbe_bq_cad2d_check_barriers(pool, 8, flange_bars_hi, 2), BREP_OK);

    /* Shift = 4 (1.0 = 16). Box x in [1.5, 2.0] = [24, 32]: b0 < 0 and b1 < 0 */
    const Cad2DBox box_flange_neg = { 24, 32, 0, 16 };
    CHECK_EQ_I64("flange_deg4_strict_neg",
                 leanqbe_bq_cad2d_eval_biv_iv(pool, 3, &box_flange_neg, 4), CAD2D_SIGN_NEG);
    CHECK_EQ_U64("flange_box_mid_sign_inv_ok",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, flange_bars_mid, 2,
                                                     &box_flange_neg, 4),
                 BREP_OK);

    /* Box x in [5.0, 6.0] = [80, 96]: b0 > 0 and b1 < 0 */
    const Cad2DBox box_flange_pos = { 80, 96, 0, 16 };
    CHECK_EQ_I64("flange_deg4_strict_pos",
                 leanqbe_bq_cad2d_eval_biv_iv(pool, 3, &box_flange_pos, 4), CAD2D_SIGN_POS);
    CHECK_EQ_U64("flange_box_hi_sign_inv_ok",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, flange_bars_hi, 2,
                                                     &box_flange_pos, 4),
                 BREP_OK);

    /* Adversarial: box x in [3.0, 3.25] = [48, 52] straddles root ~3.1214 -> INDET / FAIL */
    const Cad2DBox box_flange_root = { 48, 52, 0, 16 };
    CHECK_EQ_I64("flange_deg4_straddle_indet",
                 leanqbe_bq_cad2d_eval_biv_iv(pool, 3, &box_flange_root, 4), CAD2D_SIGN_INDET);
    CHECK_EQ_U64("flange_box_root_fail",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, flange_bars_hi, 2,
                                                     &box_flange_root, 4),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial: wrong req_sign (+1 on a STRICT_NEG box) -> FAIL */
    CHECK_EQ_U64("flange_wrong_req_sign_fail",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, flange_bars_hi, 2,
                                                     &box_flange_neg, 4),
                 BREP_ERR_CERT_FAIL);

    /* Tripod boss: x^2 + 8x - 112 positive on [8, 12] = [128, 192], INDET on [7, 8] = [112, 128] */
    const Cad2DBox box_tripod_pos = { 128, 192, 0, 16 };
    const Cad2DBox box_tripod_str = { 112, 128, 0, 16 };
    CHECK_EQ_U64("tripod_pos_ok",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, tripod_bar_pos, 1,
                                                     &box_tripod_pos, 4),
                 BREP_OK);
    CHECK_EQ_U64("tripod_straddle_fail",
                 leanqbe_bq_cad2d_check_box_sign_inv(pool, 8, tripod_bar_pos, 1,
                                                     &box_tripod_str, 4),
                 BREP_ERR_CERT_FAIL);
}

static void test_mccallum_conic_fiber_lift(void) {
    /*
     * Phase 5b Quadric/Torus SSI 2D CAD Vertical Fiber Lift:
     *   b0: circle  P0(x, y) = x^2 + y^2 - 25   (at x=2: y = +/-sqrt(21) ~ +/-4.5826)
     *   b1: ellipse P1(x, y) = x^2 + 4*y^2 - 36 (at x=2: y = +/-2*sqrt(2) ~ +/-2.8284)
     * Scale shift = 4 (1.0 = 16): x_sample = 32 (2.0), y in [-96, 96] ([-6, 6]).
     * 4 odd-crossing root brackets -> 9 alternating spans (5 SECTOR + 4 ROOT).
     */
    const Cad2DTerm pool[6] = {
        { 1, 2, 0, 0 }, { 1, 0, 2, 0 }, { -25, 0, 0, 0 },
        { 1, 2, 0, 0 }, { 4, 0, 2, 0 }, { -36, 0, 0, 0 },
    };
    const Cad2DBarrier bars[2] = {
        { 0, 3, CAD2D_SIGN_NEG, 0 },
        { 3, 3, CAD2D_SIGN_NEG, 0 },
    };
    const Cad2DFiberHdr hdr = {
        .x_sample = 32,
        .y_dom_lo = -96,
        .y_dom_hi = 96,
        .scale_shift = 4,
        .n_spans = 9,
        .expected_roots = 4,
        .pad0 = 0,
        .pad1 = 0,
    };
    const Cad2DFiberSpan spans[9] = {
        { -96, -74, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        { -74, -73, CAD2D_SPAN_ROOT,   0,  1, -1, 0, 0 },
        { -73, -46, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        { -46, -45, CAD2D_SPAN_ROOT,   1,  1, -1, 0, 0 },
        { -45,  45, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        {  45,  46, CAD2D_SPAN_ROOT,   1, -1,  1, 0, 0 },
        {  46,  73, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        {  73,  74, CAD2D_SPAN_ROOT,   0, -1,  1, 0, 0 },
        {  74,  96, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
    };

    /* Direct unit checks on helpers 15 & 16 + full fiber lift 17 */
    CHECK_EQ_U64("fiber_one_barrier_nz_ok",
                 leanqbe_bq_cad2d_check_one_barrier_nz(pool, 6, &bars[0], &hdr, &spans[0]),
                 BREP_OK);
    CHECK_EQ_U64("fiber_root_span_ok",
                 leanqbe_bq_cad2d_check_root_span(pool, 6, bars, 2, &hdr, &spans[1]),
                 BREP_OK);
    CHECK_EQ_U64("fiber_one_span_sector_ok",
                 leanqbe_bq_cad2d_check_one_fiber_span(pool, 6, bars, 2, &hdr, &spans[4]),
                 BREP_OK);
    CHECK_EQ_U64("fiber_one_span_root_ok",
                 leanqbe_bq_cad2d_check_one_fiber_span(pool, 6, bars, 2, &hdr, &spans[1]),
                 BREP_OK);
    CHECK_EQ_U64("fiber_lift_conic_4roots_ok",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &hdr, spans),
                 BREP_OK);

    /* Adversarial 1: wrong expected_roots (3 instead of 4) */
    Cad2DFiberHdr bad_hdr = hdr;
    bad_hdr.expected_roots = 3;
    CHECK_EQ_U64("fiber_adv_wrong_root_count",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &bad_hdr, spans),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial 2: flipped root signs (+1 -> +1 instead of +1 -> -1) */
    Cad2DFiberSpan bad_spans[9];
    memcpy(bad_spans, spans, sizeof(spans));
    bad_spans[1].hi_sign = 1;
    CHECK_EQ_U64("fiber_adv_same_root_sign",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &hdr, bad_spans),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial 3: inverted root signs (-1 -> +1 on descending branch) */
    memcpy(bad_spans, spans, sizeof(spans));
    bad_spans[1].lo_sign = -1;
    bad_spans[1].hi_sign = 1;
    CHECK_EQ_U64("fiber_adv_inverted_root_sign",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &hdr, bad_spans),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial 4: gap between consecutive spans */
    memcpy(bad_spans, spans, sizeof(spans));
    bad_spans[2].y_lo = -72;
    CHECK_EQ_U64("fiber_adv_gap_between_spans",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &hdr, bad_spans),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial 5: sector span straddling a root (merged [-96, -46] skips root at -73.32) */
    const Cad2DFiberSpan skipped_root[7] = {
        { -96, -46, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        { -46, -45, CAD2D_SPAN_ROOT,   1,  1, -1, 0, 0 },
        { -45,  45, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        {  45,  46, CAD2D_SPAN_ROOT,   1, -1,  1, 0, 0 },
        {  46,  73, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        {  73,  74, CAD2D_SPAN_ROOT,   0, -1,  1, 0, 0 },
        {  74,  96, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
    };
    bad_hdr = hdr;
    bad_hdr.n_spans = 7;
    bad_hdr.expected_roots = 3;
    CHECK_EQ_U64("fiber_adv_sector_straddles_root",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &bad_hdr, skipped_root),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial 6: adjacent ROOT spans without separating SECTOR */
    const Cad2DFiberSpan adj_roots[3] = {
        { -96, -74, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        { -74, -73, CAD2D_SPAN_ROOT,   0,  1, -1, 0, 0 },
        { -73,  96, CAD2D_SPAN_ROOT,   1,  1, -1, 0, 0 },
    };
    bad_hdr = hdr;
    bad_hdr.n_spans = 3;
    bad_hdr.expected_roots = 2;
    CHECK_EQ_U64("fiber_adv_adjacent_roots",
                 leanqbe_bq_cad2d_check_fiber_lift(pool, 6, bars, 2, &bad_hdr, adj_roots),
                 BREP_ERR_CERT_FAIL);
}

static void test_validmap2d_quadtree_and_check_all(void) {
    /*
     * Track 2 Curved #validMap2D flange2D + composite check_all:
     *   b0: 625 - x^2 - y^2 > 0  (inside radius-25 disk)
     *   b1: y - 4 > 0            (above y = 4)
     * Target box: [0, 32] x [0, 32] at scale_shift = 0 (integer grid).
     * Exact 6-leaf adaptive partition (area sum = 32*32 = 1024):
     *   L0: [0, 32] x [0, 4]    ALL_INVALID (area 128) — b1 <= 0; wait: at y=4, b1=0!
     *       So split y in [0, 3] (ALL_INVALID, b1 < 0 everywhere) and [3, 5] (INVALID, wit y=3)!
     *   Let's build a clean exact 7-leaf partition of [0, 32] x [0, 32] (area = 1024):
     *     L0: [0, 32] x [0, 3]    ALL_INVALID (b1: y-4 in [-4,-1] < 0; wit (1,1))     area=96
     *     L1: [0, 32] x [3, 5]    INVALID     (straddles y=4; wit (1,3) -> b1=-1)     area=64
     *     L2: [0, 15] x [5, 19]   VALID       (x^2+y^2 <= 225+361=586 < 625, y >= 5)  area=210
     *     L3: [15, 25] x [5, 19]  INVALID     (straddles circle; wit (24,10) b0=-51)  area=140
     *     L4: [25, 32] x [5, 19]  ALL_INVALID (x^2+y^2 >= 625+25=650 > 625; wit 26,6) area=98
     *     L5: [0, 15] x [19, 26]  INVALID     (straddles circle; wit (15,25) b0=-225) area=105
     *     L6: [15, 32] x [19, 26] ALL_INVALID (x^2+y^2 >= 225+361=586? No: use [18,32]x[19,32]!)
     *
     * Even cleaner 6-leaf exact partition of [0, 32] x [0, 32] (area = 1024):
     *   L0: [0, 32]  x [0, 3]   ALL_INVALID (b1: y-4 in [-4,-1] < 0; wit (0,0), b1)    area = 96
     *   L1: [0, 32]  x [3, 5]   INVALID     (wit (0,3) -> b1=-1)                       area = 64
     *   L2: [0, 15]  x [5, 19]  VALID       (625-x^2-y^2 >= 39 > 0, y-4 >= 1 > 0)      area = 210
     *   L3: [15, 26] x [5, 19]  INVALID     (wit (26,5) -> 625-676-25=-76 < 0, b0)     area = 154
     *   L4: [26, 32] x [5, 32]  ALL_INVALID (x>=26 => 625-x^2-y^2 <= 625-676-25 < 0)   area = 162
     *   L5: [0, 26]  x [19, 26] INVALID     (wit (26,26) -> 625-676-676 < 0, b0)       area = 182
     *   L6: [0, 26]  x [26, 32] ALL_INVALID (y>=26 => 625-x^2-y^2 <= 625-0-676 < 0)    area = 156
     * Total area: 96 + 64 + 210 + 154 + 162 + 182 + 156 = 1024 == 32 * 32!
     */
    const Cad2DTerm pool[5] = {
        /* b0: 625 - x^2 - y^2 (off 0, len 3) */
        { 625, 0, 0, 0 }, { -1, 2, 0, 0 }, { -1, 0, 2, 0 },
        /* b1: y - 4 (off 3, len 2) */
        {   1, 0, 1, 0 }, { -4, 0, 0, 0 },
    };
    const Cad2DBarrier bars[2] = {
        { 0, 3, CAD2D_SIGN_POS, 0 },
        { 3, 2, CAD2D_SIGN_POS, 0 },
    };
    const Cad2DQuadHdr qhdr = {
        .target = { 0, 32, 0, 32 },
        .scale_shift = 0,
        .n_leaves = 7,
        .pad0 = 0,
        .pad1 = 0,
    };
    const Cad2DQuadLeaf leaves[7] = {
        { {  0, 32,  0,  3 },  0,  0, CAD2D_LEAF_ALL_INVALID, 1 },
        { {  0, 32,  3,  5 },  0,  3, CAD2D_LEAF_INVALID,     1 },
        { {  0, 15,  5, 19 },  0,  0, CAD2D_LEAF_VALID,       0 },
        { { 15, 26,  5, 19 }, 26,  5, CAD2D_LEAF_INVALID,     0 },
        { { 26, 32,  5, 32 }, 26,  5, CAD2D_LEAF_ALL_INVALID, 0 },
        { {  0, 26, 19, 26 }, 26, 26, CAD2D_LEAF_INVALID,     0 },
        { {  0, 26, 26, 32 },  0, 26, CAD2D_LEAF_ALL_INVALID, 0 },
    };

    /* Direct unit checks on helpers 18, 19, 20 */
    CHECK_EQ_U64("quad_leaves_disjoint_ok",
                 leanqbe_bq_cad2d_check_leaves_disjoint(leaves, 7), BREP_OK);
    CHECK_EQ_U64("quad_invalid_leaf_ok",
                 leanqbe_bq_cad2d_check_invalid_leaf(pool, 5, bars, 2, &qhdr, &leaves[1]),
                 BREP_OK);
    CHECK_EQ_U64("quad_all_invalid_leaf_ok",
                 leanqbe_bq_cad2d_check_invalid_leaf(pool, 5, bars, 2, &qhdr, &leaves[4]),
                 BREP_OK);
    CHECK_EQ_U64("quadtree_cover_flange2d_ok",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, leaves),
                 BREP_OK);

    /* Build a matching vertical fiber at x = 15 (scale_shift = 0), y in [0, 32]:
     *   b1(15, y) = y - 4: root at y = 4 -> bracket in [3, 5] (lo=-1, hi=+1; b0 > 0 on [3,5]!)
     *   b0(15, y) = 400 - y^2: root at y = 20 -> bracket in [19, 21] (lo=+1, hi=-1; b1 > 0!)
     *   5 spans: SECTOR[0,3], ROOT[3,5](b1), SECTOR[5,19], ROOT[19,21](b0), SECTOR[21,32].
     */
    const Cad2DFiberSpan fspans[5] = {
        {  0,  3, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        {  3,  5, CAD2D_SPAN_ROOT,   1, -1,  1, 0, 0 },
        {  5, 19, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
        { 19, 21, CAD2D_SPAN_ROOT,   0,  1, -1, 0, 0 },
        { 21, 32, CAD2D_SPAN_SECTOR, 0,  0,  0, 0, 0 },
    };
    const Cad2DCertHdr cert = {
        .n_pool_terms = 5,
        .n_barriers = 2,
        .scale_shift = 0,
        .mode_flags = CAD2D_MODE_ALL,
        .fiber_hdr = {
            .x_sample = 15,
            .y_dom_lo = 0,
            .y_dom_hi = 32,
            .scale_shift = 0,
            .n_spans = 5,
            .expected_roots = 2,
            .pad0 = 0,
            .pad1 = 0,
        },
        .quad_hdr = qhdr,
    };

    /* Top-level check_all (BOTH fiber + quadtree modes!) */
    CHECK_EQ_U64("check_all_flange2d_both_ok",
                 leanqbe_bq_cad2d_check_all(&cert, pool, bars, fspans, leaves),
                 BREP_OK);

    /* Adversarial quadtree 1: overlapping leaves */
    Cad2DQuadLeaf bad_leaves[7];
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[3].box.x_lo = 14; /* overlaps L2 [0, 15] */
    CHECK_EQ_U64("quad_adv_overlap_disjoint_fail",
                 leanqbe_bq_cad2d_check_leaves_disjoint(bad_leaves, 7),
                 BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("quad_adv_overlap_cover_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial quadtree 2: uncovered gap (shrink L2 x_hi from 15 to 14 -> area < 1024) */
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[2].box.x_hi = 14;
    CHECK_EQ_U64("quad_adv_uncovered_gap_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial quadtree 3: false VALID on barrier-straddling leaf L3 */
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[3].status = CAD2D_LEAF_VALID;
    CHECK_EQ_U64("quad_adv_false_valid_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial quadtree 4: INVALID leaf witness outside leaf box */
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[3].wit_x = 27; /* outside [15, 26] */
    CHECK_EQ_U64("quad_adv_witness_outside_box_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial quadtree 5: INVALID leaf witness actually satisfies barrier (b0 > 0) */
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[3].wit_x = 15;
    bad_leaves[3].wit_y = 5; /* 625 - 225 - 25 = +375 > 0 */
    CHECK_EQ_U64("quad_adv_bogus_witness_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial quadtree 6: ALL_INVALID claimed on partially-valid leaf L3 */
    memcpy(bad_leaves, leaves, sizeof(leaves));
    bad_leaves[3].status = CAD2D_LEAF_ALL_INVALID;
    CHECK_EQ_U64("quad_adv_false_all_invalid_fail",
                 leanqbe_bq_cad2d_check_quadtree_cover(pool, 5, bars, 2, &qhdr, bad_leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial check_all: scale_shift mismatch, mode_flags=0, mode_flags=4 */
    Cad2DCertHdr bad_cert = cert;
    bad_cert.fiber_hdr.scale_shift = 1;
    CHECK_EQ_U64("all_adv_fiber_shift_mismatch",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    bad_cert = cert;
    bad_cert.quad_hdr.scale_shift = 1;
    CHECK_EQ_U64("all_adv_quad_shift_mismatch",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    bad_cert = cert;
    bad_cert.mode_flags = 0;
    CHECK_EQ_U64("all_adv_mode_zero",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    bad_cert = cert;
    bad_cert.mode_flags = 4;
    CHECK_EQ_U64("all_adv_mode_oob",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    /* Adversarial check_all (P1-1): CAD2D_MODE_ALL cross-link fiber_hdr <-> quad_hdr.target */
    bad_cert = cert;
    bad_cert.fiber_hdr.x_sample = -1; /* < target.x_lo = 0 (fiber itself valid at x=-1!) */
    CHECK_EQ_U64("all_adv_fiber_x_below_target",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    bad_cert = cert;
    bad_cert.fiber_hdr.x_sample = 999999; /* >> target.x_hi = 32 */
    CHECK_EQ_U64("all_adv_fiber_x_above_target",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, fspans, leaves),
                 BREP_ERR_CERT_FAIL);

    /* Fiber with y_dom = [1, 32] (valid fiber on its own, but y_dom_lo != target.y_lo = 0!) */
    Cad2DFiberSpan shifted_lo_spans[5];
    memcpy(shifted_lo_spans, fspans, sizeof(fspans));
    shifted_lo_spans[0].y_lo = 1;
    bad_cert = cert;
    bad_cert.fiber_hdr.y_dom_lo = 1;
    CHECK_EQ_U64("all_adv_fiber_ydom_lo_mismatch",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, shifted_lo_spans, leaves),
                 BREP_ERR_CERT_FAIL);

    /* Fiber with y_dom = [0, 31] (valid fiber on its own, but y_dom_hi != target.y_hi = 32!) */
    Cad2DFiberSpan shifted_hi_spans[5];
    memcpy(shifted_hi_spans, fspans, sizeof(fspans));
    shifted_hi_spans[4].y_hi = 31;
    bad_cert = cert;
    bad_cert.fiber_hdr.y_dom_hi = 31;
    CHECK_EQ_U64("all_adv_fiber_ydom_hi_mismatch",
                 leanqbe_bq_cad2d_check_all(&bad_cert, pool, bars, shifted_hi_spans, leaves),
                 BREP_ERR_CERT_FAIL);
}

static void test_overflow_and_degenerate_bounds(void) {
    const Cad2DTerm ok_pool[1] = { { 1, 0, 0, 0 } };
    const Cad2DTerm bad_deg[1] = { { 1, 5, 4, 0 } }; /* ex + ey = 9 > 8 */
    const Cad2DTerm bad_coeff[1] = { { CAD2D_MAX_COEFF + 1, 0, 0, 0 } };
    const Cad2DBarrier ok_bar[1] = { { 0, 1, 1, 0 } };
    const Cad2DBox ok_box = { 0, 1, 0, 1 };
    const Cad2DBox bad_box = { 0, CAD2D_MAX_IV + 1, 0, 1 };

    /* Degree > 8 and coeff > 2^28 fail closed */
    CHECK_EQ_U64("bounds_deg9_barriers_fail",
                 leanqbe_bq_cad2d_check_barriers(bad_deg, 1, ok_bar, 1), BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("bounds_coeff_oob_barriers_fail",
                 leanqbe_bq_cad2d_check_barriers(bad_coeff, 1, ok_bar, 1), BREP_ERR_CERT_FAIL);
    CHECK_EQ_I64("bounds_deg9_eval_indet",
                 leanqbe_bq_cad2d_eval_biv_iv(bad_deg, 1, &ok_box, 0), CAD2D_SIGN_INDET);
    CHECK_EQ_I64("bounds_box_oob_eval_indet",
                 leanqbe_bq_cad2d_eval_biv_iv(ok_pool, 1, &bad_box, 0), CAD2D_SIGN_INDET);
    CHECK_EQ_I64("bounds_core_shift17_indet",
                 leanqbe_bq_cad2d_eval_biv_iv_core(ok_pool, (17ULL << 32) | 1ULL, 0, 1, 0, 1),
                 CAD2D_SIGN_INDET);

    /* n = 0 and UINT64_MAX fail closed without touching pointers */
    CHECK_EQ_U64("bounds_n_pool_zero",
                 leanqbe_bq_cad2d_check_barriers(ok_pool, 0, ok_bar, 1), BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("bounds_n_bar_uint64_max",
                 leanqbe_bq_cad2d_check_barriers(ok_pool, 1, ok_bar, UINT64_MAX),
                 BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("bounds_n_leaves_zero",
                 leanqbe_bq_cad2d_check_leaves_disjoint(NULL, 0), BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("bounds_n_leaves_uint64_max",
                 leanqbe_bq_cad2d_check_leaves_disjoint(NULL, UINT64_MAX), BREP_ERR_CERT_FAIL);

    /* Direct C ABI hardened checks (P2-3): check_root_span & check_invalid_leaf */
    const Cad2DTerm lin_pool[2] = { { 1, 0, 1, 0 }, { -4, 0, 0, 0 } };
    const Cad2DBarrier lin_bar[1] = { { 0, 2, 1, 0 } };
    const Cad2DFiberHdr fhdr = { 0, 0, 10, 0, 1, 1, 0, 0 };
    const Cad2DFiberSpan eq_span = { 4, 4, CAD2D_SPAN_ROOT, 0, -1, 1, 0, 0 };
    const Cad2DFiberSpan rev_span = { 5, 3, CAD2D_SPAN_ROOT, 0, 1, -1, 0, 0 };
    const Cad2DFiberSpan ok_rspan = { 3, 5, CAD2D_SPAN_ROOT, 0, -1, 1, 0, 0 };
    CHECK_EQ_U64("direct_root_span_ylo_eq_yhi",
                 leanqbe_bq_cad2d_check_root_span(lin_pool, 2, lin_bar, 1, &fhdr, &eq_span),
                 BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("direct_root_span_ylo_gt_yhi",
                 leanqbe_bq_cad2d_check_root_span(lin_pool, 2, lin_bar, 1, &fhdr, &rev_span),
                 BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("direct_root_span_n_pool_oob",
                 leanqbe_bq_cad2d_check_root_span(lin_pool, CAD2D_MAX_POOL + 1,
                                                  lin_bar, 1, &fhdr, &ok_rspan),
                 BREP_ERR_CERT_FAIL);

    const Cad2DQuadHdr qhdr = { { 0, 10, 0, 10 }, 0, 1, 0, 0 };
    const Cad2DQuadLeaf inv_lf = { { 0, 10, 0, 5 }, 0, 1, CAD2D_LEAF_INVALID, 0 };
    CHECK_EQ_U64("direct_invalid_leaf_n_pool_oob",
                 leanqbe_bq_cad2d_check_invalid_leaf(lin_pool, CAD2D_MAX_POOL + 1,
                                                     lin_bar, 1, &qhdr, &inv_lf),
                 BREP_ERR_CERT_FAIL);
    CHECK_EQ_U64("direct_invalid_leaf_n_bar_oob",
                 leanqbe_bq_cad2d_check_invalid_leaf(lin_pool, 2, lin_bar,
                                                     CAD2D_MAX_BARRIERS + 1, &qhdr, &inv_lf),
                 BREP_ERR_CERT_FAIL);
}

int main(void) {
    test_dyadic_helpers();
    test_track1_flange_and_tripod_barriers();
    test_mccallum_conic_fiber_lift();
    test_validmap2d_quadtree_and_check_all();
    test_overflow_and_degenerate_bounds();

    printf("verified_cad2d_test: %d passed, %d failed\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
