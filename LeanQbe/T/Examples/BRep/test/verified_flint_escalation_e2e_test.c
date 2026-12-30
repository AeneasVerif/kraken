/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track C — Live SysV x86-64 Silicon Escalation E2E Test linking BOTH:
 *   1. `verified_brep_vkernel_alg_x64.o` (`NativeBRepVKernelAlg`, 0 relocations)
 *   2. `verified_flint_qqbar_x64.o` (`NativeFlintQqbar`, 0 relocations,
 *      emitted by `scripts/EmitFlintQqbarAsm.lean`)
 *
 * Demonstrates live on x86-64 silicon:
 *   - Low-degree (`deg = 2`, `deg = 32`) handled directly inside `VKernelAlg`
 *   - Degree-36 (`(x - 1)(x - 2)(x^34 + 1)`, matching proved `vkalg_flint_deg36_witness`)
 *     and degree-40 (`(x^2 - 2)(x^38 + 1)` irrational ±sqrt(2) + `(x - 1)(x - 3)(x^38 + 1)`)
 *     cleanly triggering fail-closed `BREP_ERR_CERT_FAIL = 6` in `VKernelAlg` (`deg > 32`)
 *     and escalating to verified `NativeFlintQqbar` exact root certification, interval
 *     refinement, algebraic equality, arithmetic, and strict root ordering!
 */
#define _DEFAULT_SOURCE
#define BREP_LINK_VERIFIED_X64_VKERNEL_ALG 1
#include "brep_vkernel_alg_proto.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define BREP_OK            1ULL
#define BREP_ERR_CAPACITY  5ULL
#define BREP_ERR_CERT_FAIL 6ULL
#define ARB_PREC_MAX       65536ULL

/* ============================================================================
 * LP64 ABI-Locked FLINT / BigNum / Arb / QQbar Structs (Matches Flint/Src Headers)
 * ============================================================================ */

#define BI_ZERO 1ULL
#define BI_ONE  3ULL

typedef struct {
    uint64_t limbs;
    uint64_t len;
    uint64_t cap;
    uint64_t scratch;
    uint64_t scratch_cap;
} FlintBiPool;
_Static_assert(sizeof(FlintBiPool) == 40, "FlintBiPool 40B");

typedef struct {
    uint8_t *buf;
    uint64_t top;
    uint64_t cap;
} FlintArena;
_Static_assert(sizeof(FlintArena) == 24, "FlintArena 24B");

typedef struct {
    FlintBiPool *pool;
    FlintArena  *arena;
} FlintPolyCtx;
_Static_assert(sizeof(FlintPolyCtx) == 16, "FlintPolyCtx 16B");

typedef struct {
    uint64_t *coeffs;
    uint64_t  length;
    uint64_t  alloc;
} flint_fmpz_poly_t;
_Static_assert(sizeof(flint_fmpz_poly_t) == 24, "flint_fmpz_poly_t 24B");

typedef struct {
    uint64_t man;
    int64_t  exp;
} flint_mag_t;
_Static_assert(sizeof(flint_mag_t) == 16, "flint_mag_t 16B");

typedef struct {
    uint64_t mant;
    int64_t  exp;
    uint64_t special;
} flint_arf_t;
_Static_assert(sizeof(flint_arf_t) == 24, "flint_arf_t 24B");

typedef struct {
    flint_arf_t mid;
    flint_mag_t rad;
} flint_arb_t;
_Static_assert(sizeof(flint_arb_t) == 40, "flint_arb_t 40B");

typedef struct {
    flint_arb_t real;
    flint_arb_t imag;
} flint_acb_t;
_Static_assert(sizeof(flint_acb_t) == 80, "flint_acb_t 80B");

typedef struct {
    FlintBiPool *pool;
    uint8_t     *scratch;
    uint64_t     scratch_cap;
} FlintArbCtx;
_Static_assert(sizeof(FlintArbCtx) == 24, "FlintArbCtx 24B");

typedef struct {
    flint_fmpz_poly_t poly;
    flint_acb_t       enclosure;
} flint_qqbar_t;
_Static_assert(sizeof(flint_qqbar_t) == 104, "flint_qqbar_t 104B");

typedef struct {
    FlintPolyCtx *poly;
    FlintArbCtx  *arb;
} FlintQqbarCtx;
_Static_assert(sizeof(FlintQqbarCtx) == 16, "FlintQqbarCtx 16B");

/* Strong externs from `verified_flint_qqbar_x64.o` (emitted by `EmitFlintQqbarAsm.lean`). */
extern uint64_t leanqbe_qqbar_add(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                  const flint_qqbar_t *x, const flint_qqbar_t *y);
extern uint64_t leanqbe_qqbar_sub(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                  const flint_qqbar_t *x, const flint_qqbar_t *y);
extern uint64_t leanqbe_qqbar_mul(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                  const flint_qqbar_t *x, const flint_qqbar_t *y);
extern uint64_t leanqbe_qqbar_div(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                  const flint_qqbar_t *x, const flint_qqbar_t *y);
extern uint64_t leanqbe_qqbar_pow_ui(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                     const flint_qqbar_t *x, uint64_t e);
extern uint64_t leanqbe_qqbar_abs(FlintQqbarCtx *ctx, flint_qqbar_t *res,
                                  const flint_qqbar_t *x);
extern int64_t  leanqbe_qqbar_cmp_re(FlintQqbarCtx *ctx, const flint_qqbar_t *x,
                                     const flint_qqbar_t *y);
extern int64_t  leanqbe_qqbar_cmp_im(FlintQqbarCtx *ctx, const flint_qqbar_t *x,
                                     const flint_qqbar_t *y);
extern uint64_t leanqbe_qqbar_clamp_prec(uint64_t wp);
extern uint64_t leanqbe_qqbar_u64_gcd(uint64_t a, uint64_t b);
extern uint64_t leanqbe_qqbar_u64_isqrt(uint64_t n);
extern uint64_t leanqbe_qqbar_degree(const flint_qqbar_t *x);
extern uint64_t leanqbe_qqbar_is_rational(const flint_qqbar_t *x);
extern uint64_t leanqbe_qqbar_is_zero(const flint_qqbar_t *x);
extern uint64_t leanqbe_qqbar_is_one(const flint_qqbar_t *x);
extern uint64_t leanqbe_acb_is_finite(const flint_acb_t *z);
extern uint64_t leanqbe_acb_is_zero(const flint_acb_t *z);
extern uint64_t leanqbe_acb_is_real(const flint_acb_t *z);

/* ============================================================================
 * Test Helpers
 * ============================================================================ */

static int g_pass = 0;
static int g_fail = 0;

static void check(bool cond, const char *msg) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", msg);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", msg);
    }
}

/* Inline 63-bit signed BigInt handle encoding (matches Std/BigNum/Src/BigInt.lean). */
static uint64_t bi_inline(int64_t v) {
    return (((uint64_t)v) << 1ULL) | 1ULL;
}

static void arf_set_dyadic(flint_arf_t *x, int64_t mant_i64, int64_t exp) {
    if (mant_i64 == 0) {
        x->mant = BI_ZERO;
        x->exp = 0;
        x->special = 0ULL;
        return;
    }
    while ((mant_i64 & 1LL) == 0LL) {
        mant_i64 >>= 1;
        exp++;
    }
    x->mant = bi_inline(mant_i64);
    x->exp = exp;
    x->special = 0ULL;
}

/* Set mag_t = 2^e (exact normalized: man = 2^29, exp = e + 1 => 2^29 * 2^(e+1-30) = 2^e). */
static void mag_set_2exp(flint_mag_t *m, int64_t e) {
    m->man = 0x20000000ULL;
    m->exp = e + 1LL;
}

static void arb_set_dyadic_ball(flint_arb_t *a, int64_t mid_m, int64_t mid_e, int64_t rad_e) {
    arf_set_dyadic(&a->mid, mid_m, mid_e);
    if (rad_e == INT64_MIN) {
        a->rad.man = 0ULL;
        a->rad.exp = 0LL;
    } else {
        mag_set_2exp(&a->rad, rad_e);
    }
}

static void acb_set_real_ball(flint_acb_t *z, int64_t mid_m, int64_t mid_e, int64_t rad_e) {
    arb_set_dyadic_ball(&z->real, mid_m, mid_e, rad_e);
    arb_set_dyadic_ball(&z->imag, 0, 0, INT64_MIN);
}

static void qqbar_init_rat(flint_qqbar_t *x, uint64_t *coeffs2, int64_t num, int64_t den) {
    /* Primitive linear poly den * t - num = 0 (den > 0). */
    coeffs2[0] = bi_inline(-num);
    coeffs2[1] = bi_inline(den);
    x->poly.coeffs = coeffs2;
    x->poly.length = 2ULL;
    x->poly.alloc = 2ULL;
    /* Enclose num / den safely: find dyadic center and radius. */
    if ((den & (den - 1LL)) == 0LL) {
        int64_t shift = 0;
        int64_t d = den;
        while (d > 1LL) { d >>= 1; shift++; }
        acb_set_real_ball(&x->enclosure, num, -shift, INT64_MIN);
    } else {
        /* General rational num/den: center = round(num*64/den)/64, rad = 2^-5. */
        int64_t m64 = (num * 64LL) / den;
        acb_set_real_ball(&x->enclosure, m64, -6LL, -5LL);
    }
}

/* VKernelAlg arena helper */
typedef struct {
    uint64_t        *limbs;
    BrepVkAlgNum     tmp[16];
    BrepVkAlgArena   arena;
    BrepVkAlgNum    *scr_nums;
    BrepVkAlgPoly1   scr_polys[32];
    BrepVkAlgPoly2   scr_bivs[8];
    BrepVkAlgRat     scr_rats[16];
    BrepVkAlgScratch scr;
} VkAlgEnv;

static void vkalg_env_init(VkAlgEnv *e, uint64_t limb_cap) {
    memset(e, 0, sizeof(*e));
    e->limbs = (uint64_t *)calloc((size_t)limb_cap, sizeof(uint64_t));
    e->scr_nums = (BrepVkAlgNum *)calloc(4096, sizeof(BrepVkAlgNum));
    e->arena.limbs = e->limbs;
    e->arena.cap = limb_cap;
    e->arena.tmp = e->tmp;
    e->scr.poly_nums = e->scr_nums;
    e->scr.poly_cap = 4096ULL;
    e->scr.polys = e->scr_polys;
    e->scr.polys_cap = 32ULL;
    e->scr.bivs = e->scr_bivs;
    e->scr.bivs_cap = 8ULL;
    e->scr.rats = e->scr_rats;
    e->scr.rats_cap = 16ULL;
}

static void vkalg_env_free(VkAlgEnv *e) {
    free(e->limbs);
    free(e->scr_nums);
}

static BrepVkAlgNum vkalg_push_i64(BrepVkAlgArena *a, int64_t v) {
    BrepVkAlgNum n = { a->len, 0ULL, 0ULL, 0ULL };
    if (v == 0LL) return n;
    uint64_t mag = (v < 0LL) ? (uint64_t)(-(v + 1LL)) + 1ULL : (uint64_t)v;
    n.neg = (v < 0LL) ? 1ULL : 0ULL;
    while (mag != 0ULL) {
        a->limbs[a->len++] = mag & BREP_VKALG_LIMB_MASK;
        mag >>= 32;
        n.len++;
    }
    return n;
}

static BrepVkAlgRat vkalg_push_rat(BrepVkAlgArena *a, int64_t p, int64_t q) {
    BrepVkAlgRat r;
    r.num = vkalg_push_i64(a, p);
    r.den = vkalg_push_i64(a, q);
    return r;
}

/* Guard-page allocator: surrounds usable region [base, base + nbytes) with PROT_NONE pages. */
typedef struct {
    void  *raw;
    size_t raw_bytes;
    void  *ptr;
} GuardBuf;

static bool guard_alloc(GuardBuf *g, size_t nbytes) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_bytes = ((nbytes + pg - 1U) / pg) * pg;
    size_t total = data_bytes + 2U * pg;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return false;
    if (mprotect(raw, pg, PROT_NONE) != 0 ||
        mprotect((uint8_t *)raw + pg + data_bytes, pg, PROT_NONE) != 0) {
        munmap(raw, total);
        return false;
    }
    g->raw = raw;
    g->raw_bytes = total;
    g->ptr = (uint8_t *)raw + pg + (data_bytes - nbytes);
    return true;
}

static void guard_free(GuardBuf *g) {
    if (g->raw != NULL) {
        munmap(g->raw, g->raw_bytes);
        g->raw = NULL;
        g->ptr = NULL;
    }
}

/* ============================================================================
 * Main Live Silicon Escalation Suite
 * ============================================================================ */

int main(void) {
    printf("=== Track C Live Dual-Image VKernelAlg -> NativeFlintQqbar Escalation Suite ===\n");

    /* Allocate FLINT BigInt pool, arena, and Arb scratch with hardware PROT_NONE guard pages. */
    const uint64_t pool_words = 262144ULL;
    const uint64_t scr_words = 65536ULL;
    const uint64_t arena_bytes = 2ULL * 1024ULL * 1024ULL;
    const uint64_t arb_scr_bytes = 512ULL * 1024ULL;

    GuardBuf g_pool = {0}, g_arena = {0}, g_arb = {0};
    bool guards_ok = guard_alloc(&g_pool, (size_t)pool_words * sizeof(uint64_t)) &&
                     guard_alloc(&g_arena, (size_t)arena_bytes) &&
                     guard_alloc(&g_arb, (size_t)arb_scr_bytes);
    check(guards_ok, "guard-page mmap allocations for FLINT pool/arena/scratch");
    if (!guards_ok) return 1;

    uint64_t *pool_buf = (uint64_t *)g_pool.ptr;
    uint8_t  *arena_buf = (uint8_t *)g_arena.ptr;
    uint8_t  *arb_scr = (uint8_t *)g_arb.ptr;

    FlintBiPool pool;
    pool.limbs = (uint64_t)(uintptr_t)pool_buf;
    pool.len = 0ULL;
    pool.cap = pool_words - scr_words;
    pool.scratch = (uint64_t)(uintptr_t)(pool_buf + pool.cap);
    pool.scratch_cap = scr_words;

    FlintArena arena = { arena_buf, 0ULL, arena_bytes };
    FlintPolyCtx pctx = { &pool, &arena };
    FlintArbCtx actx = { &pool, arb_scr, arb_scr_bytes };
    FlintQqbarCtx qctx = { &pctx, &actx };

    VkAlgEnv vkenv;
    vkalg_env_init(&vkenv, 65536ULL);

    /* 1. Sanity checks on NativeFlintQqbar utility exports */
    printf("[1] NativeFlintQqbar utility & predicate exports\n");
    check(leanqbe_qqbar_clamp_prec(64ULL) == 64ULL, "qqbar_clamp_prec(64) == 64");
    check(leanqbe_qqbar_clamp_prec(100000ULL) == ARB_PREC_MAX,
          "qqbar_clamp_prec(100000) == ARB_PREC_MAX (65536)");
    check(leanqbe_qqbar_u64_gcd(48ULL, 18ULL) == 6ULL, "qqbar_u64_gcd(48, 18) == 6");
    check(leanqbe_qqbar_u64_isqrt(144ULL) == 12ULL, "qqbar_u64_isqrt(144) == 12");
    check(leanqbe_qqbar_u64_isqrt(143ULL) == 11ULL, "qqbar_u64_isqrt(143) == 11");

    /* 2. Low-degree (deg = 2) and max-degree boundary (deg = 32) stay inside VKernelAlg */
    printf("[2] Low-degree (deg = 2) & boundary (deg = 32) handled directly in VKernelAlg\n");
    {
        BrepVkAlgNum coeffs[3];
        coeffs[0] = vkalg_push_i64(&vkenv.arena, -2);
        coeffs[1] = vkalg_push_i64(&vkenv.arena, 0);
        coeffs[2] = vkalg_push_i64(&vkenv.arena, 1);
        BrepVkAlgPoly1 p2 = { coeffs, 3ULL, 3ULL, 0ULL };
        BrepVkAlgRat ra = vkalg_push_rat(&vkenv.arena, 1, 1);
        BrepVkAlgRat rb = vkalg_push_rat(&vkenv.arena, 2, 1);
        uint64_t cnt = 99ULL;
        uint64_t rc = leanqbe_brep_vkalg_poly1_sturm_count(
            &vkenv.arena, &p2, &ra, &rb, &cnt, &vkenv.scr);
        check(rc == BREP_OK && cnt == 1ULL,
              "VKernelAlg Sturm isolates 1 root of x^2 - 2 in (1, 2)");

        /* Exact deg = 32 = BREP_VKALG_MAX_DEG boundary: (x^2 - 2)(x^30 + 1) */
        vkenv.arena.len = 0ULL;
        BrepVkAlgNum c32[33];
        for (int i = 0; i <= 32; i++) c32[i] = vkalg_push_i64(&vkenv.arena, 0);
        c32[0]  = vkalg_push_i64(&vkenv.arena, -2);
        c32[2]  = vkalg_push_i64(&vkenv.arena, 1);
        c32[30] = vkalg_push_i64(&vkenv.arena, -2);
        c32[32] = vkalg_push_i64(&vkenv.arena, 1);
        BrepVkAlgPoly1 p32 = { c32, 33ULL, 33ULL, 0ULL };
        BrepVkAlgRat ra32 = vkalg_push_rat(&vkenv.arena, 1, 1);
        BrepVkAlgRat rb32 = vkalg_push_rat(&vkenv.arena, 2, 1);
        uint64_t cnt32 = 99ULL;
        uint64_t rc32 = leanqbe_brep_vkalg_poly1_sturm_count(
            &vkenv.arena, &p32, &ra32, &rb32, &cnt32, &vkenv.scr);
        check(rc32 == BREP_OK && cnt32 == 1ULL,
              "VKernelAlg Sturm succeeds at deg = 32 boundary: 1 root of (x^2-2)(x^30+1) in (1,2)");
    }

    /* 3. Degree-36 Escalation: P_36(x) = (x - 1)(x - 2)(x^34 + 1)
     *    = x^36 - 3 x^35 + 2 x^34 + x^2 - 3 x + 2
     *    Matches proved `vkalg_flint_deg36_witness`! */
    printf("[3] Degree-36 escalation: P_36(x) = (x - 1)(x - 2)(x^34 + 1)\n");
    {
        vkenv.arena.len = 0ULL;
        BrepVkAlgNum c36[37];
        for (int i = 0; i <= 36; i++) c36[i] = vkalg_push_i64(&vkenv.arena, 0);
        c36[0]  = vkalg_push_i64(&vkenv.arena, 2);
        c36[1]  = vkalg_push_i64(&vkenv.arena, -3);
        c36[2]  = vkalg_push_i64(&vkenv.arena, 1);
        c36[34] = vkalg_push_i64(&vkenv.arena, 2);
        c36[35] = vkalg_push_i64(&vkenv.arena, -3);
        c36[36] = vkalg_push_i64(&vkenv.arena, 1);
        BrepVkAlgPoly1 p36_vk = { c36, 37ULL, 37ULL, 0ULL };
        BrepVkAlgRat ra = vkalg_push_rat(&vkenv.arena, 0, 1);
        BrepVkAlgRat rb = vkalg_push_rat(&vkenv.arena, 3, 1);
        uint64_t cnt = 0ULL;
        uint64_t rc_sturm = leanqbe_brep_vkalg_poly1_sturm_count(
            &vkenv.arena, &p36_vk, &ra, &rb, &cnt, &vkenv.scr);
        check(rc_sturm == BREP_ERR_CERT_FAIL,
              "VKernelAlg poly1_sturm_count fails closed (BREP_ERR_CERT_FAIL=6) on deg 36 > 32");

        BrepVkAlgNum sf_buf[37];
        BrepVkAlgPoly1 sf_out = { sf_buf, 0ULL, 37ULL, 0ULL };
        uint64_t rc_sf = leanqbe_brep_vkalg_poly1_squarefree(
            &vkenv.arena, &p36_vk, &sf_out, &vkenv.scr);
        check(rc_sf == BREP_ERR_CERT_FAIL,
              "VKernelAlg poly1_squarefree fails closed (BREP_ERR_CERT_FAIL=6) on deg 36 > 32");

        /* Escalate to verified NativeFlintQqbar! */
        uint64_t f36[37];
        for (int i = 0; i <= 36; i++) f36[i] = BI_ZERO;
        f36[0]  = bi_inline(2);
        f36[1]  = bi_inline(-3);
        f36[2]  = bi_inline(1);
        f36[34] = bi_inline(2);
        f36[35] = bi_inline(-3);
        f36[36] = bi_inline(1);

        /* Root 1 in (1/2, 5/4): ball [1 ± 1/4] = [3/4, 5/4], purely real */
        flint_qqbar_t r1;
        r1.poly.coeffs = f36; r1.poly.length = 37ULL; r1.poly.alloc = 37ULL;
        acb_set_real_ball(&r1.enclosure, 1, 0, -2);

        /* Root 2 in (7/4, 5/2): ball [2 ± 1/4] = [7/4, 9/4], purely real */
        flint_qqbar_t r2;
        r2.poly.coeffs = f36; r2.poly.length = 37ULL; r2.poly.alloc = 37ULL;
        acb_set_real_ball(&r2.enclosure, 2, 0, -2);

        check(leanqbe_qqbar_degree(&r1) == 36ULL, "FLINT qqbar_degree(r1) == 36");
        check(leanqbe_qqbar_degree(&r2) == 36ULL, "FLINT qqbar_degree(r2) == 36");
        check(leanqbe_acb_is_finite(&r1.enclosure) == 1ULL, "FLINT acb_is_finite(r1) == 1");
        check(leanqbe_acb_is_real(&r1.enclosure) == 1ULL, "FLINT acb_is_real(r1) == 1");
        check(leanqbe_acb_is_zero(&r1.enclosure) == 0ULL, "FLINT acb_is_zero(r1) == 0");

        uint64_t c1[2], c2[2], chalf[2], c5_4[2], c7_4[2], c5_2[2];
        flint_qqbar_t q_1, q_2, q_half, q_5_4, q_7_4, q_5_2;
        qqbar_init_rat(&q_1, c1, 1, 1);
        qqbar_init_rat(&q_2, c2, 2, 1);
        qqbar_init_rat(&q_half, chalf, 1, 2);
        qqbar_init_rat(&q_5_4, c5_4, 5, 4);
        qqbar_init_rat(&q_7_4, c7_4, 7, 4);
        qqbar_init_rat(&q_5_2, c5_2, 5, 2);

        check(leanqbe_qqbar_is_one(&q_1) == 1ULL, "FLINT qqbar_is_one(1) == 1");
        check(leanqbe_qqbar_is_rational(&q_1) == 1ULL, "FLINT qqbar_is_rational(1) == 1");
        check(leanqbe_qqbar_is_zero(&q_1) == 0ULL, "FLINT qqbar_is_zero(1) == 0");

        /* Exact algebraic root certification via NativeFlintQqbar (gcd + acb cert!) */
        check(leanqbe_qqbar_cmp_re(&qctx, &r1, &q_1) == 0LL,
              "FLINT deg-36 root r1 == 1 (exact GCD + Krawczyk certified!)");
        check(leanqbe_qqbar_cmp_re(&qctx, &r2, &q_2) == 0LL,
              "FLINT deg-36 root r2 == 2 (exact GCD + Krawczyk certified!)");
        check(leanqbe_qqbar_cmp_re(&qctx, &r1, &r2) == -1LL,
              "FLINT deg-36 strict isolation order: r1 < r2");
        check(leanqbe_qqbar_cmp_im(&qctx, &r1, &r2) == 0LL,
              "FLINT deg-36 both roots purely real: Im(r1) == Im(r2) == 0");

        /* Verify exact bracket bounds from vkalg_flint_deg36_witness: (1/2, 5/4) & (7/4, 5/2) */
        check(leanqbe_qqbar_cmp_re(&qctx, &r1, &q_half) == 1LL &&
              leanqbe_qqbar_cmp_re(&qctx, &r1, &q_5_4) == -1LL,
              "FLINT deg-36 root r1 strictly inside (1/2, 5/4)");
        check(leanqbe_qqbar_cmp_re(&qctx, &r2, &q_7_4) == 1LL &&
              leanqbe_qqbar_cmp_re(&qctx, &r2, &q_5_2) == -1LL,
              "FLINT deg-36 root r2 strictly inside (7/4, 5/2)");

        /* Exact arithmetic on degree-36 roots via NativeFlintQqbar! */
        flint_qqbar_t res_add, res_sub, res_mul, res_div, res_abs;
        memset(&res_add, 0, sizeof(res_add));
        memset(&res_sub, 0, sizeof(res_sub));
        memset(&res_mul, 0, sizeof(res_mul));
        memset(&res_div, 0, sizeof(res_div));
        memset(&res_abs, 0, sizeof(res_abs));

        check(leanqbe_qqbar_add(&qctx, &res_add, &r1, &q_1) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &res_add, &r2) == 0LL,
              "FLINT deg-36 qqbar_add: r1 + 1 == r2");
        check(leanqbe_qqbar_sub(&qctx, &res_sub, &r2, &q_1) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &res_sub, &r1) == 0LL,
              "FLINT deg-36 qqbar_sub: r2 - 1 == r1");
        check(leanqbe_qqbar_mul(&qctx, &res_mul, &r1, &q_2) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &res_mul, &r2) == 0LL,
              "FLINT deg-36 qqbar_mul: 2 * r1 == r2");
        check(leanqbe_qqbar_div(&qctx, &res_div, &r2, &q_2) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &res_div, &r1) == 0LL,
              "FLINT deg-36 qqbar_div: r2 / 2 == r1");
        check(leanqbe_qqbar_abs(&qctx, &res_abs, &r1) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &res_abs, &r1) == 0LL,
              "FLINT deg-36 qqbar_abs: |r1| == r1");
    }

    /* 4. Degree-40 Escalation (Irrational Real Roots ±sqrt(2)):
     *    P_40(x) = (x^2 - 2)(x^38 + 1) = x^40 - 2 x^38 + x^2 - 2 */
    printf("[4] Degree-40 escalation: P_40(x) = (x^2 - 2)(x^38 + 1) (irrational ±sqrt(2))\n");
    {
        vkenv.arena.len = 0ULL;
        BrepVkAlgNum c40[41];
        for (int i = 0; i <= 40; i++) c40[i] = vkalg_push_i64(&vkenv.arena, 0);
        c40[0]  = vkalg_push_i64(&vkenv.arena, -2);
        c40[2]  = vkalg_push_i64(&vkenv.arena, 1);
        c40[38] = vkalg_push_i64(&vkenv.arena, -2);
        c40[40] = vkalg_push_i64(&vkenv.arena, 1);
        BrepVkAlgPoly1 p40_vk = { c40, 41ULL, 41ULL, 0ULL };
        BrepVkAlgRat ra = vkalg_push_rat(&vkenv.arena, 1, 1);
        BrepVkAlgRat rb = vkalg_push_rat(&vkenv.arena, 2, 1);
        uint64_t cnt = 0ULL;
        uint64_t rc_sturm = leanqbe_brep_vkalg_poly1_sturm_count(
            &vkenv.arena, &p40_vk, &ra, &rb, &cnt, &vkenv.scr);
        check(rc_sturm == BREP_ERR_CERT_FAIL,
              "VKernelAlg poly1_sturm_count fails closed (BREP_ERR_CERT_FAIL=6) on deg 40 > 32");

        /* Escalate to verified NativeFlintQqbar! */
        uint64_t f40[41];
        for (int i = 0; i <= 40; i++) f40[i] = BI_ZERO;
        f40[0]  = bi_inline(-2);
        f40[2]  = bi_inline(1);
        f40[38] = bi_inline(-2);
        f40[40] = bi_inline(1);

        /* +sqrt(2) ≈ 1.41421356 in [45/32 ± 1/8] = [1.28125, 1.53125] */
        flint_qqbar_t r_pos;
        r_pos.poly.coeffs = f40; r_pos.poly.length = 41ULL; r_pos.poly.alloc = 41ULL;
        acb_set_real_ball(&r_pos.enclosure, 45, -5, -3);

        /* -sqrt(2) ≈ -1.41421356 in [-45/32 ± 1/8] = [-1.53125, -1.28125] */
        flint_qqbar_t r_neg;
        r_neg.poly.coeffs = f40; r_neg.poly.length = 41ULL; r_neg.poly.alloc = 41ULL;
        acb_set_real_ball(&r_neg.enclosure, -45, -5, -3);

        /* Exact minimal polynomial x^2 - 2 for +sqrt(2) */
        uint64_t fs2[3] = { bi_inline(-2), BI_ZERO, bi_inline(1) };
        flint_qqbar_t exact_s2;
        exact_s2.poly.coeffs = fs2; exact_s2.poly.length = 3ULL; exact_s2.poly.alloc = 3ULL;
        acb_set_real_ball(&exact_s2.enclosure, 45, -5, -3);

        uint64_t c7_5[2], c3_2[2], c2[2];
        flint_qqbar_t q_7_5, q_3_2, q_2;
        qqbar_init_rat(&q_7_5, c7_5, 7, 5);
        qqbar_init_rat(&q_3_2, c3_2, 3, 2);
        qqbar_init_rat(&q_2, c2, 2, 1);

        check(leanqbe_qqbar_degree(&r_pos) == 40ULL, "FLINT qqbar_degree(r_pos) == 40");
        check(leanqbe_qqbar_is_rational(&r_pos) == 0ULL,
              "FLINT deg-40 root r_pos not linear-poly");
        check(leanqbe_qqbar_cmp_re(&qctx, &r_pos, &exact_s2) == 0LL,
              "FLINT deg-40 root r_pos == +sqrt(2) (exact GCD + Krawczyk certified!)");
        check(leanqbe_qqbar_cmp_re(&qctx, &r_neg, &r_pos) == -1LL,
              "FLINT deg-40 strict root order: -sqrt(2) < +sqrt(2)");
        check(leanqbe_qqbar_cmp_re(&qctx, &r_pos, &q_7_5) == 1LL &&
              leanqbe_qqbar_cmp_re(&qctx, &r_pos, &q_3_2) == -1LL,
              "FLINT deg-40 irrational root strictly inside (7/5, 3/2)");

        /* |(-sqrt(2))| == +sqrt(2) on degree-40 polynomial! */
        flint_qqbar_t abs_neg;
        memset(&abs_neg, 0, sizeof(abs_neg));
        check(leanqbe_qqbar_abs(&qctx, &abs_neg, &r_neg) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &abs_neg, &r_pos) == 0LL,
              "FLINT deg-40 qqbar_abs: |-sqrt(2)| == +sqrt(2)");

        /* pow_ui on exact_s2: (sqrt(2))^2 == 2 */
        flint_qqbar_t sq;
        memset(&sq, 0, sizeof(sq));
        check(leanqbe_qqbar_pow_ui(&qctx, &sq, &exact_s2, 2ULL) == 1ULL &&
              leanqbe_qqbar_cmp_re(&qctx, &sq, &q_2) == 0LL,
              "FLINT qqbar_pow_ui: (sqrt(2))^2 == 2");
    }

    /* 5. Second Degree-40 Polynomial: Q_40(x) = (x - 1)(x - 3)(x^38 + 1) */
    printf("[5] Degree-40 escalation: Q_40(x) = (x - 1)(x - 3)(x^38 + 1)\n");
    {
        uint64_t q40[41];
        for (int i = 0; i <= 40; i++) q40[i] = BI_ZERO;
        q40[0]  = bi_inline(3);
        q40[1]  = bi_inline(-4);
        q40[2]  = bi_inline(1);
        q40[38] = bi_inline(3);
        q40[39] = bi_inline(-4);
        q40[40] = bi_inline(1);

        flint_qqbar_t r1, r3;
        r1.poly.coeffs = q40; r1.poly.length = 41ULL; r1.poly.alloc = 41ULL;
        acb_set_real_ball(&r1.enclosure, 1, 0, -2);
        r3.poly.coeffs = q40; r3.poly.length = 41ULL; r3.poly.alloc = 41ULL;
        acb_set_real_ball(&r3.enclosure, 3, 0, -2);

        uint64_t c1[2], c3[2];
        flint_qqbar_t q_1, q_3;
        qqbar_init_rat(&q_1, c1, 1, 1);
        qqbar_init_rat(&q_3, c3, 3, 1);

        check(leanqbe_qqbar_degree(&r1) == 40ULL && leanqbe_qqbar_degree(&r3) == 40ULL,
              "FLINT Q_40 degree == 40");
        check(leanqbe_qqbar_cmp_re(&qctx, &r1, &q_1) == 0LL &&
              leanqbe_qqbar_cmp_re(&qctx, &r3, &q_3) == 0LL &&
              leanqbe_qqbar_cmp_re(&qctx, &r1, &r3) == -1LL,
              "FLINT Q_40 exact isolation: r1 == 1 < r3 == 3");
    }

    vkalg_env_free(&vkenv);
    guard_free(&g_pool);
    guard_free(&g_arena);
    guard_free(&g_arb);

    printf("Flint Escalation E2E summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
