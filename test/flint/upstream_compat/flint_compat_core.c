/* Upstream FLINT 3 / Arb C11 compatibility shim (core & interval types):
 * context/pool/arena, PRNG, fmpz, fmpq, mag, arf, arb, acb.
 */
#include "flint_compat_internal.h"

/* ---- Verified C0 extern declarations ---- */
/* BigInt / BigRat */
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);

extern u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
extern u64 br_from_i64(BiPool *pool, BigRat *out, i64 x);
extern u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den);
extern u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
extern i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);

/* UlongExtras */
extern ulong n_gcd(ulong x, ulong y);

/* Mag */
extern void mag_zero(mag_t *x);
extern void mag_one(mag_t *x);
extern void mag_inf(mag_t *x);
extern ulong mag_is_zero(const mag_t *x);
extern ulong mag_is_inf(const mag_t *x);
extern ulong mag_is_finite(const mag_t *x);
extern void mag_set(mag_t *res, const mag_t *x);
extern void mag_set_ui(mag_t *res, ulong x);
extern void mag_set_ui_2exp_si(mag_t *res, ulong x, slong e);
extern void mag_set_ui_lower(mag_t *res, ulong x);
extern i64 mag_cmp(const mag_t *x, const mag_t *y);
extern void mag_max(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_min(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e);
extern void mag_add(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_add_ui_2exp_si(mag_t *z, const mag_t *x, ulong c, slong e);
extern void mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_mul(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_div(mag_t *z, const mag_t *x, const mag_t *y);
extern void mag_sqrt(mag_t *z, const mag_t *x);
extern void mag_pow_ui(mag_t *z, const mag_t *x, ulong e);
extern void mag_geom_series(mag_t *res, const mag_t *x, ulong n);

/* Arf */
extern u64 arf_bi_bitlen(BiPool *pool, u64 a);
extern u64 arf_bi_shl(BiPool *pool, u64 a, u64 shift);
extern void arf_zero(arf_t *x);
extern void arf_one(arf_t *x);
extern void arf_pos_inf(arf_t *x);
extern void arf_neg_inf(arf_t *x);
extern void arf_nan(arf_t *x);
extern ulong arf_is_zero(const arf_t *x);
extern ulong arf_is_finite(const arf_t *x);
extern ulong arf_is_nan(const arf_t *x);
extern i64 arf_sgn(BiPool *pool, const arf_t *x);
extern void arf_set(arf_t *res, const arf_t *x);
extern u64 arf_neg(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_abs(BiPool *pool, arf_t *res, const arf_t *x);
extern u64 arf_set_si(BiPool *pool, arf_t *res, slong v);
extern u64 arf_set_fmpz(arf_t *res, u64 z);
extern u64 arf_set_fmpz_2exp(BiPool *pool, arf_t *res, u64 z, slong e);
extern i64 arf_cmp(BiPool *pool, const arf_t *x, const arf_t *y);
extern void arf_get_mag(BiPool *pool, mag_t *res, const arf_t *x);
extern void arf_get_mag_lower(BiPool *pool, mag_t *res, const arf_t *x);
extern i64 arf_cmp_abs_mag(BiPool *pool, const arf_t *x, const mag_t *m);
extern u64 arf_add_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sub_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_mul_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_div_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, const arf_t *y, ulong prec);
extern u64 arf_sqrt_err(ArbCtx *ctx, arf_t *res, mag_t *err, const arf_t *x, ulong prec);

/* Arb */
extern ulong arb_is_finite(const arb_t *x);
extern void arb_zero(arb_t *x);
extern void arb_one(arb_t *x);
extern void arb_indeterminate(arb_t *x);
extern void arb_set(arb_t *res, const arb_t *x);
extern u64 arb_set_si(BiPool *pool, arb_t *res, slong v);
extern u64 arb_set_fmpz(arb_t *res, u64 z);
extern u64 arb_set_fmpq(ArbCtx *ctx, arb_t *res, const BigRat *q, ulong prec);
extern u64 arb_set_round(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_neg(BiPool *pool, arb_t *res, const arb_t *x);
extern u64 arb_abs(BiPool *pool, arb_t *res, const arb_t *x);
extern void arb_add_error_mag(arb_t *x, const mag_t *err);
extern ulong arb_contains_zero(BiPool *pool, const arb_t *x);
extern ulong arb_is_zero(const arb_t *x);
extern ulong arb_is_nonzero(BiPool *pool, const arb_t *x);
extern ulong arb_is_positive(BiPool *pool, const arb_t *x);
extern ulong arb_is_negative(BiPool *pool, const arb_t *x);
extern void arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e);
extern u64 arb_add(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sub(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern ulong arb_overlaps(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_gt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_lt(ArbCtx *ctx, const arb_t *x, const arb_t *y);
extern ulong arb_get_unique_fmpz(ArbCtx *ctx, u64 *z_out, const arb_t *x);
extern u64 arb_mul(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_sqr(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_mul_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_div(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_div_si(ArbCtx *ctx, arb_t *res, const arb_t *x, slong c, ulong prec);
extern u64 arb_inv(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sqrt(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_pow_ui(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong e, ulong prec);
extern u64 arb_hypot(ArbCtx *ctx, arb_t *res, const arb_t *x, const arb_t *y, ulong prec);
extern u64 arb_atan(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_atanh(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_const_pi(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_const_log2(ArbCtx *ctx, arb_t *res, ulong prec);
extern u64 arb_exp(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_log(ArbCtx *ctx, arb_t *res, const arb_t *x, ulong prec);
extern u64 arb_sin_cos(ArbCtx *ctx, arb_t *s_out, arb_t *c_out, const arb_t *x, ulong prec);

/* Acb */
extern ulong acb_is_finite(const acb_t *z);
extern void acb_zero(acb_t *z);
extern void acb_one(acb_t *z);
extern void acb_onei(acb_t *z);
extern void acb_indeterminate(acb_t *z);
extern void acb_set(acb_t *res, const acb_t *z);
extern void acb_set_arb(acb_t *res, const arb_t *x);
extern u64 acb_set_si(BiPool *pool, acb_t *res, slong v);
extern u64 acb_set_fmpq(ArbCtx *ctx, acb_t *res, const BigRat *q, ulong prec);
extern u64 acb_set_round(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_neg(BiPool *pool, acb_t *res, const acb_t *z);
extern u64 acb_conj(BiPool *pool, acb_t *res, const acb_t *z);
extern ulong acb_contains_zero(BiPool *pool, const acb_t *z);
extern ulong acb_is_zero(const acb_t *z);
extern ulong acb_overlaps(ArbCtx *ctx, const acb_t *x, const acb_t *y);
extern ulong acb_is_real(const acb_t *z);
extern u64 acb_add(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_sub(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_mul_arb(ArbCtx *ctx, acb_t *res, const acb_t *x, const arb_t *c, ulong prec);
extern u64 acb_inv(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_div(ArbCtx *ctx, acb_t *res, const acb_t *x, const acb_t *y, ulong prec);
extern u64 acb_pow_ui(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong e, ulong prec);
extern u64 acb_abs(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec);
extern u64 acb_arg(ArbCtx *ctx, arb_t *res, const acb_t *z, ulong prec);
extern u64 acb_sqrt(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_exp(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_log(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_sin(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_cos(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_atan(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);
extern u64 acb_atanh(ArbCtx *ctx, acb_t *res, const acb_t *z, ulong prec);

/* ---- Global default arena + pool context ---- */
#define COMPAT_POOL_WORDS   (32ULL * 1024ULL * 1024ULL)
#define COMPAT_ARENA_BYTES  (64ULL * 1024ULL * 1024ULL)
#define COMPAT_SCR_BYTES    (8ULL * 1024ULL * 1024ULL)

static u64 *g_pool_buf = NULL;
static u8  *g_arena_buf = NULL;
static u8  *g_scr_buf = NULL;

BiPool       compat_g_pool;
FlintArena   compat_g_arena;
FlintPolyCtx compat_g_pctx;
ArbCtx       compat_g_actx;
QqbarCtx     compat_g_qctx;

slong compat_g_live_objs = 0;
slong compat_g_live_ca_ctxs = 0;

static void compat_reset_buffers(void) {
    if (!bi_pool_init(&compat_g_pool, g_pool_buf, COMPAT_POOL_WORDS, COMPAT_POOL_WORDS / 4)) {
        fprintf(stderr, "flint_compat: bi_pool_init failed\n");
        abort();
    }
    compat_g_arena.buf = g_arena_buf;
    compat_g_arena.top = 0;
    compat_g_arena.cap = COMPAT_ARENA_BYTES;
    compat_g_pctx.pool = &compat_g_pool;
    compat_g_pctx.arena = &compat_g_arena;
    compat_g_actx.pool = &compat_g_pool;
    compat_g_actx.scratch = g_scr_buf;
    compat_g_actx.scratch_cap = COMPAT_SCR_BYTES;
    compat_g_qctx.poly = &compat_g_pctx;
    compat_g_qctx.arb = &compat_g_actx;
}

void compat_maybe_reset(void) {
    if (compat_g_live_objs == 0 && compat_g_live_ca_ctxs == 0) {
        compat_g_pool.len = 0;
        compat_g_arena.top = 0;
    }
}

void flint_compat_init(void) {
    if (!g_pool_buf) {
        g_pool_buf = (u64 *)calloc(COMPAT_POOL_WORDS, sizeof(u64));
        g_arena_buf = (u8 *)calloc(COMPAT_ARENA_BYTES, 1);
        g_scr_buf = (u8 *)calloc(COMPAT_SCR_BYTES, 1);
        if (!g_pool_buf || !g_arena_buf || !g_scr_buf) {
            fprintf(stderr, "flint_compat: out of host memory\n");
            abort();
        }
    }
    compat_g_live_objs = 0;
    compat_g_live_ca_ctxs = 0;
    compat_reset_buffers();
}

void flint_compat_cleanup(void) {
    free(g_pool_buf);  g_pool_buf = NULL;
    free(g_arena_buf); g_arena_buf = NULL;
    free(g_scr_buf);   g_scr_buf = NULL;
}

double flint_test_multiplier(void) {
    const char *env = getenv("FLINT_TEST_MULTIPLIER");
    if (env && *env) {
        double v = strtod(env, NULL);
        if (v > 0.0) return v;
    }
    return 1.0;
}

int compat_flint_printf(const char *fmt, ...) {
    /* Translate FLINT's %wd / %wu to %ld / %lu safely. */
    char buf[512];
    size_t i = 0, j = 0;
    while (fmt[i] && j + 4 < sizeof(buf)) {
        if (fmt[i] == '%' && fmt[i + 1] == 'w' &&
            (fmt[i + 2] == 'd' || fmt[i + 2] == 'u' || fmt[i + 2] == 'x')) {
            buf[j++] = '%';
            buf[j++] = 'l';
            buf[j++] = fmt[i + 2];
            i += 3;
        } else if (fmt[i] == '%' && fmt[i + 1] == '{') {
            /* Map FLINT custom %{type} specifiers to matching standard C11 format specifiers. */
            size_t start = i + 2;
            size_t end = start;
            while (fmt[end] && fmt[end] != '}') end++;
            size_t tlen = end - start;
            i = (fmt[end] == '}') ? end + 1 : end;
            if ((tlen == 5 && memcmp(fmt + start, "slong", 5) == 0) ||
                (tlen == 4 && memcmp(fmt + start, "word", 4) == 0)) {
                buf[j++] = '%'; buf[j++] = 'l'; buf[j++] = 'd';
            } else if ((tlen == 5 && memcmp(fmt + start, "ulong", 5) == 0) ||
                       (tlen == 5 && memcmp(fmt + start, "uword", 5) == 0)) {
                buf[j++] = '%'; buf[j++] = 'l'; buf[j++] = 'u';
            } else if (tlen == 6 && memcmp(fmt + start, "double", 6) == 0) {
                buf[j++] = '%'; buf[j++] = 'g';
            } else {
                buf[j++] = '%'; buf[j++] = 'p';
            }
        } else {
            buf[j++] = fmt[i++];
        }
    }
    buf[j] = '\0';
    va_list ap;
    va_start(ap, fmt);
    int r = vfprintf(stderr, buf, ap);
    va_end(ap);
    return r;
}

void compat_flint_abort(void) {
    fprintf(stderr, "flint_abort() called!\n");
    abort();
}

void *compat_flint_malloc(size_t size) { return malloc(size ? size : 1); }
void *compat_flint_calloc(size_t num, size_t size) { return calloc(num ? num : 1, size ? size : 1); }
void compat_flint_free(void *ptr) { free(ptr); }

/* ---- Deterministic PRNG (xorshift128+) ---- */
void compat_flint_rand_init(compat_rand_s *state) {
    const char *seed_env = getenv("FLINT_TEST_SEED");
    uint64_t seed = seed_env ? (uint64_t)strtoull(seed_env, NULL, 10) : 0x9e3779b97f4a7c15ULL;
    state->s[0] = seed ^ 0x243f6a8885a308d3ULL;
    state->s[1] = (seed * 6364136223846793005ULL) ^ 0x13198a2e03707344ULL;
    if (state->s[0] == 0 && state->s[1] == 0) state->s[0] = 1;
}

void compat_flint_rand_clear(compat_rand_s *state) { (void)state; }

ulong compat_n_randlimb(compat_rand_s *state) {
    uint64_t s1 = state->s[0];
    const uint64_t s0 = state->s[1];
    state->s[0] = s0;
    s1 ^= s1 << 23;
    state->s[1] = s1 ^ s0 ^ (s1 >> 18) ^ (s0 >> 5);
    return state->s[1] + s0;
}

ulong compat_n_randint(compat_rand_s *state, ulong limit) {
    if (limit <= 1) return 0;
    return compat_n_randlimb(state) % limit;
}

ulong compat_n_randbits(compat_rand_s *state, unsigned int bits) {
    if (bits == 0) return 0;
    if (bits >= 64) return compat_n_randlimb(state) | (1ULL << 63);
    ulong mask = (1ULL << bits) - 1ULL;
    return (compat_n_randlimb(state) & mask) | (1ULL << (bits - 1));
}

ulong compat_n_randtest(compat_rand_s *state) {
    ulong c = compat_n_randint(state, 4);
    if (c == 0) return 0;
    if (c == 1) return compat_n_randint(state, 16);
    if (c == 2) return compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, 16)));
    return compat_n_randlimb(state);
}

ulong compat_n_randtest_bits(compat_rand_s *state, int bits) {
    if (bits <= 0) return 0;
    if (bits > 64) bits = 64;
    ulong c = compat_n_randint(state, 3);
    if (c == 0) return compat_n_randint(state, bits < 6 ? (1ULL << bits) : 32);
    return compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)bits)));
}

ulong compat_n_randtest_not_zero(compat_rand_s *state) {
    ulong r = compat_n_randtest(state);
    return r ? r : 1ULL;
}

ulong compat_n_gcd(ulong x, ulong y) {
    while (y != 0) { ulong t = x % y; x = y; y = t; }
    return x;
}

int compat_n_moebius_mu(ulong n) {
    if (n == 0) return 0;
    int mu = 1;
    for (ulong p = 2; p * p <= n; p++) {
        if (n % p == 0) {
            n /= p;
            if (n % p == 0) return 0;
            mu = -mu;
        }
    }
    if (n > 1) mu = -mu;
    return mu;
}

slong compat_z_randtest(compat_rand_s *state) {
    ulong c = compat_n_randint(state, 4);
    if (c == 0) return 0;
    slong v = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, 30)));
    return compat_n_randint(state, 2) ? -v : v;
}

void compat_check_ok(u64 ok, const char *fn) {
    if (!ok) {
        fprintf(stderr, "flint_compat: C0 call %s returned OOM/failure (pool=%llu/%llu, arena=%llu/%llu)\n",
                fn, (unsigned long long)compat_g_pool.len, (unsigned long long)compat_g_pool.cap,
                (unsigned long long)compat_g_arena.top, (unsigned long long)compat_g_arena.cap);
        abort();
    }
}

/* ---- fmpz ---- */
void compat_fmpz_init(u64 *x) { compat_g_live_objs++; *x = BI_ZERO; }
void compat_fmpz_clear(u64 *x) { *x = BI_ZERO; compat_g_live_objs--; compat_maybe_reset(); }
void compat_fmpz_zero(u64 *x) { *x = BI_ZERO; }
void compat_fmpz_one(u64 *x) { *x = BI_ONE; }
void compat_fmpz_set(u64 *res, const u64 *x) { *res = *x; }
void compat_fmpz_set_si(u64 *res, slong v) {
    u64 h = bi_from_i64(&compat_g_pool, v);
    compat_check_ok(h != BI_OOM, "bi_from_i64");
    *res = h;
}
void compat_fmpz_set_ui(u64 *res, ulong v) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v);
    compat_check_ok(h != BI_OOM, "bi_from_mag1");
    *res = h;
}
slong compat_fmpz_get_si(const u64 *x) {
    if ((*x & 1ULL) == 1ULL) return ((slong)*x) >> 1;
    u64 limbs[4] = {0};
    u64 n = bi_unpack_mag(&compat_g_pool, *x, limbs);
    if (n == 0) return 0;
    slong v = (slong)limbs[0];
    return bi_is_neg(&compat_g_pool, *x) ? -v : v;
}
int compat_fmpz_is_zero(const u64 *x) { return *x == BI_ZERO; }
int compat_fmpz_is_one(const u64 *x) { return *x == BI_ONE; }
int compat_fmpz_equal(const u64 *a, const u64 *b) { return bi_cmp(&compat_g_pool, *a, *b) == 0; }
int compat_fmpz_equal_si(const u64 *a, slong b) {
    u64 bh = bi_from_i64(&compat_g_pool, b);
    compat_check_ok(bh != BI_OOM, "fmpz_equal_si");
    return bi_cmp(&compat_g_pool, *a, bh) == 0;
}
int compat_fmpz_cmp(const u64 *a, const u64 *b) {
    i64 c = bi_cmp(&compat_g_pool, *a, *b);
    return (c > 0) - (c < 0);
}
int compat_fmpz_sgn(const u64 *a) {
    if (*a == BI_ZERO) return 0;
    return bi_is_neg(&compat_g_pool, *a) ? -1 : 1;
}
void compat_fmpz_neg(u64 *res, const u64 *a) {
    u64 h = bi_neg(&compat_g_pool, *a);
    compat_check_ok(h != BI_OOM, "bi_neg");
    *res = h;
}
void compat_fmpz_abs(u64 *res, const u64 *a) {
    if (bi_is_neg(&compat_g_pool, *a)) compat_fmpz_neg(res, a);
    else *res = *a;
}
void compat_fmpz_add(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_add(&compat_g_pool, *a, *b); compat_check_ok(h != BI_OOM, "bi_add"); *res = h;
}
void compat_fmpz_add_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&compat_g_pool, 0, b); compat_check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_add(&compat_g_pool, *a, bh); compat_check_ok(h != BI_OOM, "bi_add"); *res = h;
}
void compat_fmpz_sub(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_sub(&compat_g_pool, *a, *b); compat_check_ok(h != BI_OOM, "bi_sub"); *res = h;
}
void compat_fmpz_sub_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&compat_g_pool, 0, b); compat_check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_sub(&compat_g_pool, *a, bh); compat_check_ok(h != BI_OOM, "bi_sub"); *res = h;
}
void compat_fmpz_mul(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_mul(&compat_g_pool, *a, *b); compat_check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_mul_si(u64 *res, const u64 *a, slong b) {
    u64 bh = bi_from_i64(&compat_g_pool, b); compat_check_ok(bh != BI_OOM, "bi_from_i64");
    u64 h = bi_mul(&compat_g_pool, *a, bh); compat_check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_mul_ui(u64 *res, const u64 *a, ulong b) {
    u64 bh = bi_from_mag1(&compat_g_pool, 0, b); compat_check_ok(bh != BI_OOM, "bi_from_mag1");
    u64 h = bi_mul(&compat_g_pool, *a, bh); compat_check_ok(h != BI_OOM, "bi_mul"); *res = h;
}
void compat_fmpz_gcd(u64 *res, const u64 *a, const u64 *b) {
    u64 h = bi_gcd(&compat_g_pool, *a, *b); compat_check_ok(h != BI_OOM, "bi_gcd"); *res = h;
}
void compat_fmpz_divexact(u64 *res, const u64 *a, const u64 *b) {
    u64 rem = BI_ZERO;
    u64 q = bi_divmod(&compat_g_pool, *a, *b, &rem);
    compat_check_ok(q != BI_OOM, "bi_divmod");
    *res = q;
}
void compat_fmpz_randtest_unsigned(u64 *f, compat_rand_s *state, slong bits) {
    if (bits <= 0 || compat_n_randint(state, 5) == 0) { *f = BI_ZERO; return; }
    slong b = 1 + (slong)compat_n_randint(state, (ulong)bits);
    if (b <= 62) {
        ulong v = compat_n_randbits(state, (unsigned)b);
        compat_fmpz_set_ui(f, v);
        return;
    }
    slong nlimbs = (b + 63) / 64;
    if (nlimbs > 16) nlimbs = 16;
    u64 limbs[16];
    for (slong i = 0; i < nlimbs; i++) limbs[i] = compat_n_randlimb(state);
    unsigned rem_bits = (unsigned)(b % 64);
    if (rem_bits != 0) limbs[nlimbs - 1] &= ((1ULL << rem_bits) - 1ULL);
    while (nlimbs > 0 && limbs[nlimbs - 1] == 0) nlimbs--;
    if (nlimbs == 0) { *f = BI_ZERO; return; }
    u64 h = bi_pack_limbs(&compat_g_pool, 0, limbs, (u64)nlimbs);
    compat_check_ok(h != BI_OOM, "bi_pack_limbs");
    *f = h;
}
void compat_fmpz_randtest(u64 *f, compat_rand_s *state, slong bits) {
    compat_fmpz_randtest_unsigned(f, state, bits);
    if (*f != BI_ZERO && compat_n_randint(state, 2)) compat_fmpz_neg(f, f);
}
void compat_fmpz_randtest_not_zero(u64 *f, compat_rand_s *state, slong bits) {
    if (bits <= 0) bits = 1;
    compat_fmpz_randtest(f, state, bits);
    if (*f == BI_ZERO) *f = compat_n_randint(state, 2) ? BI_ONE : BI_NEG_ONE;
}
void compat_fmpz_print(const u64 *x) {
    if ((*x & 1ULL) == 1ULL) fprintf(stderr, "%ld", (long)(((slong)*x) >> 1));
    else fprintf(stderr, "<bigint %llu limbs>", (unsigned long long)bi_limb_len(&compat_g_pool, *x));
}

/* ---- fmpq ---- */
void compat_fmpq_init(BigRat *x) { compat_g_live_objs++; x->num = BI_ZERO; x->den = BI_ONE; }
void compat_fmpq_clear(BigRat *x) { x->num = BI_ZERO; x->den = BI_ONE; compat_g_live_objs--; compat_maybe_reset(); }
void compat_fmpq_zero(BigRat *x) { x->num = BI_ZERO; x->den = BI_ONE; }
void compat_fmpq_one(BigRat *x) { x->num = BI_ONE; x->den = BI_ONE; }
void compat_fmpq_set(BigRat *res, const BigRat *x) { *res = *x; }
void compat_fmpq_set_si(BigRat *res, slong p, ulong q) {
    u64 pn = bi_from_i64(&compat_g_pool, p);
    u64 qd = bi_from_mag1(&compat_g_pool, 0, q);
    compat_check_ok(pn != BI_OOM && qd != BI_OOM, "fmpq_set_si");
    compat_check_ok(br_normalize(&compat_g_pool, res, pn, qd), "br_normalize");
}
void compat_fmpq_set_fmpz_frac(BigRat *res, const u64 *p, const u64 *q) {
    compat_check_ok(br_normalize(&compat_g_pool, res, *p, *q), "br_normalize");
}
int compat_fmpq_is_zero(const BigRat *x) { return x->num == BI_ZERO; }
int compat_fmpq_is_one(const BigRat *x) { return x->num == BI_ONE && x->den == BI_ONE; }
int compat_fmpq_equal(const BigRat *a, const BigRat *b) {
    return bi_cmp(&compat_g_pool, a->num, b->num) == 0 && bi_cmp(&compat_g_pool, a->den, b->den) == 0;
}
int compat_fmpq_cmp(const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    i64 c = br_cmp(&compat_g_pool, &aa, &bb);
    return (c > 0) - (c < 0);
}
void compat_fmpq_neg(BigRat *res, const BigRat *a) {
    u64 n = bi_neg(&compat_g_pool, a->num); compat_check_ok(n != BI_OOM, "bi_neg");
    res->num = n; res->den = a->den;
}
void compat_fmpq_add(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    compat_check_ok(br_add(&compat_g_pool, res, &aa, &bb), "br_add");
}
void compat_fmpq_add_fmpz(BigRat *res, const BigRat *a, const u64 *b) {
    BigRat aa = *a, bb = {*b, BI_ONE};
    compat_check_ok(br_add(&compat_g_pool, res, &aa, &bb), "br_add");
}
void compat_fmpq_sub(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    compat_check_ok(br_sub(&compat_g_pool, res, &aa, &bb), "br_sub");
}
void compat_fmpq_mul(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    compat_check_ok(br_mul(&compat_g_pool, res, &aa, &bb), "br_mul");
}
void compat_fmpq_div(BigRat *res, const BigRat *a, const BigRat *b) {
    BigRat aa = *a, bb = *b;
    compat_check_ok(br_div(&compat_g_pool, res, &aa, &bb), "br_div");
}
void compat_fmpq_inv(BigRat *res, const BigRat *a) {
    compat_check_ok(br_normalize(&compat_g_pool, res, a->den, a->num), "br_normalize");
}
void compat_fmpq_canonicalise(BigRat *res) {
    compat_check_ok(br_normalize(&compat_g_pool, res, res->num, res->den), "br_normalize");
}
void compat_fmpq_randtest(BigRat *res, compat_rand_s *state, slong bits) {
    u64 n, d;
    compat_fmpz_randtest(&n, state, bits);
    compat_fmpz_randtest_unsigned(&d, state, bits);
    if (d == BI_ZERO) d = BI_ONE;
    compat_check_ok(br_normalize(&compat_g_pool, res, n, d), "br_normalize");
}
void compat_fmpq_randtest_not_zero(BigRat *res, compat_rand_s *state, slong bits) {
    u64 n, d;
    compat_fmpz_randtest_not_zero(&n, state, bits);
    compat_fmpz_randtest_unsigned(&d, state, bits);
    if (d == BI_ZERO) d = BI_ONE;
    compat_check_ok(br_normalize(&compat_g_pool, res, n, d), "br_normalize");
}
void compat_fmpq_print(const BigRat *x) {
    compat_fmpz_print(&x->num); fprintf(stderr, "/"); compat_fmpz_print(&x->den);
}

/* ---- mag ---- */
void compat_mag_init(mag_t *x) { compat_g_live_objs++; mag_zero(x); }
void compat_mag_clear(mag_t *x) { (void)x; compat_g_live_objs--; compat_maybe_reset(); }
void compat_mag_zero(mag_t *x) { mag_zero(x); }
void compat_mag_one(mag_t *x) { mag_one(x); }
void compat_mag_inf(mag_t *x) { mag_inf(x); }
int compat_mag_is_zero(const mag_t *x) { return (int)mag_is_zero(x); }
int compat_mag_is_inf(const mag_t *x) { return (int)mag_is_inf(x); }
int compat_mag_is_finite(const mag_t *x) { return (int)mag_is_finite(x); }
void compat_mag_set(mag_t *res, const mag_t *x) { mag_set(res, x); }
void compat_mag_set_ui(mag_t *res, ulong x) { mag_set_ui(res, x); }
void compat_mag_set_ui_2exp_si(mag_t *res, ulong x, slong e) { mag_set_ui_2exp_si(res, x, e); }
void compat_mag_set_ui_lower(mag_t *res, ulong x) { mag_set_ui_lower(res, x); }
void compat_mag_set_d(mag_t *res, double x) {
    if (isnan(x) || isinf(x)) { mag_inf(res); return; }
    x = fabs(x);
    if (x == 0.0) { mag_zero(res); return; }
    int e = 0;
    double m = frexp(x, &e);
    ulong man = (ulong)ceil(ldexp(m, 30));
    mag_set_ui_2exp_si(res, man, (slong)e - 30);
}
int compat_mag_cmp(const mag_t *x, const mag_t *y) {
    i64 c = mag_cmp(x, y); return (c > 0) - (c < 0);
}
int compat_mag_equal(const mag_t *x, const mag_t *y) {
    return mag_cmp(x, y) == 0;
}
void compat_mag_get_fmpq(BigRat *res, const mag_t *x) {
    if (mag_is_zero(x)) { res->num = BI_ZERO; res->den = BI_ONE; return; }
    u64 m = bi_from_mag1(&compat_g_pool, 0, x->man); compat_check_ok(m != BI_OOM, "bi_from_mag1");
    u64 num = m, den = BI_ONE;
    if (x->exp > 30) {
        u64 sh = (u64)x->exp - 30ULL;
        num = arf_bi_shl(&compat_g_pool, m, sh); compat_check_ok(num != BI_OOM, "arf_bi_shl");
    } else if (x->exp < 30) {
        u64 sh = 30ULL - (u64)x->exp;
        den = arf_bi_shl(&compat_g_pool, BI_ONE, sh); compat_check_ok(den != BI_OOM, "arf_bi_shl");
    }
    compat_check_ok(br_normalize(&compat_g_pool, res, num, den), "br_normalize");
}
int compat_mag_cmp_2exp_si(const mag_t *x, slong e) {
    mag_t t; mag_set_ui_2exp_si(&t, 1ULL, e);
    return compat_mag_cmp(x, &t);
}
void compat_mag_max(mag_t *z, const mag_t *x, const mag_t *y) { mag_max(z, x, y); }
void compat_mag_min(mag_t *z, const mag_t *x, const mag_t *y) { mag_min(z, x, y); }
void compat_mag_mul_2exp_si(mag_t *z, const mag_t *x, slong e) { mag_mul_2exp_si(z, x, e); }
void compat_mag_add(mag_t *z, const mag_t *x, const mag_t *y) { mag_add(z, x, y); }
void compat_mag_add_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    /* Lower bound on x + y: if either inf -> inf; else floor((x+y)). */
    if (mag_is_inf(x) || mag_is_inf(y)) { mag_inf(z); return; }
    if (mag_is_zero(x)) { mag_set(z, y); return; }
    if (mag_is_zero(y)) { mag_set(z, x); return; }
    arf_t ax, ay, az; mag_t err;
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ax, x), "arf_set_mag");
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ay, y), "arf_set_mag");
    compat_check_ok(arf_add_err(&compat_g_actx, &az, &err, &ax, &ay, 64), "arf_add_err");
    arf_get_mag_lower(&compat_g_pool, z, &az);
}
void compat_mag_add_ui_2exp_si(mag_t *z, const mag_t *x, ulong c, slong e) { mag_add_ui_2exp_si(z, x, c, e); }
void compat_mag_sub_lower(mag_t *z, const mag_t *x, const mag_t *y) { mag_sub_lower(z, x, y); }
void compat_mag_mul(mag_t *z, const mag_t *x, const mag_t *y) { mag_mul(z, x, y); }
void compat_mag_mul_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    if (mag_is_zero(x) || mag_is_zero(y)) { mag_zero(z); return; }
    if (mag_is_inf(x) || mag_is_inf(y)) { mag_inf(z); return; }
    arf_t ax, ay, az; mag_t err;
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ax, x), "arf_set_mag");
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ay, y), "arf_set_mag");
    compat_check_ok(arf_mul_err(&compat_g_actx, &az, &err, &ax, &ay, 64), "arf_mul_err");
    arf_get_mag_lower(&compat_g_pool, z, &az);
}
void compat_mag_mul_ui(mag_t *z, const mag_t *x, ulong y) {
    mag_t my; mag_set_ui(&my, y); mag_mul(z, x, &my);
}
void compat_mag_div(mag_t *z, const mag_t *x, const mag_t *y) { mag_div(z, x, y); }
void compat_mag_div_lower(mag_t *z, const mag_t *x, const mag_t *y) {
    if (mag_is_zero(x) || mag_is_inf(y)) { mag_zero(z); return; }
    if (mag_is_inf(x) || mag_is_zero(y)) { mag_inf(z); return; }
    arf_t ax, ay, az; mag_t err;
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ax, x), "arf_set_mag");
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &ay, y), "arf_set_mag");
    compat_check_ok(arf_div_err(&compat_g_actx, &az, &err, &ax, &ay, 64), "arf_div_err");
    arf_get_mag_lower(&compat_g_pool, z, &az);
}
void compat_mag_sqrt(mag_t *z, const mag_t *x) { mag_sqrt(z, x); }
void compat_mag_pow_ui(mag_t *z, const mag_t *x, ulong e) { mag_pow_ui(z, x, e); }
void compat_mag_geom_series(mag_t *res, const mag_t *x, ulong n) { mag_geom_series(res, x, n); }
void compat_mag_randtest(mag_t *x, compat_rand_s *state, slong expbits) {
    if (compat_n_randint(state, 8) == 0) { mag_zero(x); return; }
    /* Keep exponent within slong MAG_EXP_BOUND (clamp expbits <= 40). */
    slong eb = expbits > 40 ? 40 : (expbits < 1 ? 1 : expbits);
    ulong man = MAG_LIMB_MIN + compat_n_randint(state, MAG_LIMB_MIN);
    slong e = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)eb)));
    if (compat_n_randint(state, 2)) e = -e;
    x->man = man;
    x->exp = e;
}
void compat_mag_randtest_special(mag_t *x, compat_rand_s *state, slong expbits) {
    if (compat_n_randint(state, 12) == 0) { mag_inf(x); return; }
    compat_mag_randtest(x, state, expbits);
}
void compat_mag_print(const mag_t *x) {
    if (mag_is_zero(x)) fprintf(stderr, "0");
    else if (mag_is_inf(x)) fprintf(stderr, "+inf");
    else fprintf(stderr, "(%llu * 2^%ld)", (unsigned long long)x->man, (long)(x->exp - 30));
}
void compat_mag_printd(const mag_t *x, slong d) { (void)d; compat_mag_print(x); }

/* ---- arf ---- */
void compat_arf_init(arf_t *x) { compat_g_live_objs++; arf_zero(x); }
void compat_arf_clear(arf_t *x) { (void)x; compat_g_live_objs--; compat_maybe_reset(); }
void compat_arf_zero(arf_t *x) { arf_zero(x); }
void compat_arf_one(arf_t *x) { arf_one(x); }
void compat_arf_pos_inf(arf_t *x) { arf_pos_inf(x); }
void compat_arf_neg_inf(arf_t *x) { arf_neg_inf(x); }
void compat_arf_nan(arf_t *x) { arf_nan(x); }
int compat_arf_is_zero(const arf_t *x) { return (int)arf_is_zero(x); }
int compat_arf_is_one(const arf_t *x) {
    return x->special == ARF_SPECIAL_FINITE && x->mant == BI_ONE && x->exp == 0;
}
int compat_arf_is_finite(const arf_t *x) { return (int)arf_is_finite(x); }
int compat_arf_is_nan(const arf_t *x) { return (int)arf_is_nan(x); }
int compat_arf_is_pos_inf(const arf_t *x) { return x->special == ARF_SPECIAL_POS_INF; }
int compat_arf_is_neg_inf(const arf_t *x) { return x->special == ARF_SPECIAL_NEG_INF; }
int compat_arf_is_inf(const arf_t *x) {
    return x->special == ARF_SPECIAL_POS_INF || x->special == ARF_SPECIAL_NEG_INF;
}
int compat_arf_sgn(const arf_t *x) { i64 s = arf_sgn(&compat_g_pool, x); return (s > 0) - (s < 0); }
void compat_arf_set(arf_t *res, const arf_t *x) { arf_set(res, x); }
void compat_arf_neg(arf_t *res, const arf_t *x) { compat_check_ok(arf_neg(&compat_g_pool, res, x), "arf_neg"); }
void compat_arf_abs(arf_t *res, const arf_t *x) { compat_check_ok(arf_abs(&compat_g_pool, res, x), "arf_abs"); }
void compat_arf_set_si(arf_t *res, slong v) { compat_check_ok(arf_set_si(&compat_g_pool, res, v), "arf_set_si"); }
void compat_arf_set_ui(arf_t *res, ulong v) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v); compat_check_ok(h != BI_OOM, "bi_from_mag1");
    compat_check_ok(arf_set_fmpz(res, h), "arf_set_fmpz");
}
void compat_arf_set_fmpz(arf_t *res, const u64 *z) { compat_check_ok(arf_set_fmpz(res, *z), "arf_set_fmpz"); }
void compat_arf_set_fmpz_2exp(arf_t *res, const u64 *z, const u64 *e) {
    slong es = compat_fmpz_get_si(e);
    compat_check_ok(arf_set_fmpz_2exp(&compat_g_pool, res, *z, es), "arf_set_fmpz_2exp");
}
void compat_arf_set_mag(arf_t *res, const mag_t *m) {
    if (mag_is_inf(m)) { arf_pos_inf(res); return; }
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, res, m), "qqbar_arf_set_mag");
}
void compat_arf_get_mag(mag_t *res, const arf_t *x) { arf_get_mag(&compat_g_pool, res, x); }
void compat_arf_get_mag_lower(mag_t *res, const arf_t *x) { arf_get_mag_lower(&compat_g_pool, res, x); }
void compat_arf_get_fmpq(BigRat *res, const arf_t *x) {
    if (arf_is_zero(x) || !arf_is_finite(x)) { res->num = BI_ZERO; res->den = BI_ONE; return; }
    u64 num = x->mant, den = BI_ONE;
    if (x->exp > 0) {
        num = arf_bi_shl(&compat_g_pool, x->mant, (u64)x->exp); compat_check_ok(num != BI_OOM, "arf_bi_shl");
    } else if (x->exp < 0) {
        den = arf_bi_shl(&compat_g_pool, BI_ONE, 0ULL - (u64)x->exp); compat_check_ok(den != BI_OOM, "arf_bi_shl");
    }
    compat_check_ok(br_normalize(&compat_g_pool, res, num, den), "br_normalize");
}
int compat_arf_cmp(const arf_t *x, const arf_t *y) {
    i64 c = arf_cmp(&compat_g_pool, x, y); return (c > 0) - (c < 0);
}
int compat_arf_cmpabs(const arf_t *x, const arf_t *y) {
    arf_t ax, ay;
    compat_check_ok(arf_abs(&compat_g_pool, &ax, x), "arf_abs");
    compat_check_ok(arf_abs(&compat_g_pool, &ay, y), "arf_abs");
    return compat_arf_cmp(&ax, &ay);
}
int compat_arf_cmpabs_mag(const arf_t *x, const mag_t *m) {
    i64 c = arf_cmp_abs_mag(&compat_g_pool, x, m); return (c > 0) - (c < 0);
}
int compat_arf_equal(const arf_t *x, const arf_t *y) {
    if (x->special != y->special) return 0;
    if (x->special != ARF_SPECIAL_FINITE) return 1;
    return arf_cmp(&compat_g_pool, x, y) == 0;
}
void compat_arf_mul_2exp_si(arf_t *y, const arf_t *x, slong e) {
    arf_set(y, x);
    if (y->special == ARF_SPECIAL_FINITE && y->mant != BI_ZERO) {
        if ((e > 0 && y->exp > INT64_MAX - e) || (e < 0 && y->exp < INT64_MIN - e)) {
            if (e > 0) {
                if (bi_is_neg(&compat_g_pool, y->mant)) arf_neg_inf(y); else arf_pos_inf(y);
            } else {
                arf_zero(y);
            }
        } else {
            y->exp += e;
        }
    }
}
static int compat_arf_apply_rnd(arf_t *res, const mag_t *err, int rnd) {
    if (mag_is_zero(err) || res->special != ARF_SPECIAL_FINITE) return 0;
    arf_t e_arf, tmp; mag_t e2;
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &e_arf, err), "arf_set_mag");
    int s = compat_arf_sgn(res);
    int add_e = 0, sub_e = 0;
    if (rnd == (int)ARF_RND_UP) { if (s >= 0) add_e = 1; else sub_e = 1; }
    else if (rnd == (int)ARF_RND_DOWN) { if (s > 0) sub_e = 1; else if (s < 0) add_e = 1; }
    else if (rnd == (int)ARF_RND_CEIL) { add_e = 1; }
    else if (rnd == (int)ARF_RND_FLOOR) { sub_e = 1; }
    if (add_e) {
        compat_check_ok(arf_add_err(&compat_g_actx, &tmp, &e2, res, &e_arf, 256), "arf_add_err");
        arf_set(res, &tmp);
    } else if (sub_e) {
        compat_check_ok(arf_sub_err(&compat_g_actx, &tmp, &e2, res, &e_arf, 256), "arf_sub_err");
        arf_set(res, &tmp);
    }
    return 1;
}
static ulong clamp_arf_prec(slong prec) {
    if (prec <= 0 || prec > 4096) return 4096;
    return (ulong)prec;
}
int compat_arf_add(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    compat_check_ok(arf_add_err(&compat_g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_add_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_sub(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    compat_check_ok(arf_sub_err(&compat_g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_sub_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_mul(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    compat_check_ok(arf_mul_err(&compat_g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_mul_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_mul_ui(arf_t *res, const arf_t *x, ulong y, slong prec, int rnd) {
    arf_t ay; compat_arf_set_ui(&ay, y);
    return compat_arf_mul(res, x, &ay, prec, rnd);
}
int compat_arf_div(arf_t *res, const arf_t *x, const arf_t *y, slong prec, int rnd) {
    mag_t err;
    compat_check_ok(arf_div_err(&compat_g_actx, res, &err, x, y, clamp_arf_prec(prec)), "arf_div_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
int compat_arf_sqrt(arf_t *res, const arf_t *x, slong prec, int rnd) {
    mag_t err;
    compat_check_ok(arf_sqrt_err(&compat_g_actx, res, &err, x, clamp_arf_prec(prec)), "arf_sqrt_err");
    return compat_arf_apply_rnd(res, &err, rnd);
}
void compat_arf_randtest(arf_t *x, compat_rand_s *state, slong bits, slong mag_bits) {
    if (compat_n_randint(state, 8) == 0) { arf_zero(x); return; }
    u64 m;
    compat_fmpz_randtest(&m, state, bits > 0 ? bits : 1);
    slong eb = mag_bits > 20 ? 20 : (mag_bits < 1 ? 1 : mag_bits);
    slong e = (slong)compat_n_randbits(state, (unsigned)(1 + compat_n_randint(state, (ulong)eb)));
    if (compat_n_randint(state, 2)) e = -e;
    compat_check_ok(arf_set_fmpz_2exp(&compat_g_pool, x, m, e), "arf_set_fmpz_2exp");
}
void compat_arf_randtest_special(arf_t *x, compat_rand_s *state, slong bits, slong mag_bits) {
    ulong c = compat_n_randint(state, 16);
    if (c == 0) { arf_pos_inf(x); return; }
    if (c == 1) { arf_neg_inf(x); return; }
    if (c == 2) { arf_nan(x); return; }
    compat_arf_randtest(x, state, bits, mag_bits);
}
void compat_arf_print(const arf_t *x) {
    if (x->special == ARF_SPECIAL_POS_INF) fprintf(stderr, "+inf");
    else if (x->special == ARF_SPECIAL_NEG_INF) fprintf(stderr, "-inf");
    else if (x->special == ARF_SPECIAL_NAN) fprintf(stderr, "nan");
    else { compat_fmpz_print(&x->mant); fprintf(stderr, "*2^%ld", (long)x->exp); }
}
void compat_arf_printd(const arf_t *x, slong d) { (void)d; compat_arf_print(x); }

/* ---- arb ---- */
void compat_arb_init(arb_t *x) { compat_g_live_objs++; arb_zero(x); }
void compat_arb_clear(arb_t *x) { (void)x; compat_g_live_objs--; compat_maybe_reset(); }
void compat_arb_zero(arb_t *x) { arb_zero(x); }
void compat_arb_one(arb_t *x) { arb_one(x); }
void compat_arb_indeterminate(arb_t *x) { arb_indeterminate(x); }
int compat_arb_is_finite(const arb_t *x) { return (int)arb_is_finite(x); }
int compat_arb_is_zero(const arb_t *x) { return (int)arb_is_zero(x); }
int compat_arb_is_nonzero(const arb_t *x) { return (int)arb_is_nonzero(&compat_g_pool, x); }
int compat_arb_is_positive(const arb_t *x) { return (int)arb_is_positive(&compat_g_pool, x); }
int compat_arb_is_negative(const arb_t *x) { return (int)arb_is_negative(&compat_g_pool, x); }
int compat_arb_contains_zero(const arb_t *x) { return (int)arb_contains_zero(&compat_g_pool, x); }
void compat_arb_set(arb_t *res, const arb_t *x) { arb_set(res, x); }
void compat_arb_set_si(arb_t *res, slong v) { compat_check_ok(arb_set_si(&compat_g_pool, res, v), "arb_set_si"); }
void compat_arb_set_ui(arb_t *res, ulong v) {
    u64 h = bi_from_mag1(&compat_g_pool, 0, v); compat_check_ok(h != BI_OOM, "bi_from_mag1");
    compat_check_ok(arb_set_fmpz(res, h), "arb_set_fmpz");
}
void compat_arb_set_fmpz(arb_t *res, const u64 *z) { compat_check_ok(arb_set_fmpz(res, *z), "arb_set_fmpz"); }
void compat_arb_set_fmpq(arb_t *res, const BigRat *q, slong prec) {
    compat_check_ok(arb_set_fmpq(&compat_g_actx, res, q, (ulong)(prec > 1 ? prec : 2)), "arb_set_fmpq");
}
void compat_arb_set_round(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_set_round(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_set_round");
}
void compat_arb_neg(arb_t *res, const arb_t *x) { compat_check_ok(arb_neg(&compat_g_pool, res, x), "arb_neg"); }
void compat_arb_abs(arb_t *res, const arb_t *x) { compat_check_ok(arb_abs(&compat_g_pool, res, x), "arb_abs"); }
void compat_arb_add_error_mag(arb_t *x, const mag_t *err) { arb_add_error_mag(x, err); }
void compat_arb_mul_2exp_si(arb_t *res, const arb_t *x, slong e) { arb_mul_2exp_si(res, x, e); }
void compat_arb_add(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    compat_check_ok(arb_add(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_add");
}
void compat_arb_add_si(arb_t *res, const arb_t *x, slong y, slong prec) {
    arb_t t; compat_check_ok(arb_set_si(&compat_g_pool, &t, y), "arb_set_si");
    compat_arb_add(res, x, &t, prec);
}
void compat_arb_add_ui(arb_t *res, const arb_t *x, ulong y, slong prec) {
    arb_t t; compat_arb_set_ui(&t, y); compat_arb_add(res, x, &t, prec);
}
void compat_arb_sub(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    compat_check_ok(arb_sub(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_sub");
}
void compat_arb_sub_si(arb_t *res, const arb_t *x, slong y, slong prec) {
    arb_t t; compat_check_ok(arb_set_si(&compat_g_pool, &t, y), "arb_set_si");
    compat_arb_sub(res, x, &t, prec);
}
void compat_arb_sub_ui(arb_t *res, const arb_t *x, ulong y, slong prec) {
    arb_t t; compat_arb_set_ui(&t, y); compat_arb_sub(res, x, &t, prec);
}
void compat_arb_mul(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    compat_check_ok(arb_mul(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_mul");
}
void compat_arb_sqr(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_sqr(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_sqr");
}
void compat_arb_mul_si(arb_t *res, const arb_t *x, slong c, slong prec) {
    compat_check_ok(arb_mul_si(&compat_g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "arb_mul_si");
}
void compat_arb_mul_ui(arb_t *res, const arb_t *x, ulong c, slong prec) {
    arb_t t; compat_arb_set_ui(&t, c); compat_arb_mul(res, x, &t, prec);
}
void compat_arb_div(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    compat_check_ok(arb_div(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_div");
}
void compat_arb_div_si(arb_t *res, const arb_t *x, slong c, slong prec) {
    compat_check_ok(arb_div_si(&compat_g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "arb_div_si");
}
void compat_arb_div_ui(arb_t *res, const arb_t *x, ulong c, slong prec) {
    arb_t t; compat_arb_set_ui(&t, c); compat_arb_div(res, x, &t, prec);
}
void compat_arb_inv(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_inv(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_inv");
}
void compat_arb_sqrt(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_sqrt(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_sqrt");
}
void compat_arb_pow_ui(arb_t *res, const arb_t *x, ulong e, slong prec) {
    compat_check_ok(arb_pow_ui(&compat_g_actx, res, x, e, (ulong)(prec > 1 ? prec : 2)), "arb_pow_ui");
}
void compat_arb_hypot(arb_t *res, const arb_t *x, const arb_t *y, slong prec) {
    compat_check_ok(arb_hypot(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "arb_hypot");
}
void compat_arb_atan(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_atan(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_atan");
}
void compat_arb_atanh(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_atanh(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_atanh");
}
void compat_arb_const_pi(arb_t *res, slong prec) {
    compat_check_ok(arb_const_pi(&compat_g_actx, res, (ulong)(prec > 1 ? prec : 2)), "arb_const_pi");
}
void compat_arb_const_log2(arb_t *res, slong prec) {
    compat_check_ok(arb_const_log2(&compat_g_actx, res, (ulong)(prec > 1 ? prec : 2)), "arb_const_log2");
}
void compat_arb_exp(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_exp(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_exp");
}
void compat_arb_log(arb_t *res, const arb_t *x, slong prec) {
    compat_check_ok(arb_log(&compat_g_actx, res, x, (ulong)(prec > 1 ? prec : 2)), "arb_log");
}
void compat_arb_sin_cos(arb_t *s, arb_t *c, const arb_t *x, slong prec) {
    compat_check_ok(arb_sin_cos(&compat_g_actx, s, c, x, (ulong)(prec > 1 ? prec : 2)), "arb_sin_cos");
}
void compat_arb_sin(arb_t *s, const arb_t *x, slong prec) {
    arb_t c; compat_arb_sin_cos(s, &c, x, prec);
}
void compat_arb_cos(arb_t *c, const arb_t *x, slong prec) {
    arb_t s; compat_arb_sin_cos(&s, c, x, prec);
}
int compat_arb_overlaps(const arb_t *x, const arb_t *y) { return (int)arb_overlaps(&compat_g_actx, x, y); }
int compat_arb_equal(const arb_t *x, const arb_t *y) {
    return compat_arf_equal(&x->mid, &y->mid) && mag_cmp(&x->rad, &y->rad) == 0;
}
int compat_arb_contains(const arb_t *x, const arb_t *y) {
    if (!arb_is_finite(x)) return 1;
    if (!arb_is_finite(y)) return 0;
    /* Exact check: |y->mid - x->mid| + y->rad <= x->rad using high precision. */
    u64 bx = arf_is_zero(&x->mid) ? 1 : arf_bi_bitlen(&compat_g_pool, x->mid.mant);
    u64 by = arf_is_zero(&y->mid) ? 1 : arf_bi_bitlen(&compat_g_pool, y->mid.mant);
    ulong prec = (bx > by ? bx : by) + 128;
    if (prec < 256) prec = 256;
    arf_t dm, xr, yr, lhs; mag_t e1, e2;
    compat_check_ok(arf_sub_err(&compat_g_actx, &dm, &e1, &y->mid, &x->mid, prec), "arf_sub_err");
    compat_check_ok(arf_abs(&compat_g_pool, &dm, &dm), "arf_abs");
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &xr, &x->rad), "arf_set_mag");
    compat_check_ok(qqbar_arf_set_mag(&compat_g_pool, &yr, &y->rad), "arf_set_mag");
    if (mag_is_zero(&e1)) {
        compat_check_ok(arf_add_err(&compat_g_actx, &lhs, &e2, &dm, &yr, prec + 64), "arf_add_err");
        if (mag_is_zero(&e2)) return arf_cmp(&compat_g_pool, &lhs, &xr) <= 0;
    }
    /* Fallback to conservative check with e1+e2 */
    mag_t dmag; arf_get_mag(&compat_g_pool, &dmag, &dm);
    mag_add(&dmag, &dmag, &e1);
    mag_add(&dmag, &dmag, &y->rad);
    return mag_cmp(&dmag, &x->rad) <= 0;
}
int compat_arb_contains_fmpq(const arb_t *x, const BigRat *y) {
    if (!arb_is_finite(x)) return 1;
    arb_t q;
    compat_check_ok(arb_set_fmpq(&compat_g_actx, &q, y, 256), "arb_set_fmpq");
    return (int)arb_overlaps(&compat_g_actx, x, &q);
}
void compat_arb_get_rand_fmpq(BigRat *q, compat_rand_s *state, const arb_t *x, slong bits) {
    (void)bits;
    if (!arb_is_finite(x)) { compat_fmpq_randtest(q, state, 10); return; }
    BigRat m, r;
    compat_arf_get_fmpq(&m, &x->mid);
    if (mag_is_zero(&x->rad)) { *q = m; return; }
    compat_mag_get_fmpq(&r, &x->rad);
    slong k = (slong)compat_n_randint(state, 5) - 2; /* -2..2 */
    BigRat frac; compat_fmpq_set_si(&frac, k, 2);
    BigRat off; compat_fmpq_mul(&off, &r, &frac);
    compat_fmpq_add(q, &m, &off);
}
void compat_arb_addmul(arb_t *z, const arb_t *x, const arb_t *y, slong prec) {
    arb_t t; compat_arb_mul(&t, x, y, prec); compat_arb_add(z, z, &t, prec);
}
void compat_arb_randtest(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits);
void compat_arb_randtest_special(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    if (compat_n_randint(state, 16) == 0) { arb_indeterminate(x); return; }
    compat_arb_randtest(x, state, prec, mag_bits);
}
int compat_arb_gt(const arb_t *x, const arb_t *y) { return (int)arb_gt(&compat_g_actx, x, y); }
int compat_arb_lt(const arb_t *x, const arb_t *y) { return (int)arb_lt(&compat_g_actx, x, y); }
int compat_arb_get_unique_fmpz(u64 *z, const arb_t *x) { return (int)arb_get_unique_fmpz(&compat_g_actx, z, x); }
slong compat_arb_rel_accuracy_bits(const arb_t *x) {
    if (!arb_is_finite(x)) return -ARF_PREC_EXACT;
    if (mag_is_zero(&x->rad)) return ARF_PREC_EXACT;
    if (arf_is_zero(&x->mid)) return -ARF_PREC_EXACT;
    mag_t m; arf_get_mag_lower(&compat_g_pool, &m, &x->mid);
    if (mag_is_zero(&m)) return -ARF_PREC_EXACT;
    if (x->rad.exp < 0 && m.exp > ARF_PREC_EXACT + x->rad.exp) return ARF_PREC_EXACT;
    if (x->rad.exp > 0 && m.exp < -ARF_PREC_EXACT + x->rad.exp + 1) return -ARF_PREC_EXACT;
    return (m.exp - x->rad.exp) - 1;
}
void compat_arb_randtest_exact(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    mag_zero(&x->rad);
}
void compat_arb_randtest_precise(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    if (arf_is_zero(&x->mid) || compat_n_randint(state, 4) == 0) {
        mag_zero(&x->rad);
    } else {
        mag_t m; arf_get_mag(&compat_g_pool, &m, &x->mid);
        mag_mul_2exp_si(&x->rad, &m, -(prec > 4 ? prec : 4));
    }
}
void compat_arb_randtest(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_precise(x, state, prec, mag_bits);
    if (compat_n_randint(state, 4) == 0) {
        mag_t r; compat_mag_randtest(&r, state, mag_bits > 8 ? 8 : mag_bits);
        arb_add_error_mag(x, &r);
    }
}
void compat_arb_randtest_wide(arb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arf_randtest(&x->mid, state, prec, mag_bits);
    compat_mag_randtest(&x->rad, state, mag_bits > 8 ? 8 : mag_bits);
}
void compat_arb_print(const arb_t *x) {
    fprintf(stderr, "["); compat_arf_print(&x->mid); fprintf(stderr, " +/- ");
    compat_mag_print(&x->rad); fprintf(stderr, "]");
}
void compat_arb_printd(const arb_t *x, slong d) { (void)d; compat_arb_print(x); }
void compat_arb_printn(const arb_t *x, slong d, ulong flags) { (void)d; (void)flags; compat_arb_print(x); }

/* ---- acb ---- */
void compat_acb_init(acb_t *z) { compat_g_live_objs++; acb_zero(z); }
void compat_acb_clear(acb_t *z) { (void)z; compat_g_live_objs--; compat_maybe_reset(); }
void compat_acb_zero(acb_t *z) { acb_zero(z); }
void compat_acb_one(acb_t *z) { acb_one(z); }
void compat_acb_onei(acb_t *z) { acb_onei(z); }
void compat_acb_indeterminate(acb_t *z) { acb_indeterminate(z); }
int compat_acb_is_finite(const acb_t *z) { return (int)acb_is_finite(z); }
int compat_acb_is_zero(const acb_t *z) { return (int)acb_is_zero(z); }
int compat_acb_is_real(const acb_t *z) { return (int)acb_is_real(z); }
int compat_acb_contains_zero(const acb_t *z) { return (int)acb_contains_zero(&compat_g_pool, z); }
int compat_acb_overlaps(const acb_t *x, const acb_t *y) { return (int)acb_overlaps(&compat_g_actx, x, y); }
int compat_acb_equal(const acb_t *x, const acb_t *y) {
    return compat_arb_equal(&x->real, &y->real) && compat_arb_equal(&x->imag, &y->imag);
}
int compat_acb_contains(const acb_t *x, const acb_t *y) {
    return compat_arb_contains(&x->real, &y->real) && compat_arb_contains(&x->imag, &y->imag);
}
void compat_acb_randtest_special(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_special(&x->real, state, prec, mag_bits);
    compat_arb_randtest_special(&x->imag, state, prec, mag_bits);
}
void compat_acb_set(acb_t *res, const acb_t *z) { acb_set(res, z); }
void compat_acb_set_arb(acb_t *res, const arb_t *x) { acb_set_arb(res, x); }
void compat_acb_set_si(acb_t *res, slong v) { compat_check_ok(acb_set_si(&compat_g_pool, res, v), "acb_set_si"); }
void compat_acb_set_fmpq(acb_t *res, const BigRat *q, slong prec) {
    compat_check_ok(acb_set_fmpq(&compat_g_actx, res, q, (ulong)(prec > 1 ? prec : 2)), "acb_set_fmpq");
}
void compat_acb_set_round(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_set_round(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_set_round");
}
void compat_acb_neg(acb_t *res, const acb_t *z) { compat_check_ok(acb_neg(&compat_g_pool, res, z), "acb_neg"); }
void compat_acb_conj(acb_t *res, const acb_t *z) { compat_check_ok(acb_conj(&compat_g_pool, res, z), "acb_conj"); }
void compat_acb_add(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    compat_check_ok(acb_add(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_add");
}
void compat_acb_sub(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    compat_check_ok(acb_sub(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_sub");
}
void compat_acb_mul(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    compat_check_ok(acb_mul(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_mul");
}
void compat_acb_mul_arb(acb_t *res, const acb_t *x, const arb_t *c, slong prec) {
    compat_check_ok(acb_mul_arb(&compat_g_actx, res, x, c, (ulong)(prec > 1 ? prec : 2)), "acb_mul_arb");
}
void compat_acb_inv(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_inv(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_inv");
}
void compat_acb_div(acb_t *res, const acb_t *x, const acb_t *y, slong prec) {
    compat_check_ok(acb_div(&compat_g_actx, res, x, y, (ulong)(prec > 1 ? prec : 2)), "acb_div");
}
void compat_acb_pow_ui(acb_t *res, const acb_t *z, ulong e, slong prec) {
    compat_check_ok(acb_pow_ui(&compat_g_actx, res, z, e, (ulong)(prec > 1 ? prec : 2)), "acb_pow_ui");
}
void compat_acb_abs(arb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_abs(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_abs");
}
void compat_acb_arg(arb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_arg(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_arg");
}
void compat_acb_sqrt(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_sqrt(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_sqrt");
}
void compat_acb_exp(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_exp(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_exp");
}
void compat_acb_log(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_log(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_log");
}
void compat_acb_sin(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_sin(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_sin");
}
void compat_acb_cos(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_cos(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_cos");
}
void compat_acb_sin_cos(acb_t *s, acb_t *c, const acb_t *z, slong prec) {
    acb_t tz = *z;
    compat_acb_sin(s, &tz, prec);
    compat_acb_cos(c, &tz, prec);
}
void compat_acb_atan(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_atan(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_atan");
}
void compat_acb_atanh(acb_t *res, const acb_t *z, slong prec) {
    compat_check_ok(acb_atanh(&compat_g_actx, res, z, (ulong)(prec > 1 ? prec : 2)), "acb_atanh");
}
void compat_acb_randtest(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest(&x->real, state, prec, mag_bits);
    compat_arb_randtest(&x->imag, state, prec, mag_bits);
}
void compat_acb_randtest_precise(acb_t *x, compat_rand_s *state, slong prec, slong mag_bits) {
    compat_arb_randtest_precise(&x->real, state, prec, mag_bits);
    compat_arb_randtest_precise(&x->imag, state, prec, mag_bits);
}
void compat_acb_print(const acb_t *x) {
    compat_arb_print(&x->real); fprintf(stderr, " + "); compat_arb_print(&x->imag); fprintf(stderr, "*I");
}
void compat_acb_printd(const acb_t *x, slong d) { (void)d; compat_acb_print(x); }
void compat_acb_printn(const acb_t *x, slong d, ulong flags) { (void)d; (void)flags; compat_acb_print(x); }
