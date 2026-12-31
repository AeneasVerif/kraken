/*
 * bao_ed25519.c — Freestanding RFC 8032 Ed25519 & SHA-512 for Baochip-1x Secure Boot
 *
 * Compact, UBSan-clean, zero-libc Curve25519 twisted Edwards arithmetic + FIPS 180-4 SHA-512.
 * Enforces canonical S < L and canonical y < p per RFC 8032 Section 5.1.7.
 */

#include "bao_ed25519.h"
#include "bao_verified_kernels.h"

/* =========================================================================
 * 1. FIPS 180-4 SHA-512
 * ========================================================================= */

static const uint64_t k_sha512_k[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

static inline uint64_t rotr64(uint64_t x, uint32_t n) {
    return (x >> n) | (x << (64u - n));
}

static uint64_t load_be64(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  | ((uint64_t)p[7]);
}

static void store_be64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56);
    p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40);
    p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24);
    p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);
    p[7] = (uint8_t)(v);
}

static void sha512_compress(bao_sha512_ctx_t *ctx, const uint8_t block[128]) {
    uint64_t w[80];
    for (uint32_t i = 0u; i < 16u; ++i) {
        w[i] = load_be64(&block[i * 8u]);
    }
    for (uint32_t i = 16u; i < 80u; ++i) {
        uint64_t s0 = rotr64(w[i - 15u], 1u) ^ rotr64(w[i - 15u], 8u) ^ (w[i - 15u] >> 7);
        uint64_t s1 = rotr64(w[i - 2u], 19u) ^ rotr64(w[i - 2u], 61u) ^ (w[i - 2u] >> 6);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }

    uint64_t a = ctx->state[0];
    uint64_t b = ctx->state[1];
    uint64_t c = ctx->state[2];
    uint64_t d = ctx->state[3];
    uint64_t e = ctx->state[4];
    uint64_t f = ctx->state[5];
    uint64_t g = ctx->state[6];
    uint64_t h = ctx->state[7];

    for (uint32_t i = 0u; i < 80u; ++i) {
        uint64_t S1  = rotr64(e, 14u) ^ rotr64(e, 18u) ^ rotr64(e, 41u);
        uint64_t ch  = (e & f) ^ ((~e) & g);
        uint64_t t1  = h + S1 + ch + k_sha512_k[i] + w[i];
        uint64_t S0  = rotr64(a, 28u) ^ rotr64(a, 34u) ^ rotr64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2  = S0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }

    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

__attribute__((noinline))
void bao_sha512_init(bao_sha512_ctx_t *ctx) {
    ctx->state[0]  = 0x6a09e667f3bcc908ULL;
    ctx->state[1]  = 0xbb67ae8584caa73bULL;
    ctx->state[2]  = 0x3c6ef372fe94f82bULL;
    ctx->state[3]  = 0xa54ff53a5f1d36f1ULL;
    ctx->state[4]  = 0x510e527fade682d1ULL;
    ctx->state[5]  = 0x9b05688c2b3e6c1fULL;
    ctx->state[6]  = 0x1f83d9abfb41bd6bULL;
    ctx->state[7]  = 0x5be0cd19137e2179ULL;
    ctx->bitlen_lo = 0ULL;
    ctx->bitlen_hi = 0ULL;
    ctx->buf_len   = 0u;
}

void bao_sha512_update(bao_sha512_ctx_t *ctx, const uint8_t *data, size_t len) {
    if (!data || len == 0u) {
        return;
    }
    uint64_t bits = (uint64_t)len << 3;
    uint64_t next_lo = ctx->bitlen_lo + bits;
    if (next_lo < ctx->bitlen_lo) {
        ctx->bitlen_hi++;
    }
    ctx->bitlen_lo = next_lo;
    ctx->bitlen_hi += (uint64_t)len >> 61;

    size_t off = 0u;
    if (ctx->buf_len > 0u) {
        while (off < len && ctx->buf_len < 128u) {
            ctx->buf[ctx->buf_len++] = data[off++];
        }
        if (ctx->buf_len == 128u) {
            sha512_compress(ctx, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (off + 128u <= len) {
        sha512_compress(ctx, &data[off]);
        off += 128u;
    }
    while (off < len) {
        ctx->buf[ctx->buf_len++] = data[off++];
    }
}

void bao_sha512_final(bao_sha512_ctx_t *ctx, uint8_t out[BAO_SHA512_DIGEST_LEN]) {
    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 112u) {
        while (ctx->buf_len < 128u) {
            ctx->buf[ctx->buf_len++] = 0u;
        }
        sha512_compress(ctx, ctx->buf);
        ctx->buf_len = 0u;
    }
    while (ctx->buf_len < 112u) {
        ctx->buf[ctx->buf_len++] = 0u;
    }
    store_be64(&ctx->buf[112], ctx->bitlen_hi);
    store_be64(&ctx->buf[120], ctx->bitlen_lo);
    sha512_compress(ctx, ctx->buf);

    for (uint32_t i = 0u; i < 8u; ++i) {
        store_be64(&out[i * 8u], ctx->state[i]);
    }
}

void bao_sha512(const uint8_t *data, size_t len, uint8_t out[BAO_SHA512_DIGEST_LEN]) {
    bao_sha512_ctx_t ctx;
    bao_sha512_init(&ctx);
    bao_sha512_update(&ctx, data, len);
    bao_sha512_final(&ctx, out);
}

static uint32_t load_le32_ct(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

bool bao_ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
    if (!a || !b) {
        return false;
    }
    /* M8 Kernel 5 (`ctEq4WordsKernel`): 2x silicon-verified 128-bit constant-time comparisons */
    uint32_t lo_eq = bao_verified_ct_eq4_words(
        load_le32_ct(&a[0]),  load_le32_ct(&a[4]),  load_le32_ct(&a[8]),  load_le32_ct(&a[12]),
        load_le32_ct(&b[0]),  load_le32_ct(&b[4]),  load_le32_ct(&b[8]),  load_le32_ct(&b[12]));
    uint32_t hi_eq = bao_verified_ct_eq4_words(
        load_le32_ct(&a[16]), load_le32_ct(&a[20]), load_le32_ct(&a[24]), load_le32_ct(&a[28]),
        load_le32_ct(&b[16]), load_le32_ct(&b[20]), load_le32_ct(&b[24]), load_le32_ct(&b[28]));
    return ((lo_eq & hi_eq) == 1u);
}

bool bao_ct_memeq(const uint8_t *a, const uint8_t *b, size_t len) {
    if (!a || !b) {
        return (len == 0u);
    }
    if (len == 32u) {
        return bao_ct_eq32(a, b);
    }
    uint8_t diff = 0u;
    for (size_t i = 0u; i < len; ++i) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

bool bao_ct_is_zero(const uint8_t *buf, size_t len) {
    if (!buf) {
        return (len == 0u);
    }
    uint8_t acc = 0u;
    for (size_t i = 0u; i < len; ++i) {
        acc |= buf[i];
    }
    return acc == 0u;
}

/* =========================================================================
 * 2. Field Arithmetic GF(2^255 - 19) — Radix 2^16 (16 x int64_t limbs, 0 UB)
 * ========================================================================= */

typedef int64_t fe[16];

static const fe k_fe_0 = { 0 };
static const fe k_fe_1 = { 1 };
static const fe k_fe_d = {
    0x78a3, 0x1359, 0x4dca, 0x75eb, 0xd8ab, 0x4141, 0x0a4d, 0x0070,
    0xe898, 0x7779, 0x4079, 0x8cc7, 0xfe73, 0x2b6f, 0x6cee, 0x5203
};
static const fe k_fe_d2 = {
    0xf159, 0x26b2, 0x9b94, 0xebd6, 0xb156, 0x8283, 0x149a, 0x00e0,
    0xd130, 0xeef3, 0x80f2, 0x198e, 0xfce7, 0x56df, 0xd9dc, 0x2406
};
static const fe k_fe_bx = {
    0xd51a, 0x8f25, 0x2d60, 0xc956, 0xa7b2, 0x9525, 0xc760, 0x692c,
    0xdc5c, 0xfdd6, 0xe231, 0xc0a4, 0x53fe, 0xcd6e, 0x36d3, 0x2169
};
static const fe k_fe_by = {
    0x6658, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666,
    0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666, 0x6666
};
static const fe k_fe_sqrtm1 = {
    0xa0b0, 0x4a0e, 0x1b27, 0xc4ee, 0xe478, 0xad2f, 0x1806, 0x2f43,
    0xd7a7, 0x3dfb, 0x0099, 0x2b4d, 0xdf0b, 0x4fc1, 0x2480, 0x2b83
};

static inline int64_t div_floor_2p16(int64_t x) {
    if (x >= 0) {
        return (int64_t)((uint64_t)x >> 16);
    }
    return -((int64_t)((uint64_t)(-(x + 1)) >> 16) + 1);
}

static inline int64_t div_floor_2p8(int64_t x) {
    if (x >= 0) {
        return (int64_t)((uint64_t)x >> 8);
    }
    return -((int64_t)((uint64_t)(-(x + 1)) >> 8) + 1);
}

static void fe_copy(fe o, const fe a) {
    for (int i = 0; i < 16; ++i) {
        o[i] = a[i];
    }
}

static void fe_add(fe o, const fe a, const fe b) {
    for (int i = 0; i < 16; ++i) {
        o[i] = a[i] + b[i];
    }
}

static void fe_sub(fe o, const fe a, const fe b) {
    for (int i = 0; i < 16; ++i) {
        o[i] = a[i] - b[i];
    }
}

static void fe_carry(fe o) {
    for (int i = 0; i < 16; ++i) {
        int64_t c = div_floor_2p16(o[i]);
        o[i] -= c * 65536;
        if (i < 15) {
            o[i + 1] += c;
        } else {
            o[0] += 38 * c;
        }
    }
}

static void fe_cswap(fe p, fe q, uint8_t b) {
    int64_t mask = -(int64_t)(b & 1u);
    for (int i = 0; i < 16; ++i) {
        int64_t t = (int64_t)((uint64_t)(p[i] ^ q[i]) & (uint64_t)mask);
        p[i] ^= t;
        q[i] ^= t;
    }
}

static void fe_mul(fe o, const fe a, const fe b) {
    int64_t t[31];
    for (int i = 0; i < 31; ++i) {
        t[i] = 0;
    }
    for (int i = 0; i < 16; ++i) {
        for (int j = 0; j < 16; ++j) {
            t[i + j] += a[i] * b[j];
        }
    }
    for (int i = 0; i < 15; ++i) {
        t[i] += 38 * t[i + 16];
    }
    for (int i = 0; i < 16; ++i) {
        o[i] = t[i];
    }
    fe_carry(o);
    fe_carry(o);
}

static void fe_sq(fe o, const fe a) {
    fe_mul(o, a, a);
}

static void fe_inv(fe o, const fe i) {
    fe c;
    fe_copy(c, i);
    for (int a = 253; a >= 0; --a) {
        fe_sq(c, c);
        if (a != 2 && a != 4) {
            fe_mul(c, c, i);
        }
    }
    fe_copy(o, c);
}

static void fe_pow2523(fe o, const fe i) {
    fe c;
    fe_copy(c, i);
    for (int a = 250; a >= 0; --a) {
        fe_sq(c, c);
        if (a != 1) {
            fe_mul(c, c, i);
        }
    }
    fe_copy(o, c);
}

static void fe_pack(uint8_t o[32], const fe n) {
    fe t, m;
    fe_copy(t, n);
    fe_carry(t);
    fe_carry(t);
    fe_carry(t);

    for (int j = 0; j < 2; ++j) {
        m[0] = t[0] - 0xFFED;
        for (int i = 1; i < 15; ++i) {
            int64_t borrow = (m[i - 1] < 0) ? 1 : 0;
            m[i] = t[i] - 0xFFFF - borrow;
            m[i - 1] = (int64_t)((uint64_t)m[i - 1] & 0xFFFFu);
        }
        int64_t borrow14 = (m[14] < 0) ? 1 : 0;
        m[15] = t[15] - 0x7FFF - borrow14;
        m[14] = (int64_t)((uint64_t)m[14] & 0xFFFFu);
        uint8_t neg = (m[15] < 0) ? 1u : 0u;
        m[15] = (int64_t)((uint64_t)m[15] & 0xFFFFu);
        fe_cswap(t, m, (uint8_t)(1u - neg));
    }

    for (int i = 0; i < 16; ++i) {
        o[2 * i]      = (uint8_t)((uint64_t)t[i] & 0xFFu);
        o[2 * i + 1]  = (uint8_t)(((uint64_t)t[i] >> 8) & 0xFFu);
    }
}

/* Unpack y coordinate from 32-byte point encoding; returns false if y >= p (non-canonical) */
static bool fe_unpack_canonical(fe o, const uint8_t n[32]) {
    for (int i = 0; i < 16; ++i) {
        o[i] = (int64_t)n[2 * i] + ((int64_t)n[2 * i + 1] * 256);
    }
    o[15] &= 0x7FFF;

    /* Check y < 2^255 - 19 strictly */
    if (o[15] == 0x7FFF) {
        bool all_ff = true;
        for (int i = 1; i < 15; ++i) {
            if (o[i] != 0xFFFF) {
                all_ff = false;
                break;
            }
        }
        if (all_ff && o[0] >= 0xFFED) {
            return false;
        }
    }
    return true;
}

static bool fe_is_zero(const fe a) {
    uint8_t d[32];
    uint8_t z[32];
    for (int i = 0; i < 32; ++i) {
        z[i] = 0u;
    }
    fe_pack(d, a);
    return bao_ct_memeq(d, z, 32u);
}

static uint8_t fe_parity(const fe a) {
    uint8_t d[32];
    fe_pack(d, a);
    return (uint8_t)(d[0] & 1u);
}

/* =========================================================================
 * 3. Twisted Edwards Group Operations (Extended Coordinates X, Y, Z, T)
 * ========================================================================= */

typedef struct {
    fe x;
    fe y;
    fe z;
    fe t;
} ge_ext_t;

static void ge_identity(ge_ext_t *p) {
    fe_copy(p->x, k_fe_0);
    fe_copy(p->y, k_fe_1);
    fe_copy(p->z, k_fe_1);
    fe_copy(p->t, k_fe_0);
}

static void ge_basepoint(ge_ext_t *p) {
    fe_copy(p->x, k_fe_bx);
    fe_copy(p->y, k_fe_by);
    fe_copy(p->z, k_fe_1);
    fe_mul(p->t, k_fe_bx, k_fe_by);
}

static void ge_cswap(ge_ext_t *p, ge_ext_t *q, uint8_t b) {
    fe_cswap(p->x, q->x, b);
    fe_cswap(p->y, q->y, b);
    fe_cswap(p->z, q->z, b);
    fe_cswap(p->t, q->t, b);
}

/* Unified complete addition on twisted Edwards curve a = -1: p = p + q */
static void ge_add(ge_ext_t *p, const ge_ext_t *q) {
    fe a, b, c, d, t, e, f, g, h;
    fe_sub(a, p->y, p->x);
    fe_sub(t, q->y, q->x);
    fe_mul(a, a, t);

    fe_add(b, p->x, p->y);
    fe_add(t, q->x, q->y);
    fe_mul(b, b, t);

    fe_mul(c, p->t, q->t);
    fe_mul(c, c, k_fe_d2);

    fe_mul(d, p->z, q->z);
    fe_add(d, d, d);

    fe_sub(e, b, a);
    fe_sub(f, d, c);
    fe_add(g, d, c);
    fe_add(h, b, a);

    fe_mul(p->x, e, f);
    fe_mul(p->y, h, g);
    fe_mul(p->z, g, f);
    fe_mul(p->t, e, h);
}

static void ge_scalarmult(ge_ext_t *out, const ge_ext_t *base, const uint8_t s[32]) {
    ge_ext_t q = *base;
    ge_identity(out);
    for (int i = 255; i >= 0; --i) {
        uint8_t bit = (uint8_t)((s[i >> 3] >> (i & 7)) & 1u);
        ge_cswap(out, &q, bit);
        ge_add(&q, out);
        ge_add(out, out);
        ge_cswap(out, &q, bit);
    }
}

static void ge_scalarmult_base(ge_ext_t *out, const uint8_t s[32]) {
    ge_ext_t b;
    ge_basepoint(&b);
    ge_scalarmult(out, &b, s);
}

static void ge_pack(uint8_t r[32], const ge_ext_t *p) {
    fe tx, ty, zi;
    fe_inv(zi, p->z);
    fe_mul(tx, p->x, zi);
    fe_mul(ty, p->y, zi);
    fe_pack(r, ty);
    r[31] ^= (uint8_t)(fe_parity(tx) << 7);
}

/* Decompress 32-byte point into extended coords (negating x if negate_x==true) */
static bool ge_unpack(ge_ext_t *r, const uint8_t p[32], bool negate_x) {
    fe t, chk, num, den, den2, den4, den6;
    if (!fe_unpack_canonical(r->y, p)) {
        return false;
    }
    fe_copy(r->z, k_fe_1);
    fe_sq(num, r->y);
    fe_mul(den, num, k_fe_d);
    fe_sub(num, num, r->z); /* u = y^2 - 1 */
    fe_add(den, r->z, den); /* v = d*y^2 + 1 */

    fe_sq(den2, den);
    fe_sq(den4, den2);
    fe_mul(den6, den4, den2);
    fe_mul(t, den6, num);
    fe_mul(t, t, den); /* u * v^7 */

    fe_pow2523(t, t);
    fe_mul(t, t, num);
    fe_mul(t, t, den2);
    fe_mul(t, t, den); /* x = u * v^3 * (u * v^7)^((p-5)/8) */

    fe_sq(chk, t);
    fe_mul(chk, chk, den);
    fe_sub(chk, chk, num);
    if (!fe_is_zero(chk)) {
        fe_mul(t, t, k_fe_sqrtm1);
        fe_sq(chk, t);
        fe_mul(chk, chk, den);
        fe_sub(chk, chk, num);
        if (!fe_is_zero(chk)) {
            return false;
        }
    }

    uint8_t sign_bit = (uint8_t)((p[31] >> 7) & 1u);
    if (fe_is_zero(t) && sign_bit != 0u) {
        return false; /* RFC 8032 Section 5.1.3: x == 0 with sign bit == 1 is invalid */
    }
    if (fe_parity(t) != sign_bit) {
        fe_sub(t, k_fe_0, t);
    }
    if (negate_x) {
        fe_sub(r->x, k_fe_0, t);
    } else {
        fe_copy(r->x, t);
    }
    fe_mul(r->t, r->x, r->y);
    return true;
}

/* =========================================================================
 * 4. Scalar Arithmetic Modulo Group Order L
 * ========================================================================= */

static const uint8_t k_L[32] = {
    0xedu, 0xd3u, 0xf5u, 0x5cu, 0x1au, 0x63u, 0x12u, 0x58u,
    0xd6u, 0x9cu, 0xf7u, 0xa2u, 0xdeu, 0xf9u, 0xdeu, 0x14u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x10u
};

/* Returns true strictly iff little-endian 256-bit s < L (RFC 8032 anti-malleability) */
static bool sc_is_canonical(const uint8_t s[32]) {
    for (int i = 31; i >= 0; --i) {
        if (s[i] < k_L[i]) {
            return true;
        }
        if (s[i] > k_L[i]) {
            return false;
        }
    }
    return false; /* s == L is NOT canonical */
}

static inline int64_t div_floor_2p4(int64_t x) {
    if (x >= 0) {
        return (int64_t)((uint64_t)x >> 4);
    }
    return -((int64_t)((uint64_t)(-(x + 1)) >> 4) + 1);
}

static void sc_modL(uint8_t r[32], int64_t x[64]) {
    for (int i = 63; i >= 32; --i) {
        int64_t carry = 0;
        for (int j = i - 32; j < i - 12; ++j) {
            x[j] += carry - 16 * x[i] * (int64_t)k_L[j - (i - 32)];
            carry = div_floor_2p8(x[j] + 128);
            x[j] -= carry * 256;
        }
        x[i - 12] += carry;
        x[i] = 0;
    }

    /* Propagate carries into x[31] so x[0..30] in [0, 255] */
    for (int j = 0; j < 31; ++j) {
        int64_t c = div_floor_2p8(x[j]);
        x[j] -= c * 256;
        x[j + 1] += c;
    }

    /* Reduce x[31] modulo 16 (since L = 16 * 2^248 + L_lo) */
    int64_t q = div_floor_2p4(x[31]);
    for (int j = 0; j < 32; ++j) {
        x[j] -= q * (int64_t)k_L[j];
    }

    /* Normalize x[0..30] into [0, 255] again */
    for (int j = 0; j < 31; ++j) {
        int64_t c = div_floor_2p8(x[j]);
        x[j] -= c * 256;
        x[j + 1] += c;
    }

    /* At most one +L (if negative) or -L (if >= L) brings x into [0, L-1] */
    if (x[31] < 0) {
        for (int j = 0; j < 32; ++j) {
            x[j] += (int64_t)k_L[j];
        }
        for (int j = 0; j < 31; ++j) {
            int64_t c = div_floor_2p8(x[j]);
            x[j] -= c * 256;
            x[j + 1] += c;
        }
    }

    for (int i = 0; i < 32; ++i) {
        r[i] = (uint8_t)((uint64_t)x[i] & 0xFFu);
    }

    if (!sc_is_canonical(r)) {
        int64_t borrow = 0;
        for (int j = 0; j < 32; ++j) {
            int64_t d = (int64_t)r[j] - (int64_t)k_L[j] - borrow;
            if (d < 0) {
                d += 256;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r[j] = (uint8_t)d;
        }
    }
}

static void sc_reduce64(uint8_t out[32], const uint8_t in[64]) {
    int64_t x[64];
    for (int i = 0; i < 64; ++i) {
        x[i] = (int64_t)in[i];
    }
    sc_modL(out, x);
}

/* =========================================================================
 * 5. Public RFC 8032 Ed25519 Verify, Small-Order Guard, Keygen & Sign APIs
 * ========================================================================= */

/* Canonical 32-byte encoding of Ed25519 neutral/identity point (0, 1) */
static const uint8_t k_ed25519_identity_bytes[32] = {
    0x01u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u
};

static bool ge_ext_is_small_order(const ge_ext_t *pt) {
    /* Multiply by cofactor 8 (3 doublings): [8]P == (0, 1) iff P is in the 8-torsion subgroup */
    ge_ext_t p8 = *pt;
    ge_add(&p8, &p8);
    ge_add(&p8, &p8);
    ge_add(&p8, &p8);
    uint8_t enc8[32];
    ge_pack(enc8, &p8);
    return bao_ct_eq32(enc8, k_ed25519_identity_bytes);
}

bool bao_ed25519_is_small_order_point(const uint8_t pt_bytes[BAO_ED25519_PUBKEY_LEN]) {
    if (!pt_bytes) {
        return true;
    }
    if (bao_ct_eq32(pt_bytes, k_ed25519_identity_bytes)) {
        return true;
    }
    ge_ext_t pt;
    if (!ge_unpack(&pt, pt_bytes, false)) {
        return true;
    }
    return ge_ext_is_small_order(&pt);
}

bool bao_ed25519_verify_parts3(const uint8_t sig[BAO_ED25519_SIG_LEN],
                               const uint8_t *part1, size_t len1,
                               const uint8_t *part2, size_t len2,
                               const uint8_t *part3, size_t len3,
                               const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    if (!sig || !pubkey) {
        return false;
    }
    if ((len1 > 0u && !part1) || (len2 > 0u && !part2) || (len3 > 0u && !part3)) {
        return false;
    }

    const uint8_t *r_bytes = &sig[0];
    const uint8_t *s_bytes = &sig[32];

    /* NEW-12: Reject Ed25519 small-order identity point ({0x01, 0x00...}) on pubkey or R! */
    if (bao_ct_eq32(pubkey, k_ed25519_identity_bytes) ||
        bao_ct_eq32(r_bytes, k_ed25519_identity_bytes)) {
        return false;
    }

    /* Mandatory RFC 8032 Section 5.1.7 canonical scalar check: 0 <= S < L */
    if (!sc_is_canonical(s_bytes)) {
        return false;
    }

    /* Decompress public key A (negated so we compute [S]B + [h](-A) == R) & reject 8-torsion A */
    ge_ext_t neg_a;
    if (!ge_unpack(&neg_a, pubkey, true) || ge_ext_is_small_order(&neg_a)) {
        return false;
    }

    /* Confirm R itself is a valid canonical non-small-order point encoding on the curve */
    ge_ext_t r_chk;
    if (!ge_unpack(&r_chk, r_bytes, false) || ge_ext_is_small_order(&r_chk)) {
        return false;
    }

    /* h = SHA-512(R || A || M) mod L */
    bao_sha512_ctx_t sha;
    uint8_t h_full[64];
    uint8_t h_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, r_bytes, 32u);
    bao_sha512_update(&sha, pubkey, 32u);
    if (len1 > 0u) {
        bao_sha512_update(&sha, part1, len1);
    }
    if (len2 > 0u) {
        bao_sha512_update(&sha, part2, len2);
    }
    if (len3 > 0u) {
        bao_sha512_update(&sha, part3, len3);
    }
    bao_sha512_final(&sha, h_full);
    sc_reduce64(h_red, h_full);

    /* Compute R' = [S]B + [h](-A) and compare packed encoding against sig[0..31] via M8 Kernel 5 */
    ge_ext_t p_sb, p_ha;
    ge_scalarmult_base(&p_sb, s_bytes);
    ge_scalarmult(&p_ha, &neg_a, h_red);
    ge_add(&p_sb, &p_ha);

    uint8_t r_calc[32];
    ge_pack(r_calc, &p_sb);
    return bao_ct_eq32(r_calc, r_bytes);
}

bool bao_ed25519_verify_parts(const uint8_t sig[BAO_ED25519_SIG_LEN],
                              const uint8_t *part1, size_t len1,
                              const uint8_t *part2, size_t len2,
                              const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    return bao_ed25519_verify_parts3(sig, part1, len1, part2, len2, NULL, 0u, pubkey);
}

/* RFC 8032 §5.1 dom2(1, "") prefix for Ed25519ph with empty context (34 bytes exact) */
static const uint8_t k_ed25519ph_dom2_empty[34] = {
    'S','i','g','E','d','2','5','5','1','9',' ','n','o',' ',
    'E','d','2','5','5','1','9',' ','c','o','l','l','i','s','i','o','n','s',
    0x01u, 0x00u
};

bool bao_ed25519_verify_prehashed(const uint8_t sig[BAO_ED25519_SIG_LEN],
                                  const uint8_t sha512_digest[BAO_SHA512_DIGEST_LEN],
                                  const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    if (!sig || !sha512_digest || !pubkey) {
        return false;
    }

    const uint8_t *r_bytes = &sig[0];
    const uint8_t *s_bytes = &sig[32];

    /* Reject Ed25519 small-order identity point ({0x01, 0x00...}) on pubkey or R */
    if (bao_ct_eq32(pubkey, k_ed25519_identity_bytes) ||
        bao_ct_eq32(r_bytes, k_ed25519_identity_bytes)) {
        return false;
    }

    /* Mandatory RFC 8032 §5.1.7 canonical scalar check: 0 <= S < L */
    if (!sc_is_canonical(s_bytes)) {
        return false;
    }

    /* Decompress public key A (negated so we compute [S]B + [h](-A) == R) & reject 8-torsion A */
    ge_ext_t neg_a;
    if (!ge_unpack(&neg_a, pubkey, true) || ge_ext_is_small_order(&neg_a)) {
        return false;
    }

    /* Confirm R itself is a valid canonical non-small-order point encoding on the curve */
    ge_ext_t r_chk;
    if (!ge_unpack(&r_chk, r_bytes, false) || ge_ext_is_small_order(&r_chk)) {
        return false;
    }

    /* RFC 8032 §5.1 Ed25519ph: h = SHA-512(dom2(1, "") || R || A || PH(M)) mod L */
    bao_sha512_ctx_t sha;
    uint8_t h_full[64];
    uint8_t h_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, k_ed25519ph_dom2_empty, sizeof(k_ed25519ph_dom2_empty));
    bao_sha512_update(&sha, r_bytes, 32u);
    bao_sha512_update(&sha, pubkey, 32u);
    bao_sha512_update(&sha, sha512_digest, BAO_SHA512_DIGEST_LEN);
    bao_sha512_final(&sha, h_full);
    sc_reduce64(h_red, h_full);

    ge_ext_t p_sb, p_ha;
    ge_scalarmult_base(&p_sb, s_bytes);
    ge_scalarmult(&p_ha, &neg_a, h_red);
    ge_add(&p_sb, &p_ha);

    uint8_t r_calc[32];
    ge_pack(r_calc, &p_sb);
    return bao_ct_eq32(r_calc, r_bytes);
}

bool bao_ed25519_verify(const uint8_t sig[BAO_ED25519_SIG_LEN],
                        const uint8_t *msg, size_t msg_len,
                        const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    return bao_ed25519_verify_parts3(sig, msg, msg_len, NULL, 0u, NULL, 0u, pubkey);
}

#if defined(BAO_HOST_MOCK)
void bao_ed25519_derive_pubkey(uint8_t pubkey[BAO_ED25519_PUBKEY_LEN],
                               const uint8_t seed[BAO_ED25519_SEED_LEN]) {
    uint8_t az[64];
    bao_sha512(seed, 32u, az);
    az[0]  &= 248u;
    az[31] &= 127u;
    az[31] |= 64u;

    ge_ext_t a;
    ge_scalarmult_base(&a, az);
    ge_pack(pubkey, &a);
}

void bao_ed25519ph_sign(uint8_t sig[BAO_ED25519_SIG_LEN],
                        const uint8_t *msg, size_t msg_len,
                        const uint8_t seed[BAO_ED25519_SEED_LEN],
                        const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    uint8_t az[64];
    uint8_t ph[BAO_SHA512_DIGEST_LEN];
    bao_sha512(seed, 32u, az);
    az[0]  &= 248u;
    az[31] &= 127u;
    az[31] |= 64u;
    bao_sha512(msg, msg_len, ph);

    /* r = SHA-512(dom2(1, "") || az[32..63] || PH(M)) mod L */
    bao_sha512_ctx_t sha;
    uint8_t r_full[64];
    uint8_t r_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, k_ed25519ph_dom2_empty, sizeof(k_ed25519ph_dom2_empty));
    bao_sha512_update(&sha, &az[32], 32u);
    bao_sha512_update(&sha, ph, sizeof(ph));
    bao_sha512_final(&sha, r_full);
    sc_reduce64(r_red, r_full);

    ge_ext_t r_pt;
    ge_scalarmult_base(&r_pt, r_red);
    ge_pack(&sig[0], &r_pt);

    /* k = SHA-512(dom2(1, "") || R || A || PH(M)) mod L */
    uint8_t k_full[64];
    uint8_t k_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, k_ed25519ph_dom2_empty, sizeof(k_ed25519ph_dom2_empty));
    bao_sha512_update(&sha, &sig[0], 32u);
    bao_sha512_update(&sha, pubkey, 32u);
    bao_sha512_update(&sha, ph, sizeof(ph));
    bao_sha512_final(&sha, k_full);
    sc_reduce64(k_red, k_full);

    int64_t x[64];
    for (int i = 0; i < 64; ++i) {
        x[i] = 0;
    }
    for (int i = 0; i < 32; ++i) {
        x[i] = (int64_t)r_red[i];
    }
    for (int i = 0; i < 32; ++i) {
        for (int j = 0; j < 32; ++j) {
            x[i + j] += (int64_t)k_red[i] * (int64_t)az[j];
        }
    }
    sc_modL(&sig[32], x);
}

void bao_ed25519_sign_parts3(uint8_t sig[BAO_ED25519_SIG_LEN],
                             const uint8_t *part1, size_t len1,
                             const uint8_t *part2, size_t len2,
                             const uint8_t *part3, size_t len3,
                             const uint8_t seed[BAO_ED25519_SEED_LEN],
                             const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    uint8_t az[64];
    bao_sha512(seed, 32u, az);
    az[0]  &= 248u;
    az[31] &= 127u;
    az[31] |= 64u;

    /* r = SHA-512(az[32..63] || M) mod L */
    bao_sha512_ctx_t sha;
    uint8_t r_full[64];
    uint8_t r_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, &az[32], 32u);
    if (len1 > 0u) {
        bao_sha512_update(&sha, part1, len1);
    }
    if (len2 > 0u) {
        bao_sha512_update(&sha, part2, len2);
    }
    if (len3 > 0u) {
        bao_sha512_update(&sha, part3, len3);
    }
    bao_sha512_final(&sha, r_full);
    sc_reduce64(r_red, r_full);

    /* R = [r]B */
    ge_ext_t r_pt;
    ge_scalarmult_base(&r_pt, r_red);
    ge_pack(&sig[0], &r_pt);

    /* k = SHA-512(R || A || M) mod L */
    uint8_t k_full[64];
    uint8_t k_red[32];
    bao_sha512_init(&sha);
    bao_sha512_update(&sha, &sig[0], 32u);
    bao_sha512_update(&sha, pubkey, 32u);
    if (len1 > 0u) {
        bao_sha512_update(&sha, part1, len1);
    }
    if (len2 > 0u) {
        bao_sha512_update(&sha, part2, len2);
    }
    if (len3 > 0u) {
        bao_sha512_update(&sha, part3, len3);
    }
    bao_sha512_final(&sha, k_full);
    sc_reduce64(k_red, k_full);

    /* S = (r + k * a) mod L */
    int64_t x[64];
    for (int i = 0; i < 64; ++i) {
        x[i] = 0;
    }
    for (int i = 0; i < 32; ++i) {
        x[i] = (int64_t)r_red[i];
    }
    for (int i = 0; i < 32; ++i) {
        for (int j = 0; j < 32; ++j) {
            x[i + j] += (int64_t)k_red[i] * (int64_t)az[j];
        }
    }
    sc_modL(&sig[32], x);
}

void bao_ed25519_sign_parts(uint8_t sig[BAO_ED25519_SIG_LEN],
                            const uint8_t *part1, size_t len1,
                            const uint8_t *part2, size_t len2,
                            const uint8_t seed[BAO_ED25519_SEED_LEN],
                            const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    bao_ed25519_sign_parts3(sig, part1, len1, part2, len2, NULL, 0u, seed, pubkey);
}

void bao_ed25519_sign(uint8_t sig[BAO_ED25519_SIG_LEN],
                      const uint8_t *msg, size_t msg_len,
                      const uint8_t seed[BAO_ED25519_SEED_LEN],
                      const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]) {
    bao_ed25519_sign_parts3(sig, msg, msg_len, NULL, 0u, NULL, 0u, seed, pubkey);
}
#endif /* BAO_HOST_MOCK */
