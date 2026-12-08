#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>

#ifdef HAVE_OPENSSL_LIBCRYPTO
#include <openssl/bn.h>
#endif

#include "measure.h"

typedef unsigned __int128 u128;

#define STR_HELPER(x) #x
#define STR(x) STR_HELPER(x)

enum {
    FAM_CURVE25519_FE51 = 0,
    FAM_CURVE25519_FE64 = 1,
    FAM_P256_MONT = 2,
    FAM_POLY1305_FE44 = 3,
    FAM_SECP256K1_FE52 = 4,
};

enum {
    OP_MUL = 0,
    OP_SQR = 1,
    OP_ADD = 2,
    OP_SUB = 3,
    OP_OPP = 4,
    OP_CARRY = 5,
};

enum {
    PARITY_EXACT = 0, /* limb-for-limb vs fiat-c ref AND canonical value mod p */
    PARITY_CANON = 1, /* canonical value mod p only (when carry schedule differs) */
};

/* =========================================================================
 * Deterministic PRNG (SplitMix64 + xoshiro256**)
 * ========================================================================= */

typedef struct {
    uint64_t s[4];
} prng_t;

static inline uint64_t splitmix64_step(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static void prng_seed(prng_t *p, uint64_t seed) {
    uint64_t st = seed;
    for (int i = 0; i < 4; i++) p->s[i] = splitmix64_step(&st);
}

static inline uint64_t prng_u64(prng_t *p) {
    const uint64_t res = rotl64(p->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = p->s[1] << 17;
    p->s[2] ^= p->s[0];
    p->s[3] ^= p->s[1];
    p->s[1] ^= p->s[2];
    p->s[0] ^= p->s[3];
    p->s[2] ^= t;
    p->s[3] = rotl64(p->s[3], 45);
    return res;
}

/* =========================================================================
 * 256-bit Helpers & Field Primes
 * ========================================================================= */

static const uint64_t P25519_64[4] = {
    0xffffffffffffffedULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0x7fffffffffffffffULL
};

static const uint64_t P256_64[4] = {
    0xffffffffffffffffULL, 0x00000000ffffffffULL, 0x0000000000000000ULL, 0xffffffff00000001ULL
};

static const uint64_t P256_R[4] = {
    0x0000000000000001ULL, 0xffffffff00000000ULL, 0xffffffffffffffffULL, 0x00000000fffffffeULL
};

static const uint64_t P256_R2[4] = {
    0x0000000000000003ULL, 0xfffffffbffffffffULL, 0xfffffffffffffffeULL, 0x00000004fffffffdULL
};

static const uint64_t PPOLY_64[4] = {
    0xfffffffffffffffbULL, 0xffffffffffffffffULL, 0x0000000000000003ULL, 0x0000000000000000ULL
};

static const uint64_t PSECP_64[4] = {
    0xfffffffefffffc2fULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL
};

static int u256_cmp(const uint64_t a[4], const uint64_t b[4]) {
    for (int i = 3; i >= 0; i--) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static uint64_t u256_add(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
        u128 w = (u128)a[i] + b[i] + c;
        out[i] = (uint64_t)w;
        c = w >> 64;
    }
    return (uint64_t)c;
}

static uint64_t u256_sub(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    uint64_t borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 d = (u128)a[i] - b[i] - borrow;
        out[i] = (uint64_t)d;
        borrow = (uint64_t)(d >> 127);
    }
    return borrow;
}

static void u256_schoolbook(uint64_t p[8], const uint64_t a[4], const uint64_t b[4]) {
    memset(p, 0, 8 * sizeof(uint64_t));
    for (int i = 0; i < 4; i++) {
        u128 c = 0;
        for (int j = 0; j < 4; j++) {
            u128 w = (u128)a[i] * b[j] + p[i + j] + c;
            p[i + j] = (uint64_t)w;
            c = w >> 64;
        }
        p[i + 4] += (uint64_t)c;
    }
}

static void u256_mod_add(uint64_t out[4], const uint64_t a[4], const uint64_t b[4],
                         const uint64_t p[4]) {
    uint64_t r[4];
    uint64_t c = u256_add(r, a, b);
    while (c > 0 || u256_cmp(r, p) >= 0) {
        c -= u256_sub(r, r, p);
    }
    memcpy(out, r, 32);
}

static void u256_mod_sub(uint64_t out[4], const uint64_t a[4], const uint64_t b[4],
                         const uint64_t p[4]) {
    uint64_t r[4];
    if (u256_cmp(a, b) >= 0) {
        u256_sub(r, a, b);
    } else {
        uint64_t diff[4];
        u256_sub(diff, b, a);
        u256_sub(r, p, diff);
    }
    memcpy(out, r, 32);
}

/* =========================================================================
 * Per-Family Canonical Reduction & Independent Reference Math
 * ========================================================================= */

static void canon_fe51(uint64_t out[4], const uint64_t z[5]) {
    const uint64_t M51 = (1ULL << 51) - 1ULL;
    uint64_t t[5] = { z[0], z[1], z[2], z[3], z[4] };
    for (int pass = 0; pass < 3; pass++) {
        uint64_t c0 = t[0] >> 51; t[0] &= M51; t[1] += c0;
        uint64_t c1 = t[1] >> 51; t[1] &= M51; t[2] += c1;
        uint64_t c2 = t[2] >> 51; t[2] &= M51; t[3] += c2;
        uint64_t c3 = t[3] >> 51; t[3] &= M51; t[4] += c3;
        uint64_t c4 = t[4] >> 51; t[4] &= M51; t[0] += c4 * 19ULL;
    }
    out[0] = t[0] | (t[1] << 51);
    out[1] = (t[1] >> 13) | (t[2] << 38);
    out[2] = (t[2] >> 26) | (t[3] << 25);
    out[3] = (t[3] >> 39) | (t[4] << 12);
    if (u256_cmp(out, P25519_64) >= 0) u256_sub(out, out, P25519_64);
}

static void canon_fe64(uint64_t out[4], const uint64_t z[4]) {
    const uint64_t M63 = (1ULL << 63) - 1ULL;
    uint64_t r[4] = { z[0], z[1], z[2], z[3] };
    for (int pass = 0; pass < 2; pass++) {
        uint64_t hi = r[3] >> 63;
        r[3] &= M63;
        u128 w = (u128)r[0] + hi * 19ULL;
        r[0] = (uint64_t)w;
        for (int i = 1; i < 4; i++) {
            w = (u128)r[i] + (w >> 64);
            r[i] = (uint64_t)w;
        }
    }
    if (u256_cmp(r, P25519_64) >= 0) u256_sub(r, r, P25519_64);
    memcpy(out, r, 32);
}

static void canon_p256(uint64_t out[4], const uint64_t z[4]) {
    memcpy(out, z, 32);
    while (u256_cmp(out, P256_64) >= 0) u256_sub(out, out, P256_64);
}

static void canon_poly44(uint64_t out[4], const uint64_t z[3]) {
    const uint64_t M44 = (1ULL << 44) - 1ULL;
    const uint64_t M43 = (1ULL << 43) - 1ULL;
    uint64_t t[3] = { z[0], z[1], z[2] };
    for (int pass = 0; pass < 3; pass++) {
        uint64_t c0 = t[0] >> 44; t[0] &= M44; t[1] += c0;
        uint64_t c1 = t[1] >> 43; t[1] &= M43; t[2] += c1;
        uint64_t c2 = t[2] >> 43; t[2] &= M43; t[0] += c2 * 5ULL;
    }
    out[0] = t[0] | (t[1] << 44);
    out[1] = (t[1] >> 20) | (t[2] << 23);
    out[2] = t[2] >> 41;
    out[3] = 0;
    if (u256_cmp(out, PPOLY_64) >= 0) u256_sub(out, out, PPOLY_64);
}

static void canon_secp52(uint64_t out[4], const uint64_t z[5]) {
    const uint64_t M52 = (1ULL << 52) - 1ULL;
    const uint64_t M48 = (1ULL << 48) - 1ULL;
    const uint64_t C = 0x1000003d1ULL;
    uint64_t t[5] = { z[0], z[1], z[2], z[3], z[4] };
    for (int pass = 0; pass < 3; pass++) {
        uint64_t c0 = t[0] >> 52; t[0] &= M52; t[1] += c0;
        uint64_t c1 = t[1] >> 52; t[1] &= M52; t[2] += c1;
        uint64_t c2 = t[2] >> 52; t[2] &= M52; t[3] += c2;
        uint64_t c3 = t[3] >> 52; t[3] &= M52; t[4] += c3;
        uint64_t c4 = t[4] >> 48; t[4] &= M48; t[0] += c4 * C;
    }
    out[0] = t[0] | (t[1] << 52);
    out[1] = (t[1] >> 12) | (t[2] << 40);
    out[2] = (t[2] >> 24) | (t[3] << 28);
    out[3] = (t[3] >> 36) | (t[4] << 16);
    if (u256_cmp(out, PSECP_64) >= 0) u256_sub(out, out, PSECP_64);
}

static void ref_mul_25519(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    uint64_t p[8];
    u256_schoolbook(p, a, b);
    /* 2^256 == 38 mod (2^255 - 19) */
    uint64_t r[5] = { p[0], p[1], p[2], p[3], 0 };
    for (int i = 0; i < 4; i++) {
        u128 w = (u128)p[i + 4] * 38ULL + r[i];
        r[i] = (uint64_t)w;
        u128 c = w >> 64;
        for (int k = i + 1; k < 5 && c != 0; k++) {
            u128 u = (u128)r[k] + c;
            r[k] = (uint64_t)u;
            c = u >> 64;
        }
    }
    while (r[4] > 0) {
        u128 w = (u128)r[4] * 38ULL + r[0];
        r[4] = 0;
        r[0] = (uint64_t)w;
        u128 c = w >> 64;
        for (int k = 1; k < 5 && c != 0; k++) {
            u128 u = (u128)r[k] + c;
            r[k] = (uint64_t)u;
            c = u >> 64;
        }
    }
    canon_fe64(out, r);
}

static void ref_mul_p256_mont(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    uint64_t t[9] = {0};
    u256_schoolbook(t, a, b);
    for (int i = 0; i < 4; i++) {
        uint64_t m = t[i];
        u128 c = 0;
        for (int j = 0; j < 4; j++) {
            u128 w = (u128)m * P256_64[j] + t[i + j] + c;
            t[i + j] = (uint64_t)w;
            c = w >> 64;
        }
        for (int k = i + 4; k < 9 && c != 0; k++) {
            u128 w = (u128)t[k] + c;
            t[k] = (uint64_t)w;
            c = w >> 64;
        }
    }
    uint64_t res[4] = { t[4], t[5], t[6], t[7] };
    uint64_t hi = t[8];
    while (hi > 0 || u256_cmp(res, P256_64) >= 0) {
        hi -= u256_sub(res, res, P256_64);
    }
    memcpy(out, res, 32);
}

static void ref_mul_poly1305(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    uint64_t p[8];
    u256_schoolbook(p, a, b);
    /* a, b < 2^130 => p < 2^260 => p[4] < 16 */
    /* Fold bits >= 130: 2^130 == 5 mod (2^130 - 5) */
    uint64_t t[4] = { p[0], p[1], p[2] & 3ULL, 0 };
    uint64_t hi[4] = {
        (p[2] >> 2) | (p[3] << 62),
        (p[3] >> 2) | (p[4] << 62),
        (p[4] >> 2),
        0
    };
    for (int pass = 0; pass < 3; pass++) {
        u128 w0 = (u128)t[0] + (u128)hi[0] * 5ULL;
        t[0] = (uint64_t)w0;
        u128 w1 = (u128)t[1] + (u128)hi[1] * 5ULL + (w0 >> 64);
        t[1] = (uint64_t)w1;
        u128 w2 = (u128)t[2] + (u128)hi[2] * 5ULL + (w1 >> 64);
        t[2] = (uint64_t)w2;
        uint64_t top = (uint64_t)(w2 >> 64);
        hi[0] = (t[2] >> 2) | (top << 62);
        hi[1] = top >> 2;
        hi[2] = 0;
        t[2] &= 3ULL;
        if ((hi[0] | hi[1]) == 0) break;
    }
    while (u256_cmp(t, PPOLY_64) >= 0) u256_sub(t, t, PPOLY_64);
    memcpy(out, t, 32);
}

static void ref_mul_secp256k1(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    const uint64_t C = 0x1000003d1ULL;
    uint64_t p[8];
    u256_schoolbook(p, a, b);
    uint64_t r[5] = { p[0], p[1], p[2], p[3], 0 };
    for (int i = 0; i < 4; i++) {
        u128 w = (u128)p[i + 4] * C + r[i];
        r[i] = (uint64_t)w;
        u128 c = w >> 64;
        for (int k = i + 1; k < 5 && c != 0; k++) {
            u128 u = (u128)r[k] + c;
            r[k] = (uint64_t)u;
            c = u >> 64;
        }
    }
    while (r[4] > 0) {
        u128 w = (u128)r[4] * C + r[0];
        r[4] = 0;
        r[0] = (uint64_t)w;
        u128 c = w >> 64;
        for (int k = 1; k < 5 && c != 0; k++) {
            u128 u = (u128)r[k] + c;
            r[k] = (uint64_t)u;
            c = u >> 64;
        }
    }
    while (u256_cmp(r, PSECP_64) >= 0) u256_sub(r, r, PSECP_64);
    memcpy(out, r, 32);
}

static void compute_ref_canon(int fam, int op, uint64_t out[4],
                            const uint64_t a_limbs[FIAT_MAX_LIMBS],
                            const uint64_t b_limbs[FIAT_MAX_LIMBS]) {
    uint64_t a[4] = {0}, b[4] = {0};
    const uint64_t *P = NULL;
    switch (fam) {
        case FAM_CURVE25519_FE51:
            canon_fe51(a, a_limbs);
            if (b_limbs) canon_fe51(b, b_limbs);
            P = P25519_64;
            break;
        case FAM_CURVE25519_FE64:
            canon_fe64(a, a_limbs);
            if (b_limbs) canon_fe64(b, b_limbs);
            P = P25519_64;
            break;
        case FAM_P256_MONT:
            canon_p256(a, a_limbs);
            if (b_limbs) canon_p256(b, b_limbs);
            P = P256_64;
            break;
        case FAM_POLY1305_FE44:
            canon_poly44(a, a_limbs);
            if (b_limbs) canon_poly44(b, b_limbs);
            P = PPOLY_64;
            break;
        case FAM_SECP256K1_FE52:
            canon_secp52(a, a_limbs);
            if (b_limbs) canon_secp52(b, b_limbs);
            P = PSECP_64;
            break;
    }
    switch (op) {
        case OP_MUL:
            if (fam == FAM_P256_MONT) ref_mul_p256_mont(out, a, b);
            else if (fam == FAM_POLY1305_FE44) ref_mul_poly1305(out, a, b);
            else if (fam == FAM_SECP256K1_FE52) ref_mul_secp256k1(out, a, b);
            else ref_mul_25519(out, a, b);
            break;
        case OP_SQR:
            if (fam == FAM_P256_MONT) ref_mul_p256_mont(out, a, a);
            else if (fam == FAM_POLY1305_FE44) ref_mul_poly1305(out, a, a);
            else if (fam == FAM_SECP256K1_FE52) ref_mul_secp256k1(out, a, a);
            else ref_mul_25519(out, a, a);
            break;
        case OP_CARRY:
            memcpy(out, a, 32);
            break;
        case OP_ADD:
            u256_mod_add(out, a, b, P);
            break;
        case OP_SUB:
            u256_mod_sub(out, a, b, P);
            break;
        case OP_OPP: {
            uint64_t zero[4] = {0, 0, 0, 0};
            u256_mod_sub(out, zero, a, P);
            break;
        }
    }
}

static void output_to_canon(int fam, uint64_t out[4], const uint64_t z[FIAT_MAX_LIMBS]) {
    switch (fam) {
        case FAM_CURVE25519_FE51: canon_fe51(out, z); break;
        case FAM_CURVE25519_FE64: canon_fe64(out, z); break;
        case FAM_P256_MONT:       canon_p256(out, z); break;
        case FAM_POLY1305_FE44:   canon_poly44(out, z); break;
        case FAM_SECP256K1_FE52:  canon_secp52(out, z); break;
    }
}

/* =========================================================================
 * Family Edge Vectors & Valid Domain PRNG Generators
 * ========================================================================= */

typedef struct {
    size_t n_limbs;
    uint64_t max_in[FIAT_MAX_LIMBS];
    uint64_t all_ones[FIAT_MAX_LIMBS];
    int limb_bits[FIAT_MAX_LIMBS];
    int strict_mod_lt_p;
    const uint64_t *prime_64;
} fam_info_t;

static fam_info_t get_fam_info(int fam, int op) {
    fam_info_t info;
    memset(&info, 0, sizeof(info));
    int tight_input = (op == OP_ADD || op == OP_SUB || op == OP_OPP);
    switch (fam) {
        case FAM_CURVE25519_FE51:
            info.n_limbs = 5;
            for (int i = 0; i < 5; i++) {
                info.max_in[i] = tight_input ? 0x8000000000000ULL : 0x18000000000000ULL;
                info.all_ones[i] = 0x7ffffffffffffULL;
                info.limb_bits[i] = 51;
            }
            break;
        case FAM_CURVE25519_FE64:
            info.n_limbs = 4;
            for (int i = 0; i < 4; i++) {
                info.max_in[i] = 0xffffffffffffffffULL;
                info.all_ones[i] = 0xffffffffffffffffULL;
                info.limb_bits[i] = 64;
            }
            break;
        case FAM_P256_MONT:
            info.n_limbs = 4;
            for (int i = 0; i < 4; i++) {
                info.max_in[i] = 0xffffffffffffffffULL;
                info.all_ones[i] = 0xffffffffffffffffULL;
                info.limb_bits[i] = 64;
            }
            info.strict_mod_lt_p = 1;
            info.prime_64 = P256_64;
            break;
        case FAM_POLY1305_FE44:
            info.n_limbs = 3;
            info.max_in[0] = tight_input ? 0x100000000000ULL : 0x300000000000ULL;
            info.max_in[1] = tight_input ? 0x80000000000ULL  : 0x180000000000ULL;
            info.max_in[2] = tight_input ? 0x80000000000ULL  : 0x180000000000ULL;
            info.all_ones[0] = 0xfffffffffffULL;
            info.all_ones[1] = 0x7ffffffffffULL;
            info.all_ones[2] = 0x7ffffffffffULL;
            info.limb_bits[0] = 44;
            info.limb_bits[1] = 43;
            info.limb_bits[2] = 43;
            break;
        case FAM_SECP256K1_FE52:
            info.n_limbs = 5;
            for (int i = 0; i < 4; i++) {
                info.max_in[i] = 0x1ffffffffffffeULL;
                info.all_ones[i] = 0xfffffffffffffULL;
                info.limb_bits[i] = 52;
            }
            info.max_in[4] = 0x1fffffffffffeULL;
            info.all_ones[4] = 0xffffffffffffULL;
            info.limb_bits[4] = 48;
            break;
    }
    return info;
}

static size_t build_edge_vectors(int fam, int op, uint64_t out[][FIAT_MAX_LIMBS], size_t max_vecs) {
    fam_info_t info = get_fam_info(fam, op);
    size_t n = 0;
    memset(out, 0, max_vecs * FIAT_MAX_LIMBS * sizeof(uint64_t));

    /* 0 */
    n++;
    /* 1 */
    out[n][0] = 1ULL;
    n++;

    /* p - 1 and p - 2 in family representation */
    if (fam == FAM_CURVE25519_FE51) {
        uint64_t pm1[5] = { 0x7ffffffffffedULL, 0x7ffffffffffffULL, 0x7ffffffffffffULL,
                            0x7ffffffffffffULL, 0x7ffffffffffffULL };
        memcpy(out[n++], pm1, 5 * 8);
        pm1[0]--;
        memcpy(out[n++], pm1, 5 * 8);
    } else if (fam == FAM_CURVE25519_FE64) {
        uint64_t pm1[4] = { 0xffffffffffffffecULL, 0xffffffffffffffffULL,
                            0xffffffffffffffffULL, 0x7fffffffffffffffULL };
        memcpy(out[n++], pm1, 4 * 8);
        pm1[0]--;
        memcpy(out[n++], pm1, 4 * 8);
    } else if (fam == FAM_P256_MONT) {
        uint64_t pm1[4] = { 0xfffffffffffffffeULL, 0x00000000ffffffffULL,
                            0x0000000000000000ULL, 0xffffffff00000001ULL };
        memcpy(out[n++], pm1, 4 * 8);
        pm1[0]--;
        memcpy(out[n++], pm1, 4 * 8);
        memcpy(out[n++], P256_R, 4 * 8);
        memcpy(out[n++], P256_R2, 4 * 8);
    } else if (fam == FAM_POLY1305_FE44) {
        uint64_t pm1[3] = { 0xffffffffffaULL, 0x7ffffffffffULL, 0x7ffffffffffULL };
        memcpy(out[n++], pm1, 3 * 8);
        pm1[0]--;
        memcpy(out[n++], pm1, 3 * 8);
    } else if (fam == FAM_SECP256K1_FE52) {
        uint64_t pm1[5] = { 0xffffefffffc2eULL, 0xfffffffffffffULL, 0xfffffffffffffULL,
                            0xfffffffffffffULL, 0xffffffffffffULL };
        memcpy(out[n++], pm1, 5 * 8);
        pm1[0]--;
        memcpy(out[n++], pm1, 5 * 8);
    }

    /* All-ones (clamped < p for strict_mod_lt_p) + max input bounds */
    if (info.strict_mod_lt_p) {
        uint64_t v1[4] = { 0xffffffffffffffffULL, 0xffffffffffffffffULL,
                           0xffffffffffffffffULL, 0xffffffff00000000ULL };
        memcpy(out[n++], v1, 32);
        uint64_t v2[4] = { 0xffffffffffffffffULL, 0xffffffffffffffffULL,
                           0xffffffffffffffffULL, 0ULL };
        memcpy(out[n++], v2, 32);
        uint64_t v3[4] = { 0xffffffffffffffffULL, 0x00000000fffffffeULL,
                           0ULL, 0xffffffff00000001ULL };
        memcpy(out[n++], v3, 32);
    } else {
        memcpy(out[n++], info.all_ones, info.n_limbs * 8);
        memcpy(out[n++], info.max_in, info.n_limbs * 8);
    }

    /* Alternating & carry-stress patterns */
    for (size_t i = 0; i < info.n_limbs; i++) {
        out[n][i] = (i & 1) ? 0ULL : info.all_ones[i];
    }
    if (!info.strict_mod_lt_p || u256_cmp(out[n], info.prime_64) < 0) n++;
    else memset(out[n], 0, FIAT_MAX_LIMBS * 8);

    for (size_t i = 0; i < info.n_limbs; i++) {
        out[n][i] = (i & 1) ? info.all_ones[i] : 0ULL;
    }
    if (!info.strict_mod_lt_p || u256_cmp(out[n], info.prime_64) < 0) n++;
    else memset(out[n], 0, FIAT_MAX_LIMBS * 8);

    /* Key single-bit limbs (LSB, mid, MSB of each limb) for exhaustive pairwise cross */
    for (size_t i = 0; i < info.n_limbs && n + 3 < max_vecs; i++) {
        int w = info.limb_bits[i];
        int bits[3] = { 0, w / 2, w - 1 };
        for (int k = 0; k < 3; k++) {
            uint64_t v[FIAT_MAX_LIMBS] = {0};
            v[i] = 1ULL << bits[k];
            if (v[i] <= info.max_in[i] && (!info.strict_mod_lt_p || u256_cmp(v, info.prime_64) < 0)) {
                memcpy(out[n++], v, info.n_limbs * 8);
            }
        }
    }
    return n;
}

static void gen_random_valid(int fam, int op, prng_t *rng, int adversarial,
                             uint64_t out[FIAT_MAX_LIMBS]) {
    fam_info_t info = get_fam_info(fam, op);
    memset(out, 0, FIAT_MAX_LIMBS * sizeof(uint64_t));
    for (;;) {
        for (size_t i = 0; i < info.n_limbs; i++) {
            uint64_t lim = info.max_in[i];
            if (adversarial) {
                uint64_t cands[8] = {
                    0ULL,
                    1ULL,
                    lim,
                    lim > 0 ? lim - 1ULL : 0ULL,
                    info.all_ones[i],
                    1ULL << (info.limb_bits[i] - 1),
                    (1ULL << (info.limb_bits[i] / 2)) - 1ULL,
                    prng_u64(rng) % (lim == UINT64_MAX ? UINT64_MAX : (lim + 1ULL)),
                };
                out[i] = cands[prng_u64(rng) & 7U];
            } else {
                uint64_t r = prng_u64(rng);
                if (lim == UINT64_MAX) {
                    out[i] = r;
                } else {
                    out[i] = r % (lim + 1ULL);
                }
            }
        }
        if (!info.strict_mod_lt_p || u256_cmp(out, info.prime_64) < 0) break;
    }
}

/* =========================================================================
 * OpenSSL libcrypto BN_mod_mul_montgomery Baseline (when -lcrypto present)
 * ========================================================================= */
#ifdef HAVE_OPENSSL_LIBCRYPTO
typedef struct {
    BN_MONT_CTX *mont;
    BN_CTX *ctx;
    uint64_t a0[4], b0[4];
    BIGNUM *ta[8], *tb[8], *to[8];
    BIGNUM *lb0, *lb1, *lk;
} ossl_bn_ctx_t;

static void u64x4_to_bn(BIGNUM *bn, const uint64_t x[4]) {
    uint8_t be[32];
    for (int i = 0; i < 4; i++) {
        uint64_t w = x[3 - i];
        for (int b = 0; b < 8; b++) be[i * 8 + b] = (uint8_t)(w >> (56 - 8 * b));
    }
    BN_bin2bn(be, 32, bn);
}

static void bn_to_u64x4(uint64_t out[4], const BIGNUM *bn) {
    uint8_t be[32];
    BN_bn2binpad(bn, be, 32);
    for (int i = 0; i < 4; i++) {
        uint64_t w = 0;
        for (int b = 0; b < 8; b++) w = (w << 8) | be[i * 8 + b];
        out[3 - i] = w;
    }
}

static void ossl_bn_tput(void *vctx, size_t iters, volatile uint64_t *sink) {
    ossl_bn_ctx_t *oc = (ossl_bn_ctx_t *)vctx;
    size_t outer = (iters + 7U) / 8U;
    for (size_t i = 0; i < outer; i++) {
        BN_mod_mul_montgomery(oc->to[0], oc->ta[0], oc->tb[0], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[1], oc->ta[1], oc->tb[1], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[2], oc->ta[2], oc->tb[2], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[3], oc->ta[3], oc->tb[3], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[4], oc->ta[4], oc->tb[4], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[5], oc->ta[5], oc->tb[5], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[6], oc->ta[6], oc->tb[6], oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->to[7], oc->ta[7], oc->tb[7], oc->mont, oc->ctx);
    }
    uint64_t acc = 0;
    for (int i = 0; i < 8; i++) acc ^= (uint64_t)BN_is_odd(oc->to[i]);
    *sink ^= acc;
}

static void ossl_bn_lat(void *vctx, size_t iters, volatile uint64_t *sink) {
    ossl_bn_ctx_t *oc = (ossl_bn_ctx_t *)vctx;
    BN_copy(oc->lb0, oc->ta[0]);
    BN_copy(oc->lb1, oc->ta[0]);
    size_t outer = (iters + 3U) / 4U;
    for (size_t i = 0; i < outer; i++) {
        BN_mod_mul_montgomery(oc->lb1, oc->lb0, oc->lk, oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->lb0, oc->lb1, oc->lk, oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->lb1, oc->lb0, oc->lk, oc->mont, oc->ctx);
        BN_mod_mul_montgomery(oc->lb0, oc->lb1, oc->lk, oc->mont, oc->ctx);
    }
    *sink ^= (uint64_t)BN_is_odd(oc->lb0) ^ (uint64_t)BN_num_bits(oc->lb1);
}
#endif

/* =========================================================================
 * Candidate Loading & Parity Checker
 * ========================================================================= */

typedef struct {
    char label[128];
    int arity;
    int parity_mode;
    int check_alias;
    fiat_bin_fn fn_bin;
    fiat_un_fn fn_un;
    void *dl_handle;
    int is_ossl_bn;
    size_t parity_checked;
    int parity_ok;
    int alias_ok;
} loaded_cand_t;

static void print_limbs(const char *tag, const uint64_t *v, size_t n) {
    fprintf(stderr, "  %-10s = [", tag);
    for (size_t i = 0; i < n; i++) {
        fprintf(stderr, "%s0x%" PRIx64, i ? ", " : "", v[i]);
    }
    fprintf(stderr, "]\n");
}

static int call_cand(const loaded_cand_t *c, uint64_t *out, const uint64_t *a, const uint64_t *b) {
    if (c->arity == FIAT_ARITY_BINARY) {
        c->fn_bin(out, a, b);
    } else {
        c->fn_un(out, a);
    }
    return 0;
}

static int parse_cand_spec(const char *spec, loaded_cand_t *out) {
    /* Format: label:so_path:symbol:arity[:exact|canon[:alias|noalias]] */
    memset(out, 0, sizeof(*out));
    out->parity_mode = PARITY_EXACT;
    out->check_alias = 1;
    out->alias_ok = 1;
    char buf[512];
    snprintf(buf, sizeof(buf), "%s", spec);

    char *p1 = strchr(buf, ':');
    if (!p1) return -1;
    *p1++ = '\0';
    char *p2 = strchr(p1, ':');
    if (!p2) return -1;
    *p2++ = '\0';
    char *p3 = strchr(p2, ':');
    if (!p3) return -1;
    *p3++ = '\0';
    char *p4 = strchr(p3, ':');
    char *p5 = NULL;
    if (p4) {
        *p4++ = '\0';
        p5 = strchr(p4, ':');
        if (p5) *p5++ = '\0';
    }

    snprintf(out->label, sizeof(out->label), "%.127s", buf);
    const char *so_path = p1;
    const char *sym = p2;
    out->arity = atoi(p3);
    if (out->arity != FIAT_ARITY_UNARY && out->arity != FIAT_ARITY_BINARY) return -1;
    if (p4) {
        if (strcmp(p4, "canon") == 0) out->parity_mode = PARITY_CANON;
        else if (strcmp(p4, "exact") == 0) out->parity_mode = PARITY_EXACT;
        else return -1;
    }
    if (p5) {
        if (strcmp(p5, "noalias") == 0) out->check_alias = 0;
        else if (strcmp(p5, "alias") == 0) out->check_alias = 1;
        else return -1;
    }

    void *h = NULL;
    if (strcmp(so_path, "SELF") == 0 || strcmp(so_path, "-") == 0) {
        h = dlopen(NULL, RTLD_NOW);
    } else {
        h = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    }
    if (!h) {
        fprintf(stderr, "ERROR: dlopen(%s): %s\n", so_path, dlerror());
        return -1;
    }
    dlerror();
    void *fn = dlsym(h, sym);
    const char *err = dlerror();
    if (err || !fn) {
        fprintf(stderr, "ERROR: dlsym(%s, %s): %s\n", so_path, sym, err ? err : "null");
        dlclose(h);
        return -1;
    }
    out->dl_handle = h;
    if (out->arity == FIAT_ARITY_BINARY) out->fn_bin = (fiat_bin_fn)fn;
    else out->fn_un = (fiat_un_fn)fn;
    return 0;
}

static int verify_candidate_parity(int fam, int op, loaded_cand_t *cand,
                                   const loaded_cand_t *ref_cand,
                                   size_t prng_iters, uint64_t seed) {
    fam_info_t info = get_fam_info(fam, op);
    size_t n = info.n_limbs;
    uint64_t edges[64][FIAT_MAX_LIMBS];
    size_t n_edges = build_edge_vectors(fam, op, edges, 64);

    uint64_t got[FIAT_MAX_LIMBS], ref_limbs[FIAT_MAX_LIMBS];
    uint64_t a_cp[FIAT_MAX_LIMBS], b_cp[FIAT_MAX_LIMBS];
    uint64_t canon_got[4], canon_exp[4], canon_ref[4];
    size_t checks = 0;

    /* 1. ABI Probe */
    if (cand->arity == FIAT_ARITY_BINARY) {
        uint64_t mask = fiat_abi_probe_bin(cand->fn_bin, got, edges[1], edges[n_edges > 2 ? 2 : 0]);
        if (mask != 0) {
            fprintf(stderr, "FAIL [%s]: callee-saved ABI clobber mask=0x%" PRIx64 "\n",
                    cand->label, mask);
            return 0;
        }
    } else {
        uint64_t mask = fiat_abi_probe_un(cand->fn_un, got, edges[n_edges > 2 ? 2 : 1]);
        if (mask != 0) {
            fprintf(stderr, "FAIL [%s]: callee-saved ABI clobber mask=0x%" PRIx64 "\n",
                    cand->label, mask);
            return 0;
        }
    }

    /* 2. Exhaustive single-bit sweep (every valid bit position across all limbs) */
    for (size_t l = 0; l < n; l++) {
        for (int bit = 0; bit < info.limb_bits[l] + 1; bit++) {
            uint64_t sb[FIAT_MAX_LIMBS] = {0};
            if (bit == 64) continue;
            sb[l] = 1ULL << bit;
            if (sb[l] > info.max_in[l]) continue;
            if (info.strict_mod_lt_p && u256_cmp(sb, info.prime_64) >= 0) continue;

            size_t partner_idxs[3] = { 1, 2 % n_edges, n_edges - 1 };
            for (int p = 0; p < (cand->arity == FIAT_ARITY_BINARY ? 3 : 1); p++) {
                const uint64_t *bptr = edges[partner_idxs[p]];
                memset(got, 0, sizeof(got));
                call_cand(cand, got, sb, bptr);
                output_to_canon(fam, canon_got, got);
                compute_ref_canon(fam, op, canon_exp, sb, bptr);
                if (memcmp(canon_got, canon_exp, 32) != 0) {
                    fprintf(stderr, "FAIL [%s]: single-bit l=%zu bit=%d\n", cand->label, l, bit);
                    return 0;
                }
                if (ref_cand && cand->parity_mode == PARITY_EXACT) {
                    memset(ref_limbs, 0, sizeof(ref_limbs));
                    call_cand(ref_cand, ref_limbs, sb, bptr);
                    if (memcmp(got, ref_limbs, n * 8) != 0) {
                        fprintf(stderr, "FAIL [%s]: limb mismatch vs fiat-c on single-bit l=%zu bit=%d\n",
                                cand->label, l, bit);
                        print_limbs("got", got, n);
                        print_limbs("fiat-c", ref_limbs, n);
                        return 0;
                    }
                }
                checks++;
            }
        }
    }

    /* 3. Edge matrix + aliasing (out == a, out == b, out == a == b) + immutability */
    for (size_t i = 0; i < n_edges; i++) {
        size_t j_lim = (cand->arity == FIAT_ARITY_BINARY) ? n_edges : 1;
        for (size_t j = 0; j < j_lim; j++) {
            const uint64_t *a = edges[i];
            const uint64_t *b = edges[j];
            memcpy(a_cp, a, FIAT_MAX_LIMBS * 8);
            memcpy(b_cp, b, FIAT_MAX_LIMBS * 8);

            memset(got, 0, sizeof(got));
            call_cand(cand, got, a_cp, b_cp);
            if (memcmp(a_cp, a, n * 8) != 0 || (cand->arity == FIAT_ARITY_BINARY && memcmp(b_cp, b, n * 8) != 0)) {
                fprintf(stderr, "FAIL [%s]: input buffer mutated on edge (%zu,%zu)\n", cand->label, i, j);
                return 0;
            }
            output_to_canon(fam, canon_got, got);
            compute_ref_canon(fam, op, canon_exp, a, b);
            if (memcmp(canon_got, canon_exp, 32) != 0) {
                fprintf(stderr, "FAIL [%s]: canonical mismatch on edge (%zu,%zu)\n", cand->label, i, j);
                print_limbs("a", a, n);
                if (cand->arity == FIAT_ARITY_BINARY) print_limbs("b", b, n);
                print_limbs("got_canon", canon_got, 4);
                print_limbs("exp_canon", canon_exp, 4);
                return 0;
            }
            if (ref_cand) {
                memset(ref_limbs, 0, sizeof(ref_limbs));
                call_cand(ref_cand, ref_limbs, a, b);
                output_to_canon(fam, canon_ref, ref_limbs);
                if (memcmp(canon_got, canon_ref, 32) != 0 ||
                    (cand->parity_mode == PARITY_EXACT && memcmp(got, ref_limbs, n * 8) != 0)) {
                    fprintf(stderr, "FAIL [%s]: mismatch vs fiat-c on edge (%zu,%zu)\n", cand->label, i, j);
                    print_limbs("got", got, n);
                    print_limbs("fiat-c", ref_limbs, n);
                    return 0;
                }
            }
            checks++;

            /* Alias out == a */
            if (cand->alias_ok) {
                memcpy(a_cp, a, FIAT_MAX_LIMBS * 8);
                call_cand(cand, a_cp, a_cp, b);
                output_to_canon(fam, canon_got, a_cp);
                if (memcmp(canon_got, canon_exp, 32) != 0 ||
                    (ref_cand && cand->parity_mode == PARITY_EXACT && memcmp(a_cp, ref_limbs, n * 8) != 0)) {
                    if (cand->check_alias) {
                        fprintf(stderr, "FAIL [%s]: alias out==a edge (%zu,%zu)\n", cand->label, i, j);
                        return 0;
                    }
                    cand->alias_ok = 0;
                }
                checks++;
            }

            if (cand->arity == FIAT_ARITY_BINARY && cand->alias_ok) {
                /* Alias out == b */
                memcpy(b_cp, b, FIAT_MAX_LIMBS * 8);
                call_cand(cand, b_cp, a, b_cp);
                output_to_canon(fam, canon_got, b_cp);
                if (memcmp(canon_got, canon_exp, 32) != 0 ||
                    (ref_cand && cand->parity_mode == PARITY_EXACT && memcmp(b_cp, ref_limbs, n * 8) != 0)) {
                    if (cand->check_alias) {
                        fprintf(stderr, "FAIL [%s]: alias out==b edge (%zu,%zu)\n", cand->label, i, j);
                        return 0;
                    }
                    cand->alias_ok = 0;
                }
                checks++;

                /* Alias out == a == b */
                if (i == j && cand->alias_ok) {
                    memcpy(a_cp, a, FIAT_MAX_LIMBS * 8);
                    call_cand(cand, a_cp, a_cp, a_cp);
                    output_to_canon(fam, canon_got, a_cp);
                    if (memcmp(canon_got, canon_exp, 32) != 0 ||
                        (ref_cand && cand->parity_mode == PARITY_EXACT && memcmp(a_cp, ref_limbs, n * 8) != 0)) {
                        if (cand->check_alias) {
                            fprintf(stderr, "FAIL [%s]: alias out==a==b edge (%zu)\n", cand->label, i);
                            return 0;
                        }
                        cand->alias_ok = 0;
                    }
                    checks++;
                }
            }
        }
    }

    /* 4. 2^20 (or configured) PRNG parity vectors + aliasing on first 1024 */
    prng_t rng;
    prng_seed(&rng, seed ^ 0x46494154504152ULL);
    for (size_t i = 0; i < prng_iters; i++) {
        int adv = ((i & 7U) == 7U);
        gen_random_valid(fam, op, &rng, adv, a_cp);
        if (cand->arity == FIAT_ARITY_BINARY) gen_random_valid(fam, op, &rng, adv, b_cp);
        else memset(b_cp, 0, sizeof(b_cp));

        memset(got, 0, sizeof(got));
        call_cand(cand, got, a_cp, b_cp);
        if (ref_cand) {
            memset(ref_limbs, 0, sizeof(ref_limbs));
            call_cand(ref_cand, ref_limbs, a_cp, b_cp);
            if (cand->parity_mode == PARITY_EXACT) {
                if (memcmp(got, ref_limbs, n * 8) != 0) {
                    fprintf(stderr, "FAIL [%s]: PRNG #%zu limb mismatch vs fiat-c\n", cand->label, i);
                    print_limbs("a", a_cp, n);
                    if (cand->arity == FIAT_ARITY_BINARY) print_limbs("b", b_cp, n);
                    print_limbs("got", got, n);
                    print_limbs("fiat-c", ref_limbs, n);
                    return 0;
                }
            } else {
                output_to_canon(fam, canon_got, got);
                output_to_canon(fam, canon_ref, ref_limbs);
                if (memcmp(canon_got, canon_ref, 32) != 0) {
                    fprintf(stderr, "FAIL [%s]: PRNG #%zu canon mismatch vs fiat-c\n", cand->label, i);
                    return 0;
                }
            }
        }
        /* Check independent mathematical spec on first 16384 + every 64th vector (and all if no ref_cand) */
        if (!ref_cand || i < 16384 || (i & 63U) == 0U) {
            output_to_canon(fam, canon_got, got);
            compute_ref_canon(fam, op, canon_exp, a_cp, b_cp);
            if (memcmp(canon_got, canon_exp, 32) != 0) {
                fprintf(stderr, "FAIL [%s]: PRNG #%zu math spec mismatch\n", cand->label, i);
                print_limbs("a", a_cp, n);
                if (cand->arity == FIAT_ARITY_BINARY) print_limbs("b", b_cp, n);
                print_limbs("got_canon", canon_got, 4);
                print_limbs("exp_canon", canon_exp, 4);
                return 0;
            }
        }
        checks++;

        if (i < 1024U && cand->alias_ok) {
            uint64_t alias_buf[FIAT_MAX_LIMBS];
            memcpy(alias_buf, a_cp, FIAT_MAX_LIMBS * 8);
            call_cand(cand, alias_buf, alias_buf, b_cp);
            output_to_canon(fam, canon_got, alias_buf);
            output_to_canon(fam, canon_exp, got);
            if (memcmp(canon_got, canon_exp, 32) != 0) {
                if (cand->check_alias) {
                    fprintf(stderr, "FAIL [%s]: PRNG #%zu alias out==a\n", cand->label, i);
                    return 0;
                }
                cand->alias_ok = 0;
            }
            if (cand->arity == FIAT_ARITY_BINARY && cand->alias_ok) {
                memcpy(alias_buf, b_cp, FIAT_MAX_LIMBS * 8);
                call_cand(cand, alias_buf, a_cp, alias_buf);
                output_to_canon(fam, canon_got, alias_buf);
                if (memcmp(canon_got, canon_exp, 32) != 0) {
                    if (cand->check_alias) {
                        fprintf(stderr, "FAIL [%s]: PRNG #%zu alias out==b\n", cand->label, i);
                        return 0;
                    }
                    cand->alias_ok = 0;
                }
                memcpy(alias_buf, a_cp, FIAT_MAX_LIMBS * 8);
                call_cand(cand, alias_buf, alias_buf, alias_buf);
                output_to_canon(fam, canon_got, alias_buf);
                compute_ref_canon(fam, op, canon_exp, a_cp, a_cp);
                if (memcmp(canon_got, canon_exp, 32) != 0) {
                    if (cand->check_alias) {
                        fprintf(stderr, "FAIL [%s]: PRNG #%zu alias out==a==b\n", cand->label, i);
                        return 0;
                    }
                    cand->alias_ok = 0;
                }
            }
        }
    }

    cand->parity_checked = checks;
    cand->parity_ok = 1;
    return 1;
}

/* =========================================================================
 * CLI & Entry Point
 * ========================================================================= */

static void run_mode_trials(const fiat_timer_t *timer,
                            const fiat_cand_t *mcands,
                            size_t n_cands,
                            int mode,
                            uint64_t cyclegoal,
                            size_t nob,
                            size_t trials,
                            uint64_t seed,
                            fiat_stats_t *out_stats,
                            volatile uint64_t *sink) {
    size_t bs[66];
    for (size_t c = 0; c < n_cands; c++) {
        bs[c] = fiat_calibrate_bs(timer, &mcands[c], mode, cyclegoal,
                                  FIAT_MIN_BS, FIAT_MAX_BS, sink);
    }
    if (trials == 0) trials = 1;
    size_t max_att = trials * 2U;
    if (max_att > 64U) max_att = 64U;

    int have_any[66] = {0};
    int have_clean[66] = {0};
    size_t clean_cnt = 0;

    for (size_t att = 0; att < max_att && clean_cnt < trials; att++) {
        struct rusage ru0, ru1;
        struct timespec w0, w1, t0, t1;
        getrusage(RUSAGE_THREAD, &ru0);
        clock_gettime(CLOCK_MONOTONIC, &w0);
        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t0);

        fiat_stats_t tmp[66];
        fiat_measure_cryptopt(timer, mcands, n_cands, bs, nob, mode,
                              seed ^ (att * 0x9e3779b97f4a7c15ULL), tmp, sink);

        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t1);
        clock_gettime(CLOCK_MONOTONIC, &w1);
        getrusage(RUSAGE_THREAD, &ru1);

        double wall_ns = fiat_timespec_diff_ns(w0, w1);
        double cpu_ns = fiat_timespec_diff_ns(t0, t1);
        long nivcsw = ru1.ru_nivcsw - ru0.ru_nivcsw;
        int is_clean = (nivcsw == 0) && ((wall_ns - cpu_ns) <= 100000.0);

        for (size_t c = 0; c < n_cands; c++) {
            if (is_clean) {
                if (!have_clean[c] || tmp[c].median_cycles < out_stats[c].median_cycles) {
                    out_stats[c] = tmp[c];
                    have_clean[c] = 1;
                    have_any[c] = 1;
                }
            } else if (!have_clean[c]) {
                if (!have_any[c] || tmp[c].median_cycles < out_stats[c].median_cycles) {
                    out_stats[c] = tmp[c];
                    have_any[c] = 1;
                }
            }
        }
        if (is_clean) clean_cnt++;
    }
}

static int parse_family(const char *s) {
    if (strcmp(s, "curve25519_fe51") == 0) return FAM_CURVE25519_FE51;
    if (strcmp(s, "curve25519_fe64") == 0) return FAM_CURVE25519_FE64;
    if (strcmp(s, "p256_mont") == 0) return FAM_P256_MONT;
    if (strcmp(s, "poly1305_fe44") == 0) return FAM_POLY1305_FE44;
    if (strcmp(s, "secp256k1_fe52") == 0) return FAM_SECP256K1_FE52;
    return -1;
}

static int parse_op(const char *s) {
    if (strcmp(s, "mul") == 0) return OP_MUL;
    if (strcmp(s, "sqr") == 0 || strcmp(s, "square") == 0) return OP_SQR;
    if (strcmp(s, "add") == 0) return OP_ADD;
    if (strcmp(s, "sub") == 0) return OP_SUB;
    if (strcmp(s, "opp") == 0) return OP_OPP;
    if (strcmp(s, "carry") == 0) return OP_CARRY;
    return -1;
}

#ifdef CANDIDATE_MUL_SYM
extern void CANDIDATE_MUL_SYM(uint64_t *out, const uint64_t *a, const uint64_t *b);
#endif
#ifdef CANDIDATE_SQR_SYM
extern void CANDIDATE_SQR_SYM(uint64_t *out, const uint64_t *a);
#endif

int main(int argc, char **argv) {
    int fam = FAM_P256_MONT;
    int op = OP_MUL;
    const char *fam_name = "p256_mont";
    const char *op_name = "mul";
    const char *ref_spec = NULL;
    const char *cand_specs[64];
    size_t n_cand_specs = 0;
    int use_ossl_bn = 0;
    int do_parity = 1;
    int do_bench = 1;
    int want_lat = 1;
    int want_tput = 1;
    int json_out = 0;
    int pin_cpu = -1;
    size_t nob = FIAT_DEFAULT_NOB;
    size_t trials = 1;
    double warmup_ms = 120.0;
    uint64_t cyclegoal = FIAT_DEFAULT_CYCLEGOAL;
    size_t parity_iters = (1ULL << 20);
    uint64_t seed = 0x43727970744f7074ULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--family") == 0 && i + 1 < argc) {
            fam_name = argv[++i];
            fam = parse_family(fam_name);
        } else if (strcmp(argv[i], "--op") == 0 && i + 1 < argc) {
            op_name = argv[++i];
            op = parse_op(op_name);
        } else if (strcmp(argv[i], "--ref") == 0 && i + 1 < argc) {
            ref_spec = argv[++i];
        } else if (strcmp(argv[i], "--cand") == 0 && i + 1 < argc) {
            if (n_cand_specs < 64) cand_specs[n_cand_specs++] = argv[++i];
        } else if (strcmp(argv[i], "--openssl-bn-mont") == 0) {
            use_ossl_bn = 1;
        } else if (strcmp(argv[i], "--parity") == 0) {
            do_parity = 1;
        } else if (strcmp(argv[i], "--no-parity") == 0) {
            do_parity = 0;
        } else if (strcmp(argv[i], "--bench") == 0) {
            do_bench = 1;
        } else if (strcmp(argv[i], "--no-bench") == 0) {
            do_bench = 0;
        } else if (strcmp(argv[i], "--parity-iters") == 0 && i + 1 < argc) {
            parity_iters = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--nob") == 0 && i + 1 < argc) {
            nob = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) {
            trials = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--warmup-ms") == 0 && i + 1 < argc) {
            warmup_ms = strtod(argv[++i], NULL);
        } else if (strcmp(argv[i], "--cycle-goal") == 0 && i + 1 < argc) {
            cyclegoal = (uint64_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
            pin_cpu = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = (uint64_t)strtoull(argv[++i], NULL, 0);
        } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            const char *m = argv[++i];
            if (strcmp(m, "tput") == 0) { want_tput = 1; want_lat = 0; }
            else if (strcmp(m, "lat") == 0) { want_tput = 0; want_lat = 1; }
            else if (strcmp(m, "both") == 0) { want_tput = 1; want_lat = 1; }
            else { fprintf(stderr, "Unknown mode: %s\n", m); return 2; }
        } else if (strcmp(argv[i], "--json") == 0) {
            json_out = 1;
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (fam < 0 || op < 0) {
        fprintf(stderr, "Invalid --family or --op\n");
        return 2;
    }
    if (nob == 0 || nob > FIAT_MAX_NOB) {
        fprintf(stderr, "Invalid --nob (must be 1..%u)\n", FIAT_MAX_NOB);
        return 2;
    }
    if (trials == 0) trials = 1;

    if (pin_cpu >= 0 && fiat_pin_cpu(pin_cpu) != 0) {
        fprintf(stderr, "WARNING: failed to pin to CPU %d: %s\n", pin_cpu, strerror(errno));
    }

    /* Domain-unsafe latency chaining for unsaturated tight->loose ops disabled */
    if ((fam == FAM_CURVE25519_FE51 || fam == FAM_POLY1305_FE44) &&
        (op == OP_ADD || op == OP_SUB || op == OP_OPP)) {
        want_lat = 0;
    }

    loaded_cand_t cands[66];
    size_t n_cands = 0;
    loaded_cand_t ref_cand;
    int has_ref = 0;

    if (ref_spec) {
        if (parse_cand_spec(ref_spec, &ref_cand) != 0) return 2;
        has_ref = 1;
        cands[n_cands++] = ref_cand;
    }

#ifdef CANDIDATE_MUL_SYM
    if (op == OP_MUL) {
        loaded_cand_t lc;
        memset(&lc, 0, sizeof(lc));
        snprintf(lc.label, sizeof(lc.label), "cand_" STR(CANDIDATE_MUL_SYM));
        lc.arity = FIAT_ARITY_BINARY;
        lc.parity_mode = PARITY_EXACT;
        lc.check_alias = 1;
        lc.alias_ok = 1;
        lc.fn_bin = CANDIDATE_MUL_SYM;
        cands[n_cands++] = lc;
    }
#endif
#ifdef CANDIDATE_SQR_SYM
    if (op == OP_SQR) {
        loaded_cand_t lc;
        memset(&lc, 0, sizeof(lc));
        snprintf(lc.label, sizeof(lc.label), "cand_" STR(CANDIDATE_SQR_SYM));
        lc.arity = FIAT_ARITY_UNARY;
        lc.parity_mode = PARITY_EXACT;
        lc.check_alias = 1;
        lc.alias_ok = 1;
        lc.fn_un = CANDIDATE_SQR_SYM;
        cands[n_cands++] = lc;
    }
#endif

    for (size_t i = 0; i < n_cand_specs; i++) {
        if (parse_cand_spec(cand_specs[i], &cands[n_cands]) != 0) return 2;
        n_cands++;
    }

#ifdef HAVE_OPENSSL_LIBCRYPTO
    ossl_bn_ctx_t ossl_ctx = {0};
    if (use_ossl_bn && fam == FAM_P256_MONT && op == OP_MUL) {
        ossl_ctx.ctx = BN_CTX_new();
        ossl_ctx.mont = BN_MONT_CTX_new();
        BN_MONT_CTX_set(ossl_ctx.mont, BN_get0_nist_prime_256(), ossl_ctx.ctx);
        for (int i = 0; i < 8; i++) {
            ossl_ctx.ta[i] = BN_new();
            ossl_ctx.tb[i] = BN_new();
            ossl_ctx.to[i] = BN_new();
        }
        ossl_ctx.lb0 = BN_new();
        ossl_ctx.lb1 = BN_new();
        ossl_ctx.lk = BN_new();
        loaded_cand_t lc;
        memset(&lc, 0, sizeof(lc));
        snprintf(lc.label, sizeof(lc.label), "openssl_bn_mont");
        lc.arity = FIAT_ARITY_CUSTOM;
        lc.parity_mode = PARITY_CANON;
        lc.alias_ok = 1;
        lc.is_ossl_bn = 1;
        cands[n_cands++] = lc;
    }
#else
    if (use_ossl_bn) {
        fprintf(stderr, "WARNING: compiled without HAVE_OPENSSL_LIBCRYPTO; skipping openssl_bn_mont\n");
    }
#endif

    if (n_cands == 0) {
        fprintf(stderr, "No candidates specified\n");
        return 2;
    }

    /* Parity Verification */
    int parity_pass_all = 1;
    if (do_parity) {
        for (size_t c = 0; c < n_cands; c++) {
            if (cands[c].is_ossl_bn) {
#ifdef HAVE_OPENSSL_LIBCRYPTO
                uint64_t edges[64][FIAT_MAX_LIMBS];
                size_t ne = build_edge_vectors(fam, op, edges, 64);
                BIGNUM *ba = BN_new(), *bb = BN_new(), *br = BN_new();
                uint64_t got[4], exp[4];
                prng_t pr;
                prng_seed(&pr, seed ^ 0x4f53534cULL);
                size_t chk = 0;
                for (size_t i = 0; i < ne; i++) {
                    for (size_t j = 0; j < ne; j++) {
                        u64x4_to_bn(ba, edges[i]);
                        u64x4_to_bn(bb, edges[j]);
                        BN_mod_mul_montgomery(br, ba, bb, ossl_ctx.mont, ossl_ctx.ctx);
                        bn_to_u64x4(got, br);
                        ref_mul_p256_mont(exp, edges[i], edges[j]);
                        if (memcmp(got, exp, 32) != 0) { parity_pass_all = 0; break; }
                        chk++;
                    }
                    if (!parity_pass_all) break;
                }
                for (size_t i = 0; i < parity_iters && parity_pass_all; i++) {
                    uint64_t va[FIAT_MAX_LIMBS], vb[FIAT_MAX_LIMBS];
                    gen_random_valid(fam, op, &pr, (i & 7U) == 7U, va);
                    gen_random_valid(fam, op, &pr, (i & 7U) == 7U, vb);
                    u64x4_to_bn(ba, va);
                    u64x4_to_bn(bb, vb);
                    BN_mod_mul_montgomery(br, ba, bb, ossl_ctx.mont, ossl_ctx.ctx);
                    bn_to_u64x4(got, br);
                    ref_mul_p256_mont(exp, va, vb);
                    if (memcmp(got, exp, 32) != 0) parity_pass_all = 0;
                    chk++;
                }
                BN_free(ba); BN_free(bb); BN_free(br);
                cands[c].parity_checked = chk;
                cands[c].parity_ok = parity_pass_all;
                if (!parity_pass_all) {
                    fprintf(stderr, "FAIL [openssl_bn_mont] parity\n");
                    return 1;
                }
#endif
            } else {
                const loaded_cand_t *rptr = (has_ref && c > 0) ? &cands[0] : NULL;
                int ok = verify_candidate_parity(fam, op, &cands[c], rptr, parity_iters, seed);
                if (!ok) {
                    parity_pass_all = 0;
                    return 1;
                }
            }
        }
    }

    if (do_bench && warmup_ms > 0.0) {
        fiat_warmup_cpu(warmup_ms);
    }

    fiat_timer_t timer;
    fiat_timer_init(&timer);

    fiat_stats_t tput_stats[66], lat_stats[66];
    memset(tput_stats, 0, sizeof(tput_stats));
    memset(lat_stats, 0, sizeof(lat_stats));

    if (do_bench) {
        fam_info_t info = get_fam_info(fam, op);
        prng_t rng;
        prng_seed(&rng, seed ^ 0x1122334455667788ULL);
        uint64_t init_a[FIAT_MAX_LIMBS], init_b[FIAT_MAX_LIMBS];
        gen_random_valid(fam, op, &rng, 0, init_a);
        gen_random_valid(fam, op, &rng, 0, init_b);

#ifdef HAVE_OPENSSL_LIBCRYPTO
        if (use_ossl_bn) {
            memcpy(ossl_ctx.a0, init_a, 32);
            memcpy(ossl_ctx.b0, init_b, 32);
            for (int i = 0; i < 8; i++) {
                u64x4_to_bn(ossl_ctx.ta[i], ossl_ctx.a0);
                u64x4_to_bn(ossl_ctx.tb[i], ossl_ctx.b0);
            }
            u64x4_to_bn(ossl_ctx.lk, ossl_ctx.b0);
        }
#endif

        fiat_cand_t mcands[66];
        for (size_t c = 0; c < n_cands; c++) {
            memset(&mcands[c], 0, sizeof(mcands[c]));
            mcands[c].name = cands[c].label;
            mcands[c].arity = cands[c].arity;
            mcands[c].fn_bin = cands[c].fn_bin;
            mcands[c].fn_un = cands[c].fn_un;
            mcands[c].n_limbs = info.n_limbs;
            mcands[c].init_a = init_a;
            mcands[c].init_b = init_b;
#ifdef HAVE_OPENSSL_LIBCRYPTO
            if (cands[c].is_ossl_bn) {
                mcands[c].custom_tput = ossl_bn_tput;
                mcands[c].custom_lat = ossl_bn_lat;
                mcands[c].custom_ctx = &ossl_ctx;
            }
#endif
        }

        volatile uint64_t sink = 0;

        if (want_tput) {
            run_mode_trials(&timer, mcands, n_cands, FIAT_MODE_TPUT, cyclegoal, nob,
                            trials, seed, tput_stats, &sink);
        }
        if (want_lat) {
            run_mode_trials(&timer, mcands, n_cands, FIAT_MODE_LAT, cyclegoal, nob,
                            trials, seed ^ 0xabcdefULL, lat_stats, &sink);
        }
        (void)sink;
    }

    if (json_out) {
        printf("{\"family\":\"%s\",\"op\":\"%s\",\"counter\":\"%s\",\"is_fallback_ns\":%d,"
               "\"tsc_ghz\":%.6f,\"tsc_per_core_cycle\":%.6f,\"est_core_ghz\":%.6f,"
               "\"read_overhead\":%" PRIu64 ",\"nob\":%zu,\"cycle_goal\":%" PRIu64 ","
               "\"parity_iters\":%zu,\"results\":[",
               fam_name, op_name, timer.source, timer.is_fallback_ns,
               timer.tsc_ghz, timer.tsc_per_core_cycle, timer.est_core_ghz,
               timer.read_overhead, nob, cyclegoal, parity_iters);
        for (size_t c = 0; c < n_cands; c++) {
            double tput_core = (timer.tsc_per_core_cycle > 0.0)
                                   ? (tput_stats[c].median_cycles / timer.tsc_per_core_cycle)
                                   : tput_stats[c].median_cycles;
            double lat_core = (timer.tsc_per_core_cycle > 0.0)
                                  ? (lat_stats[c].median_cycles / timer.tsc_per_core_cycle)
                                  : lat_stats[c].median_cycles;
            printf("%s{\"label\":\"%s\",\"parity_ok\":%s,\"alias_ok\":%s,\"parity_checked\":%zu,"
                   "\"tput\":{\"bs\":%zu,\"median_cycles\":%.4f,\"est_core_cycles\":%.4f,"
                   "\"min_cycles\":%.4f,\"max_cycles\":%.4f,\"mad_cycles\":%.4f,"
                   "\"median_ns\":%.4f,\"median_batch_cycles\":%.1f},"
                   "\"lat\":{\"bs\":%zu,\"median_cycles\":%.4f,\"est_core_cycles\":%.4f,"
                   "\"min_cycles\":%.4f,\"max_cycles\":%.4f,\"mad_cycles\":%.4f,"
                   "\"median_ns\":%.4f,\"median_batch_cycles\":%.1f}}",
                   c ? "," : "",
                   cands[c].label,
                   cands[c].parity_ok ? "true" : "false",
                   cands[c].alias_ok ? "true" : "false",
                   cands[c].parity_checked,
                   tput_stats[c].batch_size, tput_stats[c].median_cycles, tput_core,
                   tput_stats[c].min_cycles, tput_stats[c].max_cycles, tput_stats[c].mad_cycles,
                   tput_stats[c].median_ns, tput_stats[c].median_batch_cycles,
                   lat_stats[c].batch_size, lat_stats[c].median_cycles, lat_core,
                   lat_stats[c].min_cycles, lat_stats[c].max_cycles, lat_stats[c].mad_cycles,
                   lat_stats[c].median_ns, lat_stats[c].median_batch_cycles);
        }
        printf("]}\n");
    } else {
        printf("[%s:%s] counter=%s tsc_ghz=%.3f tsc_per_core=%.4f est_core_ghz=%.3f nob=%zu goal=%" PRIu64 "\n",
               fam_name, op_name, timer.source, timer.tsc_ghz, timer.tsc_per_core_cycle,
               timer.est_core_ghz, nob, cyclegoal);
        for (size_t c = 0; c < n_cands; c++) {
            printf("  %-42s parity=%s(%zu)",
                   cands[c].label,
                   do_parity ? (cands[c].parity_ok ? "PASS" : "FAIL") : "SKIP",
                   cands[c].parity_checked);
            if (do_bench && want_tput) {
                printf(" tput=%.2f cy (bs=%zu, min=%.2f, ns=%.2f)",
                       tput_stats[c].median_cycles, tput_stats[c].batch_size,
                       tput_stats[c].min_cycles, tput_stats[c].median_ns);
            }
            if (do_bench && want_lat) {
                printf(" lat=%.2f cy (bs=%zu, min=%.2f)",
                       lat_stats[c].median_cycles, lat_stats[c].batch_size,
                       lat_stats[c].min_cycles);
            }
            printf("\n");
        }
    }

    fiat_timer_close(&timer);
#ifdef HAVE_OPENSSL_LIBCRYPTO
    for (int i = 0; i < 8; i++) {
        if (ossl_ctx.ta[i]) BN_free(ossl_ctx.ta[i]);
        if (ossl_ctx.tb[i]) BN_free(ossl_ctx.tb[i]);
        if (ossl_ctx.to[i]) BN_free(ossl_ctx.to[i]);
    }
    if (ossl_ctx.lb0) BN_free(ossl_ctx.lb0);
    if (ossl_ctx.lb1) BN_free(ossl_ctx.lb1);
    if (ossl_ctx.lk) BN_free(ossl_ctx.lk);
    if (ossl_ctx.mont) BN_MONT_CTX_free(ossl_ctx.mont);
    if (ossl_ctx.ctx) BN_CTX_free(ossl_ctx.ctx);
#endif
    for (size_t c = 0; c < n_cands; c++) {
        if (cands[c].dl_handle) dlclose(cands[c].dl_handle);
    }
    return parity_pass_all ? 0 : 1;
}
