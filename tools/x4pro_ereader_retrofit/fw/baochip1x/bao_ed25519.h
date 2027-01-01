/*
 * bao_ed25519.h — Freestanding RFC 8032 Ed25519 & SHA-512 for Baochip-1x Rev K Secure Boot
 *
 * Zero libc / zero heap / constant-time field & silicon-verified 4-word comparison primitives.
 * Verified against official RFC 8032 Section 7.1 Test Vectors.
 */

#ifndef BAO_ED25519_H
#define BAO_ED25519_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define BAO_SHA512_DIGEST_LEN  64u
#define BAO_ED25519_SEED_LEN   32u
#define BAO_ED25519_PUBKEY_LEN 32u
#define BAO_ED25519_SIG_LEN    64u

typedef struct {
    uint64_t state[8];
    uint64_t bitlen_lo;
    uint64_t bitlen_hi;
    uint8_t  buf[128];
    size_t   buf_len;
} bao_sha512_ctx_t;

/* Streaming SHA-512 (FIPS 180-4) */
void bao_sha512_init(bao_sha512_ctx_t *ctx);
void bao_sha512_update(bao_sha512_ctx_t *ctx, const uint8_t *data, size_t len);
void bao_sha512_final(bao_sha512_ctx_t *ctx, uint8_t out[BAO_SHA512_DIGEST_LEN]);
void bao_sha512(const uint8_t *data, size_t len, uint8_t out[BAO_SHA512_DIGEST_LEN]);

/* Constant-time 32-byte comparison backed by silicon-verified ctEq4WordsKernel (M8 Kernel 5) */
bool bao_ct_eq32(const uint8_t a[32], const uint8_t b[32]);

/* Constant-time byte comparison, zero-region & Ed25519 small-order/identity point check (NEW-12) */
bool bao_ct_memeq(const uint8_t *a, const uint8_t *b, size_t len);
bool bao_ct_is_zero(const uint8_t *buf, size_t len);
bool bao_ed25519_is_small_order_point(const uint8_t pt_bytes[BAO_ED25519_PUBKEY_LEN]);

/* RFC 8032 §5.1 Ed25519ph prehashed verification over a 64-byte SHA-512 digest (empty context) */
bool bao_ed25519_verify_prehashed(const uint8_t sig[BAO_ED25519_SIG_LEN],
                                  const uint8_t sha512_digest[BAO_SHA512_DIGEST_LEN],
                                  const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

/* RFC 8032 PureEdDSA Ed25519 signature verification (single buffer, 2-part, or 3-part streaming) */
bool bao_ed25519_verify(const uint8_t sig[BAO_ED25519_SIG_LEN],
                        const uint8_t *msg, size_t msg_len,
                        const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

bool bao_ed25519_verify_parts(const uint8_t sig[BAO_ED25519_SIG_LEN],
                              const uint8_t *part1, size_t len1,
                              const uint8_t *part2, size_t len2,
                              const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

bool bao_ed25519_verify_parts3(const uint8_t sig[BAO_ED25519_SIG_LEN],
                               const uint8_t *part1, size_t len1,
                               const uint8_t *part2, size_t len2,
                               const uint8_t *part3, size_t len3,
                               const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

#if defined(BAO_HOST_MOCK)
/* RFC 8032 Ed25519 & Ed25519ph key derivation & signing (strictly host-test only; device holds ZERO private keys!) */
void bao_ed25519_derive_pubkey(uint8_t pubkey[BAO_ED25519_PUBKEY_LEN],
                               const uint8_t seed[BAO_ED25519_SEED_LEN]);

void bao_ed25519ph_sign(uint8_t sig[BAO_ED25519_SIG_LEN],
                        const uint8_t *msg, size_t msg_len,
                        const uint8_t seed[BAO_ED25519_SEED_LEN],
                        const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

void bao_ed25519_sign_parts3(uint8_t sig[BAO_ED25519_SIG_LEN],
                             const uint8_t *part1, size_t len1,
                             const uint8_t *part2, size_t len2,
                             const uint8_t *part3, size_t len3,
                             const uint8_t seed[BAO_ED25519_SEED_LEN],
                             const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

void bao_ed25519_sign_parts(uint8_t sig[BAO_ED25519_SIG_LEN],
                            const uint8_t *part1, size_t len1,
                            const uint8_t *part2, size_t len2,
                            const uint8_t seed[BAO_ED25519_SEED_LEN],
                            const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);

void bao_ed25519_sign(uint8_t sig[BAO_ED25519_SIG_LEN],
                      const uint8_t *msg, size_t msg_len,
                      const uint8_t seed[BAO_ED25519_SEED_LEN],
                      const uint8_t pubkey[BAO_ED25519_PUBKEY_LEN]);
#endif

#ifdef __cplusplus
}
#endif

#endif /* BAO_ED25519_H */
