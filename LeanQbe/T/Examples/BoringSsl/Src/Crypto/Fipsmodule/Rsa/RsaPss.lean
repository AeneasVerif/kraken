/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Src.Header
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Upstream BoringSSL RSA-PSS Verify & X.509 RSA SPKI (`Src.Crypto.Fipsmodule.Rsa.RsaPss`)

Mirrors upstream BoringSSL (`22d599422c6e4274dd252b4cfebfbe98b529cef2`) across `29` DOIT-safe
C++0 functions (`<= 6` params, `0` heap, `0` division, peak stack `3,152` B `< 4,096` B):
- Multi-limb `64`-bit Montgomery arithmetic (`2048`/`3072`/`4096`-bit moduli, branchless
  `bssl_rsa_mul64_128`, 5-step Newton-Hensel `bssl_rsa_mont_n0`, repeated-doubling
  `bssl_rsa_mont_r2`, CIOS `bssl_rsa_mont_mul`, public-exponent `bssl_rsa_mod_exp_pub`).
- Big-endian byte/limb codecs, `bssl_rsa_check_public_key`, and `bssl_rsa_verify_raw`.
- SHA-512 streaming wrappers over `CryptoBase` `SHA512_{Init,Update,Final}`, unified digest
  dispatch, `bssl_pkcs1_mgf1`, and `bssl_rsa_verify_pkcs1_pss_mgf1` (SHA-256 `0x0804`,
  SHA-384 `0x0805`, SHA-512 `0x0806`, strict `sLen == hLen` + `emBits = mod_bits - 1`).
- Strict DER `RSAPublicKey` (`bssl_rsa_parse_public_key_der`), X.509 RSA SPKI
  (`bssl_rsa_parse_spki_der`, OID `1.2.840.113549.1.1.1` + `NULL`), and TLS 1.3
  `CertificateVerify` verifier (`bssl_rsa_pss_verify_tls13_cv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_rsa_pss "
#include \"bssl_tls13.hpp\"

static constexpr u32 BSSL_RSA_HASH_SHA256 = 0u;
static constexpr u32 BSSL_RSA_HASH_SHA384 = 1u;
static constexpr u32 BSSL_RSA_HASH_SHA512 = 2u;

static constexpr u16 BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID = 0x0804u;
static constexpr u16 BSSL_SIGN_RSA_PSS_RSAE_SHA384_ID = 0x0805u;
static constexpr u16 BSSL_SIGN_RSA_PSS_RSAE_SHA512_ID = 0x0806u;

static constexpr size_t BSSL_RSA_MAX_LIMBS = 64ULL;
static constexpr size_t BSSL_RSA_MAX_BYTES = 512ULL;
static constexpr u32 BSSL_RSA_MIN_BITS = 2048u;
static constexpr u32 BSSL_RSA_MAX_BITS = 4096u;

struct BSSL_RSA_PUBKEY {
  u64 n[64];
  u64 e;
  u32 n_bits;
  u32 n_limbs;
};

static_assert(sizeof(BSSL_RSA_PUBKEY) == 528ULL, \"BSSL_RSA_PUBKEY must be 528 bytes\");

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
i32 bssl_der_get_tlv(CBS *cbs, u8 expected_tag, CBS *out);
void bssl_md_sha256_init(u8 *raw_ctx);
void bssl_md_sha256_update(u8 *raw_ctx, const u8 *data, size_t len);
void bssl_md_sha256_final(u8 *out32, u8 *raw_ctx);
void bssl_md_sha384_init(u8 *raw_ctx);
void bssl_md_sha384_update(u8 *raw_ctx, const u8 *data, size_t len);
void bssl_md_sha384_final(u8 *out48, u8 *raw_ctx);
i32 SHA512_Init(u8 *sha208);
i32 SHA512_Update(u8 *sha208, const u8 *data, size_t len, const u64 *k640, u64 *w128);
i32 SHA512_Final(u8 *out64, u8 *sha208, const u64 *k640, u64 *w128);
void sha512_init_k(u8 *k640);
}

static const u8 k_rsa_pss_zeroes[8] = {
  0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u
};

static const u8 k_oid_rsa_encryption[9] = {
  0x2au, 0x86u, 0x48u, 0x86u, 0xf7u, 0x0du, 0x01u, 0x01u, 0x01u
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :bn_mod_mul_montgomery_small (L352-L380)
extern \"C\" u64 bssl_rsa_mul64_128(u64 a, u64 b, u64 *out_hi) {
  u64 a0 = a & 0xffffffffULL;
  u64 a1 = a >> 32;
  u64 b0 = b & 0xffffffffULL;
  u64 b1 = b >> 32;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
  u64 lo = (p00 & 0xffffffffULL) | (mid << 32);
  u64 hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
  *out_hi = hi;
  return lo;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery_inv.cc.inc
//   :bn_neg_inv_mod_u64 (L84-L120)
extern \"C\" u64 bssl_rsa_mont_n0(u64 n0_limb) {
  u64 y = n0_limb;
  y = y * (2ULL - n0_limb * y);
  y = y * (2ULL - n0_limb * y);
  y = y * (2ULL - n0_limb * y);
  y = y * (2ULL - n0_limb * y);
  y = y * (2ULL - n0_limb * y);
  return 0ULL - y;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/cmp.cc.inc
//   :bn_cmp_words_consttime (L1-L80)
extern \"C\" i32 bssl_rsa_limbs_ge(const u64 *a, const u64 *b, size_t k) {
  size_t i = k;
  while (i > 0ULL) {
    i = i - 1ULL;
    if (a[i] > b[i]) return 1;
    if (a[i] < b[i]) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/add.cc.inc
//   :bn_sub_words (L190-L230)
extern \"C\" u64 bssl_rsa_limbs_sub_raw(u64 *out, const u64 *a, const u64 *b, size_t k) {
  u64 borrow = 0ULL;
  for (size_t i = 0ULL; i < k; i++) {
    u64 ai = a[i];
    u64 bi = b[i];
    u64 d1 = ai - bi;
    u64 b1 = (ai < bi) ? 1ULL : 0ULL;
    u64 d2 = d1 - borrow;
    u64 b2 = (d1 < borrow) ? 1ULL : 0ULL;
    out[i] = d2;
    borrow = b1 | b2;
  }
  return borrow;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :BN_MONT_CTX_set (L121-L147)
extern \"C\" void bssl_rsa_limbs_double_mod(u64 *r, const u64 *n, size_t k) {
  u64 carry = 0ULL;
  for (size_t i = 0ULL; i < k; i++) {
    u64 v = r[i];
    r[i] = (v << 1) | carry;
    carry = v >> 63;
  }
  if (carry != 0ULL || bssl_rsa_limbs_ge(r, n, k) != 0) {
    bssl_rsa_limbs_sub_raw(r, r, n, k);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :BN_MONT_CTX_set (L121-L147)
extern \"C\" void bssl_rsa_mont_r2(u64 *rr, const u64 *n, size_t k) {
  for (size_t i = 0ULL; i < k; i++) {
    rr[i] = 0ULL;
  }
  if (k == 0ULL) return;
  rr[0] = 1ULL;
  size_t steps = k << 7;
  for (size_t s = 0ULL; s < steps; s++) {
    bssl_rsa_limbs_double_mod(rr, n, k);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :bn_from_montgomery_in_place (L190-L216)
static void rsa_cios_mul_add(u64 *t, const u64 *b, u64 ai, size_t k) {
  u64 c = 0ULL;
  for (size_t j = 0ULL; j < k; j++) {
    u64 hi = 0ULL;
    u64 lo = bssl_rsa_mul64_128(ai, b[j], &hi);
    u64 tj = t[j];
    u64 s1 = tj + lo;
    u64 c1 = (s1 < tj) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;
    u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    t[j] = s2;
    c = hi + c1 + c2;
  }
  u64 tk = t[k];
  u64 sk = tk + c;
  u64 ck = (sk < tk) ? 1ULL : 0ULL;
  t[k] = sk;
  t[k + 1ULL] = t[k + 1ULL] + ck;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :bn_from_montgomery_in_place (L190-L216)
static void rsa_cios_reduce_step(u64 *t, const u64 *n, u64 n0, size_t k) {
  u64 m = t[0] * n0;
  u64 hi0 = 0ULL;
  u64 lo0 = bssl_rsa_mul64_128(m, n[0], &hi0);
  u64 t0 = t[0];
  u64 s0 = t0 + lo0;
  u64 c0 = (s0 < t0) ? 1ULL : 0ULL;
  u64 c = hi0 + c0;
  for (size_t j = 1ULL; j < k; j++) {
    u64 hi = 0ULL;
    u64 lo = bssl_rsa_mul64_128(m, n[j], &hi);
    u64 tj = t[j];
    u64 s1 = tj + lo;
    u64 c1 = (s1 < tj) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;
    u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    t[j - 1ULL] = s2;
    c = hi + c1 + c2;
  }
  u64 tk = t[k];
  u64 sk = tk + c;
  u64 ck = (sk < tk) ? 1ULL : 0ULL;
  t[k - 1ULL] = sk;
  t[k] = t[k + 1ULL] + ck;
  t[k + 1ULL] = 0ULL;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :bn_mod_mul_montgomery_small (L352-L380)
extern \"C\" void bssl_rsa_mont_mul(u64 *out, const u64 *a, const u64 *b,
                                  const u64 *n, u64 n0, size_t k) {
  u64 t[66];
  for (size_t i = 0ULL; i < k + 2ULL; i++) {
    t[i] = 0ULL;
  }
  for (size_t i = 0ULL; i < k; i++) {
    rsa_cios_mul_add(&t[0], b, a[i], k);
    rsa_cios_reduce_step(&t[0], n, n0, k);
  }
  if (t[k] != 0ULL || bssl_rsa_limbs_ge(&t[0], n, k) != 0) {
    bssl_rsa_limbs_sub_raw(out, &t[0], n, k);
  } else {
    for (size_t i = 0ULL; i < k; i++) {
      out[i] = t[i];
    }
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/exponentiation.cc.inc
//   :BN_mod_exp_mont (L129-L260)
extern \"C\" i32 bssl_rsa_mod_exp_pub(u64 *out, const u64 *base, const u64 *n,
                                      u64 e, size_t k) {
  if (out == nullptr || base == nullptr || n == nullptr) return 0;
  if (k < 32ULL || k > BSSL_RSA_MAX_LIMBS) return 0;
  if ((n[0] & 1ULL) == 0ULL) return 0;
  if (e < 3ULL || (e & 1ULL) == 0ULL || e > 0xffffffffULL) return 0;
  if (bssl_rsa_limbs_ge(base, n, k) != 0) return 0;

  u64 rr[64];
  u64 base_m[64];
  u64 acc[64];
  u64 n0 = bssl_rsa_mont_n0(n[0]);
  bssl_rsa_mont_r2(&rr[0], n, k);
  bssl_rsa_mont_mul(&base_m[0], base, &rr[0], n, n0, k);
  for (size_t i = 0ULL; i < k; i++) {
    acc[i] = base_m[i];
  }

  if (e == 65537ULL) {
    for (size_t s = 0ULL; s < 16ULL; s++) {
      bssl_rsa_mont_mul(&acc[0], &acc[0], &acc[0], n, n0, k);
    }
    bssl_rsa_mont_mul(&acc[0], &acc[0], &base_m[0], n, n0, k);
  } else {
    u32 top = 31u;
    while (top > 0u && ((e >> top) & 1ULL) == 0ULL) {
      top = top - 1u;
    }
    u32 bit = top;
    while (bit > 0u) {
      bit = bit - 1u;
      bssl_rsa_mont_mul(&acc[0], &acc[0], &acc[0], n, n0, k);
      if (((e >> bit) & 1ULL) != 0ULL) {
        bssl_rsa_mont_mul(&acc[0], &acc[0], &base_m[0], n, n0, k);
      }
    }
  }

  for (size_t i = 0ULL; i < k; i++) {
    rr[i] = 0ULL;
  }
  rr[0] = 1ULL;
  bssl_rsa_mont_mul(out, &acc[0], &rr[0], n, n0, k);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/bytes.cc.inc
//   :bn_big_endian_to_words (L1-L90)
extern \"C\" i32 bssl_rsa_bytes_to_limbs(u64 *out, size_t k, const u8 *in, size_t in_len) {
  if (out == nullptr || k == 0ULL || k > BSSL_RSA_MAX_LIMBS) return 0;
  if (in_len > (k << 3)) return 0;
  if (in_len > 0ULL && in == nullptr) return 0;
  for (size_t i = 0ULL; i < k; i++) {
    out[i] = 0ULL;
  }
  for (size_t i = 0ULL; i < in_len; i++) {
    size_t rev = in_len - 1ULL - i;
    size_t limb_idx = rev >> 3;
    u64 shift = static_cast<u64>((rev & 7ULL) << 3);
    out[limb_idx] = out[limb_idx] | (static_cast<u64>(in[i]) << shift);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/bytes.cc.inc
//   :bn_words_to_big_endian (L91-L150)
extern \"C\" void bssl_rsa_limbs_to_bytes(u8 *out, size_t out_len, const u64 *in, size_t k) {
  for (size_t i = 0ULL; i < out_len; i++) {
    size_t rev = out_len - 1ULL - i;
    size_t limb_idx = rev >> 3;
    u64 shift = static_cast<u64>((rev & 7ULL) << 3);
    u64 w = (limb_idx < k) ? in[limb_idx] : 0ULL;
    out[i] = static_cast<u8>((w >> shift) & 0xffULL);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/rsa/rsa_impl.cc.inc
//   :rsa_check_public_key (L42-L110)
extern \"C\" i32 bssl_rsa_check_public_key(const BSSL_RSA_PUBKEY *pub) {
  if (pub == nullptr) return 0;
  if (pub->n_bits < BSSL_RSA_MIN_BITS || pub->n_bits > BSSL_RSA_MAX_BITS) return 0;
  u32 expected_limbs = (pub->n_bits + 63u) >> 6;
  if (pub->n_limbs != expected_limbs) return 0;
  if ((pub->n[0] & 1ULL) == 0ULL) return 0;
  if (pub->e < 3ULL || (pub->e & 1ULL) == 0ULL || pub->e > 0xffffffffULL) return 0;

  u32 top_bit = (pub->n_bits - 1u) & 63u;
  u64 top_limb = pub->n[expected_limbs - 1u];
  if (((top_limb >> top_bit) & 1ULL) == 0ULL) return 0;
  if (top_bit < 63u && (top_limb >> (top_bit + 1u)) != 0ULL) return 0;
  for (size_t i = static_cast<size_t>(expected_limbs); i < BSSL_RSA_MAX_LIMBS; i++) {
    if (pub->n[i] != 0ULL) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/rsa/rsa_impl.cc.inc
//   :rsa_verify_raw_no_self_test (L286-L380)
extern \"C\" i32 bssl_rsa_verify_raw(const BSSL_RSA_PUBKEY *pub, u8 *out_em, size_t em_cap,
                                     const u8 *sig, size_t sig_len) {
  if (pub == nullptr || out_em == nullptr || sig == nullptr) return 0;
  if (!bssl_rsa_check_public_key(pub)) return 0;
  size_t mod_bytes = static_cast<size_t>((pub->n_bits + 7u) >> 3);
  if (sig_len != mod_bytes || em_cap < mod_bytes) return 0;
  size_t k = static_cast<size_t>(pub->n_limbs);

  u64 limbs[64];
  if (!bssl_rsa_bytes_to_limbs(&limbs[0], k, sig, sig_len)) return 0;
  if (bssl_rsa_limbs_ge(&limbs[0], &pub->n[0], k) != 0) return 0;
  if (!bssl_rsa_mod_exp_pub(&limbs[0], &limbs[0], &pub->n[0], pub->e, k)) return 0;
  bssl_rsa_limbs_to_bytes(out_em, mod_bytes, &limbs[0], k);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digests.cc.inc
//   :EVP_sha512 (L150-L175)
extern \"C\" void bssl_md_sha512_init(u8 *raw_ctx) {
  SHA512_Init(raw_ctx);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha512.cc.inc
//   :BCM_sha512_update (L125-L170)
extern \"C\" void bssl_md_sha512_update(u8 *raw_ctx, const u8 *data, size_t len) {
  if (len == 0ULL) return;
  u64 kbuf[80];
  u64 wbuf[16];
  sha512_init_k(reinterpret_cast<u8 *>(&kbuf[0]));
  SHA512_Update(raw_ctx, data, len, &kbuf[0], &wbuf[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&kbuf[0]), 640ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&wbuf[0]), 128ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha512.cc.inc
//   :BCM_sha512_final (L171-L220)
extern \"C\" void bssl_md_sha512_final(u8 *out64, u8 *raw_ctx) {
  u64 kbuf[80];
  u64 wbuf[16];
  sha512_init_k(reinterpret_cast<u8 *>(&kbuf[0]));
  SHA512_Final(out64, raw_ctx, &kbuf[0], &wbuf[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&kbuf[0]), 640ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&wbuf[0]), 128ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digest.cc.inc
//   :EVP_MD_size (L1-L80)
extern \"C\" size_t bssl_rsa_hash_len(u32 hash_id) {
  if (hash_id == BSSL_RSA_HASH_SHA256) return 32ULL;
  if (hash_id == BSSL_RSA_HASH_SHA384) return 48ULL;
  if (hash_id == BSSL_RSA_HASH_SHA512) return 64ULL;
  return 0ULL;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_privkey.cc
//   :kSignatureAlgorithms (L60-L120)
extern \"C\" i32 bssl_rsa_tls13_scheme_to_hash(u16 sig_alg, u32 *out_hash_id) {
  if (out_hash_id == nullptr) return 0;
  if (sig_alg == BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID) {
    *out_hash_id = BSSL_RSA_HASH_SHA256;
    return 1;
  }
  if (sig_alg == BSSL_SIGN_RSA_PSS_RSAE_SHA384_ID) {
    *out_hash_id = BSSL_RSA_HASH_SHA384;
    return 1;
  }
  if (sig_alg == BSSL_SIGN_RSA_PSS_RSAE_SHA512_ID) {
    *out_hash_id = BSSL_RSA_HASH_SHA512;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digest.cc.inc
//   :EVP_DigestInit_ex (L100-L160)
static i32 rsa_hash_init(u32 hash_id, u8 *ctx208) {
  if (hash_id == BSSL_RSA_HASH_SHA256) {
    bssl_md_sha256_init(ctx208);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA384) {
    bssl_md_sha384_init(ctx208);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA512) {
    bssl_md_sha512_init(ctx208);
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digest.cc.inc
//   :EVP_DigestUpdate (L161-L180)
static i32 rsa_hash_update(u32 hash_id, u8 *ctx208, const u8 *data, size_t len) {
  if (hash_id == BSSL_RSA_HASH_SHA256) {
    bssl_md_sha256_update(ctx208, data, len);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA384) {
    bssl_md_sha384_update(ctx208, data, len);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA512) {
    bssl_md_sha512_update(ctx208, data, len);
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digest.cc.inc
//   :EVP_DigestFinal_ex (L181-L215)
static i32 rsa_hash_final(u32 hash_id, u8 *out64, u8 *ctx208) {
  if (hash_id == BSSL_RSA_HASH_SHA256) {
    bssl_md_sha256_final(out64, ctx208);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA384) {
    bssl_md_sha384_final(out64, ctx208);
    return 1;
  }
  if (hash_id == BSSL_RSA_HASH_SHA512) {
    bssl_md_sha512_final(out64, ctx208);
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/rsa/padding.cc.inc
//   :PKCS1_MGF1 (L123-L164)
extern \"C\" i32 bssl_pkcs1_mgf1(u8 *out, size_t out_len, const u8 *seed,
                                 size_t seed_len, u32 hash_id) {
  size_t md_len = bssl_rsa_hash_len(hash_id);
  if (md_len == 0ULL) return 0;
  if (out_len > 0ULL && out == nullptr) return 0;
  if (seed_len > 0ULL && seed == nullptr) return 0;

  u8 ctx[208];
  u8 counter[4];
  u8 digest[64];
  size_t pos = 0ULL;
  size_t rem = out_len;
  u32 ctr = 0u;
  while (rem > 0ULL) {
    counter[0] = static_cast<u8>((ctr >> 24) & 0xffu);
    counter[1] = static_cast<u8>((ctr >> 16) & 0xffu);
    counter[2] = static_cast<u8>((ctr >> 8) & 0xffu);
    counter[3] = static_cast<u8>(ctr & 0xffu);
    rsa_hash_init(hash_id, &ctx[0]);
    rsa_hash_update(hash_id, &ctx[0], seed, seed_len);
    rsa_hash_update(hash_id, &ctx[0], &counter[0], 4ULL);
    if (md_len <= rem) {
      rsa_hash_final(hash_id, out + pos, &ctx[0]);
      pos = pos + md_len;
      rem = rem - md_len;
    } else {
      rsa_hash_final(hash_id, &digest[0], &ctx[0]);
      bssl_memcpy_u8(out + pos, &digest[0], rem);
      rem = 0ULL;
    }
    ctr = ctr + 1u;
  }
  bssl_memzero_u8(&digest[0], 64ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/rsa/padding.cc.inc
//   :RSA_verify_PKCS1_PSS_mgf1 (L168-L265)
extern \"C\" i32 bssl_rsa_verify_pkcs1_pss_mgf1(u32 mod_bits, u32 hash_id,
                                                const u8 *mhash, size_t mhash_len,
                                                const u8 *em, size_t em_len) {
  if (mod_bits < BSSL_RSA_MIN_BITS || mod_bits > BSSL_RSA_MAX_BITS) return 0;
  size_t h_len = bssl_rsa_hash_len(hash_id);
  if (h_len == 0ULL || mhash == nullptr || em == nullptr) return 0;
  if (mhash_len != h_len) return 0;
  size_t expected_em_len = static_cast<size_t>((mod_bits + 7u) >> 3);
  if (em_len != expected_em_len) return 0;

  u32 ms_bits = (mod_bits - 1u) & 7u;
  u8 top_mask = static_cast<u8>(0xffu << ms_bits);
  if ((em[0] & top_mask) != 0u) return 0;
  if (ms_bits == 0u) {
    em = em + 1;
    em_len = em_len - 1ULL;
  }
  if (em_len < (h_len << 1) + 2ULL) return 0;
  if (em[em_len - 1ULL] != 0xbcu) return 0;

  size_t masked_db_len = em_len - h_len - 1ULL;
  const u8 *h_ptr = em + masked_db_len;
  u8 db[512];
  u8 h_buf[64];
  bssl_memcpy_u8(&h_buf[0], h_ptr, h_len);
  if (!bssl_pkcs1_mgf1(&db[0], masked_db_len, &h_buf[0], h_len, hash_id)) return 0;
  for (size_t i = 0ULL; i < masked_db_len; i++) {
    db[i] = db[i] ^ em[i];
  }
  if (ms_bits != 0u) {
    db[0] = db[0] & static_cast<u8>(0xffu >> (8u - ms_bits));
  }

  size_t ps_len = masked_db_len - h_len - 1ULL;
  for (size_t i = 0ULL; i < ps_len; i++) {
    if (db[i] != 0u) return 0;
  }
  if (db[ps_len] != 0x01u) return 0;

  u8 ctx[208];
  u8 h_prime[64];
  u8 zeroes[8];
  bssl_memcpy_u8(&zeroes[0], &k_rsa_pss_zeroes[0], 8ULL);
  rsa_hash_init(hash_id, &ctx[0]);
  rsa_hash_update(hash_id, &ctx[0], &zeroes[0], 8ULL);
  rsa_hash_update(hash_id, &ctx[0], mhash, h_len);
  rsa_hash_update(hash_id, &ctx[0], &db[ps_len + 1ULL], h_len);
  rsa_hash_final(hash_id, &h_prime[0], &ctx[0]);

  u64 eq = bssl_ct_memeq(&h_prime[0], h_ptr, h_len);
  return (eq == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_is_valid_asn1_integer (L710-L732)
extern \"C\" i32 bssl_rsa_parse_der_uint_bytes(CBS *cbs, CBS *out_val) {
  if (cbs == nullptr || out_val == nullptr) return 0;
  CBS raw;
  if (!bssl_der_get_tlv(cbs, 0x02u, &raw) || raw.len == 0ULL) return 0;
  u8 b0 = raw.data[0];
  if ((b0 & 0x80u) != 0u) return 0;
  if (raw.len >= 2ULL && b0 == 0x00u) {
    if ((raw.data[1] & 0x80u) == 0u) return 0;
    out_val->data = raw.data + 1;
    out_val->len = raw.len - 1ULL;
    return 1;
  }
  out_val->data = raw.data;
  out_val->len = raw.len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/rsa/rsa_asn1.cc
//   :RSA_parse_public_key (L60-L94)
extern \"C\" i32 bssl_rsa_parse_public_key_der(const u8 *der, size_t der_len,
                                               BSSL_RSA_PUBKEY *out_pub) {
  if (der == nullptr || out_pub == nullptr) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(out_pub), 528ULL);

  CBS top;
  top.data = der;
  top.len = der_len;
  CBS seq;
  if (!bssl_der_get_tlv(&top, 0x30u, &seq) || top.len != 0ULL) return 0;

  CBS n_val;
  CBS e_val;
  if (!bssl_rsa_parse_der_uint_bytes(&seq, &n_val)) return 0;
  if (!bssl_rsa_parse_der_uint_bytes(&seq, &e_val)) return 0;
  if (seq.len != 0ULL) return 0;

  if (n_val.len == 0ULL || n_val.len > BSSL_RSA_MAX_BYTES) return 0;
  u8 top_byte = n_val.data[0];
  if (top_byte == 0u) return 0;
  u32 top_bits = 0u;
  u8 tmp = top_byte;
  while (tmp != 0u) {
    top_bits = top_bits + 1u;
    tmp = static_cast<u8>(tmp >> 1);
  }
  u32 n_bits = static_cast<u32>((n_val.len - 1ULL) << 3) + top_bits;
  if (n_bits < BSSL_RSA_MIN_BITS || n_bits > BSSL_RSA_MAX_BITS) return 0;
  u32 n_limbs = (n_bits + 63u) >> 6;

  if (e_val.len == 0ULL || e_val.len > 4ULL) return 0;
  u64 e_num = 0ULL;
  for (size_t i = 0ULL; i < e_val.len; i++) {
    e_num = (e_num << 8) | static_cast<u64>(e_val.data[i]);
  }

  if (!bssl_rsa_bytes_to_limbs(&out_pub->n[0], static_cast<size_t>(n_limbs),
                               n_val.data, n_val.len)) {
    return 0;
  }
  out_pub->e = e_num;
  out_pub->n_bits = n_bits;
  out_pub->n_limbs = n_limbs;
  if (!bssl_rsa_check_public_key(out_pub)) {
    bssl_memzero_u8(reinterpret_cast<u8 *>(out_pub), 528ULL);
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_signed_data.cc
//   :ParsePublicKey (L86-L169)
extern \"C\" i32 bssl_rsa_parse_spki_der(const u8 *spki_der, size_t spki_len,
                                         BSSL_RSA_PUBKEY *out_pub) {
  if (spki_der == nullptr || out_pub == nullptr) return 0;
  CBS top;
  top.data = spki_der;
  top.len = spki_len;
  CBS spki;
  if (!bssl_der_get_tlv(&top, 0x30u, &spki) || top.len != 0ULL) return 0;

  CBS alg;
  CBS oid;
  CBS null_p;
  if (!bssl_der_get_tlv(&spki, 0x30u, &alg)) return 0;
  if (!bssl_der_get_tlv(&alg, 0x06u, &oid)) return 0;
  if (oid.len != 9ULL) return 0;
  if (bssl_ct_memeq(oid.data, &k_oid_rsa_encryption[0], 9ULL) != 1ULL) return 0;
  if (!bssl_der_get_tlv(&alg, 0x05u, &null_p) || null_p.len != 0ULL || alg.len != 0ULL) {
    return 0;
  }

  CBS bits;
  if (!bssl_der_get_tlv(&spki, 0x03u, &bits) || spki.len != 0ULL) return 0;
  if (bits.len < 2ULL || bits.data[0] != 0u) return 0;
  return bssl_rsa_parse_public_key_der(bits.data + 1, bits.len - 1ULL, out_pub);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/rsa/padding.cc.inc
//   :RSA_verify_PKCS1_PSS_mgf1 (L168-L265)
extern \"C\" i32 bssl_rsa_pss_verify_hash(const BSSL_RSA_PUBKEY *pub, u32 hash_id,
                                          const u8 *mhash, size_t mhash_len,
                                          const u8 *sig, size_t sig_len) {
  if (pub == nullptr || mhash == nullptr || sig == nullptr) return 0;
  u8 em[512];
  if (!bssl_rsa_verify_raw(pub, &em[0], BSSL_RSA_MAX_BYTES, sig, sig_len)) return 0;
  size_t mod_bytes = static_cast<size_t>((pub->n_bits + 7u) >> 3);
  return bssl_rsa_verify_pkcs1_pss_mgf1(pub->n_bits, hash_id, mhash, mhash_len,
                                        &em[0], mod_bytes);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_process_certificate_verify (L365-L407)
extern \"C\" i32 bssl_rsa_pss_verify_tls13_cv(const BSSL_RSA_PUBKEY *pub, u16 sig_alg,
                                              const u8 *cv_input, size_t cv_input_len,
                                              const u8 *sig, size_t sig_len) {
  if (pub == nullptr || sig == nullptr) return 0;
  if (cv_input_len > 0ULL && cv_input == nullptr) return 0;
  u32 hash_id = 0u;
  if (!bssl_rsa_tls13_scheme_to_hash(sig_alg, &hash_id)) return 0;
  size_t h_len = bssl_rsa_hash_len(hash_id);

  u8 ctx[208];
  u8 mhash[64];
  rsa_hash_init(hash_id, &ctx[0]);
  if (cv_input_len > 0ULL) {
    rsa_hash_update(hash_id, &ctx[0], cv_input, cv_input_len);
  }
  rsa_hash_final(hash_id, &mhash[0], &ctx[0]);
  return bssl_rsa_pss_verify_hash(pub, hash_id, &mhash[0], h_len, sig, sig_len);
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
