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
# Upstream BoringSSL ECDSA-P256 (`0x0403`) Sign/Verify, DER, & X.509 Hooks
(`BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa`)

Mirrors pinned upstream BoringSSL (`22d599422c6e4274dd252b4cfebfbe98b529cef2`, `30` C++0 fns):
- `crypto/fipsmodule/ecdsa/ecdsa.cc.inc` (`digest_to_scalar`, `ecdsa_verify_fixed_no_self_test`,
  `ecdsa_sign_impl`, `ecdsa_sign_fixed_with_nonce_for_known_answer_test`, `ecdsa_sign_fixed`)
- `crypto/fipsmodule/ec/p256-nistz.cc.inc` (`ecp_nistz256_ord_sqr_mont`,
  `ecp_nistz256_inv0_mod_ord`, `ecp_nistz256_cmp_x_coordinate`)
- `crypto/fipsmodule/bn/montgomery.cc.inc` (`bn_mod_mul_montgomery_small`)
- `crypto/ecdsa/ecdsa_asn1.cc` & `crypto/bn/bn_asn1.cc` (strict canonical DER `ECDSA_SIG`)
- `crypto/x509/algorithm.cc`, `crypto/evp/p_ec.cc`, & `ssl/tls13_both.cc` (`0x0403`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_ecdsa "
#include \"bssl_tls13.hpp\"

static constexpr size_t BSSL_ECDSA_P256_FIXED_LEN = 64ULL;
static constexpr size_t BSSL_ECDSA_P256_MAX_DER_LEN = 72ULL;
static constexpr size_t BSSL_P256_PUBKEY_LEN = 65ULL;
static constexpr u16 BSSL_CERT_KEY_NONE = 0u;
static constexpr u16 BSSL_CERT_KEY_ED25519 = BSSL_SIGN_ED25519;
static constexpr u16 BSSL_CERT_KEY_ECDSA_P256 = BSSL_SIGN_ECDSA_SECP256R1_SHA256;

extern \"C\" {
// Already-verified FiatCrypto.P256Ecc (`p256BsslFns` in `bsslCryptoBaseFns`)
void p256_mul(u8 *out32, const u8 *pa32, const u8 *pb32);
void p256_sqr(u8 *out32, const u8 *pa32);
void p256_selectznz(u8 *out32, u64 cond, const u8 *pa32, const u8 *pb32);
void p256_point_add(u8 *out96, const u8 *pp96, const u8 *pq96, u8 *ws384);
u64 p256_point_on_curve(const u8 *ppt_le64, u8 *ws192);
u64 p256_scalar_valid(const u8 *pscalar_le32);
void p256_be32_swap(u8 *dst32, const u8 *src32);
u64 p256_scalarmult_checked(u8 *out_le64, const u8 *pscalar_le32,
                            const u8 *ppt_le64, u8 *ws704);
u64 p256_keygen_sec1(const u8 *scalar_be32, size_t slen, u8 *out_sec1_65, size_t olen);

// Already-verified BoringSSL C++0 primitives (`Mem`, `Cbs`, `Digests`)
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_ct_zero_mask(u8 *buf, size_t n, u64 keep);
void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len);
void bssl_md_sha256_init(u8 *raw_ctx);
void bssl_md_sha256_update(u8 *raw_ctx, const u8 *data, size_t len);
void bssl_md_sha256_final(u8 *out32, u8 *raw_ctx);
}

// ---- NIST P-256 Field, Subgroup Order, Generator, & Montgomery Constants (.rodata) ----
// Matches upstream `crypto/fipsmodule/ec/builtin_curves.h:93-119` (commit 22d599422c6e).
static constexpr u64 k_p256_ord_n0 = 0xccd1c8aaee00bc4fULL;
static constexpr size_t k_ecdsa_p256_max_der_len = 72ULL;
static constexpr size_t k_ecdsa_max_sign_iters = 32ULL;

static const u64 k_p256_field[4] = {
  0xffffffffffffffffULL, 0x00000000ffffffffULL,
  0x0000000000000000ULL, 0xffffffff00000001ULL
};

static const u64 k_p256_order[4] = {
  0xf3b9cac2fc632551ULL, 0xbce6faada7179e84ULL,
  0xffffffffffffffffULL, 0xffffffff00000000ULL
};

static const u64 k_p256_order_rr[4] = {
  0x83244c95be79eea2ULL, 0x4699799c49bd6fa6ULL,
  0x2845b2392b6bec59ULL, 0x66e12d94f3d95620ULL
};

static const u64 k_p256_field_r[4] = {
  0x0000000000000001ULL, 0xffffffff00000000ULL,
  0xffffffffffffffffULL, 0x00000000fffffffeULL
};

static const u64 k_p256_field_rr[4] = {
  0x0000000000000003ULL, 0xfffffffbffffffffULL,
  0xfffffffffffffffeULL, 0x00000004fffffffdULL
};

static const u64 k_p256_gen_le[8] = {
  0xf4a13945d898c296ULL, 0x77037d812deb33a0ULL,
  0xf8bce6e563a440f2ULL, 0x6b17d1f2e12c4247ULL,
  0xcbb6406837bf51f5ULL, 0x2bce33576b315eceULL,
  0x8ee7eb4a7c0f9e16ULL, 0x4fe342e2fe1a7f9bULL
};

// Brian Smith P-256 scalar inversion addition chain (`p256-nistz.cc.inc:649-657`)
static const u8 k_ord_inv_p[27] = {
  32u, 6u, 5u, 4u, 5u, 5u, 4u, 3u, 3u,
  5u, 9u, 6u, 2u, 5u, 6u, 5u, 4u, 5u,
  5u, 3u, 10u, 2u, 5u, 5u, 3u, 7u, 6u
};

static const u8 k_ord_inv_i[27] = {
  13u, 9u, 4u, 2u, 6u, 7u, 3u, 3u, 3u,
  4u, 9u, 6u, 0u, 0u, 6u, 4u, 4u, 4u,
  3u, 2u, 9u, 2u, 2u, 2u, 0u, 7u, 6u
};

// RFC 5480 / RFC 5758 DER OID byte strings
static const u8 k_oid_ec_public_key[7] = {
  0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x02u, 0x01u
};

static const u8 k_oid_prime256v1[8] = {
  0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x03u, 0x01u, 0x07u
};

static const u8 k_oid_ecdsa_sha256[8] = {
  0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x04u, 0x03u, 0x02u
};

// ---- 1. Constant-Time Limb Load/Store & Branchless Scalar Mod n256 Arithmetic ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_load_u64_le (L944-L949)
static u64 ecdsa_load_u64_le(const u8 *p) {
  u64 v = 0ULL;
  for (size_t i = 0ULL; i < 8ULL; i = i + 1ULL) {
    v = v | (static_cast<u64>(p[i]) << (i * 8ULL));
  }
  return v;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_store_u64_le (L950-L955)
static void ecdsa_store_u64_le(u8 *p, u64 v) {
  for (size_t i = 0ULL; i < 8ULL; i = i + 1ULL) {
    p[i] = static_cast<u8>((v >> (i * 8ULL)) & 0xffULL);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/bytes.cc.inc
//   :BN_le2bn (L120-L148)
static void ecdsa_u8_to_u64x4(u64 *out4, const u8 *in32) {
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    out4[i] = ecdsa_load_u64_le(in32 + (i * 8ULL));
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/bytes.cc.inc
//   :BN_bn2le_padded (L175-L210)
static void ecdsa_u64x4_to_u8(u8 *out32, const u64 *in4) {
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    ecdsa_store_u64_le(out32 + (i * 8ULL), in4[i]);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/generic.cc.inc
//   :bn_mul_add_words (L84-L130)
static void ecdsa_mul64_128(u64 a, u64 b, u64 *out_lo, u64 *out_hi) {
  u64 a0 = a & 0xffffffffULL;
  u64 a1 = a >> 32;
  u64 b0 = b & 0xffffffffULL;
  u64 b1 = b >> 32;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
  *out_lo = (p00 & 0xffffffffULL) | (mid << 32);
  *out_hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/cmp.cc.inc
//   :bn_less_than_words (L87-L106)
static u64 ecdsa_fe_lt_p256(const u64 *a4) {
  u64 bw = 0ULL;
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    u64 ai = a4[i];
    u64 pi = k_p256_field[i];
    u64 b1 = static_cast<u64>(ai < pi);
    u64 d1 = ai - pi;
    u64 b2 = static_cast<u64>(d1 < bw);
    bw = b1 | b2;
  }
  return bw;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/div.cc.inc
//   :bn_reduce_once_in_place (L376-L395)
static void ecdsa_ord_cond_sub5(u64 *out4, const u64 *in5) {
  u64 d[4];
  u64 bw = 0ULL;
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    u64 ai = in5[i];
    u64 ni = k_p256_order[i];
    u64 b1 = static_cast<u64>(ai < ni);
    u64 d1 = ai - ni;
    u64 b2 = static_cast<u64>(d1 < bw);
    d[i] = d1 - bw;
    bw = b1 | b2;
  }
  u64 keep_in = static_cast<u64>(in5[4] < bw);
  u64 mask = 0ULL - keep_in;
  u64 nmask = ~mask;
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    out4[i] = (d[i] & nmask) | (in5[i] & mask);
  }
  bssl_memzero_u8(reinterpret_cast<u8 *>(&d[0]), 32ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :digest_to_scalar (L36-L60)
static void ecdsa_ord_reduce_once(u64 *out4, const u64 *in4) {
  u64 tmp5[5];
  tmp5[0] = in4[0];
  tmp5[1] = in4[1];
  tmp5[2] = in4[2];
  tmp5[3] = in4[3];
  tmp5[4] = 0ULL;
  ecdsa_ord_cond_sub5(out4, &tmp5[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&tmp5[0]), 40ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/scalar.cc.inc
//   :ec_scalar_add (L99-L105)
static void ecdsa_ord_add(u64 *out4, const u64 *a4, const u64 *b4) {
  u64 sum5[5];
  u64 c = 0ULL;
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    u64 s1 = a4[i] + b4[i];
    u64 c1 = static_cast<u64>(s1 < a4[i]);
    u64 s2 = s1 + c;
    u64 c2 = static_cast<u64>(s2 < s1);
    sum5[i] = s2;
    c = c1 | c2;
  }
  sum5[4] = c;
  ecdsa_ord_cond_sub5(out4, &sum5[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&sum5[0]), 40ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/bn/montgomery.cc.inc
//   :bn_mod_mul_montgomery_small (L352-L380)
static void ecdsa_ord_mul_mont(u64 *out4, const u64 *a4, const u64 *b4) {
  u64 t[6];
  for (size_t k = 0ULL; k < 6ULL; k = k + 1ULL) {
    t[k] = 0ULL;
  }
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    u64 ai = a4[i];
    u64 c = 0ULL;
    for (size_t j = 0ULL; j < 4ULL; j = j + 1ULL) {
      u64 plo = 0ULL;
      u64 phi = 0ULL;
      ecdsa_mul64_128(ai, b4[j], &plo, &phi);
      u64 s1 = t[j] + plo;
      u64 c1 = static_cast<u64>(s1 < t[j]);
      u64 s2 = s1 + c;
      u64 c2 = static_cast<u64>(s2 < s1);
      t[j] = s2;
      c = phi + c1 + c2;
    }
    u64 s4 = t[4] + c;
    t[5] = static_cast<u64>(s4 < t[4]);
    t[4] = s4;

    u64 m = t[0] * k_p256_ord_n0;
    u64 mlo = 0ULL;
    u64 mhi = 0ULL;
    ecdsa_mul64_128(m, k_p256_order[0], &mlo, &mhi);
    u64 z0 = t[0] + mlo;
    u64 cm = mhi + static_cast<u64>(z0 < t[0]);
    for (size_t j = 1ULL; j < 4ULL; j = j + 1ULL) {
      u64 plo = 0ULL;
      u64 phi = 0ULL;
      ecdsa_mul64_128(m, k_p256_order[j], &plo, &phi);
      u64 s1 = t[j] + plo;
      u64 c1 = static_cast<u64>(s1 < t[j]);
      u64 s2 = s1 + cm;
      u64 c2 = static_cast<u64>(s2 < s1);
      t[j - 1ULL] = s2;
      cm = phi + c1 + c2;
    }
    u64 sh = t[4] + cm;
    u64 ch = static_cast<u64>(sh < t[4]);
    t[3] = sh;
    t[4] = t[5] + ch;
    t[5] = 0ULL;
  }
  ecdsa_ord_cond_sub5(out4, &t[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&t[0]), 48ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/p256-nistz.cc.inc
//   :ecp_nistz256_ord_sqr_mont (L163-L171)
static void ecdsa_ord_sqr_n_mont(u64 *out4, const u64 *a4, size_t rep) {
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    out4[i] = a4[i];
  }
  for (size_t r = 0ULL; r < rep; r = r + 1ULL) {
    ecdsa_ord_mul_mont(out4, out4, out4);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/p256-nistz.cc.inc
//   :ecp_nistz256_inv0_mod_ord (L583-L662)
static void ecdsa_ord_inv0_mont(u64 *out4, const u64 *in4) {
  // Flat 14 x 4 = 56 u64 table storing precomputed powers in Montgomery domain:
  // 0:1, 1:10, 2:11, 3:101, 4:111, 5:1010, 6:1111, 7:10101, 8:101010, 9:101111,
  // 10:x6, 11:x8, 12:x16, 13:x32.
  u64 tbl[56];
  for (size_t j = 0ULL; j < 4ULL; j = j + 1ULL) {
    tbl[j] = in4[j];
  }
  ecdsa_ord_sqr_n_mont(&tbl[4], &tbl[0], 1ULL);
  ecdsa_ord_mul_mont(&tbl[8], &tbl[0], &tbl[4]);
  ecdsa_ord_mul_mont(&tbl[12], &tbl[8], &tbl[4]);
  ecdsa_ord_mul_mont(&tbl[16], &tbl[12], &tbl[4]);
  ecdsa_ord_sqr_n_mont(&tbl[20], &tbl[12], 1ULL);
  ecdsa_ord_mul_mont(&tbl[24], &tbl[20], &tbl[12]);
  ecdsa_ord_sqr_n_mont(&tbl[28], &tbl[20], 1ULL);
  ecdsa_ord_mul_mont(&tbl[28], &tbl[28], &tbl[0]);
  ecdsa_ord_sqr_n_mont(&tbl[32], &tbl[28], 1ULL);
  ecdsa_ord_mul_mont(&tbl[36], &tbl[32], &tbl[12]);
  ecdsa_ord_mul_mont(&tbl[40], &tbl[32], &tbl[28]);
  ecdsa_ord_sqr_n_mont(&tbl[44], &tbl[40], 2ULL);
  ecdsa_ord_mul_mont(&tbl[44], &tbl[44], &tbl[8]);
  ecdsa_ord_sqr_n_mont(&tbl[48], &tbl[44], 8ULL);
  ecdsa_ord_mul_mont(&tbl[48], &tbl[48], &tbl[44]);
  ecdsa_ord_sqr_n_mont(&tbl[52], &tbl[48], 16ULL);
  ecdsa_ord_mul_mont(&tbl[52], &tbl[52], &tbl[48]);

  ecdsa_ord_sqr_n_mont(out4, &tbl[52], 64ULL);
  ecdsa_ord_mul_mont(out4, out4, &tbl[52]);
  for (size_t step = 0ULL; step < 27ULL; step = step + 1ULL) {
    size_t p_sh = static_cast<size_t>(k_ord_inv_p[step]);
    size_t idx = static_cast<size_t>(k_ord_inv_i[step]) * 4ULL;
    ecdsa_ord_sqr_n_mont(out4, out4, p_sh);
    ecdsa_ord_mul_mont(out4, out4, &tbl[idx]);
  }
  bssl_memzero_u8(reinterpret_cast<u8 *>(&tbl[0]), 448ULL);
}

// ---- 2. SHA-256 & Fixed-Key HMAC-SHA256 Helpers (RFC 6979) ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha256.cc.inc
//   :BCM_sha256_final (L43-L114)
static void ecdsa_sha256_one_shot(u8 *out32, const u8 *msg, size_t msg_len) {
  u8 ctx[112];
  bssl_md_sha256_init(&ctx[0]);
  if (msg_len > 0ULL) {
    bssl_md_sha256_update(&ctx[0], msg, msg_len);
  }
  bssl_md_sha256_final(out32, &ctx[0]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/hmac/hmac.cc.inc
//   :HMAC (L30-L78)
static void ecdsa_hmac_sha256_k32(u8 *out32, const u8 *key32,
                                  const u8 *msg, size_t msg_len) {
  u8 ipad[64];
  u8 opad[64];
  u8 inner[32];
  u8 ctx[112];
  for (size_t i = 0ULL; i < 32ULL; i = i + 1ULL) {
    ipad[i] = key32[i] ^ 0x36u;
    opad[i] = key32[i] ^ 0x5cu;
  }
  for (size_t i = 32ULL; i < 64ULL; i = i + 1ULL) {
    ipad[i] = 0x36u;
    opad[i] = 0x5cu;
  }
  bssl_md_sha256_init(&ctx[0]);
  bssl_md_sha256_update(&ctx[0], &ipad[0], 64ULL);
  if (msg_len > 0ULL) {
    bssl_md_sha256_update(&ctx[0], msg, msg_len);
  }
  bssl_md_sha256_final(&inner[0], &ctx[0]);
  bssl_md_sha256_init(&ctx[0]);
  bssl_md_sha256_update(&ctx[0], &opad[0], 64ULL);
  bssl_md_sha256_update(&ctx[0], &inner[0], 32ULL);
  bssl_md_sha256_final(out32, &ctx[0]);
  bssl_memzero_u8(&ipad[0], 64ULL);
  bssl_memzero_u8(&opad[0], 64ULL);
  bssl_memzero_u8(&inner[0], 32ULL);
}

// ---- 3. SEC1 Public Key Validation & Canonical DER ECDSA_SIG Codec ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/oct.cc.inc
//   :ec_GFp_simple_oct2point (L99-L174)
extern \"C\" i32 bssl_ecdsa_p256_pubkey_valid(const u8 *pub_sec1_65) {
  if (pub_sec1_65 == nullptr || pub_sec1_65[0] != 0x04u) return 0;
  u8 pt_le[64];
  u8 ws[192];
  u64 x4[4];
  u64 y4[4];
  p256_be32_swap(&pt_le[0], pub_sec1_65 + 1ULL);
  p256_be32_swap(&pt_le[32], pub_sec1_65 + 33ULL);
  ecdsa_u8_to_u64x4(&x4[0], &pt_le[0]);
  ecdsa_u8_to_u64x4(&y4[0], &pt_le[32]);
  if (ecdsa_fe_lt_p256(&x4[0]) == 0ULL || ecdsa_fe_lt_p256(&y4[0]) == 0ULL) {
    return 0;
  }
  u64 on_c = p256_point_on_curve(&pt_le[0], &ws[0]);
  return (on_c == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bn/bn_asn1.cc
//   :BN_parse_asn1_unsigned (L21-L36)
static i32 ecdsa_der_parse_int32(CBS *seq, u8 *out_be32) {
  if (seq->len < 3ULL || seq->data[0] != 0x02u) return 0;
  u8 len0 = seq->data[1];
  if (len0 == 0u || len0 >= 0x80u) return 0;
  size_t ilen = static_cast<size_t>(len0);
  if (ilen > 33ULL || seq->len < 2ULL + ilen) return 0;
  const u8 *val = seq->data + 2ULL;
  if ((val[0] & 0x80u) != 0u) return 0;
  if (ilen >= 2ULL && val[0] == 0x00u && (val[1] & 0x80u) == 0u) return 0;
  if (ilen == 1ULL && val[0] == 0x00u) return 0;
  size_t off = (val[0] == 0x00u) ? 1ULL : 0ULL;
  size_t mag_len = ilen - off;
  if (mag_len == 0ULL || mag_len > 32ULL) return 0;
  size_t pad_len = 32ULL - mag_len;
  if (pad_len > 0ULL) bssl_memzero_u8(out_be32, pad_len);
  bssl_memcpy_u8(out_be32 + pad_len, val + off, mag_len);
  seq->data = seq->data + 2ULL + ilen;
  seq->len = seq->len - (2ULL + ilen);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/ecdsa/ecdsa_asn1.cc
//   :ECDSA_SIG_from_bytes (L259-L269)
extern \"C\" i32 bssl_ecdsa_sig_der_decode(const u8 *der, size_t der_len, u8 *out_rs64) {
  if (der == nullptr || out_rs64 == nullptr) return 0;
  if (der_len < 8ULL || der_len > k_ecdsa_p256_max_der_len) return 0;
  if (der[0] != 0x30u) return 0;
  u8 slen = der[1];
  if (slen >= 0x80u || 2ULL + static_cast<size_t>(slen) != der_len) return 0;
  CBS seq;
  bssl_cbs_init(&seq, der + 2ULL, static_cast<size_t>(slen));
  u8 rs[64];
  if (!ecdsa_der_parse_int32(&seq, &rs[0]) ||
      !ecdsa_der_parse_int32(&seq, &rs[32]) ||
      seq.len != 0ULL) {
    return 0;
  }
  u8 r_le[32];
  u8 s_le[32];
  p256_be32_swap(&r_le[0], &rs[0]);
  p256_be32_swap(&s_le[0], &rs[32]);
  if (p256_scalar_valid(&r_le[0]) != 1ULL || p256_scalar_valid(&s_le[0]) != 1ULL) {
    return 0;
  }
  bssl_memcpy_u8(out_rs64, &rs[0], 64ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bn/bn_asn1.cc
//   :BN_marshal_asn1 (L38-L57)
static size_t ecdsa_der_write_int32(u8 *out, const u8 *be32) {
  size_t first = 0ULL;
  while (first < 31ULL && be32[first] == 0u) {
    first = first + 1ULL;
  }
  size_t mag_len = 32ULL - first;
  size_t pad = ((be32[first] & 0x80u) != 0u) ? 1ULL : 0ULL;
  out[0] = 0x02u;
  out[1] = static_cast<u8>(mag_len + pad);
  if (pad != 0ULL) {
    out[2] = 0x00u;
  }
  bssl_memcpy_u8(out + 2ULL + pad, be32 + first, mag_len);
  return 2ULL + pad + mag_len;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/ecdsa/ecdsa_asn1.cc
//   :ECDSA_SIG_marshal (L271-L280)
extern \"C\" i32 bssl_ecdsa_sig_der_encode(const u8 *rs64, u8 *out_der,
                                         size_t out_cap, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (rs64 == nullptr || out_der == nullptr || out_len == nullptr) return 0;
  u8 r_le[32];
  u8 s_le[32];
  p256_be32_swap(&r_le[0], rs64);
  p256_be32_swap(&s_le[0], rs64 + 32ULL);
  if (p256_scalar_valid(&r_le[0]) != 1ULL || p256_scalar_valid(&s_le[0]) != 1ULL) {
    return 0;
  }
  u8 tmp[72];
  size_t r_len = ecdsa_der_write_int32(&tmp[2], rs64);
  size_t s_len = ecdsa_der_write_int32(&tmp[2ULL + r_len], rs64 + 32ULL);
  size_t body_len = r_len + s_len;
  size_t total = 2ULL + body_len;
  if (total > out_cap) return 0;
  tmp[0] = 0x30u;
  tmp[1] = static_cast<u8>(body_len);
  bssl_memcpy_u8(out_der, &tmp[0], total);
  *out_len = total;
  return 1;
}

// ---- 4. ECDSA-P256 Verification (Reusing Verified `p256BsslFns`) ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/p256-nistz.cc.inc
//   :ecp_nistz256_point_mul_base (L422-L464)
static void ecdsa_aff_to_jac_mont(u8 *jac96, const u8 *aff64, u64 nz) {
  u8 r2_le[32];
  u8 r_le[32];
  u8 zero32[32];
  ecdsa_u64x4_to_u8(&r2_le[0], &k_p256_field_rr[0]);
  ecdsa_u64x4_to_u8(&r_le[0], &k_p256_field_r[0]);
  bssl_memzero_u8(&zero32[0], 32ULL);
  p256_mul(jac96, aff64, &r2_le[0]);
  p256_mul(jac96 + 32ULL, aff64 + 32ULL, &r2_le[0]);
  p256_selectznz(jac96, nz, &zero32[0], jac96);
  p256_selectznz(jac96 + 32ULL, nz, &zero32[0], jac96 + 32ULL);
  p256_selectznz(jac96 + 64ULL, nz, &zero32[0], &r_le[0]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/p256-nistz.cc.inc
//   :ecp_nistz256_cmp_x_coordinate (L684-L720)
static i32 ecdsa_p256_cmp_x_coordinate(const u8 *jac96, const u8 *r_le32) {
  u8 zero32[32];
  bssl_memzero_u8(&zero32[0], 32ULL);
  if (bssl_ct_memeq(jac96 + 64ULL, &zero32[0], 32ULL) == 1ULL) {
    return 0;
  }
  u8 z2_mont[32];
  u8 r_z2[32];
  u8 x_std[32];
  u8 one32[32];
  bssl_memzero_u8(&one32[0], 32ULL);
  one32[0] = 1u;
  p256_sqr(&z2_mont[0], jac96 + 64ULL);
  p256_mul(&r_z2[0], r_le32, &z2_mont[0]);
  p256_mul(&x_std[0], jac96, &one32[0]);
  if (bssl_ct_memeq(&r_z2[0], &x_std[0], 32ULL) == 1ULL) {
    return 1;
  }
  // Handle the rare (< 2^-128) case where n256 <= x_aff < p256 (r + n256 < p256).
  u64 r4[4];
  u64 rn4[4];
  ecdsa_u8_to_u64x4(&r4[0], r_le32);
  u64 c = 0ULL;
  for (size_t i = 0ULL; i < 4ULL; i = i + 1ULL) {
    u64 s1 = r4[i] + k_p256_order[i];
    u64 c1 = static_cast<u64>(s1 < r4[i]);
    u64 s2 = s1 + c;
    u64 c2 = static_cast<u64>(s2 < s1);
    rn4[i] = s2;
    c = c1 | c2;
  }
  if (c == 0ULL && ecdsa_fe_lt_p256(&rn4[0]) == 1ULL) {
    u8 rn_le[32];
    ecdsa_u64x4_to_u8(&rn_le[0], &rn4[0]);
    p256_mul(&r_z2[0], &rn_le[0], &z2_mont[0]);
    if (bssl_ct_memeq(&r_z2[0], &x_std[0], 32ULL) == 1ULL) {
      return 1;
    }
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :ecdsa_verify_fixed_no_self_test (L62-L110)
extern \"C\" i32 bssl_ecdsa_verify_p256_fixed(const u8 *pub_sec1_65,
                                            const u8 *digest32,
                                            const u8 *sig_rs64) {
  if (pub_sec1_65 == nullptr || digest32 == nullptr || sig_rs64 == nullptr) return 0;
  if (!bssl_ecdsa_p256_pubkey_valid(pub_sec1_65)) return 0;
  u8 r_le[32];
  u8 s_le[32];
  p256_be32_swap(&r_le[0], sig_rs64);
  p256_be32_swap(&s_le[0], sig_rs64 + 32ULL);
  if (p256_scalar_valid(&r_le[0]) != 1ULL || p256_scalar_valid(&s_le[0]) != 1ULL) {
    return 0;
  }

  u64 r4[4];
  u64 s4[4];
  u64 e4[4];
  u64 s_inv[4];
  u64 u1_4[4];
  u64 u2_4[4];
  u64 one4[4];
  one4[0] = 1ULL; one4[1] = 0ULL; one4[2] = 0ULL; one4[3] = 0ULL;

  ecdsa_u8_to_u64x4(&r4[0], &r_le[0]);
  ecdsa_u8_to_u64x4(&s4[0], &s_le[0]);
  u8 e_le[32];
  p256_be32_swap(&e_le[0], digest32);
  ecdsa_u8_to_u64x4(&e4[0], &e_le[0]);
  ecdsa_ord_reduce_once(&e4[0], &e4[0]);

  // s_inv = s^-1 * R mod n256 (matching `ec_simple_scalar_to_montgomery_inv_vartime`)
  ecdsa_ord_inv0_mont(&s_inv[0], &s4[0]);
  ecdsa_ord_mul_mont(&s_inv[0], &s_inv[0], &one4[0]);
  ecdsa_ord_mul_mont(&u1_4[0], &e4[0], &s_inv[0]);
  ecdsa_ord_mul_mont(&u2_4[0], &r4[0], &s_inv[0]);

  u8 u1_le[32];
  u8 u2_le[32];
  u8 g_le[64];
  u8 q_le[64];
  ecdsa_u64x4_to_u8(&u1_le[0], &u1_4[0]);
  ecdsa_u64x4_to_u8(&u2_le[0], &u2_4[0]);
  ecdsa_u64x4_to_u8(&g_le[0], &k_p256_gen_le[0]);
  ecdsa_u64x4_to_u8(&g_le[32], &k_p256_gen_le[4]);
  p256_be32_swap(&q_le[0], pub_sec1_65 + 1ULL);
  p256_be32_swap(&q_le[32], pub_sec1_65 + 33ULL);

  u8 ws[704];
  u8 p1_aff[64];
  u8 p2_aff[64];
  u8 p1_jac[96];
  u8 p2_jac[96];
  u8 sum_jac[96];
  u64 nz1 = p256_scalarmult_checked(&p1_aff[0], &u1_le[0], &g_le[0], &ws[0]);
  u64 nz2 = p256_scalarmult_checked(&p2_aff[0], &u2_le[0], &q_le[0], &ws[0]);
  ecdsa_aff_to_jac_mont(&p1_jac[0], &p1_aff[0], nz1);
  ecdsa_aff_to_jac_mont(&p2_jac[0], &p2_aff[0], nz2);
  p256_point_add(&sum_jac[0], &p1_jac[0], &p2_jac[0], &ws[0]);
  return ecdsa_p256_cmp_x_coordinate(&sum_jac[0], &r_le[0]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/ecdsa/ecdsa_asn1.cc
//   :ECDSA_verify (L111-L141)
extern \"C\" i32 bssl_ecdsa_verify_p256_sha256(const u8 *pub_sec1_65,
                                             const u8 *msg, size_t msg_len,
                                             const u8 *sig_der, size_t sig_der_len) {
  if (pub_sec1_65 == nullptr || sig_der == nullptr) return 0;
  if (msg_len > 0ULL && msg == nullptr) return 0;
  u8 rs64[64];
  if (!bssl_ecdsa_sig_der_decode(sig_der, sig_der_len, &rs64[0])) {
    return 0;
  }
  u8 digest[32];
  ecdsa_sha256_one_shot(&digest[0], msg, msg_len);
  return bssl_ecdsa_verify_p256_fixed(pub_sec1_65, &digest[0], &rs64[0]);
}

// ---- 5. Constant-Time ECDSA-P256 Signing (Explicit-Nonce & RFC 6979 / Hedged) ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :ecdsa_sign_impl (L120-L182)
extern \"C\" i32 bssl_ecdsa_sign_p256_fixed_nonce(const u8 *priv_d_be32,
                                                const u8 *digest32,
                                                const u8 *nonce_k_be32,
                                                u8 *out_rs64) {
  if (priv_d_be32 == nullptr || digest32 == nullptr ||
      nonce_k_be32 == nullptr || out_rs64 == nullptr) {
    return 0;
  }
  u8 d_le[32];
  u8 k_le[32];
  u8 e_le[32];
  u8 r_sec1[65];
  u8 r_le[32];
  u8 s_le[32];
  u8 rs_be[64];
  u64 d4[4];
  u64 k4[4];
  u64 e4[4];
  u64 r4[4];
  u64 s4[4];
  u64 r_mont[4];
  u64 dr[4];
  u64 k_inv[4];
  u64 one4[4];
  one4[0] = 1ULL; one4[1] = 0ULL; one4[2] = 0ULL; one4[3] = 0ULL;

  p256_be32_swap(&d_le[0], priv_d_be32);
  p256_be32_swap(&k_le[0], nonce_k_be32);
  u64 d_ok = p256_scalar_valid(&d_le[0]);
  u64 k_ok = p256_scalar_valid(&k_le[0]);

  // Constant-time k * G (stack-allocates & wipes 896 B internally, 0 branches on k).
  u64 pt_ok = p256_keygen_sec1(nonce_k_be32, 32ULL, &r_sec1[0], 65ULL);
  p256_be32_swap(&r_le[0], &r_sec1[1]);
  ecdsa_u8_to_u64x4(&r4[0], &r_le[0]);
  ecdsa_ord_reduce_once(&r4[0], &r4[0]);
  ecdsa_u64x4_to_u8(&r_le[0], &r4[0]);
  u64 r_ok = p256_scalar_valid(&r_le[0]);

  // s = k^-1 * (e + d * r) mod n256 (0 branches on d, k, r, s).
  ecdsa_u8_to_u64x4(&d4[0], &d_le[0]);
  ecdsa_u8_to_u64x4(&k4[0], &k_le[0]);
  p256_be32_swap(&e_le[0], digest32);
  ecdsa_u8_to_u64x4(&e4[0], &e_le[0]);
  ecdsa_ord_reduce_once(&e4[0], &e4[0]);

  ecdsa_ord_mul_mont(&r_mont[0], &r4[0], &k_p256_order_rr[0]);
  ecdsa_ord_mul_mont(&dr[0], &d4[0], &r_mont[0]);
  ecdsa_ord_add(&s4[0], &dr[0], &e4[0]);
  ecdsa_ord_inv0_mont(&k_inv[0], &k4[0]);
  ecdsa_ord_mul_mont(&k_inv[0], &k_inv[0], &one4[0]);
  ecdsa_ord_mul_mont(&s4[0], &s4[0], &k_inv[0]);

  ecdsa_u64x4_to_u8(&s_le[0], &s4[0]);
  u64 s_ok = p256_scalar_valid(&s_le[0]);
  u64 all_ok = d_ok & k_ok & pt_ok & r_ok & s_ok;

  p256_be32_swap(&rs_be[0], &r_le[0]);
  p256_be32_swap(&rs_be[32], &s_le[0]);
  bssl_ct_zero_mask(&rs_be[0], 64ULL, all_ok);
  bssl_memcpy_u8(out_rs64, &rs_be[0], 64ULL);

  // Unconditionally scrub all secret stack material before returning.
  bssl_memzero_u8(&d_le[0], 32ULL);
  bssl_memzero_u8(&k_le[0], 32ULL);
  bssl_memzero_u8(&e_le[0], 32ULL);
  bssl_memzero_u8(&r_sec1[0], 65ULL);
  bssl_memzero_u8(&r_le[0], 32ULL);
  bssl_memzero_u8(&s_le[0], 32ULL);
  bssl_memzero_u8(&rs_be[0], 64ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&d4[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&k4[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&e4[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&r4[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&s4[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&r_mont[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&dr[0]), 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&k_inv[0]), 32ULL);
  return static_cast<i32>(all_ok);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :ecdsa_sign_fixed_with_nonce_for_known_answer_test (L184-L209)
extern \"C\" i32 bssl_ecdsa_sign_p256_sha256_nonce(const u8 *priv_d_be32,
                                                 const u8 *msg, size_t msg_len,
                                                 const u8 *nonce_k_be32,
                                                 u8 *out_der, size_t *out_der_len) {
  if (out_der_len != nullptr) *out_der_len = 0ULL;
  if (priv_d_be32 == nullptr || nonce_k_be32 == nullptr ||
      out_der == nullptr || out_der_len == nullptr) {
    return 0;
  }
  if (msg_len > 0ULL && msg == nullptr) return 0;
  u8 digest[32];
  u8 rs64[64];
  ecdsa_sha256_one_shot(&digest[0], msg, msg_len);
  i32 ok = bssl_ecdsa_sign_p256_fixed_nonce(priv_d_be32, &digest[0], nonce_k_be32, &rs64[0]);
  i32 enc_ok = 0;
  if (ok == 1) {
    enc_ok = bssl_ecdsa_sig_der_encode(&rs64[0], out_der, k_ecdsa_p256_max_der_len, out_der_len);
  }
  bssl_memzero_u8(&digest[0], 32ULL);
  bssl_memzero_u8(&rs64[0], 64ULL);
  return enc_ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :ecdsa_sign_fixed (L211-L288)
// -- intentional deviation [BSSL-DEV-011]: RFC 6979 deterministic/hedged nonce via caller entropy
extern \"C\" i32 bssl_ecdsa_sign_p256_sha256(const u8 *priv_d_be32,
                                           const u8 *msg, size_t msg_len,
                                           const u8 *entropy32,
                                           u8 *out_der, size_t *out_der_len) {
  if (out_der_len != nullptr) *out_der_len = 0ULL;
  if (priv_d_be32 == nullptr || out_der == nullptr || out_der_len == nullptr) return 0;
  if (msg_len > 0ULL && msg == nullptr) return 0;

  u8 d_le[32];
  p256_be32_swap(&d_le[0], priv_d_be32);
  u64 d_ok = p256_scalar_valid(&d_le[0]);
  bssl_memzero_u8(&d_le[0], 32ULL);
  if (d_ok != 1ULL) return 0;

  u8 digest[32];
  u8 h1_le[32];
  u8 h1_be[32];
  u64 h1_4[4];
  ecdsa_sha256_one_shot(&digest[0], msg, msg_len);
  p256_be32_swap(&h1_le[0], &digest[0]);
  ecdsa_u8_to_u64x4(&h1_4[0], &h1_le[0]);
  ecdsa_ord_reduce_once(&h1_4[0], &h1_4[0]);
  ecdsa_u64x4_to_u8(&h1_le[0], &h1_4[0]);
  p256_be32_swap(&h1_be[0], &h1_le[0]);

  // RFC 6979 Section 3.2 (+ Section 3.6 optional 32-byte additional entropy).
  u8 v[32];
  u8 k[32];
  u8 seed_buf[129];
  u8 rs64[64];
  for (size_t i = 0ULL; i < 32ULL; i = i + 1ULL) {
    v[i] = 0x01u;
    k[i] = 0x00u;
  }
  size_t seed_len = (entropy32 != nullptr) ? 129ULL : 97ULL;
  bssl_memcpy_u8(&seed_buf[0], &v[0], 32ULL);
  seed_buf[32] = 0x00u;
  bssl_memcpy_u8(&seed_buf[33], priv_d_be32, 32ULL);
  bssl_memcpy_u8(&seed_buf[65], &h1_be[0], 32ULL);
  if (entropy32 != nullptr) {
    bssl_memcpy_u8(&seed_buf[97], entropy32, 32ULL);
  }
  ecdsa_hmac_sha256_k32(&k[0], &k[0], &seed_buf[0], seed_len);
  ecdsa_hmac_sha256_k32(&v[0], &k[0], &v[0], 32ULL);

  bssl_memcpy_u8(&seed_buf[0], &v[0], 32ULL);
  seed_buf[32] = 0x01u;
  ecdsa_hmac_sha256_k32(&k[0], &k[0], &seed_buf[0], seed_len);
  ecdsa_hmac_sha256_k32(&v[0], &k[0], &v[0], 32ULL);

  i32 ret = 0;
  for (size_t iter = 0ULL; iter < k_ecdsa_max_sign_iters; iter = iter + 1ULL) {
    ecdsa_hmac_sha256_k32(&v[0], &k[0], &v[0], 32ULL);
    if (bssl_ecdsa_sign_p256_fixed_nonce(priv_d_be32, &digest[0], &v[0], &rs64[0]) == 1) {
      ret = bssl_ecdsa_sig_der_encode(&rs64[0], out_der, k_ecdsa_p256_max_der_len, out_der_len);
      break;
    }
    bssl_memcpy_u8(&seed_buf[0], &v[0], 32ULL);
    seed_buf[32] = 0x00u;
    ecdsa_hmac_sha256_k32(&k[0], &k[0], &seed_buf[0], 33ULL);
    ecdsa_hmac_sha256_k32(&v[0], &k[0], &v[0], 32ULL);
  }

  bssl_memzero_u8(&digest[0], 32ULL);
  bssl_memzero_u8(&h1_le[0], 32ULL);
  bssl_memzero_u8(&h1_be[0], 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&h1_4[0]), 32ULL);
  bssl_memzero_u8(&v[0], 32ULL);
  bssl_memzero_u8(&k[0], 32ULL);
  bssl_memzero_u8(&seed_buf[0], 129ULL);
  bssl_memzero_u8(&rs64[0], 64ULL);
  return ret;
}

// ---- 6. X.509 OID Matchers & RFC 8446 0x0403 CertificateVerify Hooks ----

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/algorithm.cc
//   :x509_digest_verify_init (L116-L183)
extern \"C\" i32 bssl_x509_is_ecdsa_sha256_alg_seq(const u8 *alg_ptr, size_t alg_len) {
  // RFC 5758 Section 3.2: OID 1.2.840.10045.4.3.2 (ecdsa-with-SHA256), absent parameters.
  if (alg_ptr == nullptr || alg_len != 10ULL) return 0;
  if (alg_ptr[0] != 0x06u || alg_ptr[1] != 0x08u) return 0;
  return (bssl_ct_memeq(alg_ptr + 2ULL, &k_oid_ecdsa_sha256[0], 8ULL) == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/evp/p_ec.cc
//   :eckey_pub_decode (L79-L113)
extern \"C\" i32 bssl_x509_is_p256_spki_alg_seq(const u8 *alg_ptr, size_t alg_len) {
  // RFC 5480 Section 2.1.1: id-ecPublicKey (1.2.840.10045.2.1) + prime256v1 (1.2.840.10045.3.1.7).
  if (alg_ptr == nullptr || alg_len != 19ULL) return 0;
  if (alg_ptr[0] != 0x06u || alg_ptr[1] != 0x07u) return 0;
  if (bssl_ct_memeq(alg_ptr + 2ULL, &k_oid_ec_public_key[0], 7ULL) != 1ULL) return 0;
  if (alg_ptr[9] != 0x06u || alg_ptr[10] != 0x08u) return 0;
  return (bssl_ct_memeq(alg_ptr + 11ULL, &k_oid_prime256v1[0], 8ULL) == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_process_certificate_verify (L365-L407)
extern \"C\" i32 bssl_ecdsa_tls13_verify_cv_body(const u8 *peer_pub65,
                                               const u8 *sig_input, size_t sig_input_len,
                                               const u8 *cv_body, size_t cv_body_len) {
  if (peer_pub65 == nullptr || sig_input == nullptr || cv_body == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (cv_body_len < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u16 sig_alg = static_cast<u16>((static_cast<u16>(cv_body[0]) << 8) |
                                 static_cast<u16>(cv_body[1]));
  size_t sig_len = (static_cast<size_t>(cv_body[2]) << 8) | static_cast<size_t>(cv_body[3]);
  if (4ULL + sig_len != cv_body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (sig_alg != BSSL_SIGN_ECDSA_SECP256R1_SHA256) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  if (sig_len < 8ULL || sig_len > k_ecdsa_p256_max_der_len) {
    return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  }
  i32 ok = bssl_ecdsa_verify_p256_sha256(peer_pub65, sig_input, sig_input_len,
                                         cv_body + 4ULL, sig_len);
  return (ok == 1) ? 1 : -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_add_certificate_verify (L614-L656)
extern \"C\" i32 bssl_ecdsa_tls13_build_cv_msg(const u8 *priv_d32, const u8 *entropy32,
                                             const u8 *sig_input, size_t sig_input_len,
                                             u8 *out_msg80, size_t *out_msg_len) {
  if (out_msg_len != nullptr) *out_msg_len = 0ULL;
  if (priv_d32 == nullptr || sig_input == nullptr ||
      out_msg80 == nullptr || out_msg_len == nullptr) {
    return 0;
  }
  size_t sig_len = 0ULL;
  if (!bssl_ecdsa_sign_p256_sha256(priv_d32, sig_input, sig_input_len, entropy32,
                                   out_msg80 + 8ULL, &sig_len)) {
    bssl_memzero_u8(out_msg80, 80ULL);
    return 0;
  }
  size_t body_len = 4ULL + sig_len;
  out_msg80[0] = 15u;
  out_msg80[1] = 0u;
  out_msg80[2] = static_cast<u8>((body_len >> 8) & 0xffULL);
  out_msg80[3] = static_cast<u8>(body_len & 0xffULL);
  out_msg80[4] = static_cast<u8>((BSSL_SIGN_ECDSA_SECP256R1_SHA256 >> 8) & 0xffu);
  out_msg80[5] = static_cast<u8>(BSSL_SIGN_ECDSA_SECP256R1_SHA256 & 0xffu);
  out_msg80[6] = static_cast<u8>((sig_len >> 8) & 0xffULL);
  out_msg80[7] = static_cast<u8>(sig_len & 0xffULL);
  *out_msg_len = 8ULL + sig_len;
  return 1;
}

"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
