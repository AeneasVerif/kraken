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
# Upstream BoringSSL AES-GCM `EVP_AEAD` (`BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes`)

Mirrors upstream `crypto/fipsmodule/cipher/e_aes.cc.inc` (`11` C++0 functions +
`.data.rel.ro` `k_aead_aes_128_gcm` & `k_aead_aes_256_gcm` `EVP_AEAD` vtables).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_e_aes "
#include \"bssl_tls13.hpp\"

extern \"C\" {
u64 aes128_gcm_bssl_open(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aes128_gcm_bssl_seal(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
u64 aes256_gcm_bssl_open(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aes256_gcm_bssl_seal(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_init (L772-L785)
extern \"C\" i32 aead_key_init(u8 *raw_ctx, const u8 *key, size_t key_len,
                         size_t want_key_len, size_t tag_len) {
  if (key_len != want_key_len || tag_len != 16ULL) return 0;
  bssl_memzero_u8(raw_ctx, 560ULL);
  bssl_memcpy_u8(raw_ctx, key, want_key_len);
  u64 *words = reinterpret_cast<u64 *>(raw_ctx);
  words[4] = want_key_len;
  words[5] = tag_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_init (L772-L785)
extern \"C\" i32 bssl_aead_aes128_init(u8 *ctx, const u8 *key, size_t key_len, size_t tag_len) {
  return aead_key_init(ctx, key, key_len, 16ULL, tag_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_init (L772-L785)
extern \"C\" i32 bssl_aead_aes256_init(u8 *ctx, const u8 *key, size_t key_len, size_t tag_len) {
  return aead_key_init(ctx, key, key_len, 32ULL, tag_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_cleanup (L786-L787)
extern \"C\" void bssl_aead_cleanup(u8 *raw_ctx) {
  bssl_memzero_u8(raw_ctx, 560ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_sealv (L788-L834)
extern \"C\" void fill_cfg_words(u8 *cfg, const u8 *key_bytes, size_t key_len,
                           const u8 *nonce12, size_t max_out, i32 with_taglen) {
  bssl_memcpy_u8(cfg, key_bytes, key_len);
  bssl_memcpy_u8(cfg + key_len, nonce12, 12ULL);
  u64 *meta = reinterpret_cast<u64 *>(cfg + key_len + 12ULL);
  meta[0] = 12ULL;
  if (with_taglen != 0) {
    meta[1] = 16ULL;
    meta[2] = max_out;
  } else {
    meta[1] = max_out;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_sealv (L824-L834)
extern \"C\" i32 bssl_aead_aes128_sealv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL) return 0;
  u8 cfg[52];
  size_t max_out = iovs[0].len + 16ULL;
  fill_cfg_words(cfg, raw_ctx, 16ULL, nonce, max_out, 1);
  u64 rc = aes128_gcm_bssl_seal(iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 52ULL);
  return static_cast<i32>(rc);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_openv_detached (L873-L910)
extern \"C\" i32 bssl_aead_aes128_openv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL || iovs[0].len < 16ULL) return 0;
  u8 cfg[52];
  size_t max_out = iovs[0].len - 16ULL;
  fill_cfg_words(cfg, raw_ctx, 16ULL, nonce, max_out, 1);
  u64 rc = aes128_gcm_bssl_open(iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 52ULL);
  return static_cast<i32>(rc);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_sealv (L824-L834)
extern \"C\" i32 bssl_aead_aes256_sealv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL) return 0;
  u8 cfg[68];
  size_t max_out = iovs[0].len + 16ULL;
  fill_cfg_words(cfg, raw_ctx, 32ULL, nonce, max_out, 1);
  u64 rc = aes256_gcm_bssl_seal(iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 68ULL);
  return static_cast<i32>(rc);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_openv_detached (L873-L910)
extern \"C\" i32 bssl_aead_aes256_openv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL || iovs[0].len < 16ULL) return 0;
  u8 cfg[68];
  size_t max_out = iovs[0].len - 16ULL;
  fill_cfg_words(cfg, raw_ctx, 32ULL, nonce, max_out, 1);
  u64 rc = aes256_gcm_bssl_open(iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 68ULL);
  return static_cast<i32>(rc);
}

static const EVP_AEAD k_aead_aes_128_gcm = {
  16u, 12u, 16u, 16u,
  &bssl_aead_aes128_init, nullptr, &bssl_aead_cleanup,
  &bssl_aead_aes128_openv, &bssl_aead_aes128_sealv, nullptr, nullptr, nullptr
};

static const EVP_AEAD k_aead_aes_256_gcm = {
  32u, 12u, 16u, 16u,
  &bssl_aead_aes256_init, nullptr, &bssl_aead_cleanup,
  &bssl_aead_aes256_openv, &bssl_aead_aes256_sealv, nullptr, nullptr, nullptr
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :EVP_aead_aes_128_gcm (L900-L925)
extern \"C\" const EVP_AEAD *bssl_evp_aead_aes128_gcm() { return &k_aead_aes_128_gcm; }

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :EVP_aead_aes_256_gcm (L900-L925)
extern \"C\" const EVP_AEAD *bssl_evp_aead_aes256_gcm() { return &k_aead_aes_256_gcm; }
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
