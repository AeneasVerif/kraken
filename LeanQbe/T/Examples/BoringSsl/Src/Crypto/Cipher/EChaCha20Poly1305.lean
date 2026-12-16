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
# Upstream BoringSSL ChaCha20-Poly1305 `EVP_AEAD` (`EChaCha20Poly1305`)

Mirrors upstream `crypto/cipher/e_chacha20poly1305.cc` (`4` C++0 functions +
`.data.rel.ro` `k_aead_chacha20_poly1305` `EVP_AEAD` vtable).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_e_chacha "
#include \"bssl_tls13.hpp\"

extern \"C\" {
u64 aead_chacha20_poly1305_bssl_open(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *ct, u64 ct_len);
u64 aead_chacha20_poly1305_bssl_seal(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *pt, u64 pt_len);
i32 aead_key_init(u8 *raw_ctx, const u8 *key, size_t key_len,
                         size_t want_key_len, size_t tag_len);
void bssl_aead_cleanup(u8 *raw_ctx);
void bssl_memzero_u8(u8 *dst, size_t n);
void fill_cfg_words(u8 *cfg, const u8 *key_bytes, size_t key_len,
                           const u8 *nonce12, size_t max_out, i32 with_taglen);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :aead_chacha20_poly1305_init (L45-L68)
extern \"C\" i32 bssl_aead_chacha_init(u8 *ctx, const u8 *key, size_t key_len, size_t tag_len) {
  return aead_key_init(ctx, key, key_len, 32ULL, tag_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :aead_chacha20_poly1305_sealv (L221-L233)
extern \"C\" i32 bssl_aead_chacha_sealv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL) return 0;
  u8 cfg[60];
  size_t max_out = iovs[0].len + 16ULL;
  fill_cfg_words(cfg, raw_ctx, 32ULL, nonce, max_out, 0);
  u64 rc = aead_chacha20_poly1305_bssl_seal(
    iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 60ULL);
  return static_cast<i32>(rc);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :aead_chacha20_poly1305_openv_detached (L335-L345)
extern \"C\" i32 bssl_aead_chacha_openv(const u8 *raw_ctx, const CRYPTO_IOVEC *iovs,
                                      size_t num_iovs, const u8 *nonce,
                                      const CRYPTO_IVEC *ad, size_t num_ad) {
  if (num_iovs != 1ULL || num_ad != 1ULL || iovs[0].len < 16ULL) return 0;
  u8 cfg[60];
  size_t max_out = iovs[0].len - 16ULL;
  fill_cfg_words(cfg, raw_ctx, 32ULL, nonce, max_out, 0);
  u64 rc = aead_chacha20_poly1305_bssl_open(
    iovs[0].out, cfg, ad[0].in, ad[0].len, iovs[0].in, iovs[0].len);
  bssl_memzero_u8(cfg, 60ULL);
  return static_cast<i32>(rc);
}

static const EVP_AEAD k_aead_chacha20_poly1305 = {
  32u, 12u, 16u, 16u,
  &bssl_aead_chacha_init, nullptr, &bssl_aead_cleanup,
  &bssl_aead_chacha_openv, &bssl_aead_chacha_sealv, nullptr, nullptr, nullptr
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :EVP_aead_chacha20_poly1305 (L400-L401)
extern \"C\" const EVP_AEAD *bssl_evp_aead_chacha20_poly1305() {
  return &k_aead_chacha20_poly1305;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
