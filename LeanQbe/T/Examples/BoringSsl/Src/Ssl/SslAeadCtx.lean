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
# Upstream BoringSSL `SSLAEADContext` (`BoringSsl.Src.Ssl.SslAeadCtx`)

Mirrors upstream `ssl/ssl_aead_ctx.cc` (`5` C++0 functions):
`rec_zero_aead_ctx`, `rec_buffers_alias`, `bssl_aead_ctx_init`,
`bssl_aead_ctx_cleanup`, and `rec_build_nonce`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_ssl_aead_ctx "
#include \"bssl_tls13.hpp\"

extern \"C\" {
const EVP_AEAD *bssl_evp_aead_aes128_gcm();
const EVP_AEAD *bssl_evp_aead_aes256_gcm();
const EVP_AEAD *bssl_evp_aead_chacha20_poly1305();
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_store_u64_be(u8 *p, u64 v);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_aead_ctx.cc:SSLAEADContext (L30-L45)
extern \"C\" void rec_zero_aead_ctx(SSL_AEAD_CTX *actx) {
  actx->cipher_id = 0u;
  actx->version = 0u;
  actx->secret_len = 0u;
  actx->fixed_nonce_len = 0u;
  actx->variable_nonce_len = 0u;
  actx->xor_fixed_nonce = 0u;
  actx->seq = 0ULL;
  actx->ctx.aead = nullptr;
  bssl_memzero_u8(reinterpret_cast<u8 *>(&actx->ctx.state[0]), 560ULL);
  actx->ctx.tag_len = 0u;
  bssl_memzero_u8(&actx->fixed_nonce[0], 12ULL);
  actx->_pad0 = 0u;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:buffers_alias (L186-L195)
extern \"C\" i32 rec_buffers_alias(const u8 *a, size_t a_len, const u8 *b, size_t b_len) {
  if (a_len == 0ULL || b_len == 0ULL) return 0;
  u64 a_u = reinterpret_cast<u64>(a);
  u64 b_u = reinterpret_cast<u64>(b);
  if (a_u == b_u) return 1;
  if (a_u < b_u) return ((b_u - a_u) < a_len) ? 1 : 0;
  return ((a_u - b_u) < b_len) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_aead_ctx.cc:Init (L50-L136)
extern \"C\" i32 bssl_aead_ctx_init(SSL_AEAD_CTX *actx, u16 cipher_id,
                                    const u8 *key, size_t key_len,
                                    const u8 *iv, size_t iv_len) {
  if (actx == nullptr || key == nullptr || iv == nullptr || iv_len != 12ULL) return 0;
  rec_zero_aead_ctx(actx);
  const EVP_AEAD *aead = nullptr;
  if (cipher_id == 0x1301u) aead = bssl_evp_aead_aes128_gcm();
  else if (cipher_id == 0x1302u) aead = bssl_evp_aead_aes256_gcm();
  else if (cipher_id == 0x1303u) aead = bssl_evp_aead_chacha20_poly1305();
  else return 0;
  actx->cipher_id = cipher_id;
  actx->version = 0x0304u;
  actx->secret_len = static_cast<u8>(key_len);
  actx->fixed_nonce_len = 12u;
  actx->variable_nonce_len = 8u;
  actx->xor_fixed_nonce = 1u;
  actx->seq = 0ULL;
  actx->ctx.aead = aead;
  actx->ctx.tag_len = 16u;
  if (!aead->init(reinterpret_cast<u8 *>(&actx->ctx.state[0]), key, key_len, 16ULL)) {
    rec_zero_aead_ctx(actx);
    return 0;
  }
  bssl_memcpy_u8(&actx->fixed_nonce[0], iv, 12ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_aead_ctx.cc:~SSLAEADContext (L38-L40)
extern \"C\" void bssl_aead_ctx_cleanup(SSL_AEAD_CTX *actx) {
  if (actx->ctx.aead != nullptr && actx->ctx.aead->cleanup != nullptr) {
    actx->ctx.aead->cleanup(reinterpret_cast<u8 *>(&actx->ctx.state[0]));
  }
  rec_zero_aead_ctx(actx);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_aead_ctx.cc:GetAdditionalData (L200-L225)
extern \"C\" void rec_build_nonce(u8 *nonce12, const u8 *fixed12, u64 seq) {
  bssl_memcpy_u8(nonce12, fixed12, 12ULL);
  u8 seq_be[8];
  bssl_store_u64_be(&seq_be[0], seq);
  for (size_t i = 0; i < 8ULL; i++) {
    nonce12[4ULL + i] = nonce12[4ULL + i] ^ seq_be[i];
  }
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
