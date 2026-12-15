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
# Upstream BoringSSL `SSLTranscript` (`BoringSsl.Src.Ssl.SslTranscript`)

Mirrors upstream `ssl/ssl_transcript.cc` (`5` C++0 functions):
`bssl_transcript_{init,update,init_hash,get_hash,update_for_hrr}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_ssl_transcript "
#include \"bssl_tls13.hpp\"

extern \"C\" {
const EVP_MD *bssl_evp_sha256();
const EVP_MD *bssl_evp_sha384();
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_transcript.cc:Init (L33-L42)
extern \"C\" i32 bssl_transcript_init(SSL_TRANSCRIPT *tr, u8 *buf, size_t cap) {
  tr->md = nullptr;
  tr->active_hash_type = 0u;
  tr->error = 0u;
  tr->buffer = buf;
  tr->buffer_len = 0ULL;
  tr->buffer_cap = cap;
  bssl_memzero_u8(&tr->hash.raw[0], 208ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_transcript.cc:Update (L55-L65)
extern \"C\" i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len) {
  if (tr->error != 0u) return 0;
  if (tr->md != nullptr) {
    tr->md->update(tr->hash.raw, data, len);
    return 1;
  }
  if (len > tr->buffer_cap - tr->buffer_len) {
    tr->error = 1u;
    return 0;
  }
  bssl_memcpy_u8(tr->buffer + tr->buffer_len, data, len);
  tr->buffer_len = tr->buffer_len + len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_transcript.cc:InitHash (L43-L64)
extern \"C\" i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *tr, u16 cipher_id) {
  if (tr == nullptr || tr->error != 0u) return 0;
  if (cipher_id != 0x1301u && cipher_id != 0x1302u && cipher_id != 0x1303u) return 0;
  const EVP_MD *md = (cipher_id == 0x1302u) ? bssl_evp_sha384() : bssl_evp_sha256();
  if (tr->md != nullptr) {
    return (tr->md == md && tr->active_hash_type == static_cast<u32>(cipher_id)) ? 1 : 0;
  }
  tr->md = md;
  tr->active_hash_type = static_cast<u32>(cipher_id);
  md->init(tr->hash.raw);
  if (tr->buffer_len > 0ULL) {
    md->update(tr->hash.raw, tr->buffer, tr->buffer_len);
    bssl_memzero_u8(tr->buffer, tr->buffer_len);
    tr->buffer_len = 0ULL;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_transcript.cc:GetHash (L150-L170)
extern \"C\" i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *tr, u8 *out, size_t *out_len) {
  if (tr->error != 0u || tr->md == nullptr) return 0;
  bssl_hash_ctx_u tmp;
  bssl_memcpy_u8(tmp.raw, tr->hash.raw, 208ULL);
  tr->md->final_md(out, tmp.raw);
  bssl_memzero_u8(tmp.raw, 208ULL);
  *out_len = static_cast<size_t>(tr->md->md_size);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_transcript.cc
//   :UpdateForHelloRetryRequest (L121-L139)
extern \"C\" i32 bssl_transcript_update_for_hrr(SSL_TRANSCRIPT *tr) {
  if (tr == nullptr || tr->error != 0u || tr->md == nullptr) return 0;
  u8 old_hash[48];
  size_t hlen = 0ULL;
  if (!bssl_transcript_get_hash(tr, old_hash, &hlen)) return 0;
  u8 hdr[4];
  hdr[0] = 254u;
  hdr[1] = 0u;
  hdr[2] = 0u;
  hdr[3] = static_cast<u8>(hlen & 0xffu);
  tr->md->init(tr->hash.raw);
  tr->md->update(tr->hash.raw, hdr, 4ULL);
  tr->md->update(tr->hash.raw, old_hash, hlen);
  bssl_memzero_u8(old_hash, 48ULL);
  if (tr->buffer != nullptr && tr->buffer_len > 0ULL) {
    bssl_memzero_u8(tr->buffer, tr->buffer_len);
  }
  tr->buffer_len = 0ULL;
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslTranscript
