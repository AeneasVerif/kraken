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
# Upstream BoringSSL `EVP_MD` Streaming Digests (`BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests`)

Mirrors upstream `crypto/fipsmodule/digest/digests.cc.inc` (`8` C++0 functions +
`.data.rel.ro` `k_evp_sha256` & `k_evp_sha384` `EVP_MD` vtables).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_digests "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_sha384_final(u8 *out48, u8 *ctx208, const u8 *k640, u8 *w128);
u64 bssl_sha384_init(u8 *ctx208);
u64 bssl_sha384_update(u8 *ctx208, const u8 *data, u64 len, const u8 *k640, u8 *w128);
void bssl_store_u64_be(u8 *p, u64 v);
void sha256_compress_blocks(u8 *st32, const u8 *data, u64 nblk, const u8 *k256, u8 *w256);
void sha256_compress_w(u8 *st32, const u8 *blk64, const u8 *k256, u8 *w256);
void sha256_init_iv(u8 *st32);
void sha256_init_k(u8 *k256);
void sha256_store_be(u8 *out32, const u8 *st32);
void sha512_init_k(u8 *k640);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digests.cc.inc
//   :EVP_sha256 (L99-L115)
extern \"C\" void bssl_md_sha256_init(u8 *raw_ctx) {
  SHA256_CTX *ctx = reinterpret_cast<SHA256_CTX *>(raw_ctx);
  bssl_memzero_u8(raw_ctx, 112ULL);
  sha256_init_iv(reinterpret_cast<u8 *>(ctx->h));
  ctx->md_len = 32u;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha256.cc.inc
//   :SHA256_Update (L110-L190)
extern \"C\" void bssl_md_sha256_update(u8 *raw_ctx, const u8 *data, size_t len) {
  if (len == 0ULL) return;
  SHA256_CTX *ctx = reinterpret_cast<SHA256_CTX *>(raw_ctx);
  u8 kbuf[256];
  u8 wbuf[256];
  sha256_init_k(kbuf);

  u64 bits = len << 3;
  u32 n_nl = ctx->Nl + static_cast<u32>(bits & 0xffffffffULL);
  u32 carry = (n_nl < ctx->Nl) ? 1u : 0u;
  ctx->Nl = n_nl;
  ctx->Nh = ctx->Nh + static_cast<u32>(bits >> 32) + carry;

  size_t num = static_cast<size_t>(ctx->num);
  size_t pos = 0ULL;
  if (num != 0ULL) {
    size_t need = 64ULL - num;
    if (len < need) {
      bssl_memcpy_u8(&ctx->data[num], data, len);
      ctx->num = static_cast<u32>(num + len);
      bssl_memzero_u8(kbuf, 256ULL);
      bssl_memzero_u8(wbuf, 256ULL);
      return;
    }
    bssl_memcpy_u8(&ctx->data[num], data, need);
    sha256_compress_w(reinterpret_cast<u8 *>(&ctx->h[0]), &ctx->data[0], kbuf, wbuf);
    pos = need;
    ctx->num = 0u;
  }
  size_t rem = len - pos;
  size_t nblk = rem >> 6;
  if (nblk > 0ULL) {
    sha256_compress_blocks(reinterpret_cast<u8 *>(&ctx->h[0]), data + pos, nblk, kbuf, wbuf);
    pos = pos + (nblk << 6);
    rem = len - pos;
  }
  if (rem > 0ULL) {
    bssl_memcpy_u8(&ctx->data[0], data + pos, rem);
    ctx->num = static_cast<u32>(rem);
  }
  bssl_memzero_u8(kbuf, 256ULL);
  bssl_memzero_u8(wbuf, 256ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha256.cc.inc
//   :SHA256_Final (L110-L220)
extern \"C\" void bssl_md_sha256_final(u8 *out32, u8 *raw_ctx) {
  SHA256_CTX *ctx = reinterpret_cast<SHA256_CTX *>(raw_ctx);
  u8 kbuf[256];
  u8 wbuf[256];
  sha256_init_k(kbuf);
  size_t n = static_cast<size_t>(ctx->num);
  if (n >= 64ULL) n = 0ULL;
  ctx->data[n] = 0x80u;
  n = n + 1ULL;
  if (n > 56ULL) {
    bssl_memzero_u8(&ctx->data[n], 64ULL - n);
    sha256_compress_w(reinterpret_cast<u8 *>(&ctx->h[0]), &ctx->data[0], kbuf, wbuf);
    n = 0ULL;
  }
  bssl_memzero_u8(&ctx->data[n], 56ULL - n);
  u64 bits = (static_cast<u64>(ctx->Nh) << 32) | static_cast<u64>(ctx->Nl);
  bssl_store_u64_be(&ctx->data[56], bits);
  sha256_compress_w(reinterpret_cast<u8 *>(&ctx->h[0]), &ctx->data[0], kbuf, wbuf);
  sha256_store_be(out32, reinterpret_cast<u8 *>(&ctx->h[0]));
  bssl_memzero_u8(raw_ctx, 112ULL);
  bssl_memzero_u8(kbuf, 256ULL);
  bssl_memzero_u8(wbuf, 256ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digests.cc.inc
//   :EVP_sha384 (L124-L140)
extern \"C\" void bssl_md_sha384_init(u8 *raw_ctx) {
  bssl_sha384_init(raw_ctx);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha512.cc.inc
//   :SHA512_Update (L145-L185)
extern \"C\" void bssl_md_sha384_update(u8 *raw_ctx, const u8 *data, size_t len) {
  if (len == 0ULL) return;
  u8 kbuf[640];
  u8 wbuf[128];
  sha512_init_k(kbuf);
  bssl_sha384_update(raw_ctx, data, len, kbuf, wbuf);
  bssl_memzero_u8(kbuf, 640ULL);
  bssl_memzero_u8(wbuf, 128ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/sha/sha512.cc.inc
//   :SHA512_Final (L145-L220)
extern \"C\" void bssl_md_sha384_final(u8 *out48, u8 *raw_ctx) {
  u8 kbuf[640];
  u8 wbuf[128];
  sha512_init_k(kbuf);
  bssl_sha384_final(out48, raw_ctx, kbuf, wbuf);
  bssl_memzero_u8(kbuf, 640ULL);
  bssl_memzero_u8(wbuf, 128ULL);
}

static const EVP_MD k_evp_sha256 = {
  672, 32u, 0u,
  &bssl_md_sha256_init,
  &bssl_md_sha256_update,
  &bssl_md_sha256_final,
  nullptr,
  64u, 112u
};

static const EVP_MD k_evp_sha384 = {
  673, 48u, 0u,
  &bssl_md_sha384_init,
  &bssl_md_sha384_update,
  &bssl_md_sha384_final,
  nullptr,
  128u, 208u
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digests.cc.inc
//   :EVP_sha256 (L99-L115)
extern \"C\" const EVP_MD *bssl_evp_sha256() { return &k_evp_sha256; }

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/digest/digests.cc.inc
//   :EVP_sha384 (L124-L140)
extern \"C\" const EVP_MD *bssl_evp_sha384() { return &k_evp_sha384; }
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
