/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Types
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL Modern `libcrypto`, `.data.rel.ro` Vtables, & `SSLTranscript` (`LibCrypto`)

Elaborated via `cpp0_rodata! (wf := true, real_fnptr := true)` against `"bssl_tls13.hpp"`:
- Real `.data.rel.ro` `EVP_MD` (`56` B: `k_evp_sha256`, `k_evp_sha384`), `EVP_AEAD` (`72` B:
  `k_aead_aes_128_gcm`, `k_aead_aes_256_gcm`, `k_aead_chacha20_poly1305`), and `BIO_METHOD` (`72` B:
  `k_bio_mem_method`) using genuine 8-byte `Expr.fnAddr`/`Expr.callInd` function pointers (`0`
  `call_table`s).
- Streaming `SHA256_CTX` (`112` B) and `SHA512_CTX` (`208` B) dispatch via `EVP_MD::init`/`update`/
  `final_md`, delegating block compression and AEAD cores directly to the verified BoringSSL
  kernels (`bsslHmacHkdfFns`, `boringSha384Fns`, `aesGcmBsslFns`, `chaChaPolyBsslFns`).
- `CBS`/`CBB` codecs, `CRYPTO_tls13_hkdf_expand_label`, and `SSL_TRANSCRIPT` (`Init`, `InitHash`,
  `Update`, `GetHash`, `UpdateForHelloRetryRequest`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.LibCrypto

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_lc_core "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void sha256_init_k(u8 *k256);
void sha256_init_iv(u8 *st32);
void sha256_compress_w(u8 *st32, const u8 *blk64, const u8 *k256, u8 *w256);
void sha256_compress_blocks(u8 *st32, const u8 *data, u64 nblk, const u8 *k256, u8 *w256);
void sha256_store_be(u8 *out32, const u8 *st32);
u64 hkdf_expand_sha256_bssl(u8 *out_ws, u64 okm_len, const u8 *prk, u64 prk_len,
                            const u8 *info, u64 info_len);

void sha512_init_k(u8 *k640);
u64 bssl_sha384_init(u8 *ctx208);
u64 bssl_sha384_update(u8 *ctx208, const u8 *data, u64 len, const u8 *k640, u8 *w128);
u64 bssl_sha384_final(u8 *out48, u8 *ctx208, const u8 *k640, u8 *w128);
u64 bssl_hkdf_expand_sha384(u8 *out_ws, u64 okm_len, const u8 *prk, u64 prk_len,
                            const u8 *info, u64 info_len);

u64 aes128_gcm_bssl_seal(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
u64 aes128_gcm_bssl_open(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aes256_gcm_bssl_seal(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
u64 aes256_gcm_bssl_open(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aead_chacha20_poly1305_bssl_seal(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *pt, u64 pt_len);
u64 aead_chacha20_poly1305_bssl_open(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *ct, u64 ct_len);
}

// ---- Basic Memory & Constant-Time Helpers ----
// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:OPENSSL_cleanse (L300-L306)
extern \"C\" void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n) {
  for (size_t i = 0; i < n; i++) {
    dst[i] = src[i];
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:OPENSSL_cleanse (L307-L320)
extern \"C\" void bssl_memzero_u8(u8 *dst, size_t n) {
  for (size_t i = 0; i < n; i++) {
    dst[i] = 0u;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:CRYPTO_memcmp (L333-L355)
// -- local bugfix: constant-time XOR reduction
extern \"C\" u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n) {
  u64 diff = 0ULL;
  for (size_t i = 0; i < n; i++) {
    diff = diff | static_cast<u64>(a[i] ^ b[i]);
  }
  u64 nz = (diff | (0ULL - diff)) >> 63;
  return 1ULL ^ nz;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:CRYPTO_memcmp (L333-L355)
// -- local bugfix: branchless arithmetic mask wipe
extern \"C\" void bssl_ct_zero_mask(u8 *buf, size_t n, u64 keep) {
  u64 nz = (keep | (0ULL - keep)) >> 63;
  u8 mask = static_cast<u8>((0ULL - nz) & 0xffULL);
  for (size_t i = 0; i < n; i++) {
    buf[i] = buf[i] & mask;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_store_u16_be (L1-L500)
extern \"C\" void bssl_store_u16_be(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_store_u64_be (L1-L500)
extern \"C\" void bssl_store_u64_be(u8 *p, u64 v) {
  p[0] = static_cast<u8>((v >> 56) & 0xffu);
  p[1] = static_cast<u8>((v >> 48) & 0xffu);
  p[2] = static_cast<u8>((v >> 40) & 0xffu);
  p[3] = static_cast<u8>((v >> 32) & 0xffu);
  p[4] = static_cast<u8>((v >> 24) & 0xffu);
  p[5] = static_cast<u8>((v >> 16) & 0xffu);
  p[6] = static_cast<u8>((v >> 8) & 0xffu);
  p[7] = static_cast<u8>(v & 0xffu);
}

// ---- CBS & CBB Byte Codecs ----
// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_init (L80-L97)
extern \"C\" void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len) {
  cbs->data = data;
  cbs->len = len;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u8 (L98-L106)
extern \"C\" i32 bssl_cbs_get_u8(CBS *cbs, u8 *out) {
  if (cbs->len < 1ULL) return 0;
  *out = cbs->data[0];
  cbs->data = cbs->data + 1;
  cbs->len = cbs->len - 1ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
extern \"C\" i32 bssl_cbs_get_u16(CBS *cbs, u16 *out) {
  if (cbs->len < 2ULL) return 0;
  *out = static_cast<u16>((static_cast<u16>(cbs->data[0]) << 8) |
                          static_cast<u16>(cbs->data[1]));
  cbs->data = cbs->data + 2;
  cbs->len = cbs->len - 2ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
extern \"C\" i32 bssl_cbs_get_u24(CBS *cbs, u32 *out) {
  if (cbs->len < 3ULL) return 0;
  *out = (static_cast<u32>(cbs->data[0]) << 16) |
         (static_cast<u32>(cbs->data[1]) << 8) |
         static_cast<u32>(cbs->data[2]);
  cbs->data = cbs->data + 3;
  cbs->len = cbs->len - 3ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_bytes (L171-L185)
extern \"C\" i32 bssl_cbs_get_bytes(CBS *cbs, CBS *out, size_t n) {
  if (cbs->len < n) return 0;
  out->data = cbs->data;
  out->len = n;
  cbs->data = cbs->data + n;
  cbs->len = cbs->len - n;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u8_length_prefixed (L200-L203)
extern \"C\" i32 bssl_cbs_get_u8_len_prefixed(CBS *cbs, CBS *out) {
  u8 n = 0u;
  if (!bssl_cbs_get_u8(cbs, &n)) return 0;
  return bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u16_length_prefixed (L204-L207)
extern \"C\" i32 bssl_cbs_get_u16_len_prefixed(CBS *cbs, CBS *out) {
  u16 n = 0u;
  if (!bssl_cbs_get_u16(cbs, &n)) return 0;
  return bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u24_length_prefixed (L208-L215)
extern \"C\" i32 bssl_cbs_get_u24_len_prefixed(CBS *cbs, CBS *out) {
  u32 n = 0u;
  if (!bssl_cbs_get_u24(cbs, &n)) return 0;
  return bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_init_fixed (L59-L63)
// -- intentional deviation [BSSL-DEV-009]: fixed-cap CBB (zero heap)
extern \"C\" i32 bssl_cbb_init_fixed(CBB *cbb, u8 *buf, size_t cap) {
  if (cbb == nullptr) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(cbb), 48ULL);
  cbb->child = nullptr;
  cbb->is_child = 0;
  cbb->u.base.buf = buf;
  cbb->u.base.len = 0ULL;
  cbb->u.base.cap = cap;
  cbb->u.base.can_resize = 0u;
  cbb->u.base.error = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:cbb_get_base (L161-L166)
static cbb_buffer_st *cbb_get_base(CBB *cbb) {
  if (cbb->is_child != 0) return cbb->u.child.base;
  return &cbb->u.base;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:cbb_on_error (L168-L189)
static void cbb_on_error(CBB *cbb) {
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != nullptr) base->error = 1u;
  cbb->child = nullptr;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_flush (L194-L286)
// -- intentional deviation [BSSL-DEV-010]: encoders migrating to child CBB
extern \"C\" i32 bssl_cbb_flush(CBB *cbb) {
  if (cbb == nullptr) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->error != 0u) return 0;
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    if (cur->is_child == 0 || cur->u.child.base != base ||
        cur->u.child.pending_is_asn1 != 0u) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t offset = cur->u.child.offset;
    size_t pend = static_cast<size_t>(cur->u.child.pending_len_len);
    size_t child_start = offset + pend;
    if (child_start < offset || base->len < child_start || base->cap < base->len) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t len = base->len - child_start;
    size_t rem = pend;
    while (rem > 0ULL) {
      rem = rem - 1ULL;
      base->buf[offset + rem] = static_cast<u8>(len & 0xffULL);
      len = len >> 8;
    }
    if (len != 0ULL) {
      cbb_on_error(cbb);
      return 0;
    }
    cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_discard_child (L504-L515)
extern \"C\" void bssl_cbb_discard_child(CBB *cbb) {
  if (cbb == nullptr) return;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->error != 0u || cbb->child == nullptr) return;
  if (cbb->child->is_child != 0) {
    base->len = cbb->child->u.child.offset;
  }
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    if (cur->is_child != 0) cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :cbb_add_length_prefixed (L308-L339)
static i32 cbb_add_length_prefixed(CBB *cbb, CBB *out_contents, u8 len_len) {
  if (cbb == nullptr || out_contents == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->buf == nullptr) return 0;
  size_t offset = base->len;
  size_t n = static_cast<size_t>(len_len);
  size_t newlen = offset + n;
  if (newlen < offset || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  bssl_memzero_u8(base->buf + offset, n);
  base->len = newlen;
  bssl_memzero_u8(reinterpret_cast<u8 *>(out_contents), 48ULL);
  out_contents->child = nullptr;
  out_contents->is_child = 1;
  out_contents->u.child.base = base;
  out_contents->u.child.offset = offset;
  out_contents->u.child.pending_len_len = len_len;
  out_contents->u.child.pending_is_asn1 = 0u;
  cbb->child = out_contents;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u8_length_prefixed (L341-L343)
extern \"C\" i32 bssl_cbb_add_u8_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 1u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u16_length_prefixed (L345-L347)
extern \"C\" i32 bssl_cbb_add_u16_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 2u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u24_length_prefixed (L349-L351)
extern \"C\" i32 bssl_cbb_add_u24_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 3u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_bytes (L408-L435)
extern \"C\" i32 bssl_cbb_add_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (cbb == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr) return 0;
  if (len > 0ULL && (data == nullptr || base->buf == nullptr)) {
    base->error = 1u;
    return 0;
  }
  if (base->len > base->cap || len > base->cap - base->len) {
    base->error = 1u;
    return 0;
  }
  if (len > 0ULL) {
    bssl_memcpy_u8(base->buf + base->len, data, len);
    base->len = base->len + len;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u8 (L473-L474)
extern \"C\" i32 bssl_cbb_add_u8(CBB *cbb, u8 v) {
  return bssl_cbb_add_bytes(cbb, &v, 1ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L480)
extern \"C\" i32 bssl_cbb_add_u16(CBB *cbb, u16 v) {
  u8 buf[2];
  buf[0] = static_cast<u8>((v >> 8) & 0xffu);
  buf[1] = static_cast<u8>(v & 0xffu);
  return bssl_cbb_add_bytes(cbb, buf, 2ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L485)
extern \"C\" i32 bssl_cbb_add_u24(CBB *cbb, u32 v) {
  if (cbb == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  if (v > 0xffffffu) {
    cbb_on_error(cbb);
    return 0;
  }
  u8 buf[3];
  buf[0] = static_cast<u8>((v >> 16) & 0xffu);
  buf[1] = static_cast<u8>((v >> 8) & 0xffu);
  buf[2] = static_cast<u8>(v & 0xffu);
  return bssl_cbb_add_bytes(cbb, buf, 3ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_finish (L134-L159)
extern \"C\" i32 bssl_cbb_finish(CBB *cbb, u8 **out_data, size_t *out_len) {
  if (cbb == nullptr || cbb->is_child != 0) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  if (out_data != nullptr) *out_data = cbb->u.base.buf;
  if (out_len != nullptr) *out_len = cbb->u.base.len;
  cbb->u.base.buf = nullptr;
  return 1;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_lc_evp "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_store_u64_be(u8 *p, u64 v);
i32 bssl_cbb_init_fixed(CBB *cbb, u8 *buf, size_t cap);
i32 bssl_cbb_add_bytes(CBB *cbb, const u8 *data, size_t len);
i32 bssl_cbb_add_u8(CBB *cbb, u8 v);
i32 bssl_cbb_add_u16(CBB *cbb, u16 v);
i32 bssl_cbb_finish(CBB *cbb, u8 **out_data, size_t *out_len);

void sha256_init_k(u8 *k256);
void sha256_init_iv(u8 *st32);
void sha256_compress_w(u8 *st32, const u8 *blk64, const u8 *k256, u8 *w256);
void sha256_compress_blocks(u8 *st32, const u8 *data, u64 nblk, const u8 *k256, u8 *w256);
void sha256_store_be(u8 *out32, const u8 *st32);
u64 hkdf_expand_sha256_bssl(u8 *out_ws, u64 okm_len, const u8 *prk, u64 prk_len,
                            const u8 *info, u64 info_len);
u64 hmac_sha256(u8 *out32, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work576);

void sha512_init_k(u8 *k640);
u64 bssl_sha384_init(u8 *ctx208);
u64 bssl_sha384_update(u8 *ctx208, const u8 *data, u64 len, const u8 *k640, u8 *w128);
u64 bssl_sha384_final(u8 *out48, u8 *ctx208, const u8 *k640, u8 *w128);
u64 bssl_hkdf_expand_sha384(u8 *out_ws, u64 okm_len, const u8 *prk, u64 prk_len,
                            const u8 *info, u64 info_len);
u64 hmac_sha384(u8 *out48, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work1152);

u64 aes128_gcm_bssl_seal(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
u64 aes128_gcm_bssl_open(u8 *out, const u8 *cfg52, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aes256_gcm_bssl_seal(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *pt, u64 pt_len);
u64 aes256_gcm_bssl_open(u8 *out, const u8 *cfg68, const u8 *aad, u64 aad_len,
                         const u8 *ct, u64 ct_len);
u64 aead_chacha20_poly1305_bssl_seal(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *pt, u64 pt_len);
u64 aead_chacha20_poly1305_bssl_open(u8 *out, const u8 *cfg60, const u8 *aad, u64 aad_len,
                                     const u8 *ct, u64 ct_len);
}

// ---- Real `EVP_MD` Streaming Callbacks (`SHA256_CTX` 112B & `SHA512_CTX` 208B) ----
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

// ---- Real `EVP_AEAD` Vtables (72 B in `.data.rel.ro`) ----
// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_init (L772-L785)
static i32 aead_key_init(u8 *raw_ctx, const u8 *key, size_t key_len,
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

// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :aead_chacha20_poly1305_init (L45-L68)
extern \"C\" i32 bssl_aead_chacha_init(u8 *ctx, const u8 *key, size_t key_len, size_t tag_len) {
  return aead_key_init(ctx, key, key_len, 32ULL, tag_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_cleanup (L786-L787)
extern \"C\" void bssl_aead_cleanup(u8 *raw_ctx) {
  bssl_memzero_u8(raw_ctx, 560ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :aead_aes_gcm_sealv (L788-L834)
static void fill_cfg_words(u8 *cfg, const u8 *key_bytes, size_t key_len,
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

static const EVP_AEAD k_aead_chacha20_poly1305 = {
  32u, 12u, 16u, 16u,
  &bssl_aead_chacha_init, nullptr, &bssl_aead_cleanup,
  &bssl_aead_chacha_openv, &bssl_aead_chacha_sealv, nullptr, nullptr, nullptr
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :EVP_aead_aes_128_gcm (L900-L925)
extern \"C\" const EVP_AEAD *bssl_evp_aead_aes128_gcm() { return &k_aead_aes_128_gcm; }
// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/cipher/e_aes.cc.inc
//   :EVP_aead_aes_256_gcm (L900-L925)
extern \"C\" const EVP_AEAD *bssl_evp_aead_aes256_gcm() { return &k_aead_aes_256_gcm; }
// UPSTREAM: third_party/openssl/boringssl/src/crypto/cipher/e_chacha20poly1305.cc
//   :EVP_aead_chacha20_poly1305 (L400-L401)
extern \"C\" const EVP_AEAD *bssl_evp_aead_chacha20_poly1305() {
  return &k_aead_chacha20_poly1305;
}

// ---- Real `BIO_METHOD` (72 B in `.data.rel.ro`) over `BSSL_BIO_MEM` ----
// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_new (L61-L78)
extern \"C\" i32 bssl_bio_mem_create(void *b) {
  if (b == nullptr) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  bio->buf = nullptr;
  bio->cap = 0ULL;
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 1u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_free (L79-L93)
extern \"C\" i32 bssl_bio_mem_destroy(void *b) {
  if (b == nullptr) return 1;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 0u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_new (L61-L78)
// -- intentional deviation [BSSL-DEV-009]: fixed-cap BSSL_BIO_MEM
extern \"C\" i32 bssl_bio_mem_init(BSSL_BIO_MEM *bio, u8 *buf, size_t cap) {
  if (bio == nullptr || buf == nullptr) return 0;
  bio->buf = buf;
  bio->cap = cap;
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 1u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write_ex (L119-L134)
extern \"C\" i32 bssl_bio_mem_bwrite(void *b, const u8 *d, i32 l) {
  if (b == nullptr || d == nullptr || l < 0) return -1;
  if (l == 0) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr) return -1;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  if (bio->wr >= bio->cap) return -1;
  size_t avail = bio->cap - bio->wr;
  size_t want = static_cast<size_t>(l);
  size_t n = (want <= avail) ? want : avail;
  if (n == 0ULL) return -1;
  bssl_memcpy_u8(bio->buf + bio->wr, d, n);
  bio->wr = bio->wr + n;
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_read (L94-L118)
extern \"C\" i32 bssl_bio_mem_bread(void *b, u8 *d, i32 l) {
  if (b == nullptr || d == nullptr || l < 0) return -1;
  if (l == 0) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr || bio->wr < bio->rd) return -1;
  size_t avail = bio->wr - bio->rd;
  if (avail == 0ULL) {
    return (bio->eof != 0u) ? 0 : -1;
  }
  size_t want = static_cast<size_t>(l);
  size_t n = (want <= avail) ? want : avail;
  bssl_memcpy_u8(d, bio->buf + bio->rd, n);
  bio->rd = bio->rd + n;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write (L108-L134)
extern \"C\" i32 bssl_bio_mem_bwrite_ex(void *b, const u8 *in, size_t inl, size_t *written) {
  if (written != nullptr) *written = 0ULL;
  if (inl > 2147483647ULL) return 0;
  i32 rc = bssl_bio_mem_bwrite(b, in, static_cast<i32>(inl));
  if (rc < 0) return 0;
  if (written != nullptr) *written = static_cast<size_t>(rc);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_puts (L150-L162)
extern \"C\" i32 bssl_bio_mem_bputs(void *b, const char *s) {
  if (b == nullptr || s == nullptr) return -1;
  size_t n = 0ULL;
  while (n < 65536ULL && s[n] != 0) {
    n = n + 1ULL;
  }
  return bssl_bio_mem_bwrite(b, reinterpret_cast<const u8 *>(s), static_cast<i32>(n));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_gets (L135-L149)
extern \"C\" i32 bssl_bio_mem_bgets(void *b, u8 *s, i32 l) {
  if (b == nullptr || s == nullptr || l <= 0) return -1;
  if (l == 1) {
    s[0] = 0u;
    return 0;
  }
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr || bio->wr < bio->rd) return -1;
  size_t avail = bio->wr - bio->rd;
  if (avail == 0ULL) {
    return (bio->eof != 0u) ? 0 : -1;
  }
  size_t max_take = static_cast<size_t>(l - 1);
  if (max_take > avail) max_take = avail;
  size_t n = 0ULL;
  while (n < max_take) {
    u8 ch = bio->buf[bio->rd + n];
    s[n] = ch;
    n = n + 1ULL;
    if (ch == 10u) break;
  }
  s[n] = 0u;
  bio->rd = bio->rd + n;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bssl_bio_mem_ctrl(void *b, i32 cmd, i64 larg, void *parg) {
  (void)parg;
  if (b == nullptr) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (cmd == BSSL_BIO_CTRL_RESET) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
    bio->eof = 0u;
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_EOF) {
    return (bio->wr == bio->rd && bio->eof != 0u) ? 1 : 0;
  }
  if (cmd == BSSL_BIO_CTRL_SET_CLOSE) {
    bio->eof = static_cast<u32>(larg);
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_PENDING) {
    if (bio->wr < bio->rd) return 0;
    return static_cast<i64>(bio->wr - bio->rd);
  }
  if (cmd == BSSL_BIO_CTRL_FLUSH) return 1;
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bssl_bio_mem_callback_ctrl(void *b, i32 cmd, void *fp) {
  (void)b;
  (void)cmd;
  (void)fp;
  return 0;
}

static const BIO_METHOD k_bio_mem_method = {
  1025,
  &bssl_bio_mem_bwrite, &bssl_bio_mem_bwrite_ex, &bssl_bio_mem_bread, &bssl_bio_mem_bgets,
  &bssl_bio_mem_ctrl, &bssl_bio_mem_create, &bssl_bio_mem_destroy, &bssl_bio_mem_callback_ctrl
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:BIO_s_mem (L231-L235)
extern \"C\" const BIO_METHOD *bssl_bio_s_mem() { return &k_bio_mem_method; }

// ---- TLS 1.3 `HKDF-Expand-Label` (`tls13_enc.cc`) ----
// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :CRYPTO_tls13_hkdf_expand_label (L100-L138)
extern \"C\" i32 bssl_tls13_hkdf_expand_label(
    u8 *out, size_t out_len, const EVP_MD *md,
    const CRYPTO_IVEC *secret, const CRYPTO_IVEC *label, const CRYPTO_IVEC *hash) {
  if (md == nullptr || secret == nullptr || label == nullptr || hash == nullptr) return 0;
  if (out == nullptr && out_len > 0ULL) return 0;
  size_t hlen = 0ULL;
  if (md->md_size == 32u) hlen = 32ULL;
  else if (md->md_size == 48u) hlen = 48ULL;
  else return 0;
  if (out_len > 255ULL * hlen || label->len > 249ULL || hash->len > 255ULL) return 0;
  if ((label->len > 0ULL && label->in == nullptr) ||
      (hash->len > 0ULL && hash->in == nullptr) ||
      (secret->len > 0ULL && secret->in == nullptr)) {
    return 0;
  }
  if (out_len == 0ULL) return 1;

  u8 mac_in[576];
  size_t base_off = 48ULL;
  size_t pos = base_off;
  mac_in[pos] = static_cast<u8>((out_len >> 8) & 0xffULL);
  mac_in[pos + 1ULL] = static_cast<u8>(out_len & 0xffULL);
  mac_in[pos + 2ULL] = static_cast<u8>(6ULL + label->len);
  mac_in[pos + 3ULL] = 0x74u;
  mac_in[pos + 4ULL] = 0x6cu;
  mac_in[pos + 5ULL] = 0x73u;
  mac_in[pos + 6ULL] = 0x31u;
  mac_in[pos + 7ULL] = 0x33u;
  mac_in[pos + 8ULL] = 0x20u;
  pos = pos + 9ULL;
  if (label->len > 0ULL) {
    bssl_memcpy_u8(&mac_in[pos], label->in, label->len);
    pos = pos + label->len;
  }
  mac_in[pos] = static_cast<u8>(hash->len & 0xffULL);
  pos = pos + 1ULL;
  if (hash->len > 0ULL) {
    bssl_memcpy_u8(&mac_in[pos], hash->in, hash->len);
    pos = pos + hash->len;
  }
  size_t info_len = pos - base_off;

  u8 key_buf[128];
  const u8 *sec_ptr = secret->in;
  if (secret->len == 0ULL) {
    sec_ptr = &key_buf[0];
  } else if (secret->len <= 128ULL) {
    bssl_memcpy_u8(&key_buf[0], secret->in, secret->len);
    sec_ptr = &key_buf[0];
  }

  u8 tbuf[48];
  u8 ws[1152];
  size_t done = 0ULL;
  u32 ctr = 1u;
  i32 ok = 1;
  while (done < out_len) {
    const u8 *msg_ptr = &mac_in[base_off];
    size_t msg_len = info_len + 1ULL;
    if (ctr > 1u) {
      size_t prev_off = base_off - hlen;
      bssl_memcpy_u8(&mac_in[prev_off], &tbuf[0], hlen);
      msg_ptr = &mac_in[prev_off];
      msg_len = hlen + info_len + 1ULL;
    }
    mac_in[base_off + info_len] = static_cast<u8>(ctr & 0xffu);
    u64 rc = 0ULL;
    if (hlen == 32ULL) {
      rc = hmac_sha256(&tbuf[0], sec_ptr, secret->len, msg_ptr, msg_len, &ws[0]);
    } else {
      rc = hmac_sha384(&tbuf[0], sec_ptr, secret->len, msg_ptr, msg_len, &ws[0]);
    }
    if (rc != 1ULL) {
      ok = 0;
      break;
    }
    size_t rem = out_len - done;
    size_t take = (rem < hlen) ? rem : hlen;
    bssl_memcpy_u8(out + done, &tbuf[0], take);
    done = done + take;
    ctr = ctr + 1u;
  }
  bssl_memzero_u8(&key_buf[0], 128ULL);
  bssl_memzero_u8(&tbuf[0], 48ULL);
  bssl_memzero_u8(&ws[0], 1152ULL);
  bssl_memzero_u8(&mac_in[0], 576ULL);
  if (ok == 0) bssl_memzero_u8(out, out_len);
  return ok;
}

// ---- `SSL_TRANSCRIPT` (`ssl/ssl_transcript.cc`) ----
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

mutual
  @[expose] public def bsslTflatHasCallTable {rs : List Ty} : TFlat rs → Bool
    | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
    | .call _ _ _ k _ | .callInd _ _ _ k => bsslTflatHasCallTable k
    | .callTable _ _ _ _ _ => true
    | .stackalloc _ _ _ b k => bsslTflatHasCallTable b || bsslTflatHasCallTable k
    | .jnz _ t e => bsslTflatHasCallTable t || bsslTflatHasCallTable e
    | .group bs k => bsslTblocksHasCallTable bs || bsslTflatHasCallTable k
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => false

  @[expose] public def bsslTblocksHasCallTable {rs : List Ty} :
      {sig : List (List Ty)} → TBlocks rs sig → Bool
    | _, .nil => false
    | _, .cons b bs => bsslTflatHasCallTable b || bsslTblocksHasCallTable bs
end

mutual
  @[expose] public def bsslTflatHasCallInd {rs : List Ty} : TFlat rs → Bool
    | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
    | .call _ _ _ k _ | .callTable _ _ _ _ k => bsslTflatHasCallInd k
    | .callInd _ _ _ _ => true
    | .stackalloc _ _ _ b k => bsslTflatHasCallInd b || bsslTflatHasCallInd k
    | .jnz _ t e => bsslTflatHasCallInd t || bsslTflatHasCallInd e
    | .group bs k => bsslTblocksHasCallInd bs || bsslTflatHasCallInd k
    | .jump _ _ | .ret _ | .exit _ _ | .hlt => false

  @[expose] public def bsslTblocksHasCallInd {rs : List Ty} :
      {sig : List (List Ty)} → TBlocks rs sig → Bool
    | _, .nil => false
    | _, .cons b bs => bsslTflatHasCallInd b || bsslTblocksHasCallInd bs
end

@[expose] public def bsslModNoCallTables (M : Module) : Bool :=
  M.fns.all fun fn => !(bsslTflatHasCallTable (reifyFunc fn.body))

@[expose] public def bsslModUsesCallInd (M : Module) : Bool :=
  M.fns.any fun fn => bsslTflatHasCallInd (reifyFunc fn.body)

public theorem bssl_lc_no_callTables :
    bsslModNoCallTables bssl_lc_core_module = true ∧
    bsslModNoCallTables bssl_lc_evp_module = true :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

public theorem bssl_lc_uses_callInd :
    bsslModUsesCallInd bssl_lc_evp_module = true := by
  t_kernel_rfl

public theorem bssl_lc_has_relocs :
    bssl_lc_evp_module.rodata.any RodataDef.hasRelocs = true :=
  bssl_lc_evp_rodata_hasRelocs

#assert_std3 bssl_lc_no_callTables
#assert_std3 bssl_lc_uses_callInd
#assert_std3 bssl_lc_has_relocs

end

end LeanQbe.T.Examples.BoringSsl.LibCrypto
