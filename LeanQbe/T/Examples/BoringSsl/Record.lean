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
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.LibCrypto
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL `SSLAEADContext` & TLS 1.3 Record Layer (`BoringSsl.Record`)

Matches upstream `ssl/ssl_aead_ctx.cc` and `ssl/tls_record.cc`:
- Initializes `SSL_AEAD_CTX` (`608` B) from `.data.rel.ro` `EVP_AEAD *` (`aes128-gcm`, `aes256-gcm`,
  `chacha20-poly1305`) invoking `EVP_AEAD::init`, `::sealv`, `::openv`, `::cleanup` via real 8-byte
  `Expr.callInd` function pointers (`0` `call_table`s).
- Enforces BoringSSL `tls13_record_seal` & `tls_open_record` invariants:
  - `seq < 2^64 - 1` (`BSSL_AD_INTERNAL_ERROR = 80`)
  - pre-unpad `TLSInnerPlaintext ≤ 16385` (`BSSL_AD_RECORD_OVERFLOW = 22`) after AEAD open
  - wire ciphertext `≤ 16704` (`BSSL_AD_RECORD_OVERFLOW = 22`)
  - outer record version `0x0303` (`PROTOCOL_VERSION = 70`) & post-open outer record type `0x17`
    (`DECODE_ERROR = 50`)
  - AEAD tag failure or `wire_len < 16` (`BAD_RECORD_MAC = 20`)
  - constant-time reverse unpadding scan rejecting all-zero inner plaintext with
    **`DECRYPT_ERROR = 51`**
  - rejecting inner CCS `0x14` or empty `0x15`/`0x16` with `UNEXPECTED_MESSAGE = 10`
  - `buffers_alias` overlap check in `bssl_tls_seal_record` (`BSSL_AD_INTERNAL_ERROR = 80`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Record

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_rec "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_store_u16_be(u8 *p, u16 v);
void bssl_store_u64_be(u8 *p, u64 v);
const EVP_AEAD *bssl_evp_aead_aes128_gcm();
const EVP_AEAD *bssl_evp_aead_aes256_gcm();
const EVP_AEAD *bssl_evp_aead_chacha20_poly1305();
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_aead_ctx.cc:SSLAEADContext (L30-L45)
static void rec_zero_aead_ctx(SSL_AEAD_CTX *actx) {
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
static i32 rec_buffers_alias(const u8 *a, size_t a_len, const u8 *b, size_t b_len) {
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
static void rec_build_nonce(u8 *nonce12, const u8 *fixed12, u64 seq) {
  bssl_memcpy_u8(nonce12, fixed12, 12ULL);
  u8 seq_be[8];
  bssl_store_u64_be(&seq_be[0], seq);
  for (size_t i = 0; i < 8ULL; i++) {
    nonce12[4ULL + i] = nonce12[4ULL + i] ^ seq_be[i];
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_seal_record (L411-L444)
extern \"C\" i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                                      const u8 *pt, size_t pt_len,
                                      u8 *out_rec, size_t *out_len) {
  u8 ctype = static_cast<u8>(ctype_and_pad & 0xffULL);
  size_t pad_zeros = static_cast<size_t>(ctype_and_pad >> 8);
  if (actx->seq == 0xffffffffffffffffULL || ctype == 0u || actx->ctx.aead == nullptr) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if ((pt == nullptr && pt_len > 0ULL) || out_rec == nullptr || out_len == nullptr) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (pt_len > BSSL_MAX_INNER_PLAINTEXT - 1ULL ||
      pad_zeros > (BSSL_MAX_INNER_PLAINTEXT - 1ULL) - pt_len) {
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  size_t inner_len = pt_len + 1ULL + pad_zeros;
  size_t cipher_len = inner_len + 16ULL;
  size_t total_len = 5ULL + cipher_len;
  if (rec_buffers_alias(pt, pt_len, out_rec, total_len) != 0) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 hdr[5];
  hdr[0] = 0x17u;
  hdr[1] = 0x03u;
  hdr[2] = 0x03u;
  bssl_store_u16_be(&hdr[3], static_cast<u16>(cipher_len));
  bssl_memcpy_u8(out_rec, &hdr[0], 5ULL);

  u8 inner_buf[16385];
  if (pt_len > 0ULL) bssl_memcpy_u8(&inner_buf[0], pt, pt_len);
  inner_buf[pt_len] = ctype;
  if (pad_zeros > 0ULL) bssl_memzero_u8(&inner_buf[pt_len + 1ULL], pad_zeros);

  u8 nonce[12];
  rec_build_nonce(&nonce[0], &actx->fixed_nonce[0], actx->seq);
  CRYPTO_IOVEC iov;
  iov.in = &inner_buf[0];
  iov.out = out_rec + 5;
  iov.len = inner_len;
  CRYPTO_IVEC ad;
  ad.in = &hdr[0];
  ad.len = 5ULL;
  i32 ok = actx->ctx.aead->sealv(
    reinterpret_cast<const u8 *>(&actx->ctx.state[0]), &iov, 1ULL, &nonce[0], &ad, 1ULL);
  bssl_memzero_u8(&inner_buf[0], inner_len);
  bssl_memzero_u8(&nonce[0], 12ULL);
  if (ok == 0) return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  actx->seq = actx->seq + 1ULL;
  *out_len = total_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L115-L260)
// -- local bugfix: explicit memzero of output on AEAD open failure
extern \"C\" i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                                      u8 *out_pt, size_t *out_len, u8 *out_type) {
  if (rec_len < 5ULL) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  if (rec == nullptr) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  size_t wire_len = (static_cast<size_t>(rec[3]) << 8) | static_cast<size_t>(rec[4]);
  if (5ULL + wire_len != rec_len) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  u16 rec_ver = static_cast<u16>((static_cast<u16>(rec[1]) << 8) | static_cast<u16>(rec[2]));
  if (rec_ver != 0x0303u) return -static_cast<i64>(BSSL_AD_PROTOCOL_VERSION);
  if (wire_len > BSSL_MAX_ENCRYPTED_RECORD) {
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  if (actx == nullptr || out_pt == nullptr || out_len == nullptr || out_type == nullptr ||
      actx->ctx.aead == nullptr || actx->seq + 1ULL == 0ULL) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (wire_len < 16ULL) return -static_cast<i64>(BSSL_AD_BAD_RECORD_MAC);
  size_t inner_len = wire_len - 16ULL;

  u8 inner_buf[16688];
  u8 nonce[12];
  rec_build_nonce(&nonce[0], &actx->fixed_nonce[0], actx->seq);
  CRYPTO_IOVEC iov;
  iov.in = rec + 5;
  iov.out = &inner_buf[0];
  iov.len = wire_len;
  CRYPTO_IVEC ad;
  ad.in = rec;
  ad.len = 5ULL;
  i32 ok = actx->ctx.aead->openv(
    reinterpret_cast<const u8 *>(&actx->ctx.state[0]), &iov, 1ULL, &nonce[0], &ad, 1ULL);
  bssl_memzero_u8(&nonce[0], 12ULL);
  if (ok == 0) {
    bssl_memzero_u8(&inner_buf[0], 16688ULL);
    return -static_cast<i64>(BSSL_AD_BAD_RECORD_MAC);
  }
  if (inner_len > BSSL_MAX_INNER_PLAINTEXT) {
    bssl_memzero_u8(&inner_buf[0], inner_len);
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  if (rec[0] != 0x17u) {
    bssl_memzero_u8(&inner_buf[0], inner_len);
    return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  }

  // Constant-time reverse unpadding scan matching `ssl/tls_record.cc:220-228`.
  u64 found = 0ULL;
  u64 found_idx = 0ULL;
  u8 found_type = 0u;
  for (size_t rev = 0; rev < inner_len; rev++) {
    size_t idx = inner_len - 1ULL - rev;
    u8 b = inner_buf[idx];
    u64 bv = static_cast<u64>(b);
    u64 nz = (bv | (0ULL - bv)) >> 63;
    u64 take = nz & (found ^ 1ULL);
    u64 mask = 0ULL - take;
    found_idx = (found_idx & (~mask)) | (static_cast<u64>(idx) & mask);
    found_type = static_cast<u8>((static_cast<u64>(found_type) & (~mask)) | (bv & mask));
    found = found | nz;
  }
  if (found == 0ULL) {
    bssl_memzero_u8(&inner_buf[0], inner_len);
    return -static_cast<i64>(BSSL_AD_DECRYPT_ERROR);
  }
  if (found_type == 0x14u ||
      ((found_type == 0x15u || found_type == 0x16u) && found_idx == 0ULL)) {
    bssl_memzero_u8(&inner_buf[0], inner_len);
    return -static_cast<i64>(BSSL_AD_UNEXPECTED_MESSAGE);
  }
  size_t msg_len = static_cast<size_t>(found_idx);
  if (msg_len > 0ULL) bssl_memcpy_u8(out_pt, &inner_buf[0], msg_len);
  bssl_memzero_u8(&inner_buf[0], inner_len);
  actx->seq = actx->seq + 1ULL;
  *out_len = msg_len;
  *out_type = found_type;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_seal_record (L411-L444)
extern \"C\" i64 bssl_tls_seal_record_cap(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                                          const u8 *pt, size_t pt_len,
                                          u8 *out_rec, size_t *out_len_cap) {
  if (out_len_cap == nullptr) return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  size_t out_cap = *out_len_cap;
  size_t pad_zeros = static_cast<size_t>(ctype_and_pad >> 8);
  if (pt_len > BSSL_MAX_INNER_PLAINTEXT - 1ULL ||
      pad_zeros > (BSSL_MAX_INNER_PLAINTEXT - 1ULL) - pt_len) {
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  size_t need = 5ULL + pt_len + 1ULL + pad_zeros + 16ULL;
  if (need > out_cap) return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  return bssl_tls_seal_record(actx, ctype_and_pad, pt, pt_len, out_rec, out_len_cap);
}
"

public theorem bssl_rec_no_callTables : bsslModNoCallTables bssl_rec_module = true := by
  t_kernel_rfl

public theorem bssl_rec_uses_callInd : bsslModUsesCallInd bssl_rec_module = true := by
  t_kernel_rfl

#assert_std3 bssl_rec_no_callTables
#assert_std3 bssl_rec_uses_callInd

end

end LeanQbe.T.Examples.BoringSsl.Record
