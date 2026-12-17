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
# M7-B Zero-Stack-Bloat TLS 1.3 Record Layer (`BoringSsl.Src.Ssl.TlsRecordM7b`)

Mirrors upstream `ssl/tls_record.cc` (`2` C++0 functions) with:
- Zero 16 KB stack buffers (`u8 inner_buf[16385]` and `u8 inner_buf[16688]` eliminated: raw
  stackalloc drops from `16,442` / `16,740` B to `57` B, aligned `<= 80` B — `> 99.5%` reduction!);
- Explicit in-out `*out_len_cap` on BOTH `bssl_tls_seal_record_m7b` and `bssl_tls_open_record_m7b`
  (retiring `M7B-CAP-1`);
- Exact in-place AEAD staging in `out_rec + 5` (reusing proved Case 4 of `EAes` /
  `EChaCha20Poly1305` `sealv`) and direct decrypt-to-`out_pt` supporting both disjoint `out_pt`
  and exact in-place `out_pt == rec + 5` (Case 3 & Case 4 of `openv`), with full zeroization on
  every error path and trailing-padding scrub on success.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_tls_record_m7b "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_store_u16_be(u8 *p, u16 v);
i32 rec_buffers_alias(const u8 *a, size_t a_len, const u8 *b, size_t b_len);
void rec_build_nonce(u8 *nonce12, const u8 *fixed12, u64 seq);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_seal_record (L411-L444)
extern \"C\" i64 bssl_tls_seal_record_m7b(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                                          const u8 *pt, size_t pt_len,
                                          u8 *out_rec, size_t *out_len_cap) {
  u8 ctype = static_cast<u8>(ctype_and_pad & 0xffULL);
  size_t pad_zeros = static_cast<size_t>(ctype_and_pad >> 8);
  if (actx == nullptr || out_rec == nullptr || out_len_cap == nullptr ||
      (pt == nullptr && pt_len > 0ULL)) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  size_t out_cap = *out_len_cap;
  if (actx->seq == 0xffffffffffffffffULL || ctype == 0u || actx->ctx.aead == nullptr) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (pt_len > BSSL_MAX_INNER_PLAINTEXT - 1ULL ||
      pad_zeros > (BSSL_MAX_INNER_PLAINTEXT - 1ULL) - pt_len) {
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  size_t inner_len = pt_len + 1ULL + pad_zeros;
  size_t cipher_len = inner_len + 16ULL;
  size_t total_len = 5ULL + cipher_len;
  if (total_len > out_cap) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (rec_buffers_alias(pt, pt_len, out_rec, total_len) != 0) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 hdr[5];
  hdr[0] = 0x17u;
  hdr[1] = 0x03u;
  hdr[2] = 0x03u;
  bssl_store_u16_be(&hdr[3], static_cast<u16>(cipher_len));
  bssl_memcpy_u8(out_rec, &hdr[0], 5ULL);

  // Stage TLSInnerPlaintext directly in `out_rec + 5` and encrypt exact in-place (Case 4).
  u8 *body = out_rec + 5;
  if (pt_len > 0ULL) bssl_memcpy_u8(body, pt, pt_len);
  body[pt_len] = ctype;
  if (pad_zeros > 0ULL) bssl_memzero_u8(body + pt_len + 1ULL, pad_zeros);

  u8 nonce[12];
  rec_build_nonce(&nonce[0], &actx->fixed_nonce[0], actx->seq);
  CRYPTO_IOVEC iov;
  iov.in = body;
  iov.out = body;
  iov.len = inner_len;
  CRYPTO_IVEC ad;
  ad.in = &hdr[0];
  ad.len = 5ULL;
  i32 ok = actx->ctx.aead->sealv(
    reinterpret_cast<const u8 *>(&actx->ctx.state[0]), &iov, 1ULL, &nonce[0], &ad, 1ULL);
  bssl_memzero_u8(&nonce[0], 12ULL);
  if (ok == 0) {
    bssl_memzero_u8(out_rec, total_len);
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  actx->seq = actx->seq + 1ULL;
  *out_len_cap = total_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L115-L260)
// -- local bugfix: explicit memzero of output on AEAD open failure and trailing pad wipe
extern \"C\" i64 bssl_tls_open_record_m7b(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                                          u8 *out_pt, size_t *out_len_cap, u8 *out_type) {
  if (rec_len < 5ULL) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  if (rec == nullptr) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  size_t wire_len = (static_cast<size_t>(rec[3]) << 8) | static_cast<size_t>(rec[4]);
  if (5ULL + wire_len != rec_len) return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  u16 rec_ver = static_cast<u16>((static_cast<u16>(rec[1]) << 8) | static_cast<u16>(rec[2]));
  if (rec_ver != 0x0303u) return -static_cast<i64>(BSSL_AD_PROTOCOL_VERSION);
  if (wire_len > BSSL_MAX_ENCRYPTED_RECORD) {
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  if (actx == nullptr || out_pt == nullptr || out_len_cap == nullptr || out_type == nullptr ||
      actx->ctx.aead == nullptr || actx->seq + 1ULL == 0ULL) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (wire_len < 16ULL) return -static_cast<i64>(BSSL_AD_BAD_RECORD_MAC);
  size_t inner_len = wire_len - 16ULL;
  size_t out_cap = *out_len_cap;
  if (out_cap < inner_len) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }
  if (out_pt != rec + 5 && rec_buffers_alias(rec, rec_len, out_pt, inner_len) != 0) {
    return -static_cast<i64>(BSSL_AD_INTERNAL_ERROR);
  }

  u8 hdr[5];
  bssl_memcpy_u8(&hdr[0], rec, 5ULL);
  u8 nonce[12];
  rec_build_nonce(&nonce[0], &actx->fixed_nonce[0], actx->seq);
  CRYPTO_IOVEC iov;
  iov.in = rec + 5;
  iov.out = out_pt;
  iov.len = wire_len;
  CRYPTO_IVEC ad;
  ad.in = &hdr[0];
  ad.len = 5ULL;
  i32 ok = actx->ctx.aead->openv(
    reinterpret_cast<const u8 *>(&actx->ctx.state[0]), &iov, 1ULL, &nonce[0], &ad, 1ULL);
  bssl_memzero_u8(&nonce[0], 12ULL);
  if (ok == 0) {
    bssl_memzero_u8(out_pt, inner_len);
    return -static_cast<i64>(BSSL_AD_BAD_RECORD_MAC);
  }
  if (inner_len > BSSL_MAX_INNER_PLAINTEXT) {
    bssl_memzero_u8(out_pt, inner_len);
    return -static_cast<i64>(BSSL_AD_RECORD_OVERFLOW);
  }
  if (hdr[0] != 0x17u) {
    bssl_memzero_u8(out_pt, inner_len);
    return -static_cast<i64>(BSSL_AD_DECODE_ERROR);
  }

  // Constant-time reverse unpadding scan directly on `out_pt[0..inner_len)` (0 stack scratch).
  u64 found = 0ULL;
  u64 found_idx = 0ULL;
  u8 found_type = 0u;
  for (size_t rev = 0; rev < inner_len; rev++) {
    size_t idx = inner_len - 1ULL - rev;
    u8 b = out_pt[idx];
    u64 bv = static_cast<u64>(b);
    u64 nz = (bv | (0ULL - bv)) >> 63;
    u64 take = nz & (found ^ 1ULL);
    u64 mask = 0ULL - take;
    found_idx = (found_idx & (~mask)) | (static_cast<u64>(idx) & mask);
    found_type = static_cast<u8>((static_cast<u64>(found_type) & (~mask)) | (bv & mask));
    found = found | nz;
  }
  if (found == 0ULL) {
    bssl_memzero_u8(out_pt, inner_len);
    return -static_cast<i64>(BSSL_AD_DECRYPT_ERROR);
  }
  if (found_type == 0x14u ||
      ((found_type == 0x15u || found_type == 0x16u) && found_idx == 0ULL)) {
    bssl_memzero_u8(out_pt, inner_len);
    return -static_cast<i64>(BSSL_AD_UNEXPECTED_MESSAGE);
  }
  size_t msg_len = static_cast<size_t>(found_idx);
  bssl_memzero_u8(out_pt + msg_len, inner_len - msg_len);
  actx->seq = actx->seq + 1ULL;
  *out_len_cap = msg_len;
  *out_type = found_type;
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecordM7b
