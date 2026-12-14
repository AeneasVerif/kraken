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
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.LibCrypto
meta import LeanQbe.T.Examples.BoringSsl.Record
meta import LeanQbe.T.Examples.BoringSsl.KeySchedule
meta import LeanQbe.T.Examples.BoringSsl.Asymmetric
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL TLS 1.3 Client Handshake FSM & `.data.rel.ro` Vtables (`BoringSsl.Handshake`)

Implements `ssl/tls13_both.cc`, `ssl/tls13_client.cc` (`enum client_hs_state_t`), and
`ssl/handshake.cc` (`SSL_PROTOCOL_METHOD`, `SSL_X509_METHOD`, `ssl_run_handshake`) via
`cpp0_rodata! (wf := true, real_fnptr := true)` with genuine 8-byte function pointers (`0`
`call_table`s):
- Real `.data.rel.ro` `SSL_X509_METHOD` (`40` B: `k_bssl_x509_method`) and `SSL_PROTOCOL_METHOD`
  (`40` B: `k_bssl_tls13_method`).
- Exact RFC 8446 §4.4.3 single-NUL `CertificateVerify` input (`130` B / `146` B), HRR
  `message_hash` transcript replacement (group switch X25519↔P-256 + cookie-only HRR) &
  second-HRR rejection, `X25519` + `SECP256R1` ECDHE shared secret with invalid-point rejection,
  strict `EncryptedExtensions` & `CertificateRequest` parsing, empty client `Certificate` emission,
  pre-wipe fatal alert sealing, constant-time `Finished` MAC verification, and absorbing
  `BSSL_STATE_DEAD` fail-closed zeroization.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Handshake

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_hs_fsm "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len);
i32 bssl_cbs_get_u8(CBS *cbs, u8 *out);
i32 bssl_cbs_get_u16(CBS *cbs, u16 *out);
i32 bssl_cbs_get_u24(CBS *cbs, u32 *out);
i32 bssl_cbs_get_bytes(CBS *cbs, CBS *out, size_t n);
i32 bssl_cbs_get_u8_len_prefixed(CBS *cbs, CBS *out);
i32 bssl_cbs_get_u16_len_prefixed(CBS *cbs, CBS *out);
i32 bssl_cbs_get_u24_len_prefixed(CBS *cbs, CBS *out);

i32 bssl_transcript_init(SSL_TRANSCRIPT *tr, u8 *buf, size_t cap);
i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *tr, u16 cipher_id);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *tr, u8 *out, size_t *out_len);
i32 bssl_transcript_update_for_hrr(SSL_TRANSCRIPT *tr);

i32 bssl_tls13_init_key_schedule(SSL_HANDSHAKE *hs, const u8 *psk, size_t psk_len);
i32 bssl_tls13_advance_key_schedule(SSL_HANDSHAKE *hs, const u8 *in, size_t len);
i32 bssl_tls13_set_read_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_set_write_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_derive_handshake_secrets(SSL_HANDSHAKE *hs);
i32 bssl_tls13_derive_application_secrets(SSL_HANDSHAKE *hs);
i32 bssl_tls13_derive_resumption_secret(SSL_HANDSHAKE *hs);
i32 bssl_tls13_finished_mac(const SSL_HANDSHAKE *hs, u8 *out, size_t *out_len, i32 is_server);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
void bssl_aead_ctx_cleanup(SSL_AEAD_CTX *actx);
i32 bssl_ed25519_verify(const u8 *pub32, const u8 *msg, size_t msg_len, const u8 *sig64);
i32 bssl_x509_extract_ed25519_cert(const u8 *cert_der, size_t cert_len,
                                   size_t *out_tbs_off, size_t *out_tbs_len,
                                   u8 *out_pub32, size_t *out_sig_off);
i32 bssl_x509_verify_ed25519_der(const u8 *cert_der, size_t cert_len,
                                 const u8 *trusted_ca_pk32, u8 *out_pub32);
i32 bssl_x509_verify_ed25519_ca_der(const u8 *cert_der, size_t cert_len,
                                    const u8 *trusted_ca_pk32, u8 *out_pub32);
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                         const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_len);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                         u8 *out_pt, size_t *out_len, u8 *out_type);

u64 X25519(u8 *out_shared, const u8 *priv, const u8 *peer);
void X25519_public_from_private(u8 *out_pub, const u8 *priv);
u64 p256_keygen_sec1(const u8 *scalar_be32, size_t slen, u8 *out_sec1_65, size_t olen);
u64 p256_ecdh_sec1(const u8 *scalar_be32, size_t slen, const u8 *peer_sec1_65, size_t plen,
                   u8 *out_x32, size_t olen);
}

static const u8 k_bssl_hrr_random[32] = {
  0xcfu, 0x21u, 0xadu, 0x74u, 0xe5u, 0x9au, 0x61u, 0x11u,
  0xbeu, 0x1du, 0x8cu, 0x02u, 0x1eu, 0x65u, 0xb8u, 0x91u,
  0xc2u, 0xa2u, 0x11u, 0x16u, 0x7au, 0xbbu, 0x8cu, 0x5eu,
  0x07u, 0x9eu, 0x09u, 0xe2u, 0xc8u, 0xa8u, 0x33u, 0x9cu
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
static u16 hs_read_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
static u32 hs_read_u24(const u8 *p) {
  return (static_cast<u32>(p[0]) << 16) | (static_cast<u32>(p[1]) << 8) |
         static_cast<u32>(p[2]);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc
//   :ssl_crypto_x509_check_client_CA_list (L92-L106)
extern \"C\" i32 bssl_x509_check_ca(void *hs_void) {
  if (hs_void == nullptr) return 0;
  const SSL_HANDSHAKE *hs = reinterpret_cast<const SSL_HANDSHAKE *>(hs_void);
  return (hs->has_trusted_root != 0u) ? 1 : 0;
}
// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc
//   :ssl_crypto_x509_cert_clear (L107-L114)
extern \"C\" void bssl_x509_cert_clear(void *cert) { (void)cert; }
// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:ssl_crypto_x509_cert_free (L115-L119)
extern \"C\" void bssl_x509_cert_free(void *cert) { (void)cert; }
// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc
//   :ssl_crypto_x509_session_clear (L193-L201)
extern \"C\" void bssl_x509_session_clear(void *sess) { (void)sess; }
// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake.cc:ssl_verify_peer_cert (L266-L310)
extern \"C\" i32 bssl_x509_verify_peer_cert(SSL_HANDSHAKE *hs, const u8 *cert_msg, size_t len) {
  if (hs == nullptr || len < 10ULL || cert_msg == nullptr) return 0;
  hs->cert_verified = 0u;
  hs->last_alert = BSSL_AD_DECODE_ERROR;
  size_t ctx_len = static_cast<size_t>(cert_msg[0]);
  if (ctx_len != 0ULL) return 0;
  size_t pos = 1ULL;
  if (pos + 3ULL > len) return 0;
  size_t entries_len = static_cast<size_t>(hs_read_u24(cert_msg + pos));
  pos = pos + 3ULL;
  if (pos + entries_len != len || entries_len < 5ULL) return 0;

  size_t scan = pos;
  size_t count = 0ULL;
  while (scan < len) {
    if (scan + 3ULL > len) return 0;
    size_t clen = static_cast<size_t>(hs_read_u24(cert_msg + scan));
    scan = scan + 3ULL;
    if (clen == 0ULL || scan + clen + 2ULL > len) return 0;
    scan = scan + clen;
    size_t elen = static_cast<size_t>(hs_read_u16(cert_msg + scan));
    if (scan + 2ULL + elen > len) return 0;
    if (elen != 0ULL) {
      size_t ep = scan + 2ULL;
      size_t eend = ep + elen;
      if (ep + 4ULL > eend) return 0;
      size_t exl = static_cast<size_t>(hs_read_u16(cert_msg + ep + 2ULL));
      if (ep + 4ULL + exl > eend) return 0;
      hs->last_alert = BSSL_AD_UNSUPPORTED_EXTENSION;
      return 0;
    }
    scan = scan + 2ULL + elen;
    count = count + 1ULL;
  }
  if (scan != len || count == 0ULL || count > 16ULL) return 0;
  if (hs->has_trusted_root == 0u) {
    bssl_memzero_u8(&hs->peer_pubkey[0], 32ULL);
    hs->last_alert = BSSL_AD_UNKNOWN_CA;
    return 0;
  }

  u8 cur_pk[32];
  u8 next_pk[32];
  bssl_memcpy_u8(&cur_pk[0], &hs->trusted_root_pubkey[0], 32ULL);
  size_t rem = count;
  while (rem > 0ULL) {
    size_t target = rem - 1ULL;
    size_t p = pos;
    size_t k = 0ULL;
    while (k < target) {
      size_t cl = static_cast<size_t>(hs_read_u24(cert_msg + p));
      p = p + 3ULL + cl;
      size_t el = static_cast<size_t>(hs_read_u16(cert_msg + p));
      p = p + 2ULL + el;
      k = k + 1ULL;
    }
    size_t clen = static_cast<size_t>(hs_read_u24(cert_msg + p));
    const u8 *cptr = cert_msg + p + 3ULL;
    i32 ok = (target == 0ULL)
      ? bssl_x509_verify_ed25519_der(cptr, clen, &cur_pk[0], &next_pk[0])
      : bssl_x509_verify_ed25519_ca_der(cptr, clen, &cur_pk[0], &next_pk[0]);
    if (ok == 0) {
      size_t meta_off[1];
      size_t meta_len[1];
      size_t meta_sig[1];
      i32 der_ok = bssl_x509_extract_ed25519_cert(
        cptr, clen, &meta_off[0], &meta_len[0], &next_pk[0], &meta_sig[0]);
      hs->last_alert = (der_ok == 0)
        ? BSSL_AD_DECODE_ERROR
        : ((rem == count) ? BSSL_AD_UNKNOWN_CA : BSSL_AD_BAD_CERTIFICATE);
      bssl_memzero_u8(&cur_pk[0], 32ULL);
      bssl_memzero_u8(&next_pk[0], 32ULL);
      bssl_memzero_u8(&hs->peer_pubkey[0], 32ULL);
      return 0;
    }
    bssl_memcpy_u8(&cur_pk[0], &next_pk[0], 32ULL);
    rem = target;
  }
  bssl_memcpy_u8(&hs->peer_pubkey[0], &cur_pk[0], 32ULL);
  bssl_memzero_u8(&cur_pk[0], 32ULL);
  bssl_memzero_u8(&next_pk[0], 32ULL);
  hs->last_alert = 0u;
  hs->cert_verified = 1u;
  return 1;
}

static const SSL_X509_METHOD k_bssl_x509_method = {
  &bssl_x509_check_ca,
  &bssl_x509_cert_clear,
  &bssl_x509_cert_free,
  &bssl_x509_session_clear,
  &bssl_x509_verify_peer_cert
};

// Seal a fatal alert record BEFORE fail-closed key wipe (`tls13_both.cc`).
// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:ssl_send_alert (L1-L58)
extern \"C\" i32 bssl_tls13_fail_emit(SSL_HANDSHAKE *hs, u32 alert, u8 *out,
                                      size_t *out_len, u8 allow_plain) {
  if (out != nullptr && out_len != nullptr) {
    *out_len = 0ULL;
    if (hs->write_aead.ctx.aead != nullptr) {
      size_t ccs_off = 0ULL;
      if (hs->is_server == 0u && hs->ccs_sent == 0u && hs->in_handshake != 0u) {
        out[0] = 20u; out[1] = 0x03u; out[2] = 0x03u;
        out[3] = 0u; out[4] = 1u; out[5] = 1u;
        ccs_off = 6ULL;
        hs->ccs_sent = 1u;
      }
      u8 abuf[2];
      abuf[0] = 2u;
      abuf[1] = static_cast<u8>(alert & 0xffu);
      size_t alen[1];
      alen[0] = 0ULL;
      i64 src = bssl_tls_seal_record(&hs->write_aead, 21ULL, &abuf[0], 2ULL,
                                     out + ccs_off, &alen[0]);
      if (src > 0) *out_len = ccs_off + alen[0];
    } else if (allow_plain != 0u) {
      out[0] = 21u; out[1] = 0x03u; out[2] = 0x03u;
      out[3] = 0u; out[4] = 2u; out[5] = 2u;
      out[6] = static_cast<u8>(alert & 0xffu);
      *out_len = 7ULL;
    }
  }
  bssl_tls13_fail_closed(hs, alert);
  return -static_cast<i32>(alert);
}

// RFC 8446 §4.4.3 single-NUL `CertificateVerify` signing input (`tls13_both.cc`).
// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_get_cert_verify_signature_input (L59-L104)
extern \"C\" i32 bssl_tls13_cert_verify_sig_input(const SSL_HANDSHAKE *hs, i32 is_server,
                                                  u8 *out146, size_t *out_len) {
  if (!bssl_transcript_get_hash(&hs->transcript, out146 + 98, out_len)) return 0;
  for (size_t i = 0; i < 64ULL; i++) out146[i] = 0x20u;
  if (is_server != 0) {
    bssl_memcpy_u8(out146 + 64,
                   reinterpret_cast<const u8 *>(\"TLS 1.3, server CertificateVerify\"), 33ULL);
  } else {
    bssl_memcpy_u8(out146 + 64,
                   reinterpret_cast<const u8 *>(\"TLS 1.3, client CertificateVerify\"), 33ULL);
  }
  out146[97] = 0x00u;
  *out_len = 98ULL + *out_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake_client.cc
//   :parse_server_version (L547-L578)
static i32 sh_check_sv_ext(const u8 *body_ptr, size_t pos, size_t end_pos) {
  u8 sv_seen = 0u;
  u16 sv_val = 0u;
  size_t p = pos;
  while (p < end_pos) {
    if (p + 4ULL > end_pos) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = hs_read_u16(body_ptr + p);
    size_t el = static_cast<size_t>(hs_read_u16(body_ptr + p + 2ULL));
    p = p + 4ULL;
    if (p + el > end_pos) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (et == 43u) {
      if (sv_seen != 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      if (el != 2ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      sv_val = hs_read_u16(body_ptr + p);
      sv_seen = 1u;
    }
    p = p + el;
  }
  if (sv_seen == 0u || sv_val != 0x0304u) {
    return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :parse_server_hello_tls13 (L108-L135)
extern \"C\" i32 bssl_parse_tls13_sh_raw(const u8 *body_ptr, size_t body_len,
                                         u16 *out_cipher, u16 *out_group,
                                         u8 *out_peer_ks32, u64 *out_ks_len) {
  *out_cipher = 0u;
  *out_group = 0u;
  *out_ks_len = 0ULL;
  if (body_len < 38ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u16 leg_ver = hs_read_u16(body_ptr);
  size_t sid_len = static_cast<size_t>(body_ptr[34]);
  if (sid_len > 32ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t pos = 35ULL + sid_len;
  if (pos + 3ULL > body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u16 cipher = hs_read_u16(body_ptr + pos);
  u8 comp = body_ptr[pos + 2ULL];
  pos = pos + 3ULL;
  if (pos == body_len) return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  if (pos + 2ULL > body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t exts_len = static_cast<size_t>(hs_read_u16(body_ptr + pos));
  pos = pos + 2ULL;
  if (pos + exts_len != body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (exts_len == 0ULL) return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  size_t end_pos = pos + exts_len;
  i32 sv_rc = sh_check_sv_ext(body_ptr, pos, end_pos);
  if (sv_rc != 1) return sv_rc;
  if (leg_ver != 0x0303u || comp != 0u) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);

  u64 is_hrr = bssl_ct_memeq(body_ptr + 2ULL, &k_bssl_hrr_random[0], 32ULL);
  u32 seen = 0u;
  while (pos < end_pos) {
    u16 ext_type = hs_read_u16(body_ptr + pos);
    size_t elen = static_cast<size_t>(hs_read_u16(body_ptr + pos + 2ULL));
    pos = pos + 4ULL;
    if (ext_type == 43u) {
      seen = seen | 1u;
    } else if (ext_type == 51u) {
      if ((seen & 2u) != 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      if (is_hrr == 1ULL) {
        if (elen != 2ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        *out_group = hs_read_u16(body_ptr + pos);
        *out_ks_len = 0ULL;
      } else {
        if (elen < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        u16 grp = hs_read_u16(body_ptr + pos);
        size_t klen = static_cast<size_t>(hs_read_u16(body_ptr + pos + 2ULL));
        if (4ULL + klen != elen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        if (klen == 0ULL) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
        *out_group = grp;
        *out_ks_len = klen;
        if (out_peer_ks32 != nullptr && klen <= 32ULL) {
          bssl_memcpy_u8(out_peer_ks32, body_ptr + pos + 4ULL, klen);
        }
      }
      seen = seen | 2u;
    } else if (ext_type == 44u) {
      if (is_hrr == 0ULL) return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
      if ((seen & 4u) != 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      if (elen < 3ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t cklen = static_cast<size_t>(hs_read_u16(body_ptr + pos));
      if (2ULL + cklen != elen || cklen == 0ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      seen = seen | 4u;
    } else {
      return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
    }
    pos = pos + elen;
  }
  if (is_hrr == 1ULL) {
    if ((seen & 6u) == 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  } else {
    if ((seen & 2u) == 0u) return -static_cast<i32>(BSSL_AD_MISSING_EXTENSION);
  }
  *out_cipher = cipher;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_ext_key_share_parse_serverhello (L2525-L2560)
static i32 hs_extract_sh_p256_ks(SSL_HANDSHAKE *hs, const u8 *body_ptr, size_t body_len) {
  size_t sid_len = static_cast<size_t>(body_ptr[34]);
  size_t pos = 35ULL + sid_len + 3ULL;
  if (pos + 2ULL > body_len) return 0;
  size_t exts_len = static_cast<size_t>(hs_read_u16(body_ptr + pos));
  pos = pos + 2ULL;
  size_t end_pos = pos + exts_len;
  if (end_pos != body_len) return 0;
  while (pos < end_pos) {
    u16 et = hs_read_u16(body_ptr + pos);
    size_t el = static_cast<size_t>(hs_read_u16(body_ptr + pos + 2ULL));
    pos = pos + 4ULL;
    if (et == 51u && el == 69ULL && hs_read_u16(body_ptr + pos) == BSSL_GROUP_SECP256R1 &&
        hs_read_u16(body_ptr + pos + 2ULL) == 65u) {
      bssl_memcpy_u8(&hs->peer_ecdhe_p256[0], body_ptr + pos + 4ULL, 65ULL);
      return 1;
    }
    pos = pos + el;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_cipher.cc:SSL_get_cipher_by_value (L1-L200)
static i32 is_supported_tls13_cipher(u16 c) {
  return (c == 0x1301u || c == 0x1302u || c == 0x1303u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L431-L550)
static i32 hs_sh_run_ecdh_ks_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  if (bssl_transcript_update(&hs->transcript, in, in_len) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u16 grp = (hs->selected_group != 0u) ? hs->selected_group : BSSL_GROUP_X25519;
  if (grp == BSSL_GROUP_SECP256R1) {
    if (p256_ecdh_sec1(&hs->ecdhe_private[0], 32ULL, &hs->peer_ecdhe_p256[0], 65ULL,
                       &hs->ecdhe_shared[0], 32ULL) != 1ULL) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
  } else {
    if (X25519(&hs->ecdhe_shared[0], &hs->ecdhe_private[0], &hs->peer_pubkey[0]) != 1ULL) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
  }
  if (bssl_tls13_init_key_schedule(hs, nullptr, 0ULL) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L431-L550)
extern \"C\" i32 hs_sh_run_ecdh_ks(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_sh_run_ecdh_ks_inner(hs, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L550-L620)
static i32 hs_sh_set_read_inner(SSL_HANDSHAKE *hs) {
  if (bssl_tls13_advance_key_schedule(hs, &hs->ecdhe_shared[0], 32ULL) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (bssl_tls13_derive_handshake_secrets(hs) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  size_t hlen = static_cast<size_t>(hs->hash_len);
  i32 r_ok = hs->method->set_read_state(hs, &hs->server_handshake_secret[0], hlen);
  if (r_ok == 0) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L550-L620)
extern \"C\" i32 hs_sh_set_read(SSL_HANDSHAKE *hs) {
  i32 rc = hs_sh_set_read_inner(hs);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L550-L620)
static i32 hs_sh_set_write_inner(SSL_HANDSHAKE *hs) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  i32 w_ok = hs->method->set_write_state(hs, &hs->client_handshake_secret[0], hlen);
  if (w_ok == 0) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  hs->state = BSSL_STATE_READ_ENCRYPTED_EXTENSIONS;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L550-L620)
extern \"C\" i32 hs_sh_set_write(SSL_HANDSHAKE *hs) {
  i32 rc = hs_sh_set_write_inner(hs);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L620-L661)
static i32 hs_sh_install_keys_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_sh_run_ecdh_ks_inner(hs, in, in_len);
  if (rc != 1) return rc;
  i32 rc2 = hs_sh_set_read_inner(hs);
  if (rc2 != 1) return rc2;
  return hs_sh_set_write_inner(hs);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L620-L661)
extern \"C\" i32 hs_sh_install_keys(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_sh_install_keys_inner(hs, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_hello_retry_request (L150-L380)
static i32 hs_extract_hrr_cookie(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  hs->hrr_cookie_len = 0u;
  hs->hrr_had_cookie = 0u;
  size_t sid_len = static_cast<size_t>(in[38]);
  size_t pos = 4ULL + 34ULL + 1ULL + sid_len + 3ULL;
  if (pos + 2ULL > in_len) return 0;
  size_t exts_len = static_cast<size_t>(hs_read_u16(in + pos));
  pos = pos + 2ULL;
  size_t end_pos = pos + exts_len;
  if (end_pos != in_len) return 0;
  while (pos < end_pos) {
    u16 et = hs_read_u16(in + pos);
    size_t el = static_cast<size_t>(hs_read_u16(in + pos + 2ULL));
    pos = pos + 4ULL;
    if (et == 44u) {
      size_t cklen = static_cast<size_t>(hs_read_u16(in + pos));
      if (cklen == 0ULL || cklen > 126ULL) return 0;
      bssl_memcpy_u8(&hs->hrr_cookie[0], in + pos + 2ULL, cklen);
      hs->hrr_cookie_len = static_cast<u16>(cklen);
      hs->hrr_had_cookie = 1u;
    }
    pos = pos + el;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_hello_retry_request (L184-L362)
static i32 hs_sh_handle_hrr_inner(SSL_HANDSHAKE *hs, u16 cipher, u16 group, u64 ks_len,
                                  const u8 *in, size_t in_len) {
  if (hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR || hs->hrr_received != 0u) {
    return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  }
  if (!hs_extract_hrr_cookie(hs, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  if (group == 0u) {
    if (hs->hrr_had_cookie == 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    hs->hrr_group = 0u;
  } else {
    if (ks_len != 0ULL || (group != BSSL_GROUP_X25519 && group != BSSL_GROUP_SECP256R1)) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    u16 ch1_grp = (hs->selected_group != 0u) ? hs->selected_group : BSSL_GROUP_X25519;
    if (hs->ch1_sent != 0u && group == ch1_grp) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    hs->hrr_group = group;
    hs->selected_group = group;
  }
  hs->cipher_id = cipher;
  hs->hash_len = (cipher == 0x1302u) ? 48u : 32u;
  hs->key_len = (cipher == 0x1301u) ? 16u : 32u;
  hs->hrr_received = 1u;
  if (bssl_transcript_init_hash(&hs->transcript, cipher) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (bssl_transcript_update_for_hrr(&hs->transcript) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (bssl_transcript_update(&hs->transcript, in, in_len) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  hs->state = BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_hello_retry_request (L184-L362)
extern \"C\" i32 hs_sh_handle_hrr(SSL_HANDSHAKE *hs, u16 cipher, u16 group, u64 ks_len,
                                  const u8 *in, size_t in_len) {
  i32 rc = hs_sh_handle_hrr_inner(hs, cipher, group, ks_len, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L431-L661)
static i32 hs_step_server_hello_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  if (in_len < 42ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u16 cipher = 0u;
  u16 group = 0u;
  u64 ks_len = 0ULL;
  i32 parsed = bssl_parse_tls13_sh_raw(
    in + 4, in_len - 4ULL, &cipher, &group, &hs->peer_pubkey[0], &ks_len);
  if (parsed < 0) {
    if (hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR &&
        parsed == -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION)) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    return parsed;
  }
  if (is_supported_tls13_cipher(cipher) == 0) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  size_t sid_len = static_cast<size_t>(in[38]);
  if (sid_len != static_cast<size_t>(hs->legacy_session_id_len)) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  if (sid_len > 0ULL &&
      bssl_ct_memeq(in + 39ULL, &hs->legacy_session_id[0], sid_len) != 1ULL) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  const u8 *srv_rand = in + 6;
  bssl_memcpy_u8(&hs->server_random[0], srv_rand, 32ULL);
  u64 is_hrr = bssl_ct_memeq(srv_rand, &k_bssl_hrr_random[0], 32ULL);
  if (is_hrr == 1ULL) {
    return hs_sh_handle_hrr_inner(hs, cipher, group, ks_len, in, in_len);
  }
  if (hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR && cipher != hs->cipher_id) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  u16 want_grp = (hs->selected_group != 0u) ? hs->selected_group : BSSL_GROUP_X25519;
  if (group != want_grp) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  if (group == BSSL_GROUP_SECP256R1) {
    if (ks_len != 65ULL) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    if (!hs_extract_sh_p256_ks(hs, in + 4, in_len - 4ULL)) {
      return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    }
  } else {
    if (ks_len != 32ULL) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  hs->cipher_id = cipher;
  hs->hash_len = (cipher == 0x1302u) ? 48u : 32u;
  hs->key_len = (cipher == 0x1301u) ? 16u : 32u;
  hs->selected_group = group;
  if (hs->state == BSSL_STATE_READ_SERVER_HELLO) {
    if (bssl_transcript_init_hash(&hs->transcript, cipher) == 0) {
      return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    }
  }
  return hs_sh_install_keys_inner(hs, in, in_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc:do_read_server_hello (L431-L661)
extern \"C\" i32 hs_step_server_hello(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_step_server_hello_inner(hs, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_alpn_list_contains_protocol (L1485-L1499)
static i32 hs_alpn_contains(const SSL_HANDSHAKE *hs, const u8 *proto, size_t plen) {
  size_t total = static_cast<size_t>(hs->alpn_len);
  size_t p = 0ULL;
  while (p < total) {
    size_t n = static_cast<size_t>(hs->alpn[p]);
    p = p + 1ULL;
    if (n == 0ULL || p + n > total) return 0;
    if (n == plen && bssl_ct_memeq(&hs->alpn[p], proto, n) == 1ULL) return 1;
    p = p + n;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_parse_serverhello_tlsext (L4690-L4755)
static i32 hs_step_encrypted_ext_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  size_t blen = in_len - 4ULL;
  if (blen < 2ULL || 2ULL + static_cast<size_t>(hs_read_u16(in + 4)) != blen) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  size_t epos = 6ULL;
  size_t eend = in_len;
  u16 seen_types[16];
  size_t n_seen = 0ULL;
  while (epos < eend) {
    if (epos + 4ULL > eend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = hs_read_u16(in + epos);
    size_t el = static_cast<size_t>(hs_read_u16(in + epos + 2ULL));
    epos = epos + 4ULL;
    if (epos + el > eend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    for (size_t j = 0ULL; j < n_seen; j = j + 1ULL) {
      if (seen_types[j] == et) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (n_seen < 16ULL) {
      seen_types[n_seen] = et;
      n_seen = n_seen + 1ULL;
    }
    if (et == 0x0000u) {
      if ((hs->ch_exts_sent_mask & BSSL_EXT_BIT_SNI) == 0u) {
        return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
      }
      if (el != 0ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    } else if (et == 0x000au) {
      if ((hs->ch_exts_sent_mask & BSSL_EXT_BIT_SUPPORTED_GROUPS) == 0u) {
        return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
      }
    } else if (et == 0x0010u) {
      if ((hs->ch_exts_sent_mask & BSSL_EXT_BIT_ALPN) == 0u) {
        return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
      }
      if (el < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t llen = static_cast<size_t>(hs_read_u16(in + epos));
      if (2ULL + llen != el || llen < 2ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t plen = static_cast<size_t>(in[epos + 2ULL]);
      if (plen == 0ULL || 1ULL + plen != llen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      if (!hs_alpn_contains(hs, in + epos + 3ULL, plen)) {
        return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      }
    } else {
      return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
    }
    epos = epos + el;
  }
  if (!bssl_transcript_update(&hs->transcript, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  hs->state = BSSL_STATE_READ_CERTIFICATE_REQUEST;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_encrypted_extensions (L662-L741)
extern \"C\" i32 hs_step_encrypted_ext(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_step_encrypted_ext_inner(hs, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_certificate_request (L767-L814)
static i32 hs_parse_cert_request(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  size_t blen = in_len - 4ULL;
  if (blen < 3ULL || in[4] != 0u) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t exts_len = static_cast<size_t>(hs_read_u16(in + 5ULL));
  if (3ULL + exts_len != blen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t epos = 7ULL;
  size_t eend = in_len;
  u16 seen[16];
  size_t n_seen = 0ULL;
  u8 sigalgs_seen = 0u;
  while (epos < eend) {
    if (epos + 4ULL > eend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = hs_read_u16(in + epos);
    size_t el = static_cast<size_t>(hs_read_u16(in + epos + 2ULL));
    epos = epos + 4ULL;
    if (epos + el > eend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    for (size_t j = 0ULL; j < n_seen; j = j + 1ULL) {
      if (seen[j] == et) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (n_seen < 16ULL) { seen[n_seen] = et; n_seen = n_seen + 1ULL; }
    if (et == 0x000du) {
      if (el < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t sl = static_cast<size_t>(hs_read_u16(in + epos));
      if (2ULL + sl != el || sl < 2ULL || (sl & 1ULL) != 0ULL) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      sigalgs_seen = 1u;
    } else if (et == 0x002fu) {
      if (el < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t cal = static_cast<size_t>(hs_read_u16(in + epos));
      if (2ULL + cal != el || cal == 0ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t cp = epos + 2ULL;
      size_t cend = cp + cal;
      while (cp < cend) {
        if (cp + 2ULL > cend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        size_t dnl = static_cast<size_t>(hs_read_u16(in + cp));
        cp = cp + 2ULL;
        if (dnl == 0ULL || cp + dnl > cend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        cp = cp + dnl;
      }
    }
    epos = epos + el;
  }
  if (sigalgs_seen == 0u) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  hs->cert_request_seen = 1u;
  if (!bssl_transcript_update(&hs->transcript, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  hs->state = BSSL_STATE_READ_SERVER_CERTIFICATE;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_certificate (L816-L837)
static i32 hs_step_cert_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len, u8 mtype) {
  if (hs->state == BSSL_STATE_READ_CERTIFICATE_REQUEST && mtype == 13u) {
    return hs_parse_cert_request(hs, in, in_len);
  }
  if (mtype != 11u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  if (in_len == 8ULL && in[4] == 0u && hs_read_u24(in + 5ULL) == 0u) {
    return -static_cast<i32>(BSSL_AD_CERTIFICATE_REQUIRED);
  }
  hs->last_alert = BSSL_AD_DECODE_ERROR;
  if (!hs->x509_method->verify_peer_cert(hs, in + 4, in_len - 4ULL)) {
    u32 ad = (hs->last_alert != 0u) ? hs->last_alert : BSSL_AD_DECODE_ERROR;
    return -static_cast<i32>(ad);
  }
  if (!bssl_transcript_update(&hs->transcript, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  hs->state = BSSL_STATE_READ_SERVER_CERTIFICATE_VERIFY;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_certificate (L816-L837)
extern \"C\" i32 hs_step_cert(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len, u8 mtype) {
  i32 rc = hs_step_cert_inner(hs, in, in_len, mtype);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_certificate_verify (L838-L878)
static i32 hs_step_cert_verify_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  size_t blen = in_len - 4ULL;
  if (hs->cert_verified == 0u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  if (blen < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u16 sig_alg = hs_read_u16(in + 4);
  size_t sig_len = static_cast<size_t>(hs_read_u16(in + 6));
  if (4ULL + sig_len != blen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (sig_alg != BSSL_SIGN_ED25519) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  if (sig_len != 64ULL) return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  u8 sig_input[146];
  size_t sig_input_len[1];
  sig_input_len[0] = 0ULL;
  if (!bssl_tls13_cert_verify_sig_input(hs, 1, &sig_input[0], &sig_input_len[0])) {
    bssl_memzero_u8(&sig_input[0], 146ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i32 sig_ok = bssl_ed25519_verify(&hs->peer_pubkey[0], &sig_input[0],
                                   sig_input_len[0], in + 8);
  bssl_memzero_u8(&sig_input[0], 146ULL);
  if (sig_ok != 1) return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  hs->negotiated_sig_alg = sig_alg;
  if (!bssl_transcript_update(&hs->transcript, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  hs->state = BSSL_STATE_READ_SERVER_FINISHED;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_certificate_verify (L838-L878)
extern \"C\" i32 hs_step_cert_verify(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len) {
  i32 rc = hs_step_cert_verify_inner(hs, in, in_len);
  if (rc < 0) bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
static i32 hs_sf_derive_app(SSL_HANDSHAKE *hs, u8 *out, size_t *out_len) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  bssl_memzero_u8(&hs->expected_verify_data[0], 48ULL);
  if (bssl_tls13_advance_key_schedule(hs, &hs->expected_verify_data[0], hlen) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (bssl_tls13_derive_application_secrets(hs) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  size_t fin_off = 0ULL;
  if (hs->cert_request_seen != 0u) {
    out[0] = 11u; out[1] = 0u; out[2] = 0u; out[3] = 4u;
    out[4] = 0u; out[5] = 0u; out[6] = 0u; out[7] = 0u;
    if (bssl_transcript_update(&hs->transcript, out, 8ULL) == 0) {
      return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    }
    fin_off = 8ULL;
  }
  size_t cli_fin_len[1];
  cli_fin_len[0] = 0ULL;
  if (bssl_tls13_finished_mac(hs, out + fin_off + 4ULL, &cli_fin_len[0], 0) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  out[fin_off] = 20u;
  out[fin_off + 1ULL] = 0u;
  out[fin_off + 2ULL] = 0u;
  out[fin_off + 3ULL] = static_cast<u8>(cli_fin_len[0] & 0xffu);
  bssl_memcpy_u8(&hs->expected_verify_data[0], out + fin_off + 4ULL, cli_fin_len[0]);
  if (bssl_transcript_update(&hs->transcript, out + fin_off, 4ULL + cli_fin_len[0]) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  *out_len = fin_off + 4ULL + cli_fin_len[0];
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
static i32 hs_sf_set_read(SSL_HANDSHAKE *hs) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  i32 r_ok = hs->method->set_read_state(hs, &hs->server_traffic_secret_0[0], hlen);
  if (r_ok == 0) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
static i32 hs_sf_set_write(SSL_HANDSHAKE *hs) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  i32 w_ok = hs->method->set_write_state(hs, &hs->client_traffic_secret_0[0], hlen);
  if (w_ok == 0) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  hs->state = BSSL_STATE_DONE;
  hs->wait = BSSL_WAIT_OK;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
static i32 hs_sf_install_app(SSL_HANDSHAKE *hs, u8 *out, size_t *out_len) {
  i32 rc = hs_sf_derive_app(hs, out, out_len);
  if (rc != 1) return rc;
  if (bssl_tls13_derive_resumption_secret(hs) == 0) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i32 r1 = hs_sf_set_read(hs);
  if (r1 != 1) return r1;
  return hs_sf_set_write(hs);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
static i32 hs_step_server_finished_inner(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                                         u8 *out, size_t *out_len) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  size_t blen = in_len - 4ULL;
  if (blen != hlen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u8 exp_mac[48];
  size_t mac_len[1];
  mac_len[0] = 0ULL;
  i32 got_mac = bssl_tls13_finished_mac(hs, &exp_mac[0], &mac_len[0], 1);
  if (got_mac == 0 || mac_len[0] != hlen) {
    bssl_memzero_u8(&exp_mac[0], 48ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u64 match = bssl_ct_memeq(in + 4, &exp_mac[0], hlen);
  bssl_memzero_u8(&exp_mac[0], 48ULL);
  if (match != 1ULL) return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  hs->finished_verified = 1u;
  if (!bssl_transcript_update(&hs->transcript, in, in_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return hs_sf_install_app(hs, out, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_server_finished (L879-L961)
extern \"C\" i32 hs_step_server_finished(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                                         u8 *out, size_t *out_len) {
  i32 rc = hs_step_server_finished_inner(hs, in, in_len, out, out_len);
  if (rc < 0) {
    *out_len = 0ULL;
    bssl_tls13_fail_closed(hs, static_cast<u32>(-rc));
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
// -- intentional deviation [BSSL-DEV-006]: unfragmented HS record model
extern \"C\" i32 bssl_tls13_client_step(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                                        u8 *out, size_t *out_len) {
  *out_len = 0ULL;
  if (hs->dead != 0u || hs->state == BSSL_STATE_DEAD) {
    hs->wait = BSSL_WAIT_ERROR;
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (hs->state == BSSL_STATE_DONE) {
    hs->wait = BSSL_WAIT_OK;
    return 1;
  }
  u8 allow_plain = (hs->state == BSSL_STATE_READ_SERVER_HELLO ||
                    hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR) ? 1u : 0u;
  if (in_len < 4ULL || 4ULL + static_cast<size_t>(hs_read_u24(in + 1)) != in_len) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out, out_len, allow_plain);
  }
  u8 mtype = in[0];
  i32 rc = -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  if (hs->state == BSSL_STATE_READ_SERVER_HELLO ||
      hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR) {
    if (mtype != 2u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, allow_plain);
    }
    rc = hs_step_server_hello_inner(hs, in, in_len);
  } else if (hs->state == BSSL_STATE_READ_ENCRYPTED_EXTENSIONS) {
    if (mtype != 8u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
    }
    rc = hs_step_encrypted_ext_inner(hs, in, in_len);
  } else if (hs->state == BSSL_STATE_READ_CERTIFICATE_REQUEST ||
             hs->state == BSSL_STATE_READ_SERVER_CERTIFICATE) {
    rc = hs_step_cert_inner(hs, in, in_len, mtype);
  } else if (hs->state == BSSL_STATE_READ_SERVER_CERTIFICATE_VERIFY) {
    if (mtype != 15u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
    }
    rc = hs_step_cert_verify_inner(hs, in, in_len);
  } else if (hs->state == BSSL_STATE_READ_SERVER_FINISHED) {
    if (mtype != 20u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
    }
    rc = hs_step_server_finished_inner(hs, in, in_len, out, out_len);
  }
  if (rc < 0) {
    return bssl_tls13_fail_emit(hs, static_cast<u32>(-rc), out, out_len, allow_plain);
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
extern \"C\" i32 bssl_tls13_expect_flight(SSL_HANDSHAKE *hs) {
  return (hs->dead == 0u) ? 1 : 0;
}

static const SSL_PROTOCOL_METHOD k_bssl_tls13_method = {
  0u, 0x0304u,
  &bssl_tls13_expect_flight,
  &bssl_tls13_set_read_state,
  &bssl_tls13_set_write_state,
  &bssl_tls13_client_step
};

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
extern \"C\" const SSL_PROTOCOL_METHOD *bssl_tls13_protocol_method() {
  return &k_bssl_tls13_method;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:ssl_crypto_x509_method (L380-L417)
extern \"C\" const SSL_X509_METHOD *bssl_default_x509_method() {
  return &k_bssl_x509_method;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake.cc:ssl_handshake_new (L40-L150)
extern \"C\" void bssl_hs_zero_all(SSL_HANDSHAKE *hs) {
  hs->state = 0u; hs->wait = 0u; hs->cipher_id = 0u;
  hs->min_version = 0u; hs->max_version = 0u; hs->hash_len = 0u; hs->key_len = 0u;
  hs->in_handshake = 0u; hs->hrr_received = 0u; hs->cert_request_seen = 0u;
  hs->cert_verified = 0u; hs->finished_verified = 0u; hs->early_data_accepted = 0u;
  hs->need_peer_cert = 0u; hs->dead = 0u; hs->key_update_count = 0u; hs->last_alert = 0u;
  hs->method = nullptr; hs->x509_method = nullptr;
  hs->read_aead.ctx.aead = nullptr; bssl_aead_ctx_cleanup(&hs->read_aead);
  hs->write_aead.ctx.aead = nullptr; bssl_aead_ctx_cleanup(&hs->write_aead);
  bssl_memzero_u8(&hs->secret[0], 48ULL);
  bssl_memzero_u8(&hs->early_traffic_secret[0], 48ULL);
  bssl_memzero_u8(&hs->client_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->server_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->client_traffic_secret_0[0], 48ULL);
  bssl_memzero_u8(&hs->server_traffic_secret_0[0], 48ULL);
  bssl_memzero_u8(&hs->exporter_secret[0], 48ULL);
  bssl_memzero_u8(&hs->resumption_master_secret[0], 48ULL);
  bssl_memzero_u8(&hs->read_traffic_secret[0], 48ULL);
  bssl_memzero_u8(&hs->write_traffic_secret[0], 48ULL);
  bssl_memzero_u8(&hs->expected_verify_data[0], 48ULL);
  bssl_memzero_u8(&hs->client_random[0], 32ULL);
  bssl_memzero_u8(&hs->server_random[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_private[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_public[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_shared[0], 32ULL);
  bssl_memzero_u8(&hs->peer_pubkey[0], 32ULL);
  hs->work_buf = nullptr; hs->work_cap = 0ULL;
  bssl_memzero_u8(&hs->trusted_root_pubkey[0], 32ULL);
  bssl_memzero_u8(&hs->legacy_session_id[0], 32ULL);
  hs->has_trusted_root = 0u; hs->legacy_session_id_len = 0u; hs->hrr_group = 0u;
  hs->consec_ccs_count = 0u; hs->ch1_sent = 0u; hs->peer_alert_received = 0u;
  hs->hrr_had_cookie = 0u; hs->hrr_cookie_len = 0u;
  bssl_memzero_u8(&hs->hrr_cookie[0], 126ULL);
  hs->is_server = 0u; hs->key_update_pending = 0u; hs->empty_record_count = 0u;
  hs->warning_alert_count = 0u; hs->ccs_sent = 0u; hs->hs_has_unprocessed = 0u;
  hs->sni_len = 0u; hs->alpn_len = 0u; hs->selected_group = 0u;
  hs->negotiated_sig_alg = 0u; hs->ch_exts_sent_mask = 0u; hs->_pad_flags = 0u;
  bssl_memzero_u8(&hs->ecdhe_public_p256[0], 65ULL);
  bssl_memzero_u8(&hs->peer_ecdhe_p256[0], 65ULL);
  bssl_memzero_u8(&hs->_pad_p256[0], 6ULL);
  bssl_memzero_u8(&hs->sni[0], 64ULL);
  bssl_memzero_u8(&hs->alpn[0], 32ULL);
  hs->hs_buf = nullptr; hs->hs_buf_len = 0ULL; hs->hs_buf_cap = 0ULL;
  hs->read_buf = nullptr; hs->read_buf_len = 0ULL; hs->read_buf_cap = 0ULL;
  hs->hs_read_off = 0ULL;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake.cc:ssl_handshake_new (L40-L150)
// -- intentional deviation [BSSL-DEV-011]: caller-supplied entropy buffer
extern \"C\" i32 bssl_ssl_handshake_init(SSL_HANDSHAKE *hs, u16 cipher_id,
                                        u8 *tr_buf, size_t tr_cap,
                                        const u8 *ch1, size_t ch1_len) {
  if (hs == nullptr || !is_supported_tls13_cipher(cipher_id)) return 0;
  bssl_hs_zero_all(hs);
  hs->state = BSSL_STATE_READ_SERVER_HELLO;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  hs->cipher_id = cipher_id;
  hs->min_version = 0x0304u;
  hs->max_version = 0x0304u;
  hs->hash_len = (cipher_id == 0x1302u) ? 48u : 32u;
  hs->key_len = (cipher_id == 0x1301u) ? 16u : 32u;
  hs->in_handshake = 1u;
  hs->need_peer_cert = 1u;
  hs->is_server = 0u;
  hs->selected_group = BSSL_GROUP_X25519;
  hs->ch_exts_sent_mask = BSSL_EXT_BIT_SUPPORTED_VERSIONS | BSSL_EXT_BIT_SUPPORTED_GROUPS |
                          BSSL_EXT_BIT_SIG_ALGS | BSSL_EXT_BIT_KEY_SHARE;
  hs->method = &k_bssl_tls13_method;
  hs->x509_method = &k_bssl_x509_method;
  bssl_transcript_init(&hs->transcript, tr_buf, tr_cap);
  if (ch1_len > 0ULL && ch1 != nullptr) {
    if (!bssl_transcript_update(&hs->transcript, ch1, ch1_len)) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
static i32 hs_expect_flight(SSL_HANDSHAKE *hs) {
  return hs->method->expect_flight(hs);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake.cc:ssl_run_handshake (L500-L690)
extern \"C\" i32 bssl_ssl_run_handshake(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                                        u8 *out, size_t *out_len) {
  if (hs->dead != 0u || hs->state == BSSL_STATE_DEAD) {
    hs->wait = BSSL_WAIT_ERROR;
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (!hs_expect_flight(hs)) return 0;
  if (hs->state == BSSL_STATE_DONE) return 1;
  return hs->method->do_handshake(hs, in, in_len, out, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:SSL_CTX_get_cert_store (L339-L350)
extern \"C\" i32 bssl_ssl_set_trusted_root(SSL_HANDSHAKE *hs, const u8 *root_pk32) {
  if (hs == nullptr || root_pk32 == nullptr) return 0;
  bssl_memcpy_u8(&hs->trusted_root_pubkey[0], root_pk32, 32ULL);
  hs->has_trusted_root = 1u;
  return 1;
}
"

public theorem bssl_hs_fsm_no_callTables : bsslModNoCallTables bssl_hs_fsm_module = true := by
  t_kernel_rfl

public theorem bssl_hs_fsm_uses_callInd : bsslModUsesCallInd bssl_hs_fsm_module = true := by
  t_kernel_rfl

public theorem bssl_hs_fsm_has_relocs :
    bssl_hs_fsm_module.rodata.any RodataDef.hasRelocs = true :=
  bssl_hs_fsm_rodata_hasRelocs

#assert_std3 bssl_hs_fsm_no_callTables
#assert_std3 bssl_hs_fsm_uses_callInd
#assert_std3 bssl_hs_fsm_has_relocs

end

end LeanQbe.T.Examples.BoringSsl.Handshake
