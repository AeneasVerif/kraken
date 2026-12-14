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
public import LeanQbe.T.Examples.BoringSsl.Handshake
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.LibCrypto
meta import LeanQbe.T.Examples.BoringSsl.Record
meta import LeanQbe.T.Examples.BoringSsl.KeySchedule
meta import LeanQbe.T.Examples.BoringSsl.Asymmetric
meta import LeanQbe.T.Examples.BoringSsl.Handshake
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# RFC 8446 Record-Layer Client & Application/KeyUpdate Wire Driver (`BoringSsl.WireTransport`)

Provides the record-framed and streaming RFC 8446 client `ClientHello` (X25519 + P-256, SNI, ALPN,
HRR cookie), handshake reassembly (`hs->hs_buf`), flight-boundary `has_unprocessed_handshake_data`
enforcement, unified `ssl_process_alert` + `close_notify`, middlebox-compat CCS placement, and
bidirectional `ApplicationData` / `KeyUpdate` / `NewSessionTicket` handlers over `SSL_HANDSHAKE`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.WireTransport

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_wire "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 bssl_tls13_rotate_traffic_key(SSL_HANDSHAKE *hs, i32 is_read);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
i32 bssl_tls13_fail_emit(SSL_HANDSHAKE *hs, u32 alert, u8 *out,
                         size_t *out_len, u8 allow_plain);
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                         const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_len);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                         u8 *out_pt, size_t *out_len, u8 *out_type);
void X25519_public_from_private(u8 *out_pub, const u8 *priv);
u64 p256_keygen_sec1(const u8 *scalar_be32, size_t slen, u8 *out_sec1_65, size_t olen);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
static u16 cw_read_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
static u32 cw_read_u24(const u8 *p) {
  return (static_cast<u32>(p[0]) << 16) | (static_cast<u32>(p[1]) << 8) |
         static_cast<u32>(p[2]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L480)
static void cw_write_u16_be(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L485)
static void cw_write_u24_be(u8 *p, size_t v) {
  p[0] = static_cast<u8>((v >> 16) & 0xffu);
  p[1] = static_cast<u8>((v >> 8) & 0xffu);
  p[2] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:ssl_send_alert (L1-L58)
static i32 cw_fail(SSL_HANDSHAKE *hs, u32 alert) {
  bssl_tls13_fail_closed(hs, alert);
  return -static_cast<i32>(alert);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc:ext_sni_add_clienthello (L520-L547)
extern \"C\" i32 bssl_tls13_set_sni(SSL_HANDSHAKE *hs, const u8 *host, size_t host_len) {
  if (hs == nullptr || host == nullptr || host_len == 0ULL || host_len > 64ULL) return 0;
  bssl_memcpy_u8(&hs->sni[0], host, host_len);
  hs->sni_len = static_cast<u8>(host_len);
  hs->ch_exts_sent_mask = hs->ch_exts_sent_mask | BSSL_EXT_BIT_SNI;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_is_valid_alpn_list (L1454-L1468)
extern \"C\" i32 bssl_tls13_set_alpn(SSL_HANDSHAKE *hs, const u8 *protos, size_t protos_len) {
  if (hs == nullptr || protos == nullptr || protos_len < 2ULL || protos_len > 32ULL) return 0;
  size_t p = 0ULL;
  while (p < protos_len) {
    size_t n = static_cast<size_t>(protos[p]);
    p = p + 1ULL;
    if (n == 0ULL || p + n > protos_len) return 0;
    p = p + n;
  }
  bssl_memcpy_u8(&hs->alpn[0], protos, protos_len);
  hs->alpn_len = static_cast<u8>(protos_len);
  hs->ch_exts_sent_mask = hs->ch_exts_sent_mask | BSSL_EXT_BIT_ALPN;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:ssl_process_alert (L445-L500)
extern \"C\" i32 bssl_tls13_process_alert(
    SSL_HANDSHAKE *hs, const u8 *alert_bytes, size_t alert_len,
    u8 *out_rec, size_t *out_rec_len, u8 allow_plain) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || alert_bytes == nullptr) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  if (alert_len != 2ULL) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
  }
  u8 level = alert_bytes[0];
  u8 desc = alert_bytes[1];
  if (level == 1u) {
    if (desc == BSSL_AD_CLOSE_NOTIFY) return 0;
    if (desc != BSSL_AD_USER_CANCELED) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
    }
    hs->warning_alert_count = static_cast<u8>(hs->warning_alert_count + 1u);
    if (hs->warning_alert_count > BSSL_MAX_WARNING_ALERTS) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE,
                                  out_rec, out_rec_len, allow_plain);
    }
    return 2;
  }
  if (level == 2u) {
    hs->peer_alert_received = (desc != 0u) ? desc : 1u;
    u32 pad = (desc != 0u) ? static_cast<u32>(desc) : BSSL_AD_UNEXPECTED_MESSAGE;
    bssl_tls13_fail_closed(hs, pad);
    return -static_cast<i32>(pad);
  }
  return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_rec, out_rec_len, allow_plain);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/s3_pkt.cc:ssl3_send_alert (L390-L430)
extern \"C\" i32 bssl_tls13_close_notify(SSL_HANDSHAKE *hs, u8 *out_rec, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (hs == nullptr || hs->dead != 0u || out_rec == nullptr || out_len == nullptr ||
      hs->write_aead.ctx.aead == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 cn[2];
  cn[0] = 1u;
  cn[1] = 0u;
  i64 src = bssl_tls_seal_record(&hs->write_aead, 21ULL, &cn[0], 2ULL, out_rec, out_len);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_key_share.cc:Generate (L55-L78)
static i32 cw_gen_keypair(SSL_HANDSHAKE *hs, u16 grp) {
  if (grp == BSSL_GROUP_SECP256R1) {
    if (p256_keygen_sec1(&hs->ecdhe_private[0], 32ULL, &hs->ecdhe_public_p256[0], 65ULL) == 1ULL) {
      return 1;
    }
    hs->ecdhe_private[0] = hs->ecdhe_private[0] & 0x7fu;
    hs->ecdhe_private[31] = hs->ecdhe_private[31] | 1u;
    return (p256_keygen_sec1(&hs->ecdhe_private[0], 32ULL,
                             &hs->ecdhe_public_p256[0], 65ULL) == 1ULL) ? 1 : 0;
  }
  X25519_public_from_private(&hs->ecdhe_public[0], &hs->ecdhe_private[0]);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake_client.cc
//   :ssl_write_client_hello (L300-L546)
extern \"C\" i32 bssl_tls13_build_client_hello_rec(
    SSL_HANDSHAKE *hs, const u8 *sess_id, size_t sid_len,
    u8 *out_rec, size_t *out_rec_len, size_t out_cap) {
  if (hs == nullptr || out_rec == nullptr || out_rec_len == nullptr || sid_len > 32ULL) return 0;
  if (hs->hrr_received == 0u) {
    hs->legacy_session_id_len = static_cast<u8>(sid_len);
    if (sid_len > 0ULL && sess_id != nullptr) {
      bssl_memcpy_u8(&hs->legacy_session_id[0], sess_id, sid_len);
    }
  } else {
    sid_len = static_cast<size_t>(hs->legacy_session_id_len);
    sess_id = &hs->legacy_session_id[0];
  }
  u16 grp = (hs->selected_group == BSSL_GROUP_SECP256R1)
    ? BSSL_GROUP_SECP256R1 : BSSL_GROUP_X25519;
  hs->selected_group = grp;
  if (!cw_gen_keypair(hs, grp)) return 0;
  size_t ks_pub_len = (grp == BSSL_GROUP_SECP256R1) ? 65ULL : 32ULL;
  size_t ks_ext_len = 10ULL + ks_pub_len;
  size_t sni_ext_len = (hs->sni_len > 0u) ? (9ULL + static_cast<size_t>(hs->sni_len)) : 0ULL;
  size_t alpn_ext_len = (hs->alpn_len > 0u) ? (6ULL + static_cast<size_t>(hs->alpn_len)) : 0ULL;
  size_t cookie_ext_len = (hs->hrr_received != 0u && hs->hrr_had_cookie != 0u)
    ? (6ULL + static_cast<size_t>(hs->hrr_cookie_len)) : 0ULL;
  // supported_versions (7) + supported_groups (10: X25519 + P-256) + sig_algs (8) + key_share
  size_t exts_len = 7ULL + 10ULL + 8ULL + ks_ext_len + sni_ext_len + alpn_ext_len + cookie_ext_len;
  size_t body_len = 2ULL + 32ULL + 1ULL + sid_len + 2ULL + 6ULL + 2ULL + 2ULL + exts_len;
  size_t msg_len = 4ULL + body_len;
  if (5ULL + msg_len > out_cap) return 0;
  out_rec[0] = 22u; out_rec[1] = 0x03u; out_rec[2] = 0x01u;
  cw_write_u16_be(out_rec + 3, static_cast<u16>(msg_len));
  u8 *m = out_rec + 5;
  m[0] = 1u; cw_write_u24_be(m + 1, body_len);
  size_t pos = 4ULL;
  m[pos] = 0x03u; m[pos + 1] = 0x03u; pos = pos + 2ULL;
  bssl_memcpy_u8(m + pos, &hs->client_random[0], 32ULL); pos = pos + 32ULL;
  m[pos] = static_cast<u8>(sid_len); pos = pos + 1ULL;
  if (sid_len > 0ULL && sess_id != nullptr) {
    bssl_memcpy_u8(m + pos, sess_id, sid_len); pos = pos + sid_len;
  }
  cw_write_u16_be(m + pos, 6u); cw_write_u16_be(m + pos + 2ULL, 0x1302u);
  cw_write_u16_be(m + pos + 4ULL, 0x1301u); cw_write_u16_be(m + pos + 6ULL, 0x1303u);
  pos = pos + 8ULL;
  m[pos] = 1u; m[pos + 1] = 0u; pos = pos + 2ULL;
  cw_write_u16_be(m + pos, static_cast<u16>(exts_len)); pos = pos + 2ULL;
  cw_write_u16_be(m + pos, 0x002bu); cw_write_u16_be(m + pos + 2ULL, 3u);
  m[pos + 4ULL] = 2u; cw_write_u16_be(m + pos + 5ULL, 0x0304u); pos = pos + 7ULL;
  cw_write_u16_be(m + pos, 0x000au); cw_write_u16_be(m + pos + 2ULL, 6u);
  cw_write_u16_be(m + pos + 4ULL, 4u); cw_write_u16_be(m + pos + 6ULL, BSSL_GROUP_X25519);
  cw_write_u16_be(m + pos + 8ULL, BSSL_GROUP_SECP256R1); pos = pos + 10ULL;
  cw_write_u16_be(m + pos, 0x000du); cw_write_u16_be(m + pos + 2ULL, 4u);
  cw_write_u16_be(m + pos + 4ULL, 2u); cw_write_u16_be(m + pos + 6ULL, BSSL_SIGN_ED25519);
  pos = pos + 8ULL;
  cw_write_u16_be(m + pos, 0x0033u);
  cw_write_u16_be(m + pos + 2ULL, static_cast<u16>(6ULL + ks_pub_len));
  cw_write_u16_be(m + pos + 4ULL, static_cast<u16>(4ULL + ks_pub_len));
  cw_write_u16_be(m + pos + 6ULL, grp);
  cw_write_u16_be(m + pos + 8ULL, static_cast<u16>(ks_pub_len));
  if (grp == BSSL_GROUP_SECP256R1) {
    bssl_memcpy_u8(m + pos + 10ULL, &hs->ecdhe_public_p256[0], 65ULL);
  } else {
    bssl_memcpy_u8(m + pos + 10ULL, &hs->ecdhe_public[0], 32ULL);
  }
  pos = pos + ks_ext_len;
  if (sni_ext_len > 0ULL) {
    size_t sl = static_cast<size_t>(hs->sni_len);
    cw_write_u16_be(m + pos, 0x0000u); cw_write_u16_be(m + pos + 2ULL, static_cast<u16>(5ULL + sl));
    cw_write_u16_be(m + pos + 4ULL, static_cast<u16>(3ULL + sl)); m[pos + 6ULL] = 0u;
    cw_write_u16_be(m + pos + 7ULL, static_cast<u16>(sl));
    bssl_memcpy_u8(m + pos + 9ULL, &hs->sni[0], sl);
    pos = pos + sni_ext_len;
  }
  if (alpn_ext_len > 0ULL) {
    size_t al = static_cast<size_t>(hs->alpn_len);
    cw_write_u16_be(m + pos, 0x0010u); cw_write_u16_be(m + pos + 2ULL, static_cast<u16>(2ULL + al));
    cw_write_u16_be(m + pos + 4ULL, static_cast<u16>(al));
    bssl_memcpy_u8(m + pos + 6ULL, &hs->alpn[0], al);
    pos = pos + alpn_ext_len;
  }
  if (cookie_ext_len > 0ULL) {
    size_t ckl = static_cast<size_t>(hs->hrr_cookie_len);
    cw_write_u16_be(m + pos, 0x002cu);
    cw_write_u16_be(m + pos + 2ULL, static_cast<u16>(2ULL + ckl));
    cw_write_u16_be(m + pos + 4ULL, static_cast<u16>(ckl));
    bssl_memcpy_u8(m + pos + 6ULL, &hs->hrr_cookie[0], ckl);
  }
  u16 mask = BSSL_EXT_BIT_SUPPORTED_VERSIONS | BSSL_EXT_BIT_SUPPORTED_GROUPS |
             BSSL_EXT_BIT_SIG_ALGS | BSSL_EXT_BIT_KEY_SHARE;
  if (sni_ext_len > 0ULL) mask = mask | BSSL_EXT_BIT_SNI;
  if (alpn_ext_len > 0ULL) mask = mask | BSSL_EXT_BIT_ALPN;
  if (cookie_ext_len > 0ULL) mask = mask | BSSL_EXT_BIT_COOKIE;
  hs->ch_exts_sent_mask = mask;
  if (!bssl_transcript_update(&hs->transcript, m, msg_len)) return 0;
  hs->ch1_sent = 1u;
  *out_rec_len = 5ULL + msg_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/s3_both.cc:tls_append_handshake_data (L455-L462)
static void cw_ensure_hs_buf(SSL_HANDSHAKE *hs, u8 **out_pt_buf, size_t *out_pt_cap) {
  if (hs->hs_buf != nullptr && hs->hs_buf_cap > 0ULL) {
    *out_pt_buf = hs->work_buf;
    *out_pt_cap = hs->work_cap;
    return;
  }
  if (hs->work_buf != nullptr && hs->work_cap >= 34000ULL) {
    *out_pt_buf = hs->work_buf;
    *out_pt_cap = 16896ULL;
    hs->hs_buf = hs->work_buf + 16896ULL;
    hs->hs_buf_cap = hs->work_cap - 16896ULL;
    return;
  }
  if (hs->work_buf != nullptr && hs->work_cap >= 16384ULL) {
    size_t half = hs->work_cap >> 1;
    *out_pt_buf = hs->work_buf;
    *out_pt_cap = half;
    hs->hs_buf = hs->work_buf + half;
    hs->hs_buf_cap = hs->work_cap - half;
    return;
  }
  *out_pt_buf = hs->work_buf;
  *out_pt_cap = hs->work_cap;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/s3_both.cc
//   :tls_has_unprocessed_handshake_data (L442-L453)
static u8 cw_is_flight_boundary(u32 prev_st, u32 next_st) {
  if ((prev_st == BSSL_STATE_READ_SERVER_HELLO ||
       prev_st == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR) &&
      (next_st == BSSL_STATE_READ_ENCRYPTED_EXTENSIONS ||
       next_st == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR ||
       next_st == BSSL_STATE_SEND_SECOND_CLIENT_HELLO)) {
    return 1u;
  }
  if (prev_st == BSSL_STATE_READ_SERVER_FINISHED && next_st == BSSL_STATE_DONE) return 1u;
  return 0u;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
static i32 cw_run_hs_msgs(SSL_HANDSHAKE *hs, const u8 *hs_bytes, size_t hs_len,
                          u8 *out_rec, size_t *out_rec_len) {
  if (hs->hs_buf != nullptr && hs->hs_buf_cap > 0ULL) {
    if (hs_len > hs->hs_buf_cap - hs->hs_buf_len) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_rec, out_rec_len, ap);
    }
    if (hs_len > 0ULL) {
      bssl_memcpy_u8(hs->hs_buf + hs->hs_buf_len, hs_bytes, hs_len);
      hs->hs_buf_len = hs->hs_buf_len + hs_len;
    }
    size_t pos = 0ULL;
    size_t fin_len = 0ULL;
    while (pos + 4ULL <= hs->hs_buf_len) {
      size_t ml = static_cast<size_t>(cw_read_u24(hs->hs_buf + pos + 1ULL));
      if (4ULL + ml > hs->hs_buf_cap) {
        hs->hs_buf_len = 0ULL;
        u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
        return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_rec, out_rec_len, ap);
      }
      if (pos + 4ULL + ml > hs->hs_buf_len) break;
      u32 prev_st = hs->state;
      *out_rec_len = 0ULL;
      i32 rc = hs->method->do_handshake(hs, hs->hs_buf + pos, 4ULL + ml, out_rec, out_rec_len);
      if (rc != 1) { hs->hs_buf_len = 0ULL; return rc; }
      if (*out_rec_len > 0ULL) fin_len = *out_rec_len;
      pos = pos + 4ULL + ml;
      if (cw_is_flight_boundary(prev_st, hs->state) != 0u && pos < hs->hs_buf_len) {
        hs->hs_buf_len = 0ULL;
        hs->hs_has_unprocessed = 1u;
        if (prev_st == BSSL_STATE_READ_SERVER_FINISHED) {
          hs->method->set_write_state(hs, &hs->client_handshake_secret[0],
                                      static_cast<size_t>(hs->hash_len));
        }
        u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
        return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, ap);
      }
    }
    size_t rem = hs->hs_buf_len - pos;
    if (rem > 0ULL && pos > 0ULL) {
      for (size_t i = 0ULL; i < rem; i = i + 1ULL) hs->hs_buf[i] = hs->hs_buf[pos + i];
    }
    hs->hs_buf_len = rem;
    hs->hs_has_unprocessed = (rem > 0ULL) ? 1u : 0u;
    *out_rec_len = fin_len;
    return 1;
  }
  size_t pos = 0ULL;
  size_t fin_len = 0ULL;
  while (pos < hs_len) {
    if (pos + 4ULL > hs_len) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, ap);
    }
    size_t ml = static_cast<size_t>(cw_read_u24(hs_bytes + pos + 1ULL));
    if (pos + 4ULL + ml > hs_len) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, ap);
    }
    u32 prev_st = hs->state;
    *out_rec_len = 0ULL;
    i32 rc = hs->method->do_handshake(hs, hs_bytes + pos, 4ULL + ml, out_rec, out_rec_len);
    if (rc != 1) return rc;
    if (*out_rec_len > 0ULL) fin_len = *out_rec_len;
    pos = pos + 4ULL + ml;
    if (cw_is_flight_boundary(prev_st, hs->state) != 0u && pos < hs_len) {
      hs->hs_has_unprocessed = 1u;
      if (prev_st == BSSL_STATE_READ_SERVER_FINISHED) {
        hs->method->set_write_state(hs, &hs->client_handshake_secret[0],
                                    static_cast<size_t>(hs->hash_len));
      }
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, ap);
    }
  }
  *out_rec_len = fin_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_finished (L658-L679)
static i32 cw_seal_client_fin(SSL_HANDSHAKE *hs, u8 *pt_buf, u8 *out_rec,
                              size_t *out_rec_len, size_t fin_len) {
  bssl_memcpy_u8(pt_buf, out_rec, fin_len);
  size_t ccs_off = 0ULL;
  if (hs->ccs_sent == 0u) {
    out_rec[0] = 20u; out_rec[1] = 0x03u; out_rec[2] = 0x03u;
    out_rec[3] = 0u; out_rec[4] = 1u; out_rec[5] = 1u;
    ccs_off = 6ULL;
    hs->ccs_sent = 1u;
  }
  size_t hlen = static_cast<size_t>(hs->hash_len);
  if (!hs->method->set_write_state(hs, &hs->client_handshake_secret[0], hlen)) {
    bssl_memzero_u8(pt_buf, fin_len);
    return cw_fail(hs, BSSL_AD_INTERNAL_ERROR);
  }
  size_t sealed_len[1];
  sealed_len[0] = 0ULL;
  i64 src = bssl_tls_seal_record(&hs->write_aead, 22ULL, pt_buf, fin_len,
                                 out_rec + ccs_off, &sealed_len[0]);
  bssl_memzero_u8(pt_buf, fin_len);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
  *out_rec_len = ccs_off + sealed_len[0];
  if (!hs->method->set_write_state(hs, &hs->client_traffic_secret_0[0], hlen)) {
    return cw_fail(hs, BSSL_AD_INTERNAL_ERROR);
  }
  bssl_memzero_u8(&hs->secret[0], 48ULL);
  bssl_memzero_u8(&hs->client_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->server_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->ecdhe_private[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_shared[0], 32ULL);
  hs->in_handshake = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L91-L260)
// -- intentional deviation [BSSL-DEV-006]: expects complete HS record
extern \"C\" i32 bssl_tls13_client_recv_record(
    SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
    u8 *out_rec, size_t *out_rec_len) {
  *out_rec_len = 0ULL;
  if (hs->dead != 0u || hs->state == BSSL_STATE_DEAD) {
    hs->wait = BSSL_WAIT_ERROR;
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u32 pre_state = hs->state;
  u8 was_hrr = hs->hrr_received;
  u8 allow_plain = (pre_state == BSSL_STATE_READ_SERVER_HELLO ||
                    pre_state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR) ? 1u : 0u;
  if (rec == nullptr || rec_len < 5ULL) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
  }
  size_t rec_body = static_cast<size_t>(cw_read_u16(rec + 3));
  if (5ULL + rec_body != rec_len) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
  }
  if (rec[0] == 20u) {
    if (rec[1] != 0x03u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_PROTOCOL_VERSION, out_rec, out_rec_len, allow_plain);
    }
    u8 ccs_allowed = (hs->state != BSSL_STATE_DONE &&
                      !(hs->state == BSSL_STATE_READ_SERVER_HELLO && hs->hrr_received == 0u))
      ? 1u : 0u;
    if (ccs_allowed != 0u && rec_body == 1ULL && rec[5] == 1u &&
        hs->empty_record_count < BSSL_MAX_EMPTY_RECORDS) {
      hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
      hs->consec_ccs_count = hs->empty_record_count;
      return 2;
    }
    return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, allow_plain);
  }
  u8 *pt_buf = nullptr;
  size_t pt_cap = 0ULL;
  cw_ensure_hs_buf(hs, &pt_buf, &pt_cap);
  const u8 *hs_bytes = nullptr;
  size_t hs_len = 0ULL;
  if (allow_plain != 0u) {
    if (rec[1] != 0x03u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_PROTOCOL_VERSION, out_rec, out_rec_len, 1u);
    }
    if (rec_body > 16384ULL) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, 1u);
    }
    if (rec[0] == 21u) {
      i32 arc = bssl_tls13_process_alert(hs, rec + 5, rec_body, out_rec, out_rec_len, 1u);
      if (arc == 0) return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
      return arc;
    }
    if (rec[0] != 22u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, 1u);
    }
    if (rec_body == 0ULL) {
      hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
      if (hs->empty_record_count > BSSL_MAX_EMPTY_RECORDS) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, 1u);
      }
      return 2;
    }
    hs->empty_record_count = 0u;
    hs->warning_alert_count = 0u;
    hs->consec_ccs_count = 0u;
    hs_bytes = rec + 5;
    hs_len = rec_body;
  } else {
    if (pt_buf == nullptr || pt_cap < rec_body + 8ULL) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, 0u);
    }
    u8 inner_t[1];
    inner_t[0] = 0u;
    size_t dec_len[1];
    dec_len[0] = 0ULL;
    i64 orc = bssl_tls_open_record(&hs->read_aead, rec, rec_len, pt_buf, &dec_len[0], &inner_t[0]);
    if (orc < 0) {
      return bssl_tls13_fail_emit(hs, static_cast<u32>(-orc), out_rec, out_rec_len, 0u);
    }
    hs_len = dec_len[0];
    if (inner_t[0] == 21u) {
      i32 arc = bssl_tls13_process_alert(hs, pt_buf, hs_len, out_rec, out_rec_len, 0u);
      bssl_memzero_u8(pt_buf, hs_len);
      if (arc == 0) return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
      return arc;
    }
    if (inner_t[0] != 22u) {
      bssl_memzero_u8(pt_buf, hs_len);
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, 0u);
    }
    hs->empty_record_count = 0u;
    hs->warning_alert_count = 0u;
    hs->consec_ccs_count = 0u;
    hs_bytes = pt_buf;
  }
  i32 mrc = cw_run_hs_msgs(hs, hs_bytes, hs_len, out_rec, out_rec_len);
  if (mrc != 1) return mrc;
  if (was_hrr == 0u && hs->hrr_received != 0u &&
      hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR && *out_rec_len == 0ULL) {
    size_t cap = (hs->work_cap > 512ULL) ? hs->work_cap : 512ULL;
    size_t ccs_off = 0ULL;
    if (hs->ccs_sent == 0u) {
      out_rec[0] = 20u; out_rec[1] = 0x03u; out_rec[2] = 0x03u;
      out_rec[3] = 0u; out_rec[4] = 1u; out_rec[5] = 1u;
      ccs_off = 6ULL;
      hs->ccs_sent = 1u;
    }
    size_t ch2_len[1];
    ch2_len[0] = 0ULL;
    if (!bssl_tls13_build_client_hello_rec(
          hs, &hs->legacy_session_id[0], static_cast<size_t>(hs->legacy_session_id_len),
          out_rec + ccs_off, &ch2_len[0], cap - ccs_off)) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, out_rec, out_rec_len, 1u);
    }
    *out_rec_len = ccs_off + ch2_len[0];
    return 1;
  }
  if (hs->state == BSSL_STATE_DONE && *out_rec_len > 0ULL && *out_rec_len <= 64ULL) {
    size_t fin_len = *out_rec_len;
    *out_rec_len = 0ULL;
    return cw_seal_client_fin(hs, pt_buf, out_rec, out_rec_len, fin_len);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_seal_record (L411-L444)
extern \"C\" i32 bssl_tls13_app_send_record(
    SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_rec_len) {
  *out_rec_len = 0ULL;
  if (hs->dead != 0u || hs->state != BSSL_STATE_DONE) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i64 src = bssl_tls_seal_record(&hs->write_aead, 23ULL, pt, pt_len, out_rec, out_rec_len);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
  hs->key_update_pending = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_key_update (L680-L715)
extern \"C\" i32 bssl_tls13_send_key_update(
    SSL_HANDSHAKE *hs, u8 req_upd, u8 *out_rec, size_t *out_rec_len) {
  *out_rec_len = 0ULL;
  if (hs->dead != 0u || hs->state != BSSL_STATE_DONE) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (req_upd > 1u) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_rec, out_rec_len, 0u);
  }
  if (hs->key_update_pending != 0u) return 1;
  u8 ku_msg[8];
  ku_msg[0] = 24u; ku_msg[1] = 0u; ku_msg[2] = 0u; ku_msg[3] = 1u; ku_msg[4] = req_upd;
  i64 src = bssl_tls_seal_record(&hs->write_aead, 22ULL, &ku_msg[0],
                                 5ULL, out_rec, out_rec_len);
  bssl_memzero_u8(&ku_msg[0], 8ULL);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
  u32 saved_ku = hs->key_update_count;
  hs->key_update_count = 0u;
  i32 rot_ok = bssl_tls13_rotate_traffic_key(hs, 0);
  hs->key_update_count = saved_ku;
  if (!rot_ok) return cw_fail(hs, BSSL_AD_INTERNAL_ERROR);
  hs->key_update_pending = 1u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_process_new_session_ticket (L1210-L1290)
static i32 cw_validate_nst(const u8 *b, size_t ml) {
  if (ml < 13ULL) return 0;
  size_t pos = 8ULL;
  size_t nlen = static_cast<size_t>(b[pos]);
  pos = pos + 1ULL + nlen;
  if (pos + 2ULL > ml) return 0;
  size_t tlen = static_cast<size_t>(cw_read_u16(b + pos));
  pos = pos + 2ULL;
  if (tlen == 0ULL || pos + tlen + 2ULL > ml) return 0;
  pos = pos + tlen;
  size_t elen = static_cast<size_t>(cw_read_u16(b + pos));
  pos = pos + 2ULL;
  if (pos + elen != ml) return 0;
  size_t end_pos = pos + elen;
  u16 seen[16];
  size_t n_seen = 0ULL;
  while (pos < end_pos) {
    if (pos + 4ULL > end_pos) return 0;
    u16 et = cw_read_u16(b + pos);
    size_t el = static_cast<size_t>(cw_read_u16(b + pos + 2ULL));
    pos = pos + 4ULL;
    if (pos + el > end_pos) return 0;
    for (size_t j = 0ULL; j < n_seen; j = j + 1ULL) {
      if (seen[j] == et) return 0;
    }
    if (n_seen < 16ULL) { seen[n_seen] = et; n_seen = n_seen + 1ULL; }
    pos = pos + el;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_post_handshake (L741-L764)
static i32 cw_handle_hs_ctrl(SSL_HANDSHAKE *hs, u8 *buf, size_t plen,
                             size_t *out_reply_len) {
  size_t pos = 0ULL;
  u8 need_ack = 0u;
  while (pos < plen) {
    if (pos + 4ULL > plen) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, buf, out_reply_len, 0u);
    }
    u8 mt = buf[pos];
    size_t ml = static_cast<size_t>(cw_read_u24(buf + pos + 1ULL));
    if (pos + 4ULL + ml > plen) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, buf, out_reply_len, 0u);
    }
    if (mt == 24u) {
      u32 next_ku = hs->key_update_count + 1u;
      if (next_ku > BSSL_MAX_KEY_UPDATES) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, buf, out_reply_len, 0u);
      }
      if (ml != 1ULL || buf[pos + 4ULL] > 1u) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, buf, out_reply_len, 0u);
      }
      hs->key_update_count = 0u;
      i32 rot_ok = bssl_tls13_rotate_traffic_key(hs, 1);
      hs->key_update_count = next_ku;
      if (!rot_ok) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, buf, out_reply_len, 0u);
      }
      if (buf[pos + 4ULL] == 1u) need_ack = 1u;
    } else if (mt == 4u) {
      if (hs->is_server != 0u) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, buf, out_reply_len, 0u);
      }
      if (!cw_validate_nst(buf + pos + 4ULL, ml)) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, buf, out_reply_len, 0u);
      }
    } else {
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, buf, out_reply_len, 0u);
    }
    pos = pos + 4ULL + ml;
  }
  if (need_ack != 0u) {
    i32 krc = bssl_tls13_send_key_update(hs, 0u, buf, out_reply_len);
    if (krc != 1) return krc;
  }
  return 2;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_post_handshake (L741-L764)
extern \"C\" i32 bssl_tls13_app_recv_record(
    SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
    u8 *out_pt, size_t *out_len) {
  *out_len = 0ULL;
  if (hs->dead != 0u || hs->state != BSSL_STATE_DONE) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  // -- frontend-blocked [C0PP-GAP-004]: u8[1] array avoids scalar &local
  u8 ctype[1];
  ctype[0] = 0u;
  i64 orc = bssl_tls_open_record(&hs->read_aead, rec, rec_len, out_pt, out_len, &ctype[0]);
  if (orc < 0) {
    return bssl_tls13_fail_emit(hs, static_cast<u32>(-orc), out_pt, out_len, 0u);
  }
  if (ctype[0] == 21u) {
    size_t alen = *out_len;
    u8 abuf[4];
    if (alen > 0ULL && alen <= 4ULL) bssl_memcpy_u8(&abuf[0], out_pt, alen);
    if (alen > 0ULL) bssl_memzero_u8(out_pt, alen);
    *out_len = 0ULL;
    return bssl_tls13_process_alert(hs, &abuf[0], alen, out_pt, out_len, 0u);
  }
  if (ctype[0] == 23u) {
    if (hs->hs_buf_len > 0ULL) {
      bssl_memzero_u8(out_pt, *out_len);
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_pt, out_len, 0u);
    }
    if (*out_len == 0ULL) {
      hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
      if (hs->empty_record_count > BSSL_MAX_EMPTY_RECORDS) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_pt, out_len, 0u);
      }
      return 1;
    }
    hs->empty_record_count = 0u;
    hs->warning_alert_count = 0u;
    hs->key_update_count = 0u;
    return 1;
  }
  size_t plen = *out_len;
  *out_len = 0ULL;
  if (ctype[0] == 22u) {
    hs->empty_record_count = 0u;
    hs->warning_alert_count = 0u;
    if (hs->hs_buf != nullptr && hs->hs_buf_cap > 0ULL) {
      if (plen > hs->hs_buf_cap - hs->hs_buf_len) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_pt, out_len, 0u);
      }
      bssl_memcpy_u8(hs->hs_buf + hs->hs_buf_len, out_pt, plen);
      hs->hs_buf_len = hs->hs_buf_len + plen;
      size_t p = 0ULL;
      while (p + 4ULL <= hs->hs_buf_len) {
        size_t ml = static_cast<size_t>(cw_read_u24(hs->hs_buf + p + 1ULL));
        if (p + 4ULL + ml > hs->hs_buf_len) break;
        p = p + 4ULL + ml;
      }
      if (p == 0ULL) return 2;
      bssl_memcpy_u8(out_pt, hs->hs_buf, p);
      size_t rem = hs->hs_buf_len - p;
      if (rem > 0ULL) {
        for (size_t i = 0ULL; i < rem; i = i + 1ULL) hs->hs_buf[i] = hs->hs_buf[p + i];
      }
      hs->hs_buf_len = rem;
      return cw_handle_hs_ctrl(hs, out_pt, p, out_len);
    }
    return cw_handle_hs_ctrl(hs, out_pt, plen, out_len);
  }
  return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_pt, out_len, 0u);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L91-L260)
extern \"C\" i32 bssl_tls13_client_feed_bytes(
    SSL_HANDSHAKE *hs, const u8 *data, size_t data_len,
    u8 *out_rec, size_t *out_rec_len, size_t out_cap) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || hs->dead != 0u || hs->state == BSSL_STATE_DEAD ||
      hs->read_buf == nullptr || hs->read_buf_cap < 5ULL || out_rec_len == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (data_len > hs->read_buf_cap - hs->read_buf_len) {
    u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
    return bssl_tls13_fail_emit(hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, ap);
  }
  if (data_len > 0ULL && data != nullptr) {
    bssl_memcpy_u8(hs->read_buf + hs->read_buf_len, data, data_len);
    hs->read_buf_len = hs->read_buf_len + data_len;
  }
  size_t total_out = 0ULL;
  while (hs->read_buf_len >= 5ULL && hs->state != BSSL_STATE_DONE) {
    size_t rbody = static_cast<size_t>(cw_read_u16(hs->read_buf + 3ULL));
    if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return bssl_tls13_fail_emit(hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, ap);
    }
    size_t rlen = 5ULL + rbody;
    if (rlen > hs->read_buf_len) break;
    size_t step_out[1];
    step_out[0] = 0ULL;
    u8 *dst = (out_rec != nullptr && total_out + 256ULL <= out_cap)
      ? (out_rec + total_out) : nullptr;
    i32 rc = bssl_tls13_client_recv_record(hs, hs->read_buf, rlen, dst, &step_out[0]);
    size_t rem = hs->read_buf_len - rlen;
    if (rem > 0ULL) {
      for (size_t i = 0ULL; i < rem; i = i + 1ULL) hs->read_buf[i] = hs->read_buf[rlen + i];
    }
    hs->read_buf_len = rem;
    if (total_out + step_out[0] <= out_cap) total_out = total_out + step_out[0];
    if (rc < 0) {
      *out_rec_len = total_out;
      return rc;
    }
  }
  *out_rec_len = total_out;
  return 1;
}
"

public theorem bssl_wire_no_callTables : bsslModNoCallTables bssl_wire_module = true := by
  t_kernel_rfl

#assert_std3 bssl_wire_no_callTables

end

end LeanQbe.T.Examples.BoringSsl.WireTransport
