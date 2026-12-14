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

Provides the record-framed RFC 8446 client `ClientHello` / flight runner and bidirectional
`ApplicationData` / `KeyUpdate` record handlers over `SSL_HANDSHAKE`, factored into small
bounded-CFG helpers for fast elaboration and clean separation-logic composition.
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
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                         const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_len);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                         u8 *out_pt, size_t *out_len, u8 *out_type);
void X25519_public_from_private(u8 *out_pub, const u8 *priv);
i32 bssl_parse_tls13_sh_raw(const u8 *body_ptr, size_t body_len,
                            u16 *out_cipher, u16 *out_group,
                            u8 *out_peer_ks32, u64 *out_ks_len);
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

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:ssl_send_alert (L1-L58)
static i32 cw_fail_emit(SSL_HANDSHAKE *hs, u32 alert, u8 *out_rec, size_t *out_rec_len,
                        u8 allow_plain) {
  if (out_rec != nullptr && out_rec_len != nullptr) {
    if (hs->write_aead.ctx.aead != nullptr) {
      u8 abuf[2];
      abuf[0] = 2u;
      abuf[1] = static_cast<u8>(alert & 0xffu);
      size_t alen = 0ULL;
      i64 src = bssl_tls_seal_record(&hs->write_aead, 21ULL, &abuf[0], 2ULL, out_rec, &alen);
      if (src > 0) *out_rec_len = alen;
    } else if (allow_plain != 0u) {
      out_rec[0] = 21u; out_rec[1] = 0x03u; out_rec[2] = 0x03u;
      out_rec[3] = 0u; out_rec[4] = 2u; out_rec[5] = 2u;
      out_rec[6] = static_cast<u8>(alert & 0xffu);
      *out_rec_len = 7ULL;
    }
  }
  bssl_tls13_fail_closed(hs, alert);
  return -static_cast<i32>(alert);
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
  X25519_public_from_private(&hs->ecdhe_public[0], &hs->ecdhe_private[0]);
  size_t cookie_ext_len = (hs->hrr_received != 0u && hs->hrr_had_cookie != 0u)
    ? (6ULL + static_cast<size_t>(hs->hrr_cookie_len)) : 0ULL;
  size_t exts_len = 7ULL + 8ULL + 8ULL + 42ULL + cookie_ext_len;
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
  cw_write_u16_be(m + pos, 0x000au); cw_write_u16_be(m + pos + 2ULL, 4u);
  cw_write_u16_be(m + pos + 4ULL, 2u); cw_write_u16_be(m + pos + 6ULL, 0x001du); pos = pos + 8ULL;
  cw_write_u16_be(m + pos, 0x000du); cw_write_u16_be(m + pos + 2ULL, 4u);
  cw_write_u16_be(m + pos + 4ULL, 2u); cw_write_u16_be(m + pos + 6ULL, 0x0807u); pos = pos + 8ULL;
  cw_write_u16_be(m + pos, 0x0033u); cw_write_u16_be(m + pos + 2ULL, 38u);
  cw_write_u16_be(m + pos + 4ULL, 36u); cw_write_u16_be(m + pos + 6ULL, 0x001du);
  cw_write_u16_be(m + pos + 8ULL, 32u);
  bssl_memcpy_u8(m + pos + 10ULL, &hs->ecdhe_public[0], 32ULL);
  pos = pos + 42ULL;
  if (cookie_ext_len > 0ULL) {
    size_t ckl = static_cast<size_t>(hs->hrr_cookie_len);
    cw_write_u16_be(m + pos, 0x002cu);
    cw_write_u16_be(m + pos + 2ULL, static_cast<u16>(2ULL + ckl));
    cw_write_u16_be(m + pos + 4ULL, static_cast<u16>(ckl));
    bssl_memcpy_u8(m + pos + 6ULL, &hs->hrr_cookie[0], ckl);
  }
  if (!bssl_transcript_update(&hs->transcript, m, msg_len)) return 0;
  hs->ch1_sent = 1u;
  *out_rec_len = 5ULL + msg_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1114-L1178)
static i32 cw_run_hs_msgs(SSL_HANDSHAKE *hs, const u8 *hs_bytes, size_t hs_len,
                          u8 *out_rec, size_t *out_rec_len) {
  size_t pos = 0ULL;
  size_t fin_len = 0ULL;
  while (pos < hs_len) {
    if (pos + 4ULL > hs_len) return cw_fail(hs, BSSL_AD_DECODE_ERROR);
    size_t ml = static_cast<size_t>(cw_read_u24(hs_bytes + pos + 1ULL));
    if (pos + 4ULL + ml > hs_len) return cw_fail(hs, BSSL_AD_DECODE_ERROR);
    *out_rec_len = 0ULL;
    i32 rc = hs->method->do_handshake(hs, hs_bytes + pos, 4ULL + ml, out_rec, out_rec_len);
    if (rc != 1) return rc;
    if (*out_rec_len > 0ULL) fin_len = *out_rec_len;
    pos = pos + 4ULL + ml;
  }
  *out_rec_len = fin_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_finished (L658-L679)
static i32 cw_seal_client_fin(SSL_HANDSHAKE *hs, u8 *pt_buf, u8 *out_rec,
                              size_t *out_rec_len, size_t fin_len) {
  bssl_memcpy_u8(pt_buf, out_rec, fin_len);
  size_t hlen = static_cast<size_t>(hs->hash_len);
  if (!hs->method->set_write_state(hs, &hs->client_handshake_secret[0], hlen)) {
    bssl_memzero_u8(pt_buf, fin_len);
    return cw_fail(hs, BSSL_AD_INTERNAL_ERROR);
  }
  i64 src = bssl_tls_seal_record(&hs->write_aead, 22ULL, pt_buf, fin_len, out_rec, out_rec_len);
  bssl_memzero_u8(pt_buf, fin_len);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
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
    return cw_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
  }
  size_t rec_body = static_cast<size_t>(cw_read_u16(rec + 3));
  if (5ULL + rec_body != rec_len) {
    return cw_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, allow_plain);
  }
  if (rec[0] == 20u) {
    if (rec[1] == 0x03u && rec[2] == 0x03u && rec_body == 1ULL && rec[5] == 1u &&
        hs->state != BSSL_STATE_DONE && hs->consec_ccs_count < 32u) {
      hs->consec_ccs_count = static_cast<u8>(hs->consec_ccs_count + 1u);
      return 2;
    }
    return cw_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, allow_plain);
  }
  hs->consec_ccs_count = 0u;
  const u8 *hs_bytes = nullptr;
  size_t hs_len = 0ULL;
  if (hs->work_buf == nullptr || hs->work_cap < rec_body + 8ULL) {
    return cw_fail_emit(hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, allow_plain);
  }
  u8 *pt_buf = hs->work_buf;
  if (allow_plain != 0u) {
    if (rec[0] == 21u) {
      if (rec_body == 2ULL && rec[1] == 0x03u && (rec[2] == 0x01u || rec[2] == 0x03u)) {
        u32 peer_ad = static_cast<u32>(rec[6]);
        hs->peer_alert_received = 1u;
        return cw_fail(hs, (peer_ad != 0u) ? peer_ad : BSSL_AD_INTERNAL_ERROR);
      }
      return cw_fail_emit(hs, BSSL_AD_DECODE_ERROR, out_rec, out_rec_len, 1u);
    }
    if (rec[0] != 22u) {
      return cw_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, 1u);
    }
    hs_bytes = rec + 5;
    hs_len = rec_body;
  } else {
    u8 inner_t[1];
    inner_t[0] = 0u;
    i64 orc = bssl_tls_open_record(&hs->read_aead, rec, rec_len,
                                   pt_buf, out_rec_len, &inner_t[0]);
    if (orc < 0) {
      return cw_fail_emit(hs, static_cast<u32>(-orc), out_rec, out_rec_len, 0u);
    }
    hs_len = *out_rec_len;
    *out_rec_len = 0ULL;
    if (inner_t[0] == 21u) {
      if (hs_len == 2ULL && pt_buf[0] == 1u && pt_buf[1] == 0u) return 3;
      u32 pad = (hs_len == 2ULL && pt_buf[1] != 0u) ? static_cast<u32>(pt_buf[1])
                                                    : BSSL_AD_UNEXPECTED_MESSAGE;
      hs->peer_alert_received = 1u;
      return cw_fail(hs, pad);
    }
    if (inner_t[0] != 22u) {
      return cw_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out_rec, out_rec_len, 0u);
    }
    hs_bytes = pt_buf;
  }
  i32 mrc = cw_run_hs_msgs(hs, hs_bytes, hs_len, out_rec, out_rec_len);
  if (mrc < 0) {
    if (allow_plain != 0u && out_rec != nullptr && out_rec_len != nullptr) {
      out_rec[0] = 21u; out_rec[1] = 0x03u; out_rec[2] = 0x03u;
      out_rec[3] = 0u; out_rec[4] = 2u; out_rec[5] = 2u;
      out_rec[6] = static_cast<u8>((-mrc) & 0xff);
      *out_rec_len = 7ULL;
    }
    return mrc;
  }
  if (mrc != 1) return mrc;
  if (was_hrr == 0u && hs->hrr_received != 0u &&
      hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR && *out_rec_len == 0ULL) {
    size_t cap = (hs->work_cap > 512ULL) ? hs->work_cap : 512ULL;
    if (!bssl_tls13_build_client_hello_rec(
          hs, &hs->legacy_session_id[0], static_cast<size_t>(hs->legacy_session_id_len),
          out_rec, out_rec_len, cap)) {
      return cw_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, out_rec, out_rec_len, 1u);
    }
  }
  size_t fin_len = *out_rec_len;
  *out_rec_len = 0ULL;
  if (hs->state == BSSL_STATE_DONE && fin_len > 0ULL && fin_len <= 64ULL) {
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
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_key_update (L680-L715)
extern \"C\" i32 bssl_tls13_send_key_update(
    SSL_HANDSHAKE *hs, u8 req_upd, u8 *out_rec, size_t *out_rec_len) {
  *out_rec_len = 0ULL;
  if (hs->dead != 0u || hs->state != BSSL_STATE_DONE) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (req_upd > 1u) return cw_fail(hs, BSSL_AD_ILLEGAL_PARAMETER);
  u8 ku_msg[8];
  ku_msg[0] = 24u;
  ku_msg[1] = 0u;
  ku_msg[2] = 0u;
  ku_msg[3] = 1u;
  ku_msg[4] = req_upd;
  i64 src = bssl_tls_seal_record(&hs->write_aead, 22ULL, &ku_msg[0],
                                 5ULL, out_rec, out_rec_len);
  bssl_memzero_u8(&ku_msg[0], 8ULL);
  if (src < 0) return cw_fail(hs, static_cast<u32>(-src));
  if (!bssl_tls13_rotate_traffic_key(hs, 0)) return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_post_handshake (L741-L764)
static i32 cw_handle_hs_ctrl(SSL_HANDSHAKE *hs, u8 *buf, size_t plen,
                             size_t *out_reply_len) {
  size_t pos = 0ULL;
  u8 need_ack = 0u;
  while (pos < plen) {
    if (pos + 4ULL > plen) return cw_fail(hs, BSSL_AD_DECODE_ERROR);
    u8 mt = buf[pos];
    size_t ml = static_cast<size_t>(cw_read_u24(buf + pos + 1ULL));
    if (pos + 4ULL + ml > plen) return cw_fail(hs, BSSL_AD_DECODE_ERROR);
    if (mt == 24u) {
      if (ml != 1ULL || buf[pos + 4ULL] > 1u) return cw_fail(hs, BSSL_AD_ILLEGAL_PARAMETER);
      if (!bssl_tls13_rotate_traffic_key(hs, 1)) return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
      if (buf[pos + 4ULL] == 1u) need_ack = 1u;
    } else if (mt == 4u) {
      if (ml < 13ULL) return cw_fail(hs, BSSL_AD_DECODE_ERROR);
    } else {
      return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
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
  if (orc < 0) return cw_fail(hs, static_cast<u32>(-orc));
  if (ctype[0] == 23u) {
    hs->key_update_count = 0u;
    return 1;
  }
  if (ctype[0] == 21u) {
    if (*out_len == 2ULL && out_pt[0] == 1u && out_pt[1] == 0u) {
      *out_len = 0ULL;
      return 0;
    }
    return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
  }
  size_t plen = *out_len;
  *out_len = 0ULL;
  if (ctype[0] == 22u) return cw_handle_hs_ctrl(hs, out_pt, plen, out_len);
  return cw_fail(hs, BSSL_AD_UNEXPECTED_MESSAGE);
}
"

public theorem bssl_wire_no_callTables : bsslModNoCallTables bssl_wire_module = true := by
  t_kernel_rfl

#assert_std3 bssl_wire_no_callTables

end

end LeanQbe.T.Examples.BoringSsl.WireTransport
