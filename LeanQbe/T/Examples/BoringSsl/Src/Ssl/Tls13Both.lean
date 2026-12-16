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
# Upstream BoringSSL Shared TLS 1.3 Alerts, App-Data & KeyUpdate (`BoringSsl.Src.Ssl.Tls13Both`)

Mirrors upstream `ssl/tls13_both.cc` (`12` C++0 functions):
pre-wipe alert emission, `CertificateVerify` signing input, alert processing,
`close_notify`, application send/recv, `KeyUpdate`, and post-handshake control.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_tls13_both "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
i32 bssl_tls13_rotate_traffic_key(SSL_HANDSHAKE *hs, i32 is_read);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                                      u8 *out_pt, size_t *out_len, u8 *out_type);
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                                      const u8 *pt, size_t pt_len,
                                      u8 *out_rec, size_t *out_len);
i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *tr, u8 *out, size_t *out_len);
}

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

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
extern \"C\" u16 cw_read_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
extern \"C\" u32 cw_read_u24(const u8 *p) {
  return (static_cast<u32>(p[0]) << 16) | (static_cast<u32>(p[1]) << 8) |
         static_cast<u32>(p[2]);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:ssl_send_alert (L1-L58)
extern \"C\" i32 cw_fail(SSL_HANDSHAKE *hs, u32 alert) {
  bssl_tls13_fail_closed(hs, alert);
  return -static_cast<i32>(alert);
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
      if (ml != 1ULL) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, buf, out_reply_len, 0u);
      }
      if (buf[pos + 4ULL] > 1u) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, buf, out_reply_len, 0u);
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
      if (p > 16384ULL) {
        return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out_pt, out_len, 0u);
      }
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
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
