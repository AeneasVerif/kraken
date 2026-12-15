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
public import LeanQbe.T.Examples.BoringSsl.WireTransport
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.LibCrypto
meta import LeanQbe.T.Examples.BoringSsl.Record
meta import LeanQbe.T.Examples.BoringSsl.KeySchedule
meta import LeanQbe.T.Examples.BoringSsl.Asymmetric
meta import LeanQbe.T.Examples.BoringSsl.Handshake
meta import LeanQbe.T.Examples.BoringSsl.WireTransport
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL TLS 1.3 Server FSM (`BoringSsl.ServerHandshake`)

Implements `ssl/tls13_server.cc` (`ssl_server_handshake` + `.data.rel.ro`
`k_bssl_tls13_server_method` using real 8-byte function pointers) across 3 small C++0 TUs
(`bssl_srv_ch`, `bssl_srv_flight`, `bssl_srv_fsm`) with server-preference cipher selection,
dual `X25519` + `SECP256R1` ECDHE negotiation & HRR, single-CCS emission, fragmented CH &
ClientFinished reassembly, flight-boundary checks, and encrypted fatal alert sealing.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.ServerHandshake

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_srv_ch "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
static u16 chp_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L480)
static void chp_put_u16(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L485)
static void chp_put_u24(u8 *p, size_t v) {
  p[0] = static_cast<u8>((v >> 16) & 0xffu);
  p[1] = static_cast<u8>((v >> 8) & 0xffu);
  p[2] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_parse_client_hello_with_trailing_data (L118-L260)
static i32 chp_has_u16(const u8 *p, size_t byte_len, u16 needle) {
  if ((byte_len & 1ULL) != 0ULL) return 0;
  for (size_t i = 0ULL; i < byte_len; i = i + 2ULL) {
    if (chp_u16(p + i) == needle) return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_ext_key_share_parse_clienthello (L2562-L2633)
static i32 chp_find_ks(const u8 *p, size_t kl, u8 *out_x25519, u8 *out_p256, u8 *ks_flags) {
  size_t kp = 0ULL;
  u16 seen_grps[16];
  size_t n_grps = 0ULL;
  while (kp < kl) {
    if (kp + 4ULL > kl) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 grp = chp_u16(p + kp);
    size_t klen = static_cast<size_t>(chp_u16(p + kp + 2ULL));
    kp = kp + 4ULL;
    if (klen == 0ULL || kp + klen > kl) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    for (size_t j = 0ULL; j < n_grps; j = j + 1ULL) {
      if (seen_grps[j] == grp) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (n_grps < 16ULL) { seen_grps[n_grps] = grp; n_grps = n_grps + 1ULL; }
    if (grp == BSSL_GROUP_X25519) {
      if (klen != 32ULL) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      if (out_x25519 != nullptr) bssl_memcpy_u8(out_x25519, p + kp, 32ULL);
      ks_flags[0] = 1u;
    } else if (grp == BSSL_GROUP_SECP256R1) {
      if (klen != 65ULL) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      if (out_p256 != nullptr) bssl_memcpy_u8(out_p256, p + kp, 65ULL);
      ks_flags[1] = 1u;
    }
    kp = kp + klen;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_parse_client_hello_with_trailing_data (L118-L260)
static i32 chp_parse_exts(const u8 *p, size_t end_pos, u8 *out_x25519, u8 *out_p256,
                          u8 *flags) {
  size_t pos = 0ULL;
  u16 seen[32];
  size_t n_seen = 0ULL;
  while (pos < end_pos) {
    if (pos + 4ULL > end_pos) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = chp_u16(p + pos);
    size_t el = static_cast<size_t>(chp_u16(p + pos + 2ULL));
    pos = pos + 4ULL;
    if (pos + el > end_pos) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    for (size_t j = 0ULL; j < n_seen; j = j + 1ULL) {
      if (seen[j] == et) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (n_seen < 32ULL) { seen[n_seen] = et; n_seen = n_seen + 1ULL; }
    if (et == 0x002bu) {
      if (el < 3ULL || 1ULL + static_cast<size_t>(p[pos]) != el || ((el - 1ULL) & 1ULL) != 0ULL) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      flags[0] = flags[0] | 1u;
      if (chp_has_u16(p + pos + 1ULL, el - 1ULL, 0x0304u)) flags[0] = flags[0] | 2u;
    } else if (et == 0x000au) {
      if (el < 4ULL || 2ULL + static_cast<size_t>(chp_u16(p + pos)) != el ||
          ((el - 2ULL) & 1ULL) != 0ULL) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      flags[1] = flags[1] | 1u;
      if (chp_has_u16(p + pos + 2ULL, el - 2ULL, BSSL_GROUP_X25519)) flags[1] = flags[1] | 2u;
      if (chp_has_u16(p + pos + 2ULL, el - 2ULL, BSSL_GROUP_SECP256R1)) flags[1] = flags[1] | 4u;
    } else if (et == 0x000du) {
      if (el < 4ULL || 2ULL + static_cast<size_t>(chp_u16(p + pos)) != el ||
          ((el - 2ULL) & 1ULL) != 0ULL) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      flags[2] = flags[2] | 1u;
      if (chp_has_u16(p + pos + 2ULL, el - 2ULL, BSSL_SIGN_ED25519)) flags[2] = flags[2] | 2u;
    } else if (et == 0x0033u) {
      if (el < 2ULL || 2ULL + static_cast<size_t>(chp_u16(p + pos)) != el) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      flags[3] = 1u;
      i32 krc = chp_find_ks(p + pos + 2ULL, el - 2ULL, out_x25519, out_p256, &flags[4]);
      if (krc < 0) return krc;
    }
    pos = pos + el;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc:do_select_parameters (L360-L489)
static i32 chp_parse_ch_core(
    const u8 *body_ptr, size_t body_len, u8 *out_sid32, size_t *out_sid_len,
    u8 *out_x25519, u8 *out_p256_and_flags) {
  if (body_len < 42ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (chp_u16(body_ptr) < 0x0300u) return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  size_t sid_len = static_cast<size_t>(body_ptr[34]);
  size_t pos = 35ULL + sid_len;
  if (sid_len > 32ULL || pos + 2ULL > body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (sid_len > 0ULL && out_sid32 != nullptr) bssl_memcpy_u8(out_sid32, body_ptr + 35, sid_len);
  *out_sid_len = sid_len;
  size_t cs_len = static_cast<size_t>(chp_u16(body_ptr + pos));
  pos = pos + 2ULL;
  if (cs_len < 2ULL || (cs_len & 1ULL) != 0ULL || pos + cs_len + 1ULL > body_len) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  u8 c_mask = 0u;
  for (size_t i = 0ULL; i < cs_len; i = i + 2ULL) {
    u16 c = chp_u16(body_ptr + pos + i);
    if (c == 0x1301u) c_mask = c_mask | 1u;
    else if (c == 0x1302u) c_mask = c_mask | 2u;
    else if (c == 0x1303u) c_mask = c_mask | 4u;
  }
  u16 chosen = 0u;
  if ((c_mask & 1u) != 0u) chosen = 0x1301u;
  else if ((c_mask & 2u) != 0u) chosen = 0x1302u;
  else if ((c_mask & 4u) != 0u) chosen = 0x1303u;
  pos = pos + cs_len;
  size_t comp_len = static_cast<size_t>(body_ptr[pos]);
  if (comp_len == 0ULL || pos + 1ULL + comp_len > body_len) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  u8 bad_comp = (comp_len != 1ULL || body_ptr[pos + 1ULL] != 0u) ? 1u : 0u;
  pos = pos + 1ULL + comp_len;
  if (pos == body_len) return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  if (pos + 2ULL > body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t exts_len = static_cast<size_t>(chp_u16(body_ptr + pos));
  pos = pos + 2ULL;
  if (pos + exts_len != body_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  u8 *flags = out_p256_and_flags + 65;
  for (size_t k = 0ULL; k < 6ULL; k = k + 1ULL) flags[k] = 0u;
  i32 erc = chp_parse_exts(body_ptr + pos, exts_len, out_x25519, out_p256_and_flags, flags);
  if (erc != 1) return erc;
  if ((flags[0] & 2u) == 0u) return -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
  if (bad_comp != 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  if (chosen == 0u) return -static_cast<i32>(BSSL_AD_HANDSHAKE_FAILURE);
  if (flags[2] == 0u) return -static_cast<i32>(BSSL_AD_MISSING_EXTENSION);
  if ((flags[2] & 2u) == 0u) return -static_cast<i32>(BSSL_AD_HANDSHAKE_FAILURE);
  if ((flags[1] & 1u) == 0u) return -static_cast<i32>(BSSL_AD_MISSING_EXTENSION);
  if ((flags[1] & 6u) == 0u) return -static_cast<i32>(BSSL_AD_HANDSHAKE_FAILURE);
  if (flags[3] == 0u) return -static_cast<i32>(BSSL_AD_MISSING_EXTENSION);
  return static_cast<i32>(chosen);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc:do_read_client_hello (L350-L580)
extern \"C\" i32 bssl_parse_tls13_ch_raw(
    const u8 *body_ptr, size_t body_len, u8 *out_sid32, size_t *out_sid_len,
    u8 *out_peer_ks32, size_t *out_ks_len) {
  *out_ks_len = 0ULL;
  u8 p256_and_flags[72];
  i32 rc = chp_parse_ch_core(body_ptr, body_len, out_sid32, out_sid_len,
                             out_peer_ks32, &p256_and_flags[0]);
  if (rc < 0) return rc;
  if (p256_and_flags[65 + 4] != 0u) *out_ks_len = 32ULL;
  else if (p256_and_flags[65 + 5] != 0u) *out_ks_len = 65ULL;
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc:do_select_session (L679-L703)
extern \"C\" i32 bssl_parse_tls13_ch_ctx(
    SSL_HANDSHAKE *hs, const u8 *body_ptr, size_t body_len,
    u8 *out_sid32, size_t *out_sid_len) {
  u8 p256_and_flags[72];
  i32 rc = chp_parse_ch_core(body_ptr, body_len, out_sid32, out_sid_len,
                             &hs->peer_pubkey[0], &p256_and_flags[0]);
  if (rc < 0) return rc;
  u16 cipher = static_cast<u16>(rc);
  u8 grp_bits = p256_and_flags[65 + 1];
  u8 has_x25519_ks = p256_and_flags[65 + 4];
  u8 has_p256_ks = p256_and_flags[65 + 5];
  if (hs->hrr_received != 0u) {
    if (cipher != hs->cipher_id || *out_sid_len != static_cast<size_t>(hs->legacy_session_id_len)) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (*out_sid_len > 0ULL &&
        bssl_ct_memeq(out_sid32, &hs->legacy_session_id[0], *out_sid_len) != 1ULL) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
  } else {
    hs->cipher_id = cipher;
    hs->hash_len = (cipher == 0x1302u) ? 48u : 32u;
    hs->key_len = (cipher == 0x1301u) ? 16u : 32u;
    hs->legacy_session_id_len = static_cast<u8>(*out_sid_len);
    hs->selected_group = ((grp_bits & 2u) != 0u) ? BSSL_GROUP_X25519 : BSSL_GROUP_SECP256R1;
  }
  if (hs->selected_group == BSSL_GROUP_SECP256R1) {
    if (has_p256_ks != 0u) {
      bssl_memcpy_u8(&hs->peer_ecdhe_p256[0], &p256_and_flags[0], 65ULL);
      return 1;
    }
    return 2;
  }
  return (has_x25519_ks != 0u) ? 1 : 2;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_hello (L1010-L1100)
extern \"C\" i32 bssl_emit_tls13_sh_rec(
    const SSL_HANDSHAKE *hs, const u8 *sid, size_t sid_len_and_hrr,
    const u8 *rand32, u8 *out_wire, size_t *out_pos) {
  size_t sid_len = sid_len_and_hrr & 0xffULL;
  u8 is_hrr = static_cast<u8>((sid_len_and_hrr >> 8) & 1ULL);
  u16 grp = (hs->selected_group == BSSL_GROUP_SECP256R1)
    ? BSSL_GROUP_SECP256R1 : BSSL_GROUP_X25519;
  size_t ks_pub_len = (grp == BSSL_GROUP_SECP256R1) ? 65ULL : 32ULL;
  size_t exts_len = (is_hrr != 0u) ? 12ULL : (14ULL + ks_pub_len);
  size_t body_len = 40ULL + sid_len + exts_len;
  size_t msg_len = 4ULL + body_len;
  u8 *rec = out_wire + *out_pos;
  rec[0] = 22u; rec[1] = 0x03u; rec[2] = 0x03u;
  chp_put_u16(rec + 3, static_cast<u16>(msg_len));
  u8 *m = rec + 5;
  m[0] = 2u; chp_put_u24(m + 1, body_len);
  m[4] = 0x03u; m[5] = 0x03u;
  bssl_memcpy_u8(m + 6, rand32, 32ULL);
  m[38] = static_cast<u8>(sid_len);
  size_t p = 39ULL + sid_len;
  if (sid_len > 0ULL) bssl_memcpy_u8(m + 39, sid, sid_len);
  chp_put_u16(m + p, hs->cipher_id);
  m[p + 2ULL] = 0u;
  chp_put_u16(m + p + 3ULL, static_cast<u16>(exts_len));
  p = p + 5ULL;
  chp_put_u16(m + p, 0x002bu); chp_put_u16(m + p + 2ULL, 2u);
  chp_put_u16(m + p + 4ULL, 0x0304u); p = p + 6ULL;
  chp_put_u16(m + p, 0x0033u);
  if (is_hrr != 0u) {
    chp_put_u16(m + p + 2ULL, 2u); chp_put_u16(m + p + 4ULL, grp);
  } else {
    chp_put_u16(m + p + 2ULL, static_cast<u16>(4ULL + ks_pub_len));
    chp_put_u16(m + p + 4ULL, grp);
    chp_put_u16(m + p + 6ULL, static_cast<u16>(ks_pub_len));
    if (grp == BSSL_GROUP_SECP256R1) {
      bssl_memcpy_u8(m + p + 8ULL, &hs->ecdhe_public_p256[0], 65ULL);
    } else {
      bssl_memcpy_u8(m + p + 8ULL, &hs->ecdhe_public[0], 32ULL);
    }
  }
  *out_pos = *out_pos + 5ULL + msg_len;
  return 1;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_srv_flight "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *tr, u16 cipher_id);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 bssl_tls13_init_key_schedule(SSL_HANDSHAKE *hs, const u8 *psk, size_t psk_len);
i32 bssl_tls13_advance_key_schedule(SSL_HANDSHAKE *hs, const u8 *in, size_t len);
i32 bssl_tls13_derive_handshake_secrets(SSL_HANDSHAKE *hs);
i32 bssl_tls13_derive_application_secrets(SSL_HANDSHAKE *hs);
i32 bssl_tls13_derive_resumption_secret(SSL_HANDSHAKE *hs);
i32 bssl_tls13_finished_mac(const SSL_HANDSHAKE *hs, u8 *out, size_t *out_len, i32 is_server);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
i32 bssl_tls13_cert_verify_sig_input(const SSL_HANDSHAKE *hs, i32 is_server,
                                      u8 *out146, size_t *out_len);
i32 bssl_ed25519_sign(const u8 *priv_seed32, const u8 *msg, size_t msg_len, u8 *out_sig64);
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                         const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_len);
u64 X25519(u8 *out_shared, const u8 *priv, const u8 *peer);
void X25519_public_from_private(u8 *out_pub, const u8 *priv);
u64 p256_keygen_sec1(const u8 *scalar_be32, size_t slen, u8 *out_sec1_65, size_t olen);
u64 p256_ecdh_sec1(const u8 *scalar_be32, size_t slen, const u8 *peer_sec1_65, size_t plen,
                   u8 *out_x32, size_t olen);
i32 bssl_emit_tls13_sh_rec(const SSL_HANDSHAKE *hs, const u8 *sid, size_t sid_len_and_hrr,
                           const u8 *rand32, u8 *out_wire, size_t *out_pos);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L480)
static void flt_put_u16(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L485)
static void flt_put_u24(u8 *p, size_t v) {
  p[0] = static_cast<u8>((v >> 16) & 0xffu);
  p[1] = static_cast<u8>((v >> 8) & 0xffu);
  p[2] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1509-L1579)
static i32 flt_fail(SSL_SERVER_CTX *ctx, u32 alert) {
  bssl_tls13_fail_closed(&ctx->hs, alert);
  ctx->srv_state = BSSL_SRV_DEAD;
  return -static_cast<i32>(alert);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_seal_record (L411-L444)
static i32 srv_append_sealed(SSL_HANDSHAKE *hs, const u8 *msg, size_t mlen,
                             u8 *out_wire, size_t *out_len, size_t out_cap) {
  size_t saved_len = *out_len;
  if (saved_len + mlen + 32ULL > out_cap) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  if (!bssl_transcript_update(&hs->transcript, msg, mlen)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  *out_len = 0ULL;
  i64 src = bssl_tls_seal_record(&hs->write_aead, 22ULL, msg, mlen,
                                 out_wire + saved_len, out_len);
  size_t rec_len = *out_len;
  if (src < 0) {
    *out_len = saved_len;
    return static_cast<i32>(src);
  }
  *out_len = saved_len + rec_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_certificate (L439-L576)
static i32 srv_emit_ee_cert(SSL_SERVER_CTX *ctx, u8 *out_wire, size_t *out_len, size_t out_cap) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  u8 *wmsg = hs->work_buf;
  wmsg[0] = 8u; wmsg[1] = 0u; wmsg[2] = 0u; wmsg[3] = 2u; wmsg[4] = 0u; wmsg[5] = 0u;
  i32 rc = srv_append_sealed(hs, wmsg, 6ULL, out_wire, out_len, out_cap);
  if (rc != 1) return rc;
  size_t cder_len = ctx->cred.cert_der_len;
  size_t cbody_len = 9ULL + cder_len;
  size_t cmsg_len = 4ULL + cbody_len;
  size_t wlim = (hs->hs_buf != nullptr && hs->hs_buf > hs->work_buf)
    ? static_cast<size_t>(hs->hs_buf - hs->work_buf) : hs->work_cap;
  if (*out_len + cmsg_len + 64ULL > out_cap || wlim < cmsg_len) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  wmsg[0] = 11u; flt_put_u24(wmsg + 1, cbody_len);
  wmsg[4] = 0u; flt_put_u24(wmsg + 5, 5ULL + cder_len);
  flt_put_u24(wmsg + 8, cder_len);
  bssl_memcpy_u8(wmsg + 11, ctx->cred.cert_der, cder_len);
  wmsg[11ULL + cder_len] = 0u; wmsg[12ULL + cder_len] = 0u;
  return srv_append_sealed(hs, wmsg, cmsg_len, out_wire, out_len, out_cap);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_add_certificate_verify (L577-L657)
static i32 srv_emit_cv(SSL_SERVER_CTX *ctx, u8 *out_wire, size_t *out_len, size_t out_cap) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  u8 *wmsg = hs->work_buf;
  u8 *sig_in_buf = wmsg + 128;
  size_t saved = *out_len;
  *out_len = 0ULL;
  i32 sig_rc = bssl_tls13_cert_verify_sig_input(hs, 1, sig_in_buf, out_len);
  size_t sig_in_len = *out_len;
  *out_len = saved;
  if (!sig_rc) {
    bssl_memzero_u8(sig_in_buf, 146ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i32 ok = bssl_ed25519_sign(&ctx->cred.priv_seed[0], sig_in_buf, sig_in_len, wmsg + 8);
  bssl_memzero_u8(sig_in_buf, 146ULL);
  if (!ok) { bssl_memzero_u8(wmsg + 8, 64ULL); return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR); }
  wmsg[0] = 15u; wmsg[1] = 0u; wmsg[2] = 0u; wmsg[3] = 68u;
  flt_put_u16(wmsg + 4, BSSL_SIGN_ED25519); flt_put_u16(wmsg + 6, 64u);
  return srv_append_sealed(hs, wmsg, 72ULL, out_wire, out_len, out_cap);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_add_finished (L658-L679)
static i32 srv_emit_fin(SSL_SERVER_CTX *ctx, u8 *out_wire, size_t *out_len, size_t out_cap) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  u8 *wmsg = hs->work_buf;
  size_t hlen = static_cast<size_t>(hs->hash_len);
  size_t saved = *out_len;
  *out_len = 0ULL;
  i32 ok = bssl_tls13_finished_mac(hs, wmsg + 4, out_len, 1);
  size_t sfin_len = *out_len;
  *out_len = saved;
  if (!ok || sfin_len != hlen) {
    bssl_memzero_u8(wmsg + 4, 48ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  wmsg[0] = 20u; flt_put_u24(wmsg + 1, sfin_len);
  return srv_append_sealed(hs, wmsg, 4ULL + sfin_len, out_wire, out_len, out_cap);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_hello (L1010-L1158)
static i32 srv_install_hs_keys(SSL_HANDSHAKE *hs) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  if (!bssl_tls13_init_key_schedule(hs, nullptr, 0ULL)) return 0;
  if (!bssl_tls13_advance_key_schedule(hs, &hs->ecdhe_shared[0], 32ULL)) return 0;
  if (!bssl_tls13_derive_handshake_secrets(hs)) return 0;
  if (!hs->method->set_write_state(hs, &hs->server_handshake_secret[0], hlen)) return 0;
  return hs->method->set_read_state(hs, &hs->client_handshake_secret[0], hlen);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_finished (L1159-L1230)
static i32 srv_install_app_write(SSL_HANDSHAKE *hs) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  bssl_memzero_u8(&hs->expected_verify_data[0], 48ULL);
  if (!bssl_tls13_advance_key_schedule(hs, &hs->expected_verify_data[0], hlen)) return 0;
  if (!bssl_tls13_derive_application_secrets(hs)) return 0;
  return hs->method->set_write_state(hs, &hs->server_traffic_secret_0[0], hlen);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_key_share.cc:Encap (L55-L177)
static i32 srv_compute_ecdhe(SSL_HANDSHAKE *hs) {
  if (hs->selected_group == BSSL_GROUP_SECP256R1) {
    if (p256_keygen_sec1(&hs->ecdhe_private[0], 32ULL,
                         &hs->ecdhe_public_p256[0], 65ULL) != 1ULL) {
      hs->ecdhe_private[0] = hs->ecdhe_private[0] & 0x7fu;
      hs->ecdhe_private[31] = hs->ecdhe_private[31] | 1u;
      if (p256_keygen_sec1(&hs->ecdhe_private[0], 32ULL,
                           &hs->ecdhe_public_p256[0], 65ULL) != 1ULL) {
        return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
      }
    }
    if (p256_ecdh_sec1(&hs->ecdhe_private[0], 32ULL, &hs->peer_ecdhe_p256[0], 65ULL,
                       &hs->ecdhe_shared[0], 32ULL) != 1ULL) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    return 1;
  }
  X25519_public_from_private(&hs->ecdhe_public[0], &hs->ecdhe_private[0]);
  if (X25519(&hs->ecdhe_shared[0], &hs->ecdhe_private[0], &hs->peer_pubkey[0]) != 1ULL) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_finished (L1159-L1230)
extern \"C\" i32 bssl_srv_send_flight(SSL_SERVER_CTX *ctx, const u8 *ch_msg, size_t ch_len,
                                        u8 *out_wire, size_t *out_len, size_t out_cap) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  const u8 *sid = &hs->legacy_session_id[0];
  size_t sid_len = static_cast<size_t>(hs->legacy_session_id_len);
  ctx->in_len = 0ULL;
  i32 erc = srv_compute_ecdhe(hs);
  if (erc < 0) return flt_fail(ctx, static_cast<u32>(-erc));
  if (out_cap < 256ULL || hs->work_cap < 2048ULL) return flt_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  size_t sh_start = *out_len;
  bssl_emit_tls13_sh_rec(hs, sid, sid_len, &hs->server_random[0], out_wire, out_len);
  size_t sh_len = (*out_len - sh_start) - 5ULL;
  if (ctx->srv_state == BSSL_SRV_READ_CLIENT_HELLO) {
    if (!bssl_transcript_init_hash(&hs->transcript, hs->cipher_id)) {
      return flt_fail(ctx, BSSL_AD_INTERNAL_ERROR);
    }
  }
  if (!bssl_transcript_update(&hs->transcript, ch_msg, ch_len) ||
      !bssl_transcript_update(&hs->transcript, out_wire + sh_start + 5ULL, sh_len)) {
    return flt_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  }
  if (ctx->send_ccs != 0u && hs->ccs_sent == 0u && *out_len + 6ULL <= out_cap) {
    u8 *ccs = out_wire + *out_len;
    ccs[0] = 20u; ccs[1] = 0x03u; ccs[2] = 0x03u; ccs[3] = 0u; ccs[4] = 1u; ccs[5] = 1u;
    *out_len = *out_len + 6ULL;
    hs->ccs_sent = 1u;
  }
  if (!srv_install_hs_keys(hs)) return flt_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  i32 r1 = srv_emit_ee_cert(ctx, out_wire, out_len, out_cap);
  if (r1 != 1) return flt_fail(ctx, static_cast<u32>(-r1));
  i32 r2 = srv_emit_cv(ctx, out_wire, out_len, out_cap);
  if (r2 != 1) return flt_fail(ctx, static_cast<u32>(-r2));
  i32 r3 = srv_emit_fin(ctx, out_wire, out_len, out_cap);
  if (r3 != 1) return flt_fail(ctx, static_cast<u32>(-r3));
  if (!srv_install_app_write(hs)) return flt_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  hs->state = BSSL_STATE_READ_SERVER_FINISHED;
  hs->wait = BSSL_WAIT_READ_MESSAGE;
  ctx->srv_state = BSSL_SRV_READ_CLIENT_FINISHED;
  return 1;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_srv_fsm "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
i32 bssl_transcript_init(SSL_TRANSCRIPT *tr, u8 *buf, size_t cap);
i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *tr, u16 cipher_id);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 bssl_transcript_update_for_hrr(SSL_TRANSCRIPT *tr);
i32 bssl_tls13_set_read_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_set_write_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_finished_mac(const SSL_HANDSHAKE *hs, u8 *out, size_t *out_len, i32 is_server);
i32 bssl_tls13_derive_resumption_secret(SSL_HANDSHAKE *hs);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
void bssl_hs_zero_all(SSL_HANDSHAKE *hs);
i32 bssl_tls13_fail_emit(SSL_HANDSHAKE *hs, u32 alert, u8 *out,
                         size_t *out_len, u8 allow_plain);
i32 bssl_tls13_process_alert(SSL_HANDSHAKE *hs, const u8 *alert_bytes, size_t alert_len,
                             u8 *out_rec, size_t *out_rec_len, u8 allow_plain);
i32 bssl_x509_extract_ed25519_cert(const u8 *cert_der, size_t cert_len,
                                    size_t *out_tbs_off, size_t *out_tbs_len,
                                    u8 *out_pub32, size_t *out_sig_off);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                         u8 *out_pt, size_t *out_len, u8 *out_type);
const SSL_X509_METHOD *bssl_default_x509_method();
i32 bssl_tls13_expect_flight(SSL_HANDSHAKE *hs);
i32 bssl_parse_tls13_ch_ctx(SSL_HANDSHAKE *hs, const u8 *body_ptr, size_t body_len,
                            u8 *out_sid32, size_t *out_sid_len);
i32 bssl_emit_tls13_sh_rec(const SSL_HANDSHAKE *hs, const u8 *sid, size_t sid_len_and_hrr,
                           const u8 *rand32, u8 *out_wire, size_t *out_pos);
i32 bssl_srv_send_flight(SSL_SERVER_CTX *ctx, const u8 *ch_msg, size_t ch_len,
                         u8 *out_wire, size_t *out_len, size_t out_cap);
}

static const u8 k_srv_hrr_random[32] = {
  0xcfu, 0x21u, 0xadu, 0x74u, 0xe5u, 0x9au, 0x61u, 0x11u,
  0xbeu, 0x1du, 0x8cu, 0x02u, 0x1eu, 0x65u, 0xb8u, 0x91u,
  0xc2u, 0xa2u, 0x11u, 0x16u, 0x7au, 0xbbu, 0x8cu, 0x5eu,
  0x07u, 0x9eu, 0x09u, 0xe2u, 0xc8u, 0xa8u, 0x33u, 0x9cu
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
static u16 fsm_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
static u32 fsm_u24(const u8 *p) {
  return (static_cast<u32>(p[0]) << 16) | (static_cast<u32>(p[1]) << 8) |
         static_cast<u32>(p[2]);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1509-L1579)
static i32 fsm_fail(SSL_SERVER_CTX *ctx, u32 alert) {
  bssl_tls13_fail_closed(&ctx->hs, alert);
  ctx->srv_state = BSSL_SRV_DEAD;
  return -static_cast<i32>(alert);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1509-L1579)
static i32 fsm_fail_emit(SSL_SERVER_CTX *ctx, u32 alert, u8 *out, size_t *out_len, u8 allow_p) {
  i32 rc = bssl_tls13_fail_emit(&ctx->hs, alert, out, out_len, allow_p);
  ctx->srv_state = BSSL_SRV_DEAD;
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_hello_retry_request (L837-L897)
static i32 srv_send_hrr(SSL_SERVER_CTX *ctx, const u8 *ch, size_t ch_total,
                        const u8 *sid, u8 *out, size_t *out_len) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  size_t sid_len = ctx->in_len;
  ctx->in_len = 0ULL;
  if (ctx->srv_state == BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR) {
    return fsm_fail(ctx, BSSL_AD_ILLEGAL_PARAMETER);
  }
  if (!bssl_transcript_init_hash(&hs->transcript, hs->cipher_id)) {
    return fsm_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  }
  if (!bssl_transcript_update(&hs->transcript, ch, ch_total) ||
      !bssl_transcript_update_for_hrr(&hs->transcript)) {
    return fsm_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  }
  bssl_emit_tls13_sh_rec(hs, sid, sid_len | 0x100ULL, &k_srv_hrr_random[0], out, out_len);
  size_t hrr_msg_len = *out_len - 5ULL;
  if (!bssl_transcript_update(&hs->transcript, out + 5, hrr_msg_len)) {
    return fsm_fail(ctx, BSSL_AD_INTERNAL_ERROR);
  }
  if (ctx->send_ccs != 0u && hs->ccs_sent == 0u) {
    u8 *ccs = out + *out_len;
    ccs[0] = 20u; ccs[1] = 0x03u; ccs[2] = 0x03u; ccs[3] = 0u; ccs[4] = 1u; ccs[5] = 1u;
    *out_len = *out_len + 6ULL;
    hs->ccs_sent = 1u;
  }
  hs->hrr_received = 1u;
  ctx->srv_state = BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc:do_select_parameters (L600-L836)
static i32 srv_dispatch_ch(SSL_SERVER_CTX *ctx, const u8 *ch, size_t ch_total,
                           u8 *out, size_t *out_len) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  if (ch[0] != 1u) return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
  size_t ch_mlen = static_cast<size_t>(fsm_u24(ch + 1));
  if (4ULL + ch_mlen < ch_total) {
    hs->hs_has_unprocessed = 1u;
    return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
  }
  if (4ULL + ch_mlen != ch_total) return fsm_fail(ctx, BSSL_AD_DECODE_ERROR);
  u8 sid_buf[32];
  size_t sid_len[1];
  sid_len[0] = 0ULL;
  i32 prc = bssl_parse_tls13_ch_ctx(hs, ch + 4, ch_mlen, &sid_buf[0], &sid_len[0]);
  ctx->in_len = sid_len[0];
  if (prc < 0) return fsm_fail(ctx, static_cast<u32>(-prc));
  if (ctx->in_len > 32ULL) return fsm_fail(ctx, BSSL_AD_DECODE_ERROR);
  if (hs->hrr_received == 0u && ctx->in_len > 0ULL) {
    bssl_memcpy_u8(&hs->legacy_session_id[0], &sid_buf[0], ctx->in_len);
  }
  if (prc == 2) return srv_send_hrr(ctx, ch, ch_total, &hs->legacy_session_id[0], out, out_len);
  return bssl_srv_send_flight(ctx, ch, ch_total, out, out_len, 16384ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc:do_select_parameters (L600-L836)
static i32 srv_step_ch(SSL_SERVER_CTX *ctx, const u8 *in, size_t rec_body,
                       u8 *out, size_t *out_len) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  if (in[0] != 22u) return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
  if (rec_body == 0ULL) {
    hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
    if (hs->empty_record_count > BSSL_MAX_EMPTY_RECORDS) {
      return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
    }
    return 2;
  }
  hs->empty_record_count = 0u;
  hs->warning_alert_count = 0u;
  hs->consec_ccs_count = 0u;
  if (hs->hs_buf != nullptr && hs->hs_buf_cap > 0ULL) {
    if (rec_body > hs->hs_buf_cap - hs->hs_buf_len) {
      return fsm_fail(ctx, BSSL_AD_ILLEGAL_PARAMETER);
    }
    bssl_memcpy_u8(hs->hs_buf + hs->hs_buf_len, in + 5, rec_body);
    hs->hs_buf_len = hs->hs_buf_len + rec_body;
    if (hs->hs_buf_len < 4ULL) { hs->hs_has_unprocessed = 1u; return 2; }
    if (hs->hs_buf[0] != 1u) {
      hs->hs_buf_len = 0ULL;
      return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
    }
    size_t ch_mlen = static_cast<size_t>(fsm_u24(hs->hs_buf + 1));
    if (4ULL + ch_mlen > hs->hs_buf_cap) {
      hs->hs_buf_len = 0ULL;
      return fsm_fail(ctx, BSSL_AD_ILLEGAL_PARAMETER);
    }
    if (4ULL + ch_mlen > hs->hs_buf_len) { hs->hs_has_unprocessed = 1u; return 2; }
    size_t total = hs->hs_buf_len;
    hs->hs_buf_len = 0ULL;
    hs->hs_has_unprocessed = 0u;
    return srv_dispatch_ch(ctx, hs->hs_buf, total, out, out_len);
  }
  if (rec_body < 4ULL) return fsm_fail(ctx, BSSL_AD_DECODE_ERROR);
  return srv_dispatch_ch(ctx, in + 5, rec_body, out, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_read_client_finished (L1446-L1508)
static i32 srv_fin_verify_and_switch(SSL_HANDSHAKE *hs, const u8 *msg, size_t pt_len,
                                     u8 *out, size_t *out_len) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  size_t exp_len[1];
  exp_len[0] = 0ULL;
  i32 got = bssl_tls13_finished_mac(hs, &hs->expected_verify_data[0], &exp_len[0], 0);
  u64 match = (got != 0 && exp_len[0] == hlen)
    ? bssl_ct_memeq(msg + 4, &hs->expected_verify_data[0], hlen) : 0ULL;
  bssl_memzero_u8(&hs->expected_verify_data[0], 48ULL);
  if (match != 1ULL) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECRYPT_ERROR, out, out_len, 0u);
  }
  if (!bssl_transcript_update(&hs->transcript, msg, pt_len)) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, out, out_len, 0u);
  }
  if (!bssl_tls13_derive_resumption_secret(hs)) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, out, out_len, 0u);
  }
  if (!hs->method->set_read_state(hs, &hs->client_traffic_secret_0[0], hlen)) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_INTERNAL_ERROR, out, out_len, 0u);
  }
  bssl_memzero_u8(&hs->secret[0], 48ULL);
  bssl_memzero_u8(&hs->client_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->server_handshake_secret[0], 48ULL);
  bssl_memzero_u8(&hs->ecdhe_private[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_shared[0], 32ULL);
  hs->finished_verified = 1u; hs->in_handshake = 0u;
  hs->state = BSSL_STATE_DONE; hs->wait = BSSL_WAIT_OK;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_read_client_finished (L1446-L1508)
extern \"C\" i32 bssl_tls13_server_fin_step(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                                            u8 *out, size_t *out_len) {
  *out_len = 0ULL;
  if (hs->dead != 0u || hs->state == BSSL_STATE_DEAD) {
    hs->wait = BSSL_WAIT_ERROR;
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (hs->state == BSSL_STATE_DONE) { hs->wait = BSSL_WAIT_OK; return 1; }
  if (in == nullptr || out == nullptr || in_len < 5ULL) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out, out_len, 0u);
  }
  if (in[0] == 20u) {
    if (in[1] != 0x03u) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_PROTOCOL_VERSION, out, out_len, 0u);
    }
    if (in_len == 6ULL && in[3] == 0u && in[4] == 1u && in[5] == 1u &&
        hs->empty_record_count < BSSL_MAX_EMPTY_RECORDS) {
      hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
      hs->consec_ccs_count = hs->empty_record_count;
      return 2;
    }
    return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
  }
  u8 *pt_buf = (hs->work_buf != nullptr) ? hs->work_buf : out;
  u8 ctype[1];
  ctype[0] = 0u;
  size_t dec_len[1];
  dec_len[0] = 0ULL;
  i64 orc = bssl_tls_open_record(&hs->read_aead, in, in_len, pt_buf, &dec_len[0], &ctype[0]);
  if (orc < 0) {
    return bssl_tls13_fail_emit(hs, static_cast<u32>(-orc), out, out_len, 0u);
  }
  size_t pt_len = dec_len[0];
  if (ctype[0] == 21u) {
    u8 abuf[4];
    if (pt_len > 0ULL && pt_len <= 4ULL) bssl_memcpy_u8(&abuf[0], pt_buf, pt_len);
    if (pt_len > 0ULL) bssl_memzero_u8(pt_buf, pt_len);
    i32 arc = bssl_tls13_process_alert(hs, &abuf[0], pt_len, out, out_len, 0u);
    if (arc == 0) {
      bssl_tls13_fail_closed(hs, BSSL_AD_UNEXPECTED_MESSAGE);
      return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
    }
    return arc;
  }
  if (ctype[0] != 22u) {
    bssl_memzero_u8(pt_buf, pt_len);
    return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
  }
  hs->empty_record_count = 0u;
  hs->warning_alert_count = 0u;
  hs->consec_ccs_count = 0u;
  const u8 *msg = pt_buf;
  size_t msg_len = pt_len;
  if (hs->hs_buf != nullptr && hs->hs_buf_cap > 0ULL) {
    if (pt_len > hs->hs_buf_cap - hs->hs_buf_len) {
      return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out, out_len, 0u);
    }
    bssl_memcpy_u8(hs->hs_buf + hs->hs_buf_len, pt_buf, pt_len);
    hs->hs_buf_len = hs->hs_buf_len + pt_len;
    if (hs->hs_buf_len < 4ULL) { hs->hs_has_unprocessed = 1u; return 2; }
    if (hs->hs_buf[0] != 20u) {
      hs->hs_buf_len = 0ULL;
      return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
    }
    size_t fml = static_cast<size_t>(fsm_u24(hs->hs_buf + 1));
    if (4ULL + fml > hs->hs_buf_cap) {
      hs->hs_buf_len = 0ULL;
      return bssl_tls13_fail_emit(hs, BSSL_AD_ILLEGAL_PARAMETER, out, out_len, 0u);
    }
    if (4ULL + fml > hs->hs_buf_len) { hs->hs_has_unprocessed = 1u; return 2; }
    msg = hs->hs_buf;
    msg_len = hs->hs_buf_len;
    hs->hs_buf_len = 0ULL;
    hs->hs_has_unprocessed = 0u;
  }
  if (msg_len < 4ULL) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out, out_len, 0u);
  }
  if (msg[0] != 20u) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
  }
  size_t flen = static_cast<size_t>(fsm_u24(msg + 1));
  if (4ULL + flen < msg_len) {
    hs->hs_has_unprocessed = 1u;
    return bssl_tls13_fail_emit(hs, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 0u);
  }
  size_t hlen = static_cast<size_t>(hs->hash_len);
  if (4ULL + flen != msg_len || flen != hlen) {
    return bssl_tls13_fail_emit(hs, BSSL_AD_DECODE_ERROR, out, out_len, 0u);
  }
  return srv_fin_verify_and_switch(hs, msg, msg_len, out, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1509-L1579)
extern \"C\" i32 bssl_tls13_server_step(SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
                                        u8 *out, size_t *out_len) {
  SSL_HANDSHAKE *hs = &ctx->hs;
  *out_len = 0ULL;
  if (hs->dead != 0u || ctx->srv_state == BSSL_SRV_DEAD) {
    hs->wait = BSSL_WAIT_ERROR;
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (ctx->srv_state == BSSL_SRV_DONE) { hs->wait = BSSL_WAIT_OK; return 1; }
  u8 allow_plain = (ctx->srv_state == BSSL_SRV_READ_CLIENT_HELLO ||
                    ctx->srv_state == BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR) ? 1u : 0u;
  if (in == nullptr || in_len < 5ULL) {
    return fsm_fail_emit(ctx, BSSL_AD_DECODE_ERROR, out, out_len, allow_plain);
  }
  size_t rec_body = static_cast<size_t>(fsm_u16(in + 3));
  if (5ULL + rec_body != in_len) {
    return fsm_fail_emit(ctx, BSSL_AD_DECODE_ERROR, out, out_len, allow_plain);
  }
  if (allow_plain != 0u) {
    if (in[1] != 0x03u) {
      return fsm_fail_emit(ctx, BSSL_AD_PROTOCOL_VERSION, out, out_len, 1u);
    }
    if (rec_body > 16384ULL) {
      return fsm_fail_emit(ctx, BSSL_AD_RECORD_OVERFLOW, out, out_len, 1u);
    }
    if (in[0] == 21u) {
      i32 arc = bssl_tls13_process_alert(hs, in + 5, rec_body, out, out_len, 1u);
      if (arc == 0) return fsm_fail(ctx, BSSL_AD_UNEXPECTED_MESSAGE);
      if (arc < 0) ctx->srv_state = BSSL_SRV_DEAD;
      return arc;
    }
    if (in[0] == 20u) {
      if (ctx->srv_state == BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR &&
          rec_body == 1ULL && in[5] == 1u &&
          hs->empty_record_count < BSSL_MAX_EMPTY_RECORDS) {
        hs->empty_record_count = static_cast<u8>(hs->empty_record_count + 1u);
        hs->consec_ccs_count = hs->empty_record_count;
        return 2;
      }
      return fsm_fail_emit(ctx, BSSL_AD_UNEXPECTED_MESSAGE, out, out_len, 1u);
    }
    i32 rc = srv_step_ch(ctx, in, rec_body, out, out_len);
    if (rc < 0 && out != nullptr) {
      out[0] = 21u; out[1] = 0x03u; out[2] = 0x03u; out[3] = 0u; out[4] = 2u;
      out[5] = 2u; out[6] = static_cast<u8>((-rc) & 0xff);
      *out_len = 7ULL;
    }
    return rc;
  }
  if (ctx->srv_state == BSSL_SRV_READ_CLIENT_FINISHED) {
    i32 rc = hs->method->do_handshake(hs, in, in_len, out, out_len);
    if (rc == 1 && hs->state == BSSL_STATE_DONE) ctx->srv_state = BSSL_SRV_DONE;
    else if (rc < 0) ctx->srv_state = BSSL_SRV_DEAD;
    return rc;
  }
  return fsm_fail(ctx, BSSL_AD_INTERNAL_ERROR);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L91-L260)
extern \"C\" i32 bssl_tls13_server_feed_bytes(
    SSL_SERVER_CTX *ctx, const u8 *data, size_t data_len,
    u8 *out, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (ctx == nullptr || out_len == nullptr) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  SSL_HANDSHAKE *hs = &ctx->hs;
  if (hs->dead != 0u || ctx->srv_state == BSSL_SRV_DEAD ||
      hs->read_buf == nullptr || hs->read_buf_cap < 5ULL) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (data_len > hs->read_buf_cap - hs->read_buf_len) {
    u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
    return fsm_fail_emit(ctx, BSSL_AD_RECORD_OVERFLOW, out, out_len, ap);
  }
  if (data_len > 0ULL && data != nullptr) {
    bssl_memcpy_u8(hs->read_buf + hs->read_buf_len, data, data_len);
    hs->read_buf_len = hs->read_buf_len + data_len;
  }
  size_t total_out = 0ULL;
  while (hs->read_buf_len >= 5ULL && ctx->srv_state != BSSL_SRV_DONE) {
    size_t rbody = static_cast<size_t>(fsm_u16(hs->read_buf + 3ULL));
    if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      return fsm_fail_emit(ctx, BSSL_AD_RECORD_OVERFLOW, out, out_len, ap);
    }
    size_t rlen = 5ULL + rbody;
    if (rlen > hs->read_buf_len) break;
    size_t step_out[1];
    step_out[0] = 0ULL;
    u8 *dst = (out != nullptr && total_out + 256ULL <= out_cap) ? (out + total_out) : nullptr;
    i32 rc = bssl_tls13_server_step(ctx, hs->read_buf, rlen, dst, &step_out[0]);
    size_t rem = hs->read_buf_len - rlen;
    if (rem > 0ULL) {
      for (size_t i = 0ULL; i < rem; i = i + 1ULL) hs->read_buf[i] = hs->read_buf[rlen + i];
    }
    hs->read_buf_len = rem;
    if (total_out + step_out[0] <= out_cap) total_out = total_out + step_out[0];
    if (rc < 0) {
      *out_len = total_out;
      return rc;
    }
  }
  *out_len = total_out;
  return 1;
}

static const SSL_PROTOCOL_METHOD k_bssl_tls13_server_method = {
  0u, 0x0304u,
  &bssl_tls13_expect_flight,
  &bssl_tls13_set_read_state,
  &bssl_tls13_set_write_state,
  &bssl_tls13_server_fin_step
};

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1509-L1579)
extern \"C\" const SSL_PROTOCOL_METHOD *bssl_tls13_server_protocol_method() {
  return &k_bssl_tls13_server_method;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake_server.cc
//   :ssl_server_handshake (L1-L150)
extern \"C\" i32 bssl_tls13_server_init(
    SSL_SERVER_CTX *ctx, u8 *tr_buf, size_t tr_cap, u8 *work_buf, size_t work_cap,
    const BSSL_SERVER_CRED *cred) {
  if (ctx == nullptr || cred == nullptr) return 0;
  bssl_hs_zero_all(&ctx->hs);
  ctx->cred.cert_der = nullptr; ctx->cred.cert_der_len = 0ULL;
  bssl_memzero_u8(&ctx->cred.priv_seed[0], 32ULL);
  bssl_memzero_u8(&ctx->cred.pubkey[0], 32ULL);
  ctx->rbio = nullptr; ctx->wbio = nullptr;
  ctx->srv_state = 0u; ctx->send_ccs = 0u;
  ctx->in_buf = nullptr; ctx->in_len = 0ULL; ctx->in_cap = 0ULL;
  SSL_HANDSHAKE *hs = &ctx->hs;
  hs->min_version = 0x0304u; hs->max_version = 0x0304u;
  hs->in_handshake = 1u;
  hs->is_server = 1u;
  hs->selected_group = BSSL_GROUP_X25519;
  hs->method = &k_bssl_tls13_server_method;
  hs->x509_method = bssl_default_x509_method();
  hs->work_buf = work_buf; hs->work_cap = work_cap;
  if (work_buf != nullptr && work_cap >= 34000ULL) {
    hs->hs_buf = work_buf + 16896ULL;
    hs->hs_buf_cap = work_cap - 16896ULL;
  } else if (work_buf != nullptr && work_cap >= 16384ULL) {
    size_t half = work_cap >> 1;
    hs->hs_buf = work_buf + half;
    hs->hs_buf_cap = work_cap - half;
  }
  if (!bssl_transcript_init(&hs->transcript, tr_buf, tr_cap)) return 0;
  size_t tbs_off[1]; size_t tbs_len[1]; size_t sig_off[1];
  tbs_off[0] = 0ULL; tbs_len[0] = 0ULL; sig_off[0] = 0ULL;
  u8 pk_loc[32];
  if (!bssl_x509_extract_ed25519_cert(cred->cert_der, cred->cert_der_len,
                                      &tbs_off[0], &tbs_len[0], &pk_loc[0], &sig_off[0])) {
    return 0;
  }
  bssl_memcpy_u8(&ctx->cred.pubkey[0], &pk_loc[0], 32ULL);
  ctx->cred.cert_der = cred->cert_der; ctx->cred.cert_der_len = cred->cert_der_len;
  bssl_memcpy_u8(&ctx->cred.priv_seed[0], &cred->priv_seed[0], 32ULL);
  ctx->srv_state = BSSL_SRV_READ_CLIENT_HELLO; ctx->send_ccs = 1u;
  return 1;
}
"

public theorem bssl_srv_fsm_no_callTables :
    bsslModNoCallTables bssl_srv_ch_module = true ∧
    bsslModNoCallTables bssl_srv_flight_module = true ∧
    bsslModNoCallTables bssl_srv_fsm_module = true :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

public theorem bssl_srv_fsm_uses_callInd : bsslModUsesCallInd bssl_srv_fsm_module = true := by
  t_kernel_rfl

public theorem bssl_srv_fsm_has_relocs :
    bssl_srv_fsm_module.rodata.any RodataDef.hasRelocs = true :=
  bssl_srv_fsm_rodata_hasRelocs

#assert_std3 bssl_srv_fsm_no_callTables
#assert_std3 bssl_srv_fsm_uses_callInd
#assert_std3 bssl_srv_fsm_has_relocs

end

end LeanQbe.T.Examples.BoringSsl.ServerHandshake
