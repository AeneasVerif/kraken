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
# Upstream BoringSSL Generic Handshake Driver (`BoringSsl.Src.Ssl.Handshake`)

Mirrors upstream `ssl/handshake.cc` (`4` C++0 functions):
`bssl_hs_zero_all`, `bssl_ssl_handshake_init`, `hs_expect_flight`, and
`bssl_ssl_run_handshake`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_handshake "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_aead_ctx_cleanup(SSL_AEAD_CTX *actx);
const SSL_X509_METHOD *bssl_default_x509_method();
void bssl_memzero_u8(u8 *dst, size_t n);
const SSL_PROTOCOL_METHOD *bssl_tls13_protocol_method();
i32 bssl_transcript_init(SSL_TRANSCRIPT *tr, u8 *buf, size_t cap);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 is_supported_tls13_cipher(u16 c);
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
  hs->method = bssl_tls13_protocol_method();
  hs->x509_method = bssl_default_x509_method();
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
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
