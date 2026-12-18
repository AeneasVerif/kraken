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
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# M7 Link Adapters (`BoringSsl.Src.Ssl.Tls13M7Adapters`)

Strictly data-pure C++0 compilation unit (`0` theorems, `0` `Spec`/`Proof` imports) providing the
`8` verified link adapters (`<= 6` params, `0` heap, `0` division, `100%` DOIT-safe) that close
every remaining cross-module boundary between M6 (`Tls13Enc`, `Tls13Both`, `HandshakeClient`,
`Tls13Server`) and M7 (`Ecdsa`, `WebPki`, `SslLib`):
1. `bssl_ecdsa_p256_verify_raw`: bridges `WebPki` to `Ecdsa.bssl_ecdsa_verify_p256_fixed`.
2. `bssl_tls13_fail_emit_cap`: capacity-guarded wrapper (`out_cap >= 64`) over `fail_emit` /
   `fail_closed`.
3. `bssl_tls13_close_notify_cap`: capacity-guarded wrapper (`out_cap >= 64`) over `close_notify`.
4. `bssl_tls13_app_send_record_cap`: capacity-guarded wrapper (`pt_len <= 16384`,
   `out_cap >= pt_len + 22`) over `app_send_record`.
5. `bssl_tls13_send_key_update_cap`: capacity-guarded wrapper (`out_cap >= 64`) over
   `send_key_update`.
6. `bssl_tls13_app_recv_record_cap`: capacity-guarded wrapper (`rec_len >= 5`,
   `out_cap >= rec_len`) over `app_recv_record`.
7. `bssl_tls13_client_recv_record_cap`: capacity-guarded wrapper (`out_cap >= 512`, else
   `dst = nullptr`) over `client_recv_record`.
8. `bssl_tls13_server_step_cap`: capacity-guarded wrapper (`out_cap >= 16384`, else
   `dst = nullptr`) over `server_step`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_m7_adapters "
#include \"bssl_tls13.hpp\"
#include \"bssl_tls13_m7b.hpp\"

extern \"C\" {
i32 bssl_ecdsa_verify_p256_fixed(const u8 *pub_sec1_65,
                                 const u8 *digest32,
                                 const u8 *sig_rs64);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
i32 bssl_tls13_fail_emit(SSL_HANDSHAKE *hs, u32 alert, u8 *out,
                         size_t *out_len, u8 allow_plain);
i32 bssl_tls13_close_notify(SSL_HANDSHAKE *hs, u8 *out_rec, size_t *out_len);
i32 bssl_tls13_app_send_record(SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_send_key_update(SSL_HANDSHAKE *hs, u8 req_upd,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_app_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                               u8 *out_pt, size_t *out_len);
i32 bssl_tls13_client_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                                  u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_server_step(SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
                           u8 *out, size_t *out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ecdsa/ecdsa.cc.inc
//   :ecdsa_verify_fixed_no_self_test (L62-L110)
extern \"C\" i32 bssl_ecdsa_p256_verify_raw(
    const u8 *pub_sec1_65, const u8 *digest32, const u8 *sig_rs64) {
  return bssl_ecdsa_verify_p256_fixed(pub_sec1_65, digest32, sig_rs64);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :ssl_send_alert (L1-L58)
extern \"C\" i32 bssl_tls13_fail_emit_cap(
    SSL_HANDSHAKE *hs, u32 alert, u8 *out,
    size_t *out_len, size_t out_cap, u8 allow_plain) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (out_len == nullptr || out == nullptr || out_cap < 64ULL) {
    bssl_tls13_fail_closed(hs, alert);
    return -static_cast<i32>(alert);
  }
  return bssl_tls13_fail_emit(hs, alert, out, out_len, allow_plain);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/s3_pkt.cc
//   :ssl_send_alert (L390-L430)
extern \"C\" i32 bssl_tls13_close_notify_cap(
    SSL_HANDSHAKE *hs, u8 *out_rec, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (out_len == nullptr || out_rec == nullptr || out_cap < 64ULL) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return bssl_tls13_close_notify(hs, out_rec, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc
//   :tls_seal_record (L411-L444)
extern \"C\" i32 bssl_tls13_app_send_record_cap(
    SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len,
    u8 *out_rec, size_t *out_rec_len, size_t out_cap) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || out_rec_len == nullptr || out_rec == nullptr ||
      pt_len > BSSL_MAX_PLAIN_RECORD || out_cap < pt_len + 22ULL) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return bssl_tls13_app_send_record(hs, pt, pt_len, out_rec, out_rec_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_add_key_update (L680-L715)
extern \"C\" i32 bssl_tls13_send_key_update_cap(
    SSL_HANDSHAKE *hs, u8 req_upd, u8 *out_rec,
    size_t *out_rec_len, size_t out_cap) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || out_rec_len == nullptr || out_rec == nullptr || out_cap < 64ULL) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return bssl_tls13_send_key_update(hs, req_upd, out_rec, out_rec_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_post_handshake (L741-L764)
extern \"C\" i32 bssl_tls13_app_recv_record_cap(
    SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
    u8 *out_pt, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (hs == nullptr || out_len == nullptr || out_pt == nullptr ||
      rec_len < 5ULL || out_cap < rec_len) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return bssl_tls13_app_recv_record(hs, rec, rec_len, out_pt, out_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_client_handshake (L1120-L1200)
extern \"C\" i32 bssl_tls13_client_recv_record_cap(
    SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
    u8 *out_rec, size_t *out_rec_len, size_t out_cap) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || out_rec_len == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 *dst = (out_rec != nullptr && out_cap >= 512ULL) ? out_rec : nullptr;
  return bssl_tls13_client_recv_record(hs, rec, rec_len, dst, out_rec_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :tls13_server_handshake (L1150-L1240)
extern \"C\" i32 bssl_tls13_server_step_cap(
    SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
    u8 *out, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (ctx == nullptr || out_len == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 *dst = (out != nullptr && out_cap >= 16384ULL) ? out : nullptr;
  return bssl_tls13_server_step(ctx, in, in_len, dst, out_len);
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
