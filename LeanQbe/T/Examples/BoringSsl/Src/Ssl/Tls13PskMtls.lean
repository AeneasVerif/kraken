/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Frontend.C0.RodataModule
public import LeanQbe.T.Examples.BoringSsl.Src.Header
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Upstream BoringSSL TLS 1.3 PSK Resumption & mTLS (`BoringSsl.Src.Ssl.Tls13PskMtls`)

Mirrors upstream BoringSSL (`22d599422c6e4274dd252b4cfebfbe98b529cef2`) across
`ssl/tls13_enc.cc`, `ssl/extensions.cc`, `ssl/ssl_session.cc`, `ssl/tls13_both.cc`,
`ssl/tls13_client.cc`, and `ssl/tls13_server.cc` (`30` DOIT-safe C++0 functions across 3 chunks:
`bssl_psk_prim`, `bssl_psk_wire`, and `bssl_mtls_hs`, plus local header `"bssl_psk_mtls.hpp"`
registering `BSSL_SSL_SESSION`, `BSSL_CLIENT_CRED`, and `BSSL_PSK_CH_INFO`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src

public section

cpp0_header! "bssl_psk_mtls.hpp" "
#ifndef BSSL_PSK_MTLS_HPP
#define BSSL_PSK_MTLS_HPP

static constexpr u32 BSSL_AD_UNKNOWN_PSK_IDENTITY = 115u;
static constexpr u16 BSSL_EXT_PRE_SHARED_KEY = 0x0029u;
static constexpr u16 BSSL_EXT_EARLY_DATA = 0x002au;
static constexpr u16 BSSL_EXT_PSK_KEY_EXCHANGE_MODES = 0x002du;
static constexpr u16 BSSL_EXT_TLS_FLAGS = 0x003eu;
static constexpr u8 BSSL_PSK_DHE_KE = 1u;

static constexpr u8 BSSL_PSK_FLAG_HAS_PSK = 1u;
static constexpr u8 BSSL_PSK_FLAG_HAS_MODES = 2u;
static constexpr u8 BSSL_PSK_FLAG_ACCEPT_DHE = 4u;

static constexpr size_t BSSL_SESSION_MAX_TICKET = 256ULL;
static constexpr size_t BSSL_SESSION_MAX_NONCE = 16ULL;

struct BSSL_SSL_SESSION {
  u16 cipher_id;
  u16 ticket_len;
  u8 secret_len;
  u8 nonce_len;
  u8 peer_verified;
  u8 resumable;
  u32 ticket_lifetime;
  u32 ticket_age_add;
  u8 secret[48];
  u8 nonce[16];
  u8 ticket[256];
};

struct BSSL_CLIENT_CRED {
  const u8 *cert_der;
  size_t cert_der_len;
  u8 priv_seed[32];
  u8 pubkey[32];
};

struct BSSL_PSK_CH_INFO {
  size_t psk_ext_off;
  size_t psk_ext_len;
  size_t id0_off;
  size_t id0_len;
  size_t binder0_off;
  size_t binder0_len;
  size_t binders_total_len;
  u32 obf_ticket_age;
  u16 num_psks;
  u8 flags;
  u8 _pad0;
};

#endif
"

cpp0_record_bytes! (real_fnptr := true)
  [BSSL_SSL_SESSION, BSSL_CLIENT_CRED, BSSL_PSK_CH_INFO] "
#include \"bssl_tls13.hpp\"
#include \"bssl_psk_mtls.hpp\"

static_assert(sizeof(BSSL_SSL_SESSION) == 336ULL, \"BSSL_SSL_SESSION\");
static_assert(offsetof(BSSL_SSL_SESSION, ticket_lifetime) == 8ULL, \"ticket_lifetime\");
static_assert(offsetof(BSSL_SSL_SESSION, secret) == 16ULL, \"secret\");
static_assert(offsetof(BSSL_SSL_SESSION, nonce) == 64ULL, \"nonce\");
static_assert(offsetof(BSSL_SSL_SESSION, ticket) == 80ULL, \"ticket\");

static_assert(sizeof(BSSL_CLIENT_CRED) == 80ULL, \"BSSL_CLIENT_CRED\");
static_assert(offsetof(BSSL_CLIENT_CRED, priv_seed) == 16ULL, \"priv_seed\");
static_assert(offsetof(BSSL_CLIENT_CRED, pubkey) == 48ULL, \"pubkey\");

static_assert(sizeof(BSSL_PSK_CH_INFO) == 64ULL, \"BSSL_PSK_CH_INFO\");
static_assert(offsetof(BSSL_PSK_CH_INFO, obf_ticket_age) == 56ULL, \"obf_ticket_age\");
static_assert(offsetof(BSSL_PSK_CH_INFO, num_psks) == 60ULL, \"num_psks\");
static_assert(offsetof(BSSL_PSK_CH_INFO, flags) == 62ULL, \"flags\");
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_psk_prim "
#include \"bssl_tls13.hpp\"
#include \"bssl_psk_mtls.hpp\"

extern \"C\" {
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
const EVP_MD *bssl_evp_sha256();
const EVP_MD *bssl_evp_sha384();
i32 bssl_hs_derive_secret(u16 cipher_id, u8 *out,
                          const u8 *secret, const u8 *label, size_t label_len,
                          const u8 *hash);
i32 bssl_hs_expand_empty(u16 cipher_id, u8 *out, size_t out_len,
                         const u8 *secret, const u8 *label, size_t label_len);
i32 bssl_hs_hkdf_extract(u16 cipher_id, u8 *out,
                         const u8 *secret, size_t secret_len,
                         const u8 *salt, size_t salt_len);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_tls13_hkdf_expand_label(
    u8 *out, size_t out_len, const EVP_MD *md,
    const CRYPTO_IVEC *secret, const CRYPTO_IVEC *label, const CRYPTO_IVEC *hash);
i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *tr, u8 *out, size_t *out_len);
i32 bssl_transcript_init(SSL_TRANSCRIPT *tr, u8 *buf, size_t cap);
i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *tr, u16 cipher_id);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
u64 hmac_sha256(u8 *out32, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work576);
u64 hmac_sha384(u8 *out48, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work1152);
}

static const u8 k_pm_empty_sha256[32] = {
  0xe3u, 0xb0u, 0xc4u, 0x42u, 0x98u, 0xfcu, 0x1cu, 0x14u,
  0x9au, 0xfbu, 0xf4u, 0xc8u, 0x99u, 0x6fu, 0xb9u, 0x24u,
  0x27u, 0xaeu, 0x41u, 0xe4u, 0x64u, 0x9bu, 0x93u, 0x4cu,
  0xa4u, 0x95u, 0x99u, 0x1bu, 0x78u, 0x52u, 0xb8u, 0x55u
};

static const u8 k_pm_empty_sha384[48] = {
  0x38u, 0xb0u, 0x60u, 0xa7u, 0x51u, 0xacu, 0x96u, 0x38u,
  0x4cu, 0xd9u, 0x32u, 0x7eu, 0xb1u, 0xb1u, 0xe3u, 0x6au,
  0x21u, 0xfdu, 0xb7u, 0x11u, 0x14u, 0xbeu, 0x07u, 0x43u,
  0x4cu, 0x0cu, 0xc7u, 0xbfu, 0x63u, 0xf6u, 0xe1u, 0xdau,
  0x27u, 0x4eu, 0xdeu, 0xbfu, 0xe7u, 0x6fu, 0x65u, 0xfbu,
  0xd5u, 0x1au, 0xd2u, 0xf1u, 0x48u, 0x98u, 0xb9u, 0x5bu
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L114)
extern \"C\" u16 pm_read_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L131)
extern \"C\" u32 pm_read_u24(const u8 *p) {
  return (static_cast<u32>(p[0]) << 16) | (static_cast<u32>(p[1]) << 8) |
         static_cast<u32>(p[2]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u32 (L133-L140)
extern \"C\" u32 pm_read_u32(const u8 *p) {
  return (static_cast<u32>(p[0]) << 24) | (static_cast<u32>(p[1]) << 16) |
         (static_cast<u32>(p[2]) << 8) | static_cast<u32>(p[3]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L479)
extern \"C\" void pm_write_u16(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L482)
extern \"C\" void pm_write_u24(u8 *p, size_t v) {
  p[0] = static_cast<u8>((v >> 16) & 0xffu);
  p[1] = static_cast<u8>((v >> 8) & 0xffu);
  p[2] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u32 (L483-L484)
extern \"C\" void pm_write_u32(u8 *p, u32 v) {
  p[0] = static_cast<u8>((v >> 24) & 0xffu);
  p[1] = static_cast<u8>((v >> 16) & 0xffu);
  p[2] = static_cast<u8>((v >> 8) & 0xffu);
  p[3] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:init_key_schedule (L41-L64)
extern \"C\" i32 pm_valid_cipher(u16 cipher_id) {
  return (cipher_id == 0x1301u || cipher_id == 0x1302u || cipher_id == 0x1303u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_session.cc:ssl_session_new (L57-L59)
extern \"C\" void bssl_session_init(BSSL_SSL_SESSION *sess) {
  if (sess == nullptr) return;
  sess->cipher_id = 0u;
  sess->ticket_len = 0u;
  sess->secret_len = 0u;
  sess->nonce_len = 0u;
  sess->peer_verified = 0u;
  sess->resumable = 0u;
  sess->ticket_lifetime = 0u;
  sess->ticket_age_add = 0u;
  bssl_memzero_u8(&sess->secret[0], 48ULL);
  bssl_memzero_u8(&sess->nonce[0], 16ULL);
  bssl_memzero_u8(&sess->ticket[0], 256ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :tls1_check_duplicate_extensions (L60-L108)
extern \"C\" i32 pm_has_prior_ext(const u8 *exts, size_t cur_off, u16 ext_type) {
  size_t p = 0ULL;
  while (p < cur_off) {
    if (p + 4ULL > cur_off) return 1;
    u16 et = pm_read_u16(exts + p);
    size_t el = static_cast<size_t>(pm_read_u16(exts + p + 2ULL));
    if (et == ext_type) return 1;
    p = p + 4ULL + el;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_derive_resumption_secret (L414-L416)
extern \"C\" i32 bssl_tls13_derive_resumption_master_secret(
    u16 cipher_id, const u8 *master_secret, const u8 *ch_cf_hash,
    u8 *out_rms, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (!pm_valid_cipher(cipher_id) || master_secret == nullptr ||
      ch_cf_hash == nullptr || out_rms == nullptr || out_len == nullptr) {
    return 0;
  }
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  i32 ok = bssl_hs_derive_secret(
    cipher_id, out_rms, master_secret,
    reinterpret_cast<const u8 *>(\"res master\"), 10ULL, ch_cf_hash);
  if (ok == 1) {
    *out_len = hlen;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_derive_session_psk (L457-L465)
extern \"C\" i32 bssl_tls13_derive_session_psk(
    u16 cipher_id, const u8 *res_master, const u8 *nonce, size_t nonce_len,
    u8 *out_psk, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (!pm_valid_cipher(cipher_id) || res_master == nullptr ||
      out_psk == nullptr || out_len == nullptr || nonce_len > 255ULL ||
      (nonce_len > 0ULL && nonce == nullptr)) {
    return 0;
  }
  const EVP_MD *md = (cipher_id == 0x1302u) ? bssl_evp_sha384() : bssl_evp_sha256();
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  CRYPTO_IVEC sec_v;
  sec_v.in = res_master;
  sec_v.len = hlen;
  CRYPTO_IVEC lbl_v;
  lbl_v.in = reinterpret_cast<const u8 *>(\"resumption\");
  lbl_v.len = 10ULL;
  CRYPTO_IVEC nonce_v;
  nonce_v.in = (nonce_len > 0ULL) ? nonce : res_master;
  nonce_v.len = nonce_len;
  i32 ok = bssl_tls13_hkdf_expand_label(out_psk, hlen, md, &sec_v, &lbl_v, &nonce_v);
  if (ok == 1) {
    *out_len = hlen;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_verify_data (L423-L437)
extern \"C\" i32 pm_hmac_hash(u16 cipher_id, const u8 *key, const u8 *data,
                            size_t data_len, u8 *out) {
  if (!pm_valid_cipher(cipher_id) || key == nullptr || data == nullptr || out == nullptr) {
    return 0;
  }
  u8 ws[1152];
  u64 rc = 0ULL;
  if (cipher_id == 0x1302u) {
    rc = hmac_sha384(out, key, 48ULL, data, data_len, &ws[0]);
  } else {
    rc = hmac_sha256(out, key, 32ULL, data, data_len, &ws[0]);
  }
  bssl_memzero_u8(&ws[0], 1152ULL);
  return (rc == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_psk_binder (L526-L596)
extern \"C\" i32 bssl_tls13_compute_psk_binder_from_hash(
    u16 cipher_id, const u8 *psk, size_t psk_len, const u8 *trunc_hash,
    u8 *out_binder, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (!pm_valid_cipher(cipher_id) || psk == nullptr || psk_len == 0ULL ||
      trunc_hash == nullptr || out_binder == nullptr || out_len == nullptr) {
    return 0;
  }
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  const u8 *empty_h = (cipher_id == 0x1302u) ? &k_pm_empty_sha384[0] : &k_pm_empty_sha256[0];
  u8 zeros[48];
  u8 early[48];
  u8 bkey[48];
  u8 fkey[48];
  bssl_memzero_u8(&zeros[0], 48ULL);
  i32 ok = bssl_hs_hkdf_extract(cipher_id, &early[0], psk, psk_len, &zeros[0], hlen);
  if (ok == 1) {
    ok = bssl_hs_derive_secret(
      cipher_id, &bkey[0], &early[0],
      reinterpret_cast<const u8 *>(\"res binder\"), 10ULL, empty_h);
  }
  if (ok == 1) {
    ok = bssl_hs_expand_empty(
      cipher_id, &fkey[0], hlen, &bkey[0],
      reinterpret_cast<const u8 *>(\"finished\"), 8ULL);
  }
  if (ok == 1) {
    ok = pm_hmac_hash(cipher_id, &fkey[0], trunc_hash, hlen, out_binder);
  }
  bssl_memzero_u8(&early[0], 48ULL);
  bssl_memzero_u8(&bkey[0], 48ULL);
  bssl_memzero_u8(&fkey[0], 48ULL);
  if (ok == 1) {
    *out_len = hlen;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_psk_binder (L526-L596)
extern \"C\" i32 bssl_tls13_compute_psk_binder(
    const SSL_TRANSCRIPT *prior_tr, const BSSL_SSL_SESSION *sess,
    const u8 *ch_msg, size_t ch_trunc_len, u8 *out_binder, size_t *out_len) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (sess == nullptr || ch_msg == nullptr || ch_trunc_len < 4ULL ||
      out_binder == nullptr || out_len == nullptr) {
    return 0;
  }
  if (!pm_valid_cipher(sess->cipher_id)) return 0;
  size_t hlen = (sess->cipher_id == 0x1302u) ? 48ULL : 32ULL;
  if (static_cast<size_t>(sess->secret_len) != hlen) return 0;

  SSL_TRANSCRIPT tmp;
  bssl_transcript_init(&tmp, nullptr, 0ULL);
  if (prior_tr != nullptr && prior_tr->md != nullptr) {
    if (prior_tr->error != 0u ||
        static_cast<size_t>(prior_tr->md->md_size) != hlen) {
      return 0;
    }
    tmp.md = prior_tr->md;
    tmp.active_hash_type = prior_tr->active_hash_type;
    tmp.error = 0u;
    bssl_memcpy_u8(&tmp.hash.raw[0], &prior_tr->hash.raw[0], 208ULL);
  } else {
    if (!bssl_transcript_init_hash(&tmp, sess->cipher_id)) {
      bssl_memzero_u8(&tmp.hash.raw[0], 208ULL);
      return 0;
    }
  }
  u8 thash[48];
  size_t thlen = 0ULL;
  i32 ok = bssl_transcript_update(&tmp, ch_msg, ch_trunc_len);
  if (ok == 1) {
    ok = bssl_transcript_get_hash(&tmp, &thash[0], &thlen);
  }
  bssl_memzero_u8(&tmp.hash.raw[0], 208ULL);
  if (ok == 1 && thlen == hlen) {
    ok = bssl_tls13_compute_psk_binder_from_hash(
      sess->cipher_id, &sess->secret[0], hlen, &thash[0], out_binder, out_len);
  } else {
    ok = 0;
  }
  bssl_memzero_u8(&thash[0], 48ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_verify_psk_binder (L2166-L2223)
extern \"C\" i32 bssl_tls13_verify_psk_binder(
    const SSL_TRANSCRIPT *prior_tr, const BSSL_SSL_SESSION *sess,
    const u8 *ch_msg, size_t ch_trunc_len, const u8 *binder, size_t binder_len) {
  if (sess == nullptr || ch_msg == nullptr || binder == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u8 expected[48];
  size_t exp_len = 0ULL;
  i32 ok = bssl_tls13_compute_psk_binder(
    prior_tr, sess, ch_msg, ch_trunc_len, &expected[0], &exp_len);
  if (ok != 1) {
    bssl_memzero_u8(&expected[0], 48ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  u64 match = 0ULL;
  if (binder_len == exp_len) {
    match = bssl_ct_memeq(binder, &expected[0], exp_len);
  }
  bssl_memzero_u8(&expected[0], 48ULL);
  if (match != 1ULL) {
    return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  }
  return 1;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_psk_wire "
#include \"bssl_tls13.hpp\"
#include \"bssl_psk_mtls.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_session_init(BSSL_SSL_SESSION *sess);
i32 bssl_tls13_compute_psk_binder(
    const SSL_TRANSCRIPT *prior_tr, const BSSL_SSL_SESSION *sess,
    const u8 *ch_msg, size_t ch_trunc_len, u8 *out_binder, size_t *out_len);
i32 bssl_tls13_derive_session_psk(
    u16 cipher_id, const u8 *res_master, const u8 *nonce, size_t nonce_len,
    u8 *out_psk, size_t *out_len);
i32 pm_has_prior_ext(const u8 *exts, size_t cur_off, u16 ext_type);
u16 pm_read_u16(const u8 *p);
u32 pm_read_u24(const u8 *p);
u32 pm_read_u32(const u8 *p);
i32 pm_valid_cipher(u16 cipher_id);
void pm_write_u16(u8 *p, u16 v);
void pm_write_u24(u8 *p, size_t v);
void pm_write_u32(u8 *p, u32 v);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :add_new_session_tickets (L159-L265)
extern \"C\" i32 bssl_tls13_build_new_session_ticket(
    const BSSL_SSL_SESSION *sess, u32 max_early_data,
    u8 *out_msg, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (sess == nullptr || out_msg == nullptr || out_len == nullptr) return 0;
  size_t nlen = static_cast<size_t>(sess->nonce_len);
  size_t tlen = static_cast<size_t>(sess->ticket_len);
  if (nlen > BSSL_SESSION_MAX_NONCE || tlen == 0ULL || tlen > BSSL_SESSION_MAX_TICKET) {
    return 0;
  }
  size_t exts_len = (max_early_data != 0u) ? 8ULL : 0ULL;
  size_t body_len = 8ULL + 1ULL + nlen + 2ULL + tlen + 2ULL + exts_len;
  size_t total = 4ULL + body_len;
  if (total > out_cap) return 0;
  out_msg[0] = 4u;
  pm_write_u24(out_msg + 1ULL, body_len);
  pm_write_u32(out_msg + 4ULL, sess->ticket_lifetime);
  pm_write_u32(out_msg + 8ULL, sess->ticket_age_add);
  size_t p = 12ULL;
  out_msg[p] = static_cast<u8>(nlen);
  p = p + 1ULL;
  if (nlen > 0ULL) {
    bssl_memcpy_u8(out_msg + p, &sess->nonce[0], nlen);
    p = p + nlen;
  }
  pm_write_u16(out_msg + p, static_cast<u16>(tlen));
  p = p + 2ULL;
  bssl_memcpy_u8(out_msg + p, &sess->ticket[0], tlen);
  p = p + tlen;
  pm_write_u16(out_msg + p, static_cast<u16>(exts_len));
  p = p + 2ULL;
  if (max_early_data != 0u) {
    pm_write_u16(out_msg + p, BSSL_EXT_EARLY_DATA);
    pm_write_u16(out_msg + p + 2ULL, 4u);
    pm_write_u32(out_msg + p + 4ULL, max_early_data);
  }
  *out_len = total;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_create_session_with_ticket (L1278-L1314)
extern \"C\" i32 pm_validate_nst_exts(const u8 *exts, size_t exts_len) {
  size_t pos = 0ULL;
  while (pos < exts_len) {
    if (pos + 4ULL > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = pm_read_u16(exts + pos);
    size_t el = static_cast<size_t>(pm_read_u16(exts + pos + 2ULL));
    if (pos + 4ULL + el > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (pm_has_prior_ext(exts, pos, et) != 0) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    const u8 *ed = exts + pos + 4ULL;
    if (et == BSSL_EXT_EARLY_DATA) {
      if (el != 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    } else if (et == BSSL_EXT_TLS_FLAGS) {
      if (el < 2ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t flen = static_cast<size_t>(ed[0]);
      if (flen == 0ULL || 1ULL + flen != el) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      if (ed[flen] == 0u) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    pos = pos + 4ULL + el;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :tls13_process_new_session_ticket (L1218-L1324)
extern \"C\" i32 bssl_tls13_parse_new_session_ticket(
    const u8 *msg, size_t msg_len, u16 cipher_id,
    const u8 *res_master, BSSL_SSL_SESSION *out_sess) {
  if (msg == nullptr || res_master == nullptr || out_sess == nullptr ||
      !pm_valid_cipher(cipher_id)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (msg_len < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (msg[0] != 4u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  size_t body_len = static_cast<size_t>(pm_read_u24(msg + 1ULL));
  if (4ULL + body_len != msg_len || body_len < 13ULL) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  u32 lifetime = pm_read_u32(msg + 4ULL);
  u32 age_add = pm_read_u32(msg + 8ULL);
  size_t pos = 12ULL;
  size_t nlen = static_cast<size_t>(msg[pos]);
  pos = pos + 1ULL;
  if (pos + nlen + 2ULL > msg_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  const u8 *nonce_ptr = msg + pos;
  pos = pos + nlen;
  size_t tlen = static_cast<size_t>(pm_read_u16(msg + pos));
  pos = pos + 2ULL;
  if (tlen == 0ULL || pos + tlen + 2ULL > msg_len) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  const u8 *ticket_ptr = msg + pos;
  pos = pos + tlen;
  size_t elen = static_cast<size_t>(pm_read_u16(msg + pos));
  pos = pos + 2ULL;
  if (pos + elen != msg_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  i32 erc = pm_validate_nst_exts(msg + pos, elen);
  if (erc != 1) return erc;
  if (nlen > BSSL_SESSION_MAX_NONCE || tlen > BSSL_SESSION_MAX_TICKET) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  bssl_session_init(out_sess);
  size_t psk_len = 0ULL;
  if (!bssl_tls13_derive_session_psk(
        cipher_id, res_master, nonce_ptr, nlen, &out_sess->secret[0], &psk_len)) {
    bssl_session_init(out_sess);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  out_sess->cipher_id = cipher_id;
  out_sess->ticket_lifetime = lifetime;
  out_sess->ticket_age_add = age_add;
  out_sess->nonce_len = static_cast<u8>(nlen);
  if (nlen > 0ULL) bssl_memcpy_u8(&out_sess->nonce[0], nonce_ptr, nlen);
  out_sess->ticket_len = static_cast<u16>(tlen);
  bssl_memcpy_u8(&out_sess->ticket[0], ticket_ptr, tlen);
  out_sess->secret_len = static_cast<u8>(psk_len);
  out_sess->resumable = 1u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ext_psk_key_exchange_modes_add_clienthello (L2246-L2267)
extern \"C\" i32 bssl_tls13_add_psk_modes_ext(u8 *out, size_t *pos, size_t cap) {
  if (out == nullptr || pos == nullptr || *pos > cap || cap - *pos < 6ULL) return 0;
  size_t p = *pos;
  pm_write_u16(out + p, BSSL_EXT_PSK_KEY_EXCHANGE_MODES);
  pm_write_u16(out + p + 2ULL, 2u);
  out[p + 4ULL] = 1u;
  out[p + 5ULL] = BSSL_PSK_DHE_KE;
  *pos = p + 6ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_ext_pre_shared_key_add_serverhello (L2225-L2239)
extern \"C\" i32 bssl_tls13_add_sh_psk_ext(u16 selected_id, u8 *out, size_t *pos, size_t cap) {
  if (out == nullptr || pos == nullptr || *pos > cap || cap - *pos < 6ULL) return 0;
  size_t p = *pos;
  pm_write_u16(out + p, BSSL_EXT_PRE_SHARED_KEY);
  pm_write_u16(out + p + 2ULL, 2u);
  pm_write_u16(out + p + 4ULL, selected_id);
  *pos = p + 6ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_ext_pre_shared_key_parse_serverhello (L2088-L2105)
extern \"C\" i32 bssl_tls13_parse_sh_psk_ext(
    const u8 *ext_data, size_t ext_len, u16 num_offered, u16 *out_selected) {
  if (out_selected == nullptr) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  if (num_offered == 0u) return -static_cast<i32>(BSSL_AD_UNSUPPORTED_EXTENSION);
  if (ext_data == nullptr || ext_len != 2ULL) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  u16 sel = pm_read_u16(ext_data);
  if (sel >= num_offered) return -static_cast<i32>(BSSL_AD_UNKNOWN_PSK_IDENTITY);
  *out_selected = sel;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ssl_ext_pre_shared_key_parse_clienthello (L2123-L2164)
extern \"C\" i32 pm_parse_ch_psk_body(
    const u8 *body, size_t body_len, size_t data_off, BSSL_PSK_CH_INFO *info) {
  if (body == nullptr || info == nullptr || body_len < 4ULL) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  size_t ids_len = static_cast<size_t>(pm_read_u16(body));
  if (ids_len == 0ULL || 2ULL + ids_len + 2ULL > body_len) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  size_t b_off = 2ULL + ids_len;
  size_t binders_len = static_cast<size_t>(pm_read_u16(body + b_off));
  if (binders_len == 0ULL || b_off + 2ULL + binders_len != body_len) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  size_t ip = 2ULL;
  size_t iend = 2ULL + ids_len;
  size_t n_ids = 0ULL;
  while (ip < iend) {
    if (ip + 2ULL > iend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    size_t il = static_cast<size_t>(pm_read_u16(body + ip));
    ip = ip + 2ULL;
    if (il == 0ULL || ip + il + 4ULL > iend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (n_ids == 0ULL) {
      info->id0_off = data_off + ip;
      info->id0_len = il;
      info->obf_ticket_age = pm_read_u32(body + ip + il);
    }
    ip = ip + il + 4ULL;
    n_ids = n_ids + 1ULL;
  }
  size_t bp = b_off + 2ULL;
  size_t bend = body_len;
  size_t n_binders = 0ULL;
  while (bp < bend) {
    size_t bl = static_cast<size_t>(body[bp]);
    bp = bp + 1ULL;
    if (bl < 32ULL || bp + bl > bend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (n_binders == 0ULL) {
      info->binder0_off = data_off + bp;
      info->binder0_len = bl;
    }
    bp = bp + bl;
    n_binders = n_binders + 1ULL;
  }
  if (n_ids != n_binders || n_ids > 65535ULL) {
    return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  }
  info->binders_total_len = 2ULL + binders_len;
  info->num_psks = static_cast<u16>(n_ids);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ext_psk_key_exchange_modes_parse_clienthello (L2269-L2289)
extern \"C\" i32 bssl_tls13_parse_ch_psk_exts(
    const u8 *exts, size_t exts_len, BSSL_PSK_CH_INFO *out_info) {
  if (out_info == nullptr || (exts_len > 0ULL && exts == nullptr)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  out_info->psk_ext_off = 0ULL;
  out_info->psk_ext_len = 0ULL;
  out_info->id0_off = 0ULL;
  out_info->id0_len = 0ULL;
  out_info->binder0_off = 0ULL;
  out_info->binder0_len = 0ULL;
  out_info->binders_total_len = 0ULL;
  out_info->obf_ticket_age = 0u;
  out_info->num_psks = 0u;
  out_info->flags = 0u;
  out_info->_pad0 = 0u;

  size_t pos = 0ULL;
  while (pos < exts_len) {
    if (pos + 4ULL > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = pm_read_u16(exts + pos);
    size_t el = static_cast<size_t>(pm_read_u16(exts + pos + 2ULL));
    if (pos + 4ULL + el > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (pm_has_prior_ext(exts, pos, et) != 0) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    size_t data_off = pos + 4ULL;
    size_t next_pos = data_off + el;
    if (et == BSSL_EXT_PSK_KEY_EXCHANGE_MODES) {
      if (el < 2ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t mlen = static_cast<size_t>(exts[data_off]);
      if (mlen == 0ULL || 1ULL + mlen != el) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      out_info->flags = out_info->flags | BSSL_PSK_FLAG_HAS_MODES;
      for (size_t k = 0ULL; k < mlen; k = k + 1ULL) {
        if (exts[data_off + 1ULL + k] == BSSL_PSK_DHE_KE) {
          out_info->flags = out_info->flags | BSSL_PSK_FLAG_ACCEPT_DHE;
        }
      }
    } else if (et == BSSL_EXT_PRE_SHARED_KEY) {
      if (next_pos != exts_len) {
        return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      }
      out_info->psk_ext_off = pos;
      out_info->psk_ext_len = 4ULL + el;
      out_info->flags = out_info->flags | BSSL_PSK_FLAG_HAS_PSK;
      i32 prc = pm_parse_ch_psk_body(exts + data_off, el, data_off, out_info);
      if (prc != 1) return prc;
    }
    pos = next_pos;
  }
  if ((out_info->flags & BSSL_PSK_FLAG_HAS_PSK) != 0u &&
      (out_info->flags & BSSL_PSK_FLAG_HAS_MODES) == 0u) {
    return -static_cast<i32>(BSSL_AD_MISSING_EXTENSION);
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :ext_pre_shared_key_add_clienthello (L1991-L2086)
extern \"C\" i32 bssl_tls13_build_ch_psk_ext(
    const SSL_TRANSCRIPT *prior_tr, const BSSL_SSL_SESSION *sess, u32 ticket_age_ms,
    u8 *ch_buf, size_t *ch_len, size_t ch_cap) {
  if (sess == nullptr || ch_buf == nullptr || ch_len == nullptr) return 0;
  if (sess->resumable == 0u || !pm_valid_cipher(sess->cipher_id)) return 0;
  size_t tlen = static_cast<size_t>(sess->ticket_len);
  size_t hlen = (sess->cipher_id == 0x1302u) ? 48ULL : 32ULL;
  if (tlen == 0ULL || tlen > BSSL_SESSION_MAX_TICKET ||
      static_cast<size_t>(sess->secret_len) != hlen) {
    return 0;
  }
  size_t cur_len = *ch_len;
  if (cur_len < 46ULL || ch_buf[0] != 1u) return 0;
  size_t old_body_len = static_cast<size_t>(pm_read_u24(ch_buf + 1ULL));
  if (4ULL + old_body_len != cur_len) return 0;
  size_t sid_len = static_cast<size_t>(ch_buf[38]);
  size_t p = 39ULL + sid_len;
  if (sid_len > 32ULL || p + 2ULL > cur_len) return 0;
  size_t cs_len = static_cast<size_t>(pm_read_u16(ch_buf + p));
  p = p + 2ULL + cs_len;
  if (p + 1ULL > cur_len) return 0;
  size_t comp_len = static_cast<size_t>(ch_buf[p]);
  p = p + 1ULL + comp_len;
  if (p + 2ULL > cur_len) return 0;
  size_t exts_len_off = p;
  size_t old_exts_len = static_cast<size_t>(pm_read_u16(ch_buf + exts_len_off));
  if (exts_len_off + 2ULL + old_exts_len != cur_len) return 0;

  size_t id_entry_len = 2ULL + tlen + 4ULL;
  size_t binders_list_len = 1ULL + hlen;
  size_t psk_body_len = 2ULL + id_entry_len + 2ULL + binders_list_len;
  size_t psk_ext_total = 4ULL + psk_body_len;
  if (old_exts_len + psk_ext_total > 65535ULL || cur_len + psk_ext_total > ch_cap) {
    return 0;
  }
  pm_write_u24(ch_buf + 1ULL, old_body_len + psk_ext_total);
  pm_write_u16(ch_buf + exts_len_off, static_cast<u16>(old_exts_len + psk_ext_total));

  size_t w = cur_len;
  pm_write_u16(ch_buf + w, BSSL_EXT_PRE_SHARED_KEY);
  pm_write_u16(ch_buf + w + 2ULL, static_cast<u16>(psk_body_len));
  pm_write_u16(ch_buf + w + 4ULL, static_cast<u16>(id_entry_len));
  pm_write_u16(ch_buf + w + 6ULL, static_cast<u16>(tlen));
  bssl_memcpy_u8(ch_buf + w + 8ULL, &sess->ticket[0], tlen);
  u32 obf_age = ticket_age_ms + sess->ticket_age_add;
  pm_write_u32(ch_buf + w + 8ULL + tlen, obf_age);
  size_t ch_trunc_len = w + 8ULL + tlen + 4ULL;

  u8 binder[48];
  size_t blen = 0ULL;
  i32 ok = bssl_tls13_compute_psk_binder(
    prior_tr, sess, ch_buf, ch_trunc_len, &binder[0], &blen);
  if (ok != 1 || blen != hlen) {
    pm_write_u24(ch_buf + 1ULL, old_body_len);
    pm_write_u16(ch_buf + exts_len_off, static_cast<u16>(old_exts_len));
    bssl_memzero_u8(&binder[0], 48ULL);
    return 0;
  }
  pm_write_u16(ch_buf + ch_trunc_len, static_cast<u16>(binders_list_len));
  ch_buf[ch_trunc_len + 2ULL] = static_cast<u8>(hlen);
  bssl_memcpy_u8(ch_buf + ch_trunc_len + 3ULL, &binder[0], hlen);
  bssl_memzero_u8(&binder[0], 48ULL);
  *ch_len = ch_trunc_len + 3ULL + hlen;
  return 1;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_mtls_hs "
#include \"bssl_tls13.hpp\"
#include \"bssl_psk_mtls.hpp\"

extern \"C\" {
i32 bssl_ed25519_sign(const u8 *priv_seed32, const u8 *msg,
                      size_t msg_len, u8 *out_sig64);
i32 bssl_ed25519_verify(const u8 *pub32, const u8 *msg,
                        size_t msg_len, const u8 *sig64);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_tls13_cert_verify_sig_input(const SSL_HANDSHAKE *hs, i32 is_server,
                                     u8 *out146, size_t *out_len);
i32 bssl_transcript_update(SSL_TRANSCRIPT *tr, const u8 *data, size_t len);
i32 pm_has_prior_ext(const u8 *exts, size_t cur_off, u16 ext_type);
u16 pm_read_u16(const u8 *p);
u32 pm_read_u24(const u8 *p);
void pm_write_u16(u8 *p, u16 v);
void pm_write_u24(u8 *p, size_t v);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_hello (L1094-L1125)
extern \"C\" i32 bssl_tls13_build_cert_request(
    const u16 *sig_algs, size_t num_sig_algs,
    u8 *out_msg, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (sig_algs == nullptr || out_msg == nullptr || out_len == nullptr ||
      num_sig_algs == 0ULL || num_sig_algs > 32ULL) {
    return 0;
  }
  size_t sig_bytes = num_sig_algs << 1;
  size_t sig_ext_len = 2ULL + sig_bytes;
  size_t exts_len = 4ULL + sig_ext_len;
  size_t body_len = 1ULL + 2ULL + exts_len;
  size_t total = 4ULL + body_len;
  if (total > out_cap) return 0;
  out_msg[0] = 13u;
  pm_write_u24(out_msg + 1ULL, body_len);
  out_msg[4] = 0u;
  pm_write_u16(out_msg + 5ULL, static_cast<u16>(exts_len));
  pm_write_u16(out_msg + 7ULL, 0x000du);
  pm_write_u16(out_msg + 9ULL, static_cast<u16>(sig_ext_len));
  pm_write_u16(out_msg + 11ULL, static_cast<u16>(sig_bytes));
  for (size_t i = 0ULL; i < num_sig_algs; i = i + 1ULL) {
    pm_write_u16(out_msg + 13ULL + (i << 1), sig_algs[i]);
  }
  *out_len = total;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_client.cc
//   :do_read_certificate_request (L767-L814)
extern \"C\" i32 bssl_tls13_parse_cert_request(
    const u8 *msg, size_t msg_len, u16 *out_sig_algs,
    size_t max_sig_algs, size_t *out_num_algs) {
  if (out_num_algs != nullptr) *out_num_algs = 0ULL;
  if (msg == nullptr || out_num_algs == nullptr ||
      (max_sig_algs > 0ULL && out_sig_algs == nullptr)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (msg_len < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (msg[0] != 13u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  size_t blen = static_cast<size_t>(pm_read_u24(msg + 1ULL));
  if (4ULL + blen != msg_len || blen < 3ULL || msg[4] != 0u) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  size_t exts_len = static_cast<size_t>(pm_read_u16(msg + 5ULL));
  if (3ULL + exts_len != blen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  const u8 *exts = msg + 7ULL;
  size_t pos = 0ULL;
  u8 sigalgs_seen = 0u;
  size_t copied = 0ULL;
  while (pos < exts_len) {
    if (pos + 4ULL > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 et = pm_read_u16(exts + pos);
    size_t el = static_cast<size_t>(pm_read_u16(exts + pos + 2ULL));
    if (pos + 4ULL + el > exts_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    if (pm_has_prior_ext(exts, pos, et) != 0) {
      return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
    }
    const u8 *ed = exts + pos + 4ULL;
    if (et == 0x000du) {
      if (el < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t sl = static_cast<size_t>(pm_read_u16(ed));
      if (2ULL + sl != el || sl < 2ULL || (sl & 1ULL) != 0ULL) {
        return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      }
      sigalgs_seen = 1u;
      for (size_t i = 0ULL; i < sl; i = i + 2ULL) {
        if (copied < max_sig_algs) {
          out_sig_algs[copied] = pm_read_u16(ed + 2ULL + i);
          copied = copied + 1ULL;
        }
      }
    } else if (et == 0x002fu) {
      if (el < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t cal = static_cast<size_t>(pm_read_u16(ed));
      if (2ULL + cal != el || cal == 0ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
      size_t cp = 2ULL;
      size_t cend = 2ULL + cal;
      while (cp < cend) {
        if (cp + 2ULL > cend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        size_t dnl = static_cast<size_t>(pm_read_u16(ed + cp));
        cp = cp + 2ULL;
        if (dnl == 0ULL || cp + dnl > cend) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
        cp = cp + dnl;
      }
    }
    pos = pos + 4ULL + el;
  }
  if (sigalgs_seen == 0u) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  *out_num_algs = copied;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_add_certificate (L439-L551)
extern \"C\" i32 bssl_tls13_build_client_cert(
    const BSSL_CLIENT_CRED *cred, u8 *out_msg, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (out_msg == nullptr || out_len == nullptr) return 0;
  if (cred == nullptr || cred->cert_der == nullptr || cred->cert_der_len == 0ULL) {
    if (out_cap < 8ULL) return 0;
    out_msg[0] = 11u; out_msg[1] = 0u; out_msg[2] = 0u; out_msg[3] = 4u;
    out_msg[4] = 0u; out_msg[5] = 0u; out_msg[6] = 0u; out_msg[7] = 0u;
    *out_len = 8ULL;
    return 1;
  }
  size_t cder_len = cred->cert_der_len;
  if (cder_len > 16777200ULL) return 0;
  size_t entries_len = 3ULL + cder_len + 2ULL;
  size_t body_len = 1ULL + 3ULL + entries_len;
  size_t total = 4ULL + body_len;
  if (total > out_cap) return 0;
  out_msg[0] = 11u;
  pm_write_u24(out_msg + 1ULL, body_len);
  out_msg[4] = 0u;
  pm_write_u24(out_msg + 5ULL, entries_len);
  pm_write_u24(out_msg + 8ULL, cder_len);
  bssl_memcpy_u8(out_msg + 11ULL, cred->cert_der, cder_len);
  out_msg[11ULL + cder_len] = 0u;
  out_msg[12ULL + cder_len] = 0u;
  *out_len = total;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc
//   :tls13_add_certificate_verify (L614-L656)
extern \"C\" i32 bssl_tls13_build_client_cert_verify(
    const SSL_HANDSHAKE *hs, const BSSL_CLIENT_CRED *cred, u16 sig_alg,
    u8 *out_msg, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (hs == nullptr || cred == nullptr || out_msg == nullptr || out_len == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (sig_alg != BSSL_SIGN_ED25519) {
    return -static_cast<i32>(BSSL_AD_HANDSHAKE_FAILURE);
  }
  if (out_cap < 72ULL) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  u8 sig_in[146];
  size_t sig_in_len = 0ULL;
  if (!bssl_tls13_cert_verify_sig_input(hs, 0, &sig_in[0], &sig_in_len)) {
    bssl_memzero_u8(&sig_in[0], 146ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i32 ok = bssl_ed25519_sign(&cred->priv_seed[0], &sig_in[0], sig_in_len, out_msg + 8ULL);
  bssl_memzero_u8(&sig_in[0], 146ULL);
  if (ok != 1) {
    bssl_memzero_u8(out_msg + 8ULL, 64ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  out_msg[0] = 15u; out_msg[1] = 0u; out_msg[2] = 0u; out_msg[3] = 68u;
  pm_write_u16(out_msg + 4ULL, sig_alg);
  pm_write_u16(out_msg + 6ULL, 64u);
  *out_len = 72ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_read_client_certificate (L1356-L1388)
extern \"C\" i32 bssl_tls13_srv_read_client_cert(
    SSL_HANDSHAKE *hs, const u8 *msg, size_t msg_len,
    u8 require_client_cert, u8 *out_has_cert) {
  if (out_has_cert != nullptr) *out_has_cert = 0u;
  if (hs == nullptr || msg == nullptr || out_has_cert == nullptr ||
      hs->x509_method == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (msg_len < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (msg[0] != 11u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  size_t blen = static_cast<size_t>(pm_read_u24(msg + 1ULL));
  if (4ULL + blen != msg_len || blen < 4ULL) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  if (msg[4] != 0u) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t entries_len = static_cast<size_t>(pm_read_u24(msg + 5ULL));
  if (4ULL + entries_len != blen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (entries_len == 0ULL) {
    if (require_client_cert != 0u) {
      return -static_cast<i32>(BSSL_AD_CERTIFICATE_REQUIRED);
    }
    hs->cert_verified = 0u;
    if (!bssl_transcript_update(&hs->transcript, msg, msg_len)) {
      return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    }
    *out_has_cert = 0u;
    return 1;
  }
  hs->last_alert = BSSL_AD_DECODE_ERROR;
  if (!hs->x509_method->verify_peer_cert(hs, msg + 4ULL, blen)) {
    u32 ad = (hs->last_alert != 0u) ? hs->last_alert : BSSL_AD_DECODE_ERROR;
    return -static_cast<i32>(ad);
  }
  if (!bssl_transcript_update(&hs->transcript, msg, msg_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  *out_has_cert = 1u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_read_client_certificate_verify (L1390-L1422)
extern \"C\" i32 bssl_tls13_srv_read_client_cert_verify(
    SSL_HANDSHAKE *hs, const u8 *msg, size_t msg_len) {
  if (hs == nullptr || msg == nullptr) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (hs->cert_verified == 0u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  if (msg_len < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (msg[0] != 15u) return -static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
  size_t blen = static_cast<size_t>(pm_read_u24(msg + 1ULL));
  if (4ULL + blen != msg_len || blen < 4ULL) {
    return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  }
  u16 sig_alg = pm_read_u16(msg + 4ULL);
  size_t sig_len = static_cast<size_t>(pm_read_u16(msg + 6ULL));
  if (4ULL + sig_len != blen) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  if (sig_alg != BSSL_SIGN_ED25519) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
  if (sig_len != 64ULL) return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);

  u8 sig_in[146];
  size_t sig_in_len = 0ULL;
  if (!bssl_tls13_cert_verify_sig_input(hs, 0, &sig_in[0], &sig_in_len)) {
    bssl_memzero_u8(&sig_in[0], 146ULL);
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  i32 sig_ok = bssl_ed25519_verify(&hs->peer_pubkey[0], &sig_in[0], sig_in_len, msg + 8ULL);
  bssl_memzero_u8(&sig_in[0], 146ULL);
  if (sig_ok != 1) return -static_cast<i32>(BSSL_AD_DECRYPT_ERROR);
  hs->negotiated_sig_alg = sig_alg;
  if (!bssl_transcript_update(&hs->transcript, msg, msg_len)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  return 1;
}
"

/-- Combined list of all `30` M7-C2 PSK / `NewSessionTicket` / mTLS C++0 functions. -/
@[expose] public def bssl_psk_mtls_all_fns : List Fn :=
  bssl_psk_prim_fns ++ bssl_psk_wire_fns ++ bssl_mtls_hs_fns

/-- Combined `.rodata` definitions across all `3` M7-C2 chunks. -/
@[expose] public def bssl_psk_mtls_all_rodata : List RodataDef :=
  bssl_psk_prim_rodata ++ bssl_psk_wire_rodata ++ bssl_mtls_hs_rodata

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
