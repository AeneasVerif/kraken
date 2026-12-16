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
# Upstream BoringSSL TLS 1.3 Key Schedule (`BoringSsl.Src.Ssl.Tls13Enc`)

Mirrors upstream `ssl/tls13_enc.cc` (`16` C++0 functions across 3 chunks:
`bssl_hkdf_label`, `bssl_hs_prim`, and `bssl_hs_enc` including `bssl_tls13_fail_closed`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_hkdf_label "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 hmac_sha256(u8 *out32, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work576);
u64 hmac_sha384(u8 *out48, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work1152);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :CRYPTO_tls13_hkdf_expand_label (L100-L138)
extern \"C\" i32 bssl_tls13_hkdf_expand_label(
    u8 *out, size_t out_len, const EVP_MD *md,
    const CRYPTO_IVEC *secret, const CRYPTO_IVEC *label, const CRYPTO_IVEC *hash) {
  if (md == nullptr || secret == nullptr || label == nullptr || hash == nullptr) return 0;
  if (out == nullptr && out_len > 0ULL) return 0;
  size_t hlen = 0ULL;
  if (md->md_size == 32u) hlen = 32ULL;
  else if (md->md_size == 48u) hlen = 48ULL;
  else return 0;
  if (out_len > 255ULL * hlen || label->len > 249ULL || hash->len > 255ULL) return 0;
  if ((label->len > 0ULL && label->in == nullptr) ||
      (hash->len > 0ULL && hash->in == nullptr) ||
      (secret->len > 0ULL && secret->in == nullptr)) {
    return 0;
  }
  if (out_len == 0ULL) return 1;

  u8 mac_in[576];
  size_t base_off = 48ULL;
  size_t pos = base_off;
  mac_in[pos] = static_cast<u8>((out_len >> 8) & 0xffULL);
  mac_in[pos + 1ULL] = static_cast<u8>(out_len & 0xffULL);
  mac_in[pos + 2ULL] = static_cast<u8>(6ULL + label->len);
  mac_in[pos + 3ULL] = 0x74u;
  mac_in[pos + 4ULL] = 0x6cu;
  mac_in[pos + 5ULL] = 0x73u;
  mac_in[pos + 6ULL] = 0x31u;
  mac_in[pos + 7ULL] = 0x33u;
  mac_in[pos + 8ULL] = 0x20u;
  pos = pos + 9ULL;
  if (label->len > 0ULL) {
    bssl_memcpy_u8(&mac_in[pos], label->in, label->len);
    pos = pos + label->len;
  }
  mac_in[pos] = static_cast<u8>(hash->len & 0xffULL);
  pos = pos + 1ULL;
  if (hash->len > 0ULL) {
    bssl_memcpy_u8(&mac_in[pos], hash->in, hash->len);
    pos = pos + hash->len;
  }
  size_t info_len = pos - base_off;

  u8 key_buf[128];
  const u8 *sec_ptr = secret->in;
  if (secret->len == 0ULL) {
    sec_ptr = &key_buf[0];
  } else if (secret->len <= 128ULL) {
    bssl_memcpy_u8(&key_buf[0], secret->in, secret->len);
    sec_ptr = &key_buf[0];
  }

  u8 tbuf[48];
  u8 ws[1152];
  size_t done = 0ULL;
  u32 ctr = 1u;
  i32 ok = 1;
  while (done < out_len) {
    const u8 *msg_ptr = &mac_in[base_off];
    size_t msg_len = info_len + 1ULL;
    if (ctr > 1u) {
      size_t prev_off = base_off - hlen;
      bssl_memcpy_u8(&mac_in[prev_off], &tbuf[0], hlen);
      msg_ptr = &mac_in[prev_off];
      msg_len = hlen + info_len + 1ULL;
    }
    mac_in[base_off + info_len] = static_cast<u8>(ctr & 0xffu);
    u64 rc = 0ULL;
    if (hlen == 32ULL) {
      rc = hmac_sha256(&tbuf[0], sec_ptr, secret->len, msg_ptr, msg_len, &ws[0]);
    } else {
      rc = hmac_sha384(&tbuf[0], sec_ptr, secret->len, msg_ptr, msg_len, &ws[0]);
    }
    if (rc != 1ULL) {
      ok = 0;
      break;
    }
    size_t rem = out_len - done;
    size_t take = (rem < hlen) ? rem : hlen;
    bssl_memcpy_u8(out + done, &tbuf[0], take);
    done = done + take;
    ctr = ctr + 1u;
  }
  bssl_memzero_u8(&key_buf[0], 128ULL);
  bssl_memzero_u8(&tbuf[0], 48ULL);
  bssl_memzero_u8(&ws[0], 1152ULL);
  bssl_memzero_u8(&mac_in[0], 576ULL);
  if (ok == 0) bssl_memzero_u8(out, out_len);
  return ok;
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_hs_prim "
#include \"bssl_tls13.hpp\"

extern \"C\" {
const EVP_MD *bssl_evp_sha256();
const EVP_MD *bssl_evp_sha384();
u64 bssl_hkdf_extract_sha384(u8 *out_ws, u64 *out_len, const u8 *secret, u64 slen,
                             const u8 *salt, u64 salt_len);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_tls13_hkdf_expand_label(
    u8 *out, size_t out_len, const EVP_MD *md,
    const CRYPTO_IVEC *secret, const CRYPTO_IVEC *label, const CRYPTO_IVEC *hash);
u64 hkdf_extract_sha256_bssl_outlen(u8 *out_ws, u64 *out_len, const u8 *secret, u64 slen,
                                    const u8 *salt, u64 salt_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:init_key_schedule (L41-L64)
static i32 ks_valid_cipher(u16 cipher_id) {
  return (cipher_id == 0x1301u || cipher_id == 0x1302u || cipher_id == 0x1303u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:init_key_schedule (L41-L64)
extern \"C\" i32 bssl_hs_hkdf_extract(u16 cipher_id, u8 *out,
                                      const u8 *secret, size_t secret_len,
                                      const u8 *salt, size_t salt_len) {
  if (!ks_valid_cipher(cipher_id)) return 0;
  u8 ws[1200];
  u64 out_len = 0ULL;
  u64 rc = 0ULL;
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  if (hlen == 48ULL) {
    rc = bssl_hkdf_extract_sha384(&ws[0], &out_len, secret, secret_len, salt, salt_len);
  } else {
    rc = hkdf_extract_sha256_bssl_outlen(&ws[0], &out_len, secret, secret_len, salt, salt_len);
  }
  if (rc == 1ULL) {
    bssl_memcpy_u8(out, &ws[0], hlen);
  }
  bssl_memzero_u8(&ws[0], 1200ULL);
  return static_cast<i32>(rc);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:derive_secret (L100-L138)
extern \"C\" i32 bssl_hs_derive_secret(u16 cipher_id, u8 *out,
                                       const u8 *secret, const u8 *label, size_t label_len,
                                       const u8 *hash) {
  if (!ks_valid_cipher(cipher_id)) return 0;
  const EVP_MD *md = (cipher_id == 0x1302u) ? bssl_evp_sha384() : bssl_evp_sha256();
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  CRYPTO_IVEC sec_v;
  sec_v.in = secret;
  sec_v.len = hlen;
  CRYPTO_IVEC lbl_v;
  lbl_v.in = label;
  lbl_v.len = label_len;
  CRYPTO_IVEC hsh_v;
  hsh_v.in = hash;
  hsh_v.len = hlen;
  return bssl_tls13_hkdf_expand_label(out, hlen, md, &sec_v, &lbl_v, &hsh_v);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:derive_secret_with_hash (L100-L138)
extern \"C\" i32 bssl_hs_expand_empty(u16 cipher_id, u8 *out, size_t out_len,
                                      const u8 *secret, const u8 *label, size_t label_len) {
  if (!ks_valid_cipher(cipher_id)) return 0;
  const EVP_MD *md = (cipher_id == 0x1302u) ? bssl_evp_sha384() : bssl_evp_sha256();
  size_t hlen = (cipher_id == 0x1302u) ? 48ULL : 32ULL;
  CRYPTO_IVEC sec_v;
  sec_v.in = secret;
  sec_v.len = hlen;
  CRYPTO_IVEC lbl_v;
  lbl_v.in = label;
  lbl_v.len = label_len;
  CRYPTO_IVEC hsh_v;
  hsh_v.in = secret;
  hsh_v.len = 0ULL;
  return bssl_tls13_hkdf_expand_label(out, out_len, md, &sec_v, &lbl_v, &hsh_v);
}
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_hs_enc "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_aead_ctx_cleanup(SSL_AEAD_CTX *actx);
i32 bssl_aead_ctx_init(SSL_AEAD_CTX *actx, u16 cipher_id,
                                    const u8 *key, size_t key_len,
                                    const u8 *iv, size_t iv_len);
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
i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *tr, u8 *out, size_t *out_len);
u64 hmac_sha256(u8 *out32, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work576);
u64 hmac_sha384(u8 *out48, const u8 *key, u64 key_len,
                const u8 *data, u64 data_len, u8 *work1152);
}

static const u8 k_bssl_empty_sha256[32] = {
  0xe3u, 0xb0u, 0xc4u, 0x42u, 0x98u, 0xfcu, 0x1cu, 0x14u,
  0x9au, 0xfbu, 0xf4u, 0xc8u, 0x99u, 0x6fu, 0xb9u, 0x24u,
  0x27u, 0xaeu, 0x41u, 0xe4u, 0x64u, 0x9bu, 0x93u, 0x4cu,
  0xa4u, 0x95u, 0x99u, 0x1bu, 0x78u, 0x52u, 0xb8u, 0x55u
};

static const u8 k_bssl_empty_sha384[48] = {
  0x38u, 0xb0u, 0x60u, 0xa7u, 0x51u, 0xacu, 0x96u, 0x38u,
  0x4cu, 0xd9u, 0x32u, 0x7eu, 0xb1u, 0xb1u, 0xe3u, 0x6au,
  0x21u, 0xfdu, 0xb7u, 0x11u, 0x14u, 0xbeu, 0x07u, 0x43u,
  0x4cu, 0x0cu, 0xc7u, 0xbfu, 0x63u, 0xf6u, 0xe1u, 0xdau,
  0x27u, 0x4eu, 0xdeu, 0xbfu, 0xe7u, 0x6fu, 0x65u, 0xfbu,
  0xd5u, 0x1au, 0xd2u, 0xf1u, 0x48u, 0x98u, 0xb9u, 0x5bu
};

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_init_key_schedule (L65-L99)
extern \"C\" i32 bssl_tls13_init_key_schedule(SSL_HANDSHAKE *hs, const u8 *psk, size_t psk_len) {
  if (hs == nullptr ||
      (hs->cipher_id != 0x1301u && hs->cipher_id != 0x1302u && hs->cipher_id != 0x1303u)) {
    return 0;
  }
  size_t hlen = (hs->cipher_id == 0x1302u) ? 48ULL : 32ULL;
  hs->hash_len = static_cast<u8>(hlen);
  hs->key_len = (hs->cipher_id == 0x1301u) ? 16u : 32u;
  u8 zeros[48];
  bssl_memzero_u8(&zeros[0], 48ULL);
  if (psk_len > 0ULL && psk != nullptr) {
    return bssl_hs_hkdf_extract(hs->cipher_id, &hs->secret[0], psk, psk_len, &zeros[0], hlen);
  }
  return bssl_hs_hkdf_extract(hs->cipher_id, &hs->secret[0], &zeros[0], hlen, &zeros[0], hlen);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_advance_key_schedule (L139-L175)
extern \"C\" i32 bssl_tls13_advance_key_schedule(SSL_HANDSHAKE *hs, const u8 *in, size_t len) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  const u8 *empty_h = (hlen == 48ULL) ? &k_bssl_empty_sha384[0] : &k_bssl_empty_sha256[0];
  u8 derived[48];
  i32 d_ok = bssl_hs_derive_secret(
    hs->cipher_id, &derived[0], &hs->secret[0],
    reinterpret_cast<const u8 *>(\"derived\"), 7ULL, empty_h);
  if (d_ok == 0) {
    bssl_memzero_u8(&derived[0], 48ULL);
    return 0;
  }
  i32 ok = bssl_hs_hkdf_extract(hs->cipher_id, &hs->secret[0], in, len, &derived[0], hlen);
  bssl_memzero_u8(&derived[0], 48ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_set_traffic_key (L176-L240)
extern \"C\" i32 bssl_tls13_set_traffic_key(SSL_HANDSHAKE *hs, i32 is_read,
                                            const u8 *secret, size_t secret_len) {
  if (hs == nullptr || secret == nullptr) return 0;
  size_t hlen = (hs->cipher_id == 0x1302u) ? 48ULL : 32ULL;
  if (secret_len != hlen) return 0;
  size_t klen = static_cast<size_t>(hs->key_len);
  if (klen != 16ULL && klen != 32ULL) return 0;
  u8 k_dst[32];
  u8 iv_dst[12];
  if (!bssl_hs_expand_empty(hs->cipher_id, &k_dst[0], klen, secret,
                            reinterpret_cast<const u8 *>(\"key\"), 3ULL)) {
    bssl_memzero_u8(&k_dst[0], 32ULL);
    bssl_memzero_u8(&iv_dst[0], 12ULL);
    return 0;
  }
  if (!bssl_hs_expand_empty(hs->cipher_id, &iv_dst[0], 12ULL, secret,
                            reinterpret_cast<const u8 *>(\"iv\"), 2ULL)) {
    bssl_memzero_u8(&k_dst[0], 32ULL);
    bssl_memzero_u8(&iv_dst[0], 12ULL);
    return 0;
  }
  i32 ok = 0;
  if (is_read != 0) {
    ok = bssl_aead_ctx_init(&hs->read_aead, hs->cipher_id, &k_dst[0], klen, &iv_dst[0], 12ULL);
    if (ok != 0) bssl_memcpy_u8(&hs->read_traffic_secret[0], secret, secret_len);
  } else {
    ok = bssl_aead_ctx_init(&hs->write_aead, hs->cipher_id, &k_dst[0], klen, &iv_dst[0], 12ULL);
    if (ok != 0) bssl_memcpy_u8(&hs->write_traffic_secret[0], secret, secret_len);
  }
  bssl_memzero_u8(&k_dst[0], 32ULL);
  bssl_memzero_u8(&iv_dst[0], 12ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_set_traffic_key (L176-L240)
extern \"C\" i32 bssl_tls13_set_read_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len) {
  return bssl_tls13_set_traffic_key(hs, 1, sec, len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_set_traffic_key (L176-L240)
extern \"C\" i32 bssl_tls13_set_write_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len) {
  return bssl_tls13_set_traffic_key(hs, 0, sec, len);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_derive_handshake_secrets (L361-L376)
extern \"C\" i32 bssl_tls13_derive_handshake_secrets(SSL_HANDSHAKE *hs) {
  u8 thash[48];
  size_t hlen = 0ULL;
  if (!bssl_transcript_get_hash(&hs->transcript, &thash[0], &hlen)) {
    bssl_memzero_u8(&thash[0], 48ULL);
    return 0;
  }
  i32 ok = bssl_hs_derive_secret(hs->cipher_id, &hs->client_handshake_secret[0],
                                 &hs->secret[0], reinterpret_cast<const u8 *>(\"c hs traffic\"),
                                 12ULL, &thash[0]);
  if (ok != 0) {
    ok = bssl_hs_derive_secret(hs->cipher_id, &hs->server_handshake_secret[0],
                               &hs->secret[0], reinterpret_cast<const u8 *>(\"s hs traffic\"),
                               12ULL, &thash[0]);
  }
  bssl_memzero_u8(&thash[0], 48ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_derive_application_secrets (L377-L396)
extern \"C\" i32 bssl_tls13_derive_application_secrets(SSL_HANDSHAKE *hs) {
  u8 thash[48];
  size_t hlen = 0ULL;
  if (!bssl_transcript_get_hash(&hs->transcript, &thash[0], &hlen)) {
    bssl_memzero_u8(&thash[0], 48ULL);
    return 0;
  }
  i32 ok = bssl_hs_derive_secret(hs->cipher_id, &hs->client_traffic_secret_0[0],
                                 &hs->secret[0], reinterpret_cast<const u8 *>(\"c ap traffic\"),
                                 12ULL, &thash[0]);
  if (ok != 0) {
    ok = bssl_hs_derive_secret(hs->cipher_id, &hs->server_traffic_secret_0[0],
                               &hs->secret[0], reinterpret_cast<const u8 *>(\"s ap traffic\"),
                               12ULL, &thash[0]);
  }
  if (ok != 0) {
    ok = bssl_hs_derive_secret(hs->cipher_id, &hs->exporter_secret[0],
                               &hs->secret[0], reinterpret_cast<const u8 *>(\"exp master\"),
                               10ULL, &thash[0]);
  }
  bssl_memzero_u8(&thash[0], 48ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc
//   :tls13_derive_resumption_secret (L414-L438)
extern \"C\" i32 bssl_tls13_derive_resumption_secret(SSL_HANDSHAKE *hs) {
  u8 thash[48];
  size_t hlen = 0ULL;
  if (!bssl_transcript_get_hash(&hs->transcript, &thash[0], &hlen)) {
    bssl_memzero_u8(&thash[0], 48ULL);
    return 0;
  }
  if (static_cast<size_t>(hs->hash_len) > 48ULL) {
    bssl_memzero_u8(&thash[0], 48ULL);
    return 0;
  }
  i32 ok = bssl_hs_derive_secret(hs->cipher_id, &hs->resumption_master_secret[0],
                                 &hs->secret[0], reinterpret_cast<const u8 *>(\"res master\"),
                                 10ULL, &thash[0]);
  bssl_memzero_u8(&thash[0], 48ULL);
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_rotate_traffic_key (L397-L413)
extern \"C\" i32 bssl_tls13_rotate_traffic_key(SSL_HANDSHAKE *hs, i32 is_read) {
  if (hs == nullptr || hs->method == nullptr) return 0;
  if (is_read != 0 && hs->key_update_count >= BSSL_MAX_KEY_UPDATES) return 0;
  size_t hlen = static_cast<size_t>(hs->hash_len);
  if (hlen != 32ULL && hlen != 48ULL) return 0;
  u8 next_sec[48];
  i32 ok = 0;
  if (is_read != 0) {
    if (!bssl_hs_expand_empty(hs->cipher_id, &next_sec[0], hlen, &hs->read_traffic_secret[0],
                              reinterpret_cast<const u8 *>(\"traffic upd\"), 11ULL)) {
      bssl_memzero_u8(&next_sec[0], 48ULL);
      return 0;
    }
    bssl_memcpy_u8(&hs->read_traffic_secret[0], &next_sec[0], hlen);
    bssl_memzero_u8(&next_sec[0], 48ULL);
    ok = hs->method->set_read_state(hs, &hs->read_traffic_secret[0], hlen);
    if (ok == 0) {
      bssl_memzero_u8(&hs->read_traffic_secret[0], 48ULL);
    } else {
      hs->key_update_count = hs->key_update_count + 1u;
    }
  } else {
    if (!bssl_hs_expand_empty(hs->cipher_id, &next_sec[0], hlen, &hs->write_traffic_secret[0],
                              reinterpret_cast<const u8 *>(\"traffic upd\"), 11ULL)) {
      bssl_memzero_u8(&next_sec[0], 48ULL);
      return 0;
    }
    bssl_memcpy_u8(&hs->write_traffic_secret[0], &next_sec[0], hlen);
    bssl_memzero_u8(&next_sec[0], 48ULL);
    ok = hs->method->set_write_state(hs, &hs->write_traffic_secret[0], hlen);
    if (ok == 0) bssl_memzero_u8(&hs->write_traffic_secret[0], 48ULL);
  }
  return ok;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_enc.cc:tls13_finished_mac (L439-L470)
extern \"C\" i32 bssl_tls13_finished_mac(const SSL_HANDSHAKE *hs, u8 *out,
                                         size_t *out_len, i32 is_server) {
  size_t hlen = static_cast<size_t>(hs->hash_len);
  const u8 *base_sec = (is_server != 0)
    ? &hs->server_handshake_secret[0] : &hs->client_handshake_secret[0];
  u8 fkey[48];
  if (!bssl_hs_expand_empty(hs->cipher_id, &fkey[0], hlen, base_sec,
                            reinterpret_cast<const u8 *>(\"finished\"), 8ULL)) {
    bssl_memzero_u8(&fkey[0], 48ULL);
    return 0;
  }
  u8 thash[48];
  size_t thlen = 0ULL;
  if (!bssl_transcript_get_hash(&hs->transcript, &thash[0], &thlen)) {
    bssl_memzero_u8(&fkey[0], 48ULL);
    bssl_memzero_u8(&thash[0], 48ULL);
    return 0;
  }
  u8 ws[1200];
  u64 rc = 0ULL;
  if (hlen == 48ULL) {
    rc = hmac_sha384(out, &fkey[0], hlen, &thash[0], thlen, &ws[0]);
  } else {
    rc = hmac_sha256(out, &fkey[0], hlen, &thash[0], thlen, &ws[0]);
  }
  bssl_memzero_u8(&fkey[0], 48ULL);
  bssl_memzero_u8(&thash[0], 48ULL);
  bssl_memzero_u8(&ws[0], 1200ULL);
  if (rc == 1ULL) {
    *out_len = hlen;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake.cc:ssl_handshake (L500-L690)
// -- local bugfix: atomic zeroization of all secrets and AEAD ctxs
extern \"C\" void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert) {
  if (hs == nullptr) return;
  hs->state = BSSL_STATE_DEAD;
  hs->wait = BSSL_WAIT_ERROR;
  hs->dead = 1u;
  hs->last_alert = alert;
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
  bssl_memzero_u8(&hs->ecdhe_private[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_public[0], 32ULL);
  bssl_memzero_u8(&hs->ecdhe_shared[0], 32ULL);
  bssl_memzero_u8(&hs->peer_pubkey[0], 32ULL);
  bssl_memzero_u8(&hs->hrr_cookie[0], 126ULL);
  hs->hrr_cookie_len = 0u;
  bssl_memzero_u8(&hs->ecdhe_public_p256[0], 65ULL);
  bssl_memzero_u8(&hs->peer_ecdhe_p256[0], 65ULL);
  bssl_memzero_u8(&hs->transcript.hash.raw[0], 208ULL);
  if (hs->transcript.buffer != nullptr && hs->transcript.buffer_len > 0ULL) {
    bssl_memzero_u8(hs->transcript.buffer, hs->transcript.buffer_len);
  }
  hs->transcript.buffer_len = 0ULL;
  hs->transcript.md = nullptr;
  hs->transcript.error = 1u;
  bssl_aead_ctx_cleanup(&hs->read_aead);
  bssl_aead_ctx_cleanup(&hs->write_aead);
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
