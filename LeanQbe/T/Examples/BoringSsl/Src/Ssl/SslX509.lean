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
# Upstream BoringSSL `SSL_X509_METHOD` & Peer Cert Verification (`BoringSsl.Src.Ssl.SslX509`)

Mirrors upstream `ssl/ssl_x509.cc` (`9` C++0 functions + `.data.rel.ro`
`k_bssl_x509_method` vtable).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_ssl_x509 "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_x509_extract_ed25519_cert(const u8 *cert_der, size_t cert_len,
                                                size_t *out_tbs_off, size_t *out_tbs_len,
                                                u8 *out_pub32, size_t *out_sig_off);
i32 bssl_x509_verify_ed25519_ca_depth_der(const u8 *cert_der, size_t cert_len,
                                          const u8 *trusted_ca_pk32,
                                          u8 *out_pub32, size_t depth_below);
i32 bssl_x509_verify_ed25519_der(const u8 *cert_der, size_t cert_len,
                                              const u8 *trusted_ca_pk32,
                                              u8 *out_pub32);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
extern \"C\" u16 hs_read_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
extern \"C\" u32 hs_read_u24(const u8 *p) {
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
      : bssl_x509_verify_ed25519_ca_depth_der(cptr, clen, &cur_pk[0], &next_pk[0], target - 1ULL);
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

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:ssl_crypto_x509_method (L380-L417)
extern \"C\" const SSL_X509_METHOD *bssl_default_x509_method() {
  return &k_bssl_x509_method;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:SSL_CTX_get_cert_store (L339-L350)
extern \"C\" i32 bssl_ssl_set_trusted_root(SSL_HANDSHAKE *hs, const u8 *root_pk32) {
  if (hs == nullptr || root_pk32 == nullptr) return 0;
  bssl_memcpy_u8(&hs->trusted_root_pubkey[0], root_pk32, 32ULL);
  hs->has_trusted_root = 1u;
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
