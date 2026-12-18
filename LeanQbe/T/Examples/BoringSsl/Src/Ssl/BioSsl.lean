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
# Upstream BoringSSL Filter `BIO_f_ssl` (`BoringSsl.Src.Ssl.BioSsl`)

Mirrors upstream `ssl/bio_ssl.cc` (`7` C++0 functions + `.data.rel.ro` `k_bio_ssl_method`
`BIO_METHOD` vtable with real `Expr.callInd` / function pointers):
`bio_ssl_bread`, `bio_ssl_bwrite`, `bio_ssl_ctrl`, `bio_ssl_create`, `bio_ssl_destroy`,
`bio_ssl_callback_ctrl`, and `bssl_bio_f_ssl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_bio_ssl "
#include \"bssl_tls13.hpp\"
#include \"bssl_tls13_m7b.hpp\"

extern \"C\" {
i32 bssl_ssl_read(BSSL_SSL *ssl, u8 *buf, i32 num);
i32 bssl_ssl_write(BSSL_SSL *ssl, const u8 *buf, i32 num);
i32 bssl_ssl_get_error(const BSSL_SSL *ssl, i32 ret_code);
i32 bssl_ssl_pending(const BSSL_SSL *ssl);
i32 bssl_ssl_shutdown(BSSL_SSL *ssl);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_read (L24-L62)
extern \"C\" i32 bio_ssl_bread(void *b, u8 *out, i32 outl) {
  if (b == nullptr) return 0;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  BSSL_SSL *ssl = reinterpret_cast<BSSL_SSL *>(bio->ptr);
  if (ssl == nullptr) return 0;
  bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
  i32 ret = bssl_ssl_read(ssl, out, outl);
  i32 err = bssl_ssl_get_error(ssl, ret);
  if (err == BSSL_ERROR_WANT_READ) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_READ | BSSL_BIO_FLAGS_SHOULD_RETRY;
  } else if (err == BSSL_ERROR_WANT_WRITE) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_WRITE | BSSL_BIO_FLAGS_SHOULD_RETRY;
  } else if (err == BSSL_ERROR_WANT_ACCEPT) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_IO_SPECIAL | BSSL_BIO_FLAGS_SHOULD_RETRY;
    bio->retry_reason = BSSL_BIO_RR_ACCEPT;
  } else if (err == BSSL_ERROR_WANT_CONNECT) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_IO_SPECIAL | BSSL_BIO_FLAGS_SHOULD_RETRY;
    bio->retry_reason = BSSL_BIO_RR_CONNECT;
  }
  return ret;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_write (L64-L96)
extern \"C\" i32 bio_ssl_bwrite(void *b, const u8 *in, i32 inl) {
  if (b == nullptr) return 0;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  BSSL_SSL *ssl = reinterpret_cast<BSSL_SSL *>(bio->ptr);
  if (ssl == nullptr) return 0;
  bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
  i32 ret = bssl_ssl_write(ssl, in, inl);
  i32 err = bssl_ssl_get_error(ssl, ret);
  if (err == BSSL_ERROR_WANT_WRITE) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_WRITE | BSSL_BIO_FLAGS_SHOULD_RETRY;
  } else if (err == BSSL_ERROR_WANT_READ) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_READ | BSSL_BIO_FLAGS_SHOULD_RETRY;
  } else if (err == BSSL_ERROR_WANT_CONNECT) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_IO_SPECIAL | BSSL_BIO_FLAGS_SHOULD_RETRY;
    bio->retry_reason = BSSL_BIO_RR_CONNECT;
  }
  return ret;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_ctrl (L98-L152)
extern \"C\" i64 bio_ssl_ctrl(void *b, i32 cmd, i64 num, void *ptr) {
  if (b == nullptr) return 0;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  BSSL_SSL *ssl = reinterpret_cast<BSSL_SSL *>(bio->ptr);
  if (ssl == nullptr && cmd != BSSL_BIO_C_SET_SSL) return 0;
  if (cmd == BSSL_BIO_C_SET_SSL) {
    if (ssl != nullptr) return 0;
    bio->shutdown = static_cast<i32>(num);
    bio->ptr = ptr;
    bio->init = 1;
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_GET_CLOSE) return static_cast<i64>(bio->shutdown);
  if (cmd == BSSL_BIO_CTRL_SET_CLOSE) {
    bio->shutdown = static_cast<i32>(num);
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_PENDING) return static_cast<i64>(bssl_ssl_pending(ssl));
  if (cmd == BSSL_BIO_CTRL_WPENDING) {
    BSSL_BIO *wbio = ssl->wbio;
    if (wbio == nullptr || wbio->method == nullptr || wbio->method->ctrl == nullptr) return 0;
    return wbio->method->ctrl(wbio, cmd, num, ptr);
  }
  if (cmd == BSSL_BIO_CTRL_FLUSH) {
    BSSL_BIO *wbio = ssl->wbio;
    bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
    if (wbio == nullptr || wbio->method == nullptr || wbio->method->ctrl == nullptr) return 0;
    i64 ret = wbio->method->ctrl(wbio, cmd, num, ptr);
    bio->flags = bio->flags | (wbio->flags & (BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
    bio->retry_reason = wbio->retry_reason;
    return ret;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_new (L154-L154)
extern \"C\" i32 bio_ssl_create(void *b) {
  (void)b;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_free (L156-L169)
extern \"C\" i32 bio_ssl_destroy(void *b) {
  if (b == nullptr) return 1;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  BSSL_SSL *ssl = reinterpret_cast<BSSL_SSL *>(bio->ptr);
  if (ssl == nullptr) return 1;
  bssl_ssl_shutdown(ssl);
  bio->ptr = nullptr;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:ssl_callback_ctrl (L171-L184)
extern \"C\" i64 bio_ssl_callback_ctrl(void *b, i32 cmd, void *fp) {
  (void)b;
  (void)cmd;
  (void)fp;
  return 0;
}

static const BIO_METHOD k_bio_ssl_method = {
  519,
  &bio_ssl_bwrite,
  nullptr,
  &bio_ssl_bread,
  nullptr,
  &bio_ssl_ctrl,
  &bio_ssl_create,
  &bio_ssl_destroy,
  &bio_ssl_callback_ctrl
};

// UPSTREAM: third_party/openssl/boringssl/src/ssl/bio_ssl.cc:BIO_f_ssl (L192-L192)
extern \"C\" const BIO_METHOD *bssl_bio_f_ssl() { return &k_bio_ssl_method; }
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
