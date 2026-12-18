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
# M7-B BIO-Driven `SSL_*` API, CSPRNG Hook, & Explicit-`out_cap` Feeders (`Src.Ssl.SslLib`)

Mirrors upstream `ssl/ssl_lib.cc`, `ssl/ssl_buffer.cc`, `ssl/s3_pkt.cc`, `crypto/bio/bio.cc`,
`crypto/bio/bio_mem.cc`, and `crypto/rand/rand.cc` (`49` DOIT-safe C++0 functions + `.data.rel.ro`
`k_bio_mem_obj_method` `BIO_METHOD` vtable + `.rodata` `k_ssl_hrr_random`):
- Explicit-`out_cap` streaming feeders (`bssl_tls13_{client,server,app}_feed_bytes*`, retiring
  `M7B-CAP-1`)
- `BSSL_BIO` memory adapter (`bssl_bio_init`, `bio_mem_obj_*`, `bssl_bio_s_mem_bio`)
- Fail-closed mandatory CSPRNG callback (`ssl_ct_is_all_zero`, `ssl_rand_bytes_nonzero`,
  `ssl_rand_server_random`, `bssl_ssl_set_rand`, closing `SSL_*` entropy under `BSSL-DEV-011`)
- Complete BIO-driven `SSL_*` lifecycle (`init`, `set_bio`, `get_{r,w}bio`, `set_arena`,
  `set_{connect,accept}_state`, `set_{mode,max_send_fragment,quiet_shutdown,verify_mode}`,
  `pending`, `in_init`, `is_init_finished`, `get_shutdown`, `do_handshake`, `connect`, `accept`,
  `peek`, `read`, `write`, `key_update`, `shutdown`, `get_error`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_ssl_lib "
#include \"bssl_tls13.hpp\"
#include \"bssl_tls13_m7b.hpp\"

extern \"C\" {
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_bio_mem_bwrite(void *b, const u8 *d, i32 l);
i32 bssl_bio_mem_bread(void *b, u8 *d, i32 l);
i32 bssl_bio_mem_bgets(void *b, u8 *s, i32 l);
i64 bssl_bio_mem_ctrl(void *b, i32 cmd, i64 larg, void *parg);
void bssl_tls13_fail_closed(SSL_HANDSHAKE *hs, u32 alert);
i32 bssl_tls13_fail_emit_cap(SSL_HANDSHAKE *hs, u32 alert, u8 *out,
                             size_t *out_len, size_t out_cap, u8 allow_plain);
i32 bssl_tls13_close_notify_cap(SSL_HANDSHAKE *hs, u8 *out_rec,
                                size_t *out_len, size_t out_cap);
i32 bssl_tls13_app_send_record_cap(SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len,
                                   u8 *out_rec, size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_send_key_update_cap(SSL_HANDSHAKE *hs, u8 req_upd, u8 *out_rec,
                                   size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_app_recv_record_cap(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                                   u8 *out_pt, size_t *out_len, size_t out_cap);
i32 bssl_tls13_build_client_hello_rec(SSL_HANDSHAKE *hs, const u8 *sess_id, size_t sid_len,
                                      u8 *out_rec, size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_client_recv_record_cap(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                                      u8 *out_rec, size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_server_step_cap(SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
                               u8 *out, size_t *out_len, size_t out_cap);
i32 bssl_ssl_handshake_init(SSL_HANDSHAKE *hs, u16 cipher_id, u8 *tr_buf,
                            size_t tr_cap, const u8 *ch1, size_t ch1_len);
i32 bssl_tls13_server_init(SSL_SERVER_CTX *ctx, u8 *tr_buf, size_t tr_cap,
                           u8 *work_buf, size_t work_cap, const BSSL_SERVER_CRED *cred);
}

// ============================================================================
// Part 1: Explicit-`out_cap` Streaming Feeders (Handshake + Post-Handshake)
// ============================================================================

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
static u16 sl_u16(const u8 *p) {
  return static_cast<u16>((static_cast<u16>(p[0]) << 8) | static_cast<u16>(p[1]));
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_buffer.cc:Consume (L104-L111)
static void sl_consume_read_buf(SSL_HANDSHAKE *hs, size_t n) {
  size_t rem = hs->read_buf_len - n;
  if (rem > 0ULL && n > 0ULL) {
    for (size_t i = 0ULL; i < rem; i = i + 1ULL) {
      hs->read_buf[i] = hs->read_buf[n + i];
    }
  }
  hs->read_buf_len = rem;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L91-L260)
extern \"C\" i32 bssl_tls13_client_feed_bytes_m7b(
    SSL_HANDSHAKE *hs, const u8 *data, size_t data_len,
    u8 *out_rec, size_t *out_rec_len, size_t out_cap) {
  if (out_rec_len != nullptr) *out_rec_len = 0ULL;
  if (hs == nullptr || out_rec_len == nullptr || hs->dead != 0u ||
      hs->state == BSSL_STATE_DEAD || hs->read_buf == nullptr ||
      hs->read_buf_cap < 5ULL || (data_len > 0ULL && data == nullptr)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (data_len > hs->read_buf_cap - hs->read_buf_len) {
    u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
    return bssl_tls13_fail_emit_cap(
        hs, BSSL_AD_RECORD_OVERFLOW, out_rec, out_rec_len, out_cap, ap);
  }
  if (data_len > 0ULL) {
    bssl_memcpy_u8(hs->read_buf + hs->read_buf_len, data, data_len);
    hs->read_buf_len = hs->read_buf_len + data_len;
  }
  size_t total_out = 0ULL;
  while (hs->read_buf_len >= 5ULL && hs->state != BSSL_STATE_DONE) {
    size_t rbody = static_cast<size_t>(sl_u16(hs->read_buf + 3ULL));
    size_t rem_cap = (out_rec != nullptr && total_out <= out_cap) ? out_cap - total_out : 0ULL;
    u8 *dst = (out_rec != nullptr) ? out_rec + total_out : nullptr;
    size_t step_out[1];
    step_out[0] = 0ULL;
    if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      i32 arc = bssl_tls13_fail_emit_cap(
          hs, BSSL_AD_RECORD_OVERFLOW, dst, &step_out[0], rem_cap, ap);
      if (step_out[0] <= rem_cap) total_out = total_out + step_out[0];
      *out_rec_len = total_out;
      return arc;
    }
    size_t rlen = 5ULL + rbody;
    if (rlen > hs->read_buf_len) break;
    i32 rc = bssl_tls13_client_recv_record_cap(
        hs, hs->read_buf, rlen, dst, &step_out[0], rem_cap);
    sl_consume_read_buf(hs, rlen);
    if (step_out[0] <= rem_cap) total_out = total_out + step_out[0];
    if (rc < 0) {
      *out_rec_len = total_out;
      return rc;
    }
  }
  *out_rec_len = total_out;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls_record.cc:tls_open_record (L91-L260)
extern \"C\" i32 bssl_tls13_server_feed_bytes_m7b(
    SSL_SERVER_CTX *ctx, const u8 *data, size_t data_len,
    u8 *out, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (ctx == nullptr || out_len == nullptr) return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  SSL_HANDSHAKE *hs = &ctx->hs;
  if (hs->dead != 0u || ctx->srv_state == BSSL_SRV_DEAD ||
      hs->read_buf == nullptr || hs->read_buf_cap < 5ULL ||
      (data_len > 0ULL && data == nullptr)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (data_len > hs->read_buf_cap - hs->read_buf_len) {
    u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
    i32 arc = bssl_tls13_fail_emit_cap(
        hs, BSSL_AD_RECORD_OVERFLOW, out, out_len, out_cap, ap);
    ctx->srv_state = BSSL_SRV_DEAD;
    return arc;
  }
  if (data_len > 0ULL) {
    bssl_memcpy_u8(hs->read_buf + hs->read_buf_len, data, data_len);
    hs->read_buf_len = hs->read_buf_len + data_len;
  }
  size_t total_out = 0ULL;
  while (hs->read_buf_len >= 5ULL && ctx->srv_state != BSSL_SRV_DONE) {
    size_t rbody = static_cast<size_t>(sl_u16(hs->read_buf + 3ULL));
    size_t rem_cap = (out != nullptr && total_out <= out_cap) ? out_cap - total_out : 0ULL;
    u8 *dst = (out != nullptr) ? out + total_out : nullptr;
    size_t step_out[1];
    step_out[0] = 0ULL;
    if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
      u8 ap = (hs->write_aead.ctx.aead == nullptr) ? 1u : 0u;
      i32 arc = bssl_tls13_fail_emit_cap(
          hs, BSSL_AD_RECORD_OVERFLOW, dst, &step_out[0], rem_cap, ap);
      ctx->srv_state = BSSL_SRV_DEAD;
      if (step_out[0] <= rem_cap) total_out = total_out + step_out[0];
      *out_len = total_out;
      return arc;
    }
    size_t rlen = 5ULL + rbody;
    if (rlen > hs->read_buf_len) break;
    i32 rc = bssl_tls13_server_step_cap(ctx, hs->read_buf, rlen, dst, &step_out[0], rem_cap);
    sl_consume_read_buf(hs, rlen);
    if (step_out[0] <= rem_cap) total_out = total_out + step_out[0];
    if (rc < 0) {
      *out_len = total_out;
      return rc;
    }
  }
  *out_len = total_out;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_both.cc:tls13_post_handshake (L741-L764)
extern \"C\" i32 bssl_tls13_app_feed_bytes(SSL_HANDSHAKE *hs, const u8 *data, size_t data_len,
                                           u8 *out_buf, size_t *out_len, size_t out_cap) {
  if (out_len != nullptr) *out_len = 0ULL;
  if (hs == nullptr || out_len == nullptr || hs->dead != 0u || hs->state != BSSL_STATE_DONE ||
      hs->read_buf == nullptr || hs->read_buf_cap < 5ULL ||
      (data_len > 0ULL && data == nullptr)) {
    return -static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
  }
  if (data_len > hs->read_buf_cap - hs->read_buf_len) {
    return bssl_tls13_fail_emit_cap(hs, BSSL_AD_RECORD_OVERFLOW, out_buf, out_len, out_cap, 0u);
  }
  if (data_len > 0ULL) {
    bssl_memcpy_u8(hs->read_buf + hs->read_buf_len, data, data_len);
    hs->read_buf_len = hs->read_buf_len + data_len;
  }
  while (hs->read_buf_len >= 5ULL) {
    size_t rbody = static_cast<size_t>(sl_u16(hs->read_buf + 3ULL));
    if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
      return bssl_tls13_fail_emit_cap(hs, BSSL_AD_RECORD_OVERFLOW, out_buf, out_len, out_cap, 0u);
    }
    size_t rlen = 5ULL + rbody;
    if (rlen > hs->read_buf_len) break;
    size_t step_len[1];
    step_len[0] = 0ULL;
    i32 rc = bssl_tls13_app_recv_record_cap(
        hs, hs->read_buf, rlen, out_buf, &step_len[0], out_cap);
    sl_consume_read_buf(hs, rlen);
    if (rc < 0) {
      *out_len = step_len[0];
      return rc;
    }
    if (rc == 0) {
      *out_len = 0ULL;
      return 0;
    }
    if (rc == 2) {
      if (step_len[0] > 0ULL) {
        *out_len = step_len[0];
        return 2;
      }
      continue;
    }
    if (step_len[0] > 0ULL) {
      *out_len = step_len[0];
      return 1;
    }
  }
  *out_len = 0ULL;
  return 1;
}

// ============================================================================
// Part 2: `BSSL_BIO` Memory Adapter & `.data.rel.ro` `BIO_METHOD`
// ============================================================================

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio.cc:BIO_new (L42-L55)
extern \"C\" i32 bssl_bio_init(BSSL_BIO *bio, const BIO_METHOD *method, void *ptr) {
  if (bio == nullptr || method == nullptr) return 0;
  bio->method = method;
  bio->ptr = ptr;
  bio->init = 1;
  bio->shutdown = 1;
  bio->flags = 0u;
  bio->retry_reason = 0;
  bio->num = -1;
  bio->_pad0 = 0u;
  bio->num_read = 0ULL;
  bio->num_write = 0ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_read (L94-L118)
extern \"C\" i32 bio_mem_obj_bread(void *b, u8 *out, i32 len) {
  if (b == nullptr) return -1;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
  if (bio->ptr == nullptr) return -1;
  BSSL_BIO_MEM *mem = reinterpret_cast<BSSL_BIO_MEM *>(bio->ptr);
  i32 rc = bssl_bio_mem_bread(mem, out, len);
  if (rc < 0 && mem->eof == 0u && mem->buf != nullptr && mem->rd == mem->wr) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_READ | BSSL_BIO_FLAGS_SHOULD_RETRY;
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write_ex (L119-L134)
extern \"C\" i32 bio_mem_obj_bwrite(void *b, const u8 *in, i32 len) {
  if (b == nullptr) return -1;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
  if (bio->ptr == nullptr) return -1;
  BSSL_BIO_MEM *mem = reinterpret_cast<BSSL_BIO_MEM *>(bio->ptr);
  i32 rc = bssl_bio_mem_bwrite(mem, in, len);
  if (rc < 0 && mem->buf != nullptr && mem->wr >= mem->cap) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_WRITE | BSSL_BIO_FLAGS_SHOULD_RETRY;
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write_ex (L119-L134)
extern \"C\" i32 bio_mem_obj_bwrite_ex(void *b, const u8 *in, size_t len, size_t *written) {
  if (written != nullptr) *written = 0ULL;
  if (len > 2147483647ULL) return 0;
  i32 rc = bio_mem_obj_bwrite(b, in, static_cast<i32>(len));
  if (rc < 0) return 0;
  if (written != nullptr) *written = static_cast<size_t>(rc);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_gets (L135-L149)
extern \"C\" i32 bio_mem_obj_bgets(void *b, u8 *out, i32 len) {
  if (b == nullptr) return -1;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  bio->flags = bio->flags & (~(BSSL_BIO_FLAGS_RWS | BSSL_BIO_FLAGS_SHOULD_RETRY));
  if (bio->ptr == nullptr) return -1;
  BSSL_BIO_MEM *mem = reinterpret_cast<BSSL_BIO_MEM *>(bio->ptr);
  i32 rc = bssl_bio_mem_bgets(mem, out, len);
  if (rc < 0 && mem->eof == 0u && mem->buf != nullptr && mem->rd == mem->wr) {
    bio->flags = bio->flags | BSSL_BIO_FLAGS_READ | BSSL_BIO_FLAGS_SHOULD_RETRY;
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bio_mem_obj_ctrl(void *b, i32 cmd, i64 larg, void *parg) {
  if (b == nullptr) return 0;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  if (cmd == BSSL_BIO_CTRL_GET_CLOSE) return static_cast<i64>(bio->shutdown);
  if (bio->ptr == nullptr) return 0;
  if (cmd == BSSL_BIO_CTRL_SET_CLOSE) bio->shutdown = static_cast<i32>(larg);
  return bssl_bio_mem_ctrl(bio->ptr, cmd, larg, parg);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_new (L61-L78)
extern \"C\" i32 bio_mem_obj_create(void *b) {
  if (b == nullptr) return 0;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  bio->init = 1;
  bio->shutdown = 1;
  bio->num = -1;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_free (L79-L93)
extern \"C\" i32 bio_mem_obj_destroy(void *b) {
  if (b == nullptr) return 1;
  BSSL_BIO *bio = reinterpret_cast<BSSL_BIO *>(b);
  bio->init = 0;
  bio->ptr = nullptr;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bio_mem_obj_callback_ctrl(void *b, i32 cmd, void *fp) {
  (void)b;
  (void)cmd;
  (void)fp;
  return 0;
}

// ============================================================================
// Part 3: Verified CSPRNG Hook & BIO-Driven `SSL_*` API
// ============================================================================

static const u8 k_ssl_hrr_random[32] = {
  0xcfu, 0x21u, 0xadu, 0x74u, 0xe5u, 0x9au, 0x61u, 0x11u,
  0xbeu, 0x1du, 0x8cu, 0x02u, 0x1eu, 0x65u, 0xb8u, 0x91u,
  0xc2u, 0xa2u, 0x11u, 0x16u, 0x7au, 0xbbu, 0x8cu, 0x5eu,
  0x07u, 0x9eu, 0x09u, 0xe2u, 0xc8u, 0xa8u, 0x33u, 0x9cu
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/rand/rand.cc:RAND_bytes (L25-L28)
static u8 ssl_ct_is_all_zero(const u8 *buf, size_t len) {
  u32 acc = 0u;
  for (size_t i = 0ULL; i < len; i = i + 1ULL) {
    acc = acc | static_cast<u32>(buf[i]);
  }
  return (acc == 0u) ? 1u : 0u;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/rand/rand.cc:RAND_bytes (L25-L28)
static i32 ssl_rand_bytes_nonzero(BSSL_SSL *ssl, u8 *out, size_t len) {
  if (ssl == nullptr || ssl->rand_fn == nullptr || out == nullptr || len == 0ULL) {
    return 0;
  }
  bssl_memzero_u8(out, len);
  i32 ok = ssl->rand_fn(ssl->rand_ctx, out, len);
  if (ok != 1 || ssl_ct_is_all_zero(out, len) != 0u) {
    bssl_memzero_u8(out, len);
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/tls13_server.cc
//   :do_send_server_hello (L1010-L1060)
static i32 ssl_rand_server_random(BSSL_SSL *ssl, u8 *out32) {
  for (u32 attempt = 0u; attempt < 4u; attempt = attempt + 1u) {
    if (!ssl_rand_bytes_nonzero(ssl, out32, 32ULL)) return 0;
    if (bssl_ct_memeq(out32, &k_ssl_hrr_random[0], 32ULL) == 0ULL) {
      return 1;
    }
  }
  bssl_memzero_u8(out32, 32ULL);
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_new (L481-L587)
extern \"C\" i32 bssl_ssl_init(BSSL_SSL *ssl) {
  if (ssl == nullptr) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(ssl), sizeof(BSSL_SSL));
  ssl->max_send_fragment = static_cast<u16>(BSSL_MAX_PLAIN_RECORD);
  ssl->rwstate = BSSL_ERROR_NONE;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_set_bio (L606-L638)
extern \"C\" void bssl_ssl_set_bio(BSSL_SSL *ssl, BSSL_BIO *rbio, BSSL_BIO *wbio) {
  if (ssl == nullptr) return;
  ssl->rbio = rbio;
  ssl->wbio = wbio;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_get_rbio (L640-L640)
extern \"C\" BSSL_BIO *bssl_ssl_get_rbio(const BSSL_SSL *ssl) {
  return (ssl != nullptr) ? ssl->rbio : nullptr;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_get_wbio (L642-L642)
extern \"C\" BSSL_BIO *bssl_ssl_get_wbio(const BSSL_SSL *ssl) {
  return (ssl != nullptr) ? ssl->wbio : nullptr;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/rand/rand.cc:RAND_set_rand_method (L74-L74)
extern \"C\" i32 bssl_ssl_set_rand(BSSL_SSL *ssl, bssl_rand_fn fn, void *ctx) {
  if (ssl == nullptr || fn == nullptr) return 0;
  ssl->rand_fn = fn;
  ssl->rand_ctx = ctx;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_set_mode (L1376-L1379)
extern \"C\" u32 bssl_ssl_set_mode(BSSL_SSL *ssl, u32 mode) {
  if (ssl == nullptr) return 0u;
  ssl->mode = ssl->mode | mode;
  return ssl->mode;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc
//   :SSL_set_max_send_fragment (L1750-L1764)
extern \"C\" i32 bssl_ssl_set_max_send_fragment(BSSL_SSL *ssl, size_t max_frag) {
  if (ssl == nullptr || max_frag == 0ULL || max_frag > BSSL_MAX_PLAIN_RECORD) return 0;
  ssl->max_send_fragment = static_cast<u16>(max_frag);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_set_quiet_shutdown (L2721-L2723)
extern \"C\" void bssl_ssl_set_quiet_shutdown(BSSL_SSL *ssl, i32 mode) {
  if (ssl == nullptr) return;
  ssl->quiet_shutdown = (mode != 0) ? 1u : 0u;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_x509.cc:SSL_set_verify (L518-L526)
extern \"C\" void bssl_ssl_set_verify_mode(BSSL_SSL *ssl, u32 mode) {
  if (ssl == nullptr) return;
  ssl->verify_mode = mode;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_buffer.cc:EnsureCap (L49-L95)
extern \"C\" i32 bssl_ssl_set_arena(BSSL_SSL *ssl, u8 *arena, size_t arena_cap) {
  if (ssl == nullptr || arena == nullptr) return 0;
  size_t kTr = 16384ULL;
  size_t kWork = 16896ULL;
  size_t kHs = 16384ULL;
  size_t kRead = 16896ULL;
  size_t kWrite = 20480ULL;
  size_t kApp = 16384ULL;
  size_t kMinArena = kTr + kWork + kHs + kRead + kWrite + kApp;
  if (arena_cap < kMinArena) return 0;
  size_t off = 0ULL;
  SSL_HANDSHAKE *hs = &ssl->srv.hs;
  hs->transcript.buffer = arena + off;
  hs->transcript.buffer_cap = kTr;
  hs->transcript.buffer_len = 0ULL;
  off = off + kTr;
  hs->work_buf = arena + off;
  hs->work_cap = kWork;
  off = off + kWork;
  hs->hs_buf = arena + off;
  hs->hs_buf_cap = kHs;
  hs->hs_buf_len = 0ULL;
  off = off + kHs;
  hs->read_buf = arena + off;
  hs->read_buf_cap = kRead;
  hs->read_buf_len = 0ULL;
  off = off + kRead;
  ssl->write_buf = arena + off;
  ssl->write_buf_cap = kWrite;
  ssl->write_buf_off = 0ULL;
  ssl->write_buf_len = 0ULL;
  off = off + kWrite;
  ssl->app_buf = arena + off;
  ssl->app_buf_cap = kApp;
  ssl->app_buf_off = 0ULL;
  ssl->app_buf_len = 0ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_set_connect_state (L590-L594)
extern \"C\" i32 bssl_ssl_set_connect_state(BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->srv.hs.transcript.buffer == nullptr) return 0;
  u8 *tr_buf = ssl->srv.hs.transcript.buffer;
  size_t tr_cap = ssl->srv.hs.transcript.buffer_cap;
  u8 *work_buf = ssl->srv.hs.work_buf;
  size_t work_cap = ssl->srv.hs.work_cap;
  u8 *hs_buf = ssl->srv.hs.hs_buf;
  size_t hs_cap = ssl->srv.hs.hs_buf_cap;
  u8 *read_buf = ssl->srv.hs.read_buf;
  size_t read_cap = ssl->srv.hs.read_buf_cap;
  if (!bssl_ssl_handshake_init(&ssl->srv.hs, 0x1301u, tr_buf, tr_cap, nullptr, 0ULL)) {
    return 0;
  }
  ssl->srv.hs.work_buf = work_buf;
  ssl->srv.hs.work_cap = work_cap;
  ssl->srv.hs.hs_buf = hs_buf;
  ssl->srv.hs.hs_buf_cap = hs_cap;
  ssl->srv.hs.read_buf = read_buf;
  ssl->srv.hs.read_buf_cap = read_cap;
  ssl->mode_set = 1u;
  ssl->init_flight_queued = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_set_accept_state (L596-L600)
extern \"C\" i32 bssl_ssl_set_accept_state(BSSL_SSL *ssl, const BSSL_SERVER_CRED *cred) {
  if (ssl == nullptr || cred == nullptr || ssl->srv.hs.transcript.buffer == nullptr) return 0;
  u8 *tr_buf = ssl->srv.hs.transcript.buffer;
  size_t tr_cap = ssl->srv.hs.transcript.buffer_cap;
  u8 *work_buf = ssl->srv.hs.work_buf;
  size_t work_cap = ssl->srv.hs.work_cap;
  u8 *hs_buf = ssl->srv.hs.hs_buf;
  size_t hs_cap = ssl->srv.hs.hs_buf_cap;
  u8 *read_buf = ssl->srv.hs.read_buf;
  size_t read_cap = ssl->srv.hs.read_buf_cap;
  if (!bssl_tls13_server_init(&ssl->srv, tr_buf, tr_cap, work_buf, work_cap, cred)) {
    return 0;
  }
  ssl->srv.hs.hs_buf = hs_buf;
  ssl->srv.hs.hs_buf_cap = hs_cap;
  ssl->srv.hs.read_buf = read_buf;
  ssl->srv.hs.read_buf_cap = read_cap;
  ssl->mode_set = 2u;
  ssl->init_flight_queued = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_pending (L1622-L1624)
extern \"C\" i32 bssl_ssl_pending(const BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->app_buf_off >= ssl->app_buf_len) return 0;
  size_t rem = ssl->app_buf_len - ssl->app_buf_off;
  return (rem > 2147483647ULL) ? 2147483647 : static_cast<i32>(rem);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_in_init (L3043-L3047)
extern \"C\" i32 bssl_ssl_in_init(const BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->mode_set == 0u) return 1;
  if (ssl->write_buf_off < ssl->write_buf_len &&
      ssl->srv.hs.in_handshake != 0u) {
    return 1;
  }
  if (ssl->mode_set == 1u) {
    return (ssl->srv.hs.state != BSSL_STATE_DONE) ? 1 : 0;
  }
  return (ssl->srv.srv_state != BSSL_SRV_DONE) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_is_init_finished (L3041-L3041)
extern \"C\" i32 bssl_ssl_is_init_finished(const BSSL_SSL *ssl) {
  return (bssl_ssl_in_init(ssl) == 0) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_get_shutdown (L2746-L2756)
extern \"C\" i32 bssl_ssl_get_shutdown(const BSSL_SSL *ssl) {
  if (ssl == nullptr) return 0;
  i32 ret = 0;
  if (ssl->write_shutdown == BSSL_SHUTDOWN_CLOSE_NOTIFY) ret = ret | BSSL_SENT_SHUTDOWN;
  if (ssl->read_shutdown == BSSL_SHUTDOWN_CLOSE_NOTIFY) ret = ret | BSSL_RECEIVED_SHUTDOWN;
  return ret;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_buffer.cc:tls_write_buffer_flush (L258-L270)
static i32 ssl_flush_write_buf(BSSL_SSL *ssl) {
  if (ssl->write_buf_off >= ssl->write_buf_len) {
    ssl->write_buf_off = 0ULL;
    ssl->write_buf_len = 0ULL;
    return 1;
  }
  if (ssl->wbio == nullptr || ssl->wbio->method == nullptr ||
      (ssl->wbio->method->bwrite == nullptr && ssl->wbio->method->bwrite_ex == nullptr)) {
    ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  while (ssl->write_buf_off < ssl->write_buf_len) {
    size_t rem = ssl->write_buf_len - ssl->write_buf_off;
    i32 chunk = (rem > 2147483647ULL) ? 2147483647 : static_cast<i32>(rem);
    const u8 *src = ssl->write_buf + ssl->write_buf_off;
    i32 w = 0;
    if (ssl->wbio->method->bwrite != nullptr) {
      w = ssl->wbio->method->bwrite(ssl->wbio, src, chunk);
    } else {
      size_t wr[1];
      wr[0] = 0ULL;
      i32 ok = ssl->wbio->method->bwrite_ex(
          ssl->wbio, src, static_cast<size_t>(chunk), &wr[0]);
      if (ok != 0 && wr[0] > 0ULL) {
        w = static_cast<i32>(wr[0]);
      } else {
        w = -1;
      }
    }
    if (w <= 0) {
      ssl->rwstate = BSSL_ERROR_WANT_WRITE;
      return -1;
    }
    size_t wn = static_cast<size_t>(w);
    if (wn > rem) wn = rem;
    ssl->wbio->num_write = ssl->wbio->num_write + wn;
    ssl->write_buf_off = ssl->write_buf_off + wn;
  }
  ssl->write_buf_off = 0ULL;
  ssl->write_buf_len = 0ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_buffer.cc
//   :tls_read_buffer_extend_to (L140-L162)
static i32 ssl_fill_read_buf(BSSL_SSL *ssl, size_t target) {
  SSL_HANDSHAKE *hs = &ssl->srv.hs;
  if (hs->read_buf == nullptr || target > hs->read_buf_cap) {
    ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  if (hs->read_buf_len >= target) return 1;
  if (ssl->rbio == nullptr || ssl->rbio->method == nullptr ||
      ssl->rbio->method->bread == nullptr) {
    ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  while (hs->read_buf_len < target) {
    size_t need = target - hs->read_buf_len;
    i32 ask = (need > 2147483647ULL) ? 2147483647 : static_cast<i32>(need);
    i32 r = ssl->rbio->method->bread(ssl->rbio, hs->read_buf + hs->read_buf_len, ask);
    if (r == 0) {
      return 0;
    }
    if (r < 0) {
      ssl->rwstate = BSSL_ERROR_WANT_READ;
      return -1;
    }
    size_t rn = static_cast<size_t>(r);
    if (rn > need) rn = need;
    ssl->rbio->num_read = ssl->rbio->num_read + rn;
    hs->read_buf_len = hs->read_buf_len + rn;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/s3_pkt.cc:ssl_send_alert (L319-L360)
static i32 ssl_abort_with_alert(BSSL_SSL *ssl, u32 alert, u8 allow_plain) {
  SSL_HANDSHAKE *hs = &ssl->srv.hs;
  size_t alen[1];
  alen[0] = 0ULL;
  bssl_tls13_fail_emit_cap(hs, alert, ssl->write_buf, &alen[0], ssl->write_buf_cap, allow_plain);
  if (ssl->mode_set == 2u) ssl->srv.srv_state = BSSL_SRV_DEAD;
  if (alen[0] > 0ULL) {
    ssl->write_buf_off = 0ULL;
    ssl->write_buf_len = alen[0];
    ssl_flush_write_buf(ssl);
  }
  ssl->err_code = static_cast<i32>(alert);
  ssl->read_shutdown = BSSL_SHUTDOWN_ERROR;
  ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
  return -1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_buffer.cc:ssl_handle_open_record (L205-L244)
static i32 ssl_read_next_record(BSSL_SSL *ssl, u8 allow_plain, size_t *out_rlen) {
  *out_rlen = 0ULL;
  i32 hr = ssl_fill_read_buf(ssl, 5ULL);
  if (hr <= 0) return hr;
  size_t rbody = static_cast<size_t>(sl_u16(ssl->srv.hs.read_buf + 3ULL));
  if (rbody > BSSL_MAX_ENCRYPTED_RECORD) {
    return ssl_abort_with_alert(ssl, BSSL_AD_RECORD_OVERFLOW, allow_plain);
  }
  size_t rlen = 5ULL + rbody;
  i32 br = ssl_fill_read_buf(ssl, rlen);
  if (br <= 0) return br;
  *out_rlen = rlen;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_do_handshake (L717-L749)
extern \"C\" i32 bssl_ssl_do_handshake(BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->mode_set == 0u) return -1;
  ssl->rwstate = BSSL_ERROR_NONE;
  SSL_HANDSHAKE *hs = &ssl->srv.hs;
  if (hs->dead != 0u || ssl->err_code != 0) {
    if (ssl->err_code == 0) ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  i32 fl = ssl_flush_write_buf(ssl);
  if (fl <= 0) return fl;

  if (ssl->mode_set == 1u) {
    if (hs->state == BSSL_STATE_DONE) {
      hs->in_handshake = 0u;
      return 1;
    }
    if (ssl->init_flight_queued == 0u) {
      u8 sid[32];
      if (!ssl_rand_bytes_nonzero(ssl, &hs->client_random[0], 32ULL) ||
          !ssl_rand_bytes_nonzero(ssl, &hs->ecdhe_private[0], 32ULL) ||
          !ssl_rand_bytes_nonzero(ssl, &sid[0], 32ULL)) {
        bssl_memzero_u8(&sid[0], 32ULL);
        bssl_tls13_fail_closed(hs, BSSL_AD_INTERNAL_ERROR);
        ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
        return -1;
      }
      size_t ch_len[1];
      ch_len[0] = 0ULL;
      i32 ch_ok = bssl_tls13_build_client_hello_rec(
          hs, &sid[0], 32ULL, ssl->write_buf, &ch_len[0], ssl->write_buf_cap);
      bssl_memzero_u8(&sid[0], 32ULL);
      if (ch_ok != 1) {
        bssl_tls13_fail_closed(hs, BSSL_AD_INTERNAL_ERROR);
        ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
        return -1;
      }
      ssl->write_buf_off = 0ULL;
      ssl->write_buf_len = ch_len[0];
      ssl->init_flight_queued = 1u;
      fl = ssl_flush_write_buf(ssl);
      if (fl <= 0) return fl;
    }
    while (hs->state != BSSL_STATE_DONE) {
      u8 ap = (hs->state == BSSL_STATE_READ_SERVER_HELLO ||
               hs->state == BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR) ? 1u : 0u;
      size_t rlen[1];
      rlen[0] = 0ULL;
      i32 rr = ssl_read_next_record(ssl, ap, &rlen[0]);
      if (rr <= 0) return rr;
      size_t out_len[1];
      out_len[0] = 0ULL;
      i32 rc = bssl_tls13_client_recv_record_cap(
          hs, hs->read_buf, rlen[0], ssl->write_buf, &out_len[0], ssl->write_buf_cap);
      sl_consume_read_buf(hs, rlen[0]);
      if (out_len[0] > 0ULL) {
        ssl->write_buf_off = 0ULL;
        ssl->write_buf_len = out_len[0];
      }
      if (rc < 0) {
        ssl_flush_write_buf(ssl);
        ssl->err_code = -rc;
        ssl->read_shutdown = BSSL_SHUTDOWN_ERROR;
        ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
        return -1;
      }
      if (out_len[0] > 0ULL) {
        fl = ssl_flush_write_buf(ssl);
        if (fl <= 0) return fl;
      }
    }
    hs->in_handshake = 0u;
    return 1;
  }

  if (ssl->srv.srv_state == BSSL_SRV_DONE) {
    hs->in_handshake = 0u;
    return 1;
  }
  if (ssl->init_flight_queued == 0u) {
    if (!ssl_rand_server_random(ssl, &hs->server_random[0]) ||
        !ssl_rand_bytes_nonzero(ssl, &hs->ecdhe_private[0], 32ULL)) {
      bssl_tls13_fail_closed(hs, BSSL_AD_INTERNAL_ERROR);
      ssl->srv.srv_state = BSSL_SRV_DEAD;
      ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
      return -1;
    }
    ssl->init_flight_queued = 1u;
  }
  while (ssl->srv.srv_state != BSSL_SRV_DONE) {
    u8 ap = (ssl->srv.srv_state == BSSL_SRV_READ_CLIENT_HELLO ||
             ssl->srv.srv_state == BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR) ? 1u : 0u;
    size_t rlen[1];
    rlen[0] = 0ULL;
    i32 rr = ssl_read_next_record(ssl, ap, &rlen[0]);
    if (rr <= 0) return rr;
    size_t out_len[1];
    out_len[0] = 0ULL;
    i32 rc = bssl_tls13_server_step_cap(
        &ssl->srv, hs->read_buf, rlen[0], ssl->write_buf, &out_len[0], ssl->write_buf_cap);
    sl_consume_read_buf(hs, rlen[0]);
    if (out_len[0] > 0ULL) {
      ssl->write_buf_off = 0ULL;
      ssl->write_buf_len = out_len[0];
    }
    if (rc < 0) {
      ssl_flush_write_buf(ssl);
      ssl->err_code = -rc;
      ssl->read_shutdown = BSSL_SHUTDOWN_ERROR;
      ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
      return -1;
    }
    if (out_len[0] > 0ULL) {
      fl = ssl_flush_write_buf(ssl);
      if (fl <= 0) return fl;
    }
  }
  hs->in_handshake = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_connect (L751-L758)
extern \"C\" i32 bssl_ssl_connect(BSSL_SSL *ssl) {
  if (ssl == nullptr) return -1;
  if (ssl->mode_set == 0u && !bssl_ssl_set_connect_state(ssl)) return -1;
  return bssl_ssl_do_handshake(ssl);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_accept (L760-L767)
extern \"C\" i32 bssl_ssl_accept(BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->mode_set != 2u) return -1;
  return bssl_ssl_do_handshake(ssl);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:ssl_read_impl (L833-L910)
static i32 ssl_read_impl(BSSL_SSL *ssl) {
  ssl->rwstate = BSSL_ERROR_NONE;
  if (ssl->mode_set == 0u || ssl->app_buf == nullptr || ssl->app_buf_cap == 0ULL) {
    ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  while (ssl->app_buf_off >= ssl->app_buf_len) {
    ssl->app_buf_off = 0ULL;
    ssl->app_buf_len = 0ULL;
    i32 fl = ssl_flush_write_buf(ssl);
    if (fl <= 0) return fl;
    if (bssl_ssl_in_init(ssl) != 0) {
      i32 hrc = bssl_ssl_do_handshake(ssl);
      if (hrc <= 0) return hrc;
    }
    if (ssl->read_shutdown == BSSL_SHUTDOWN_CLOSE_NOTIFY) {
      ssl->rwstate = BSSL_ERROR_ZERO_RETURN;
      return 0;
    }
    if (ssl->read_shutdown == BSSL_SHUTDOWN_ERROR || ssl->srv.hs.dead != 0u) {
      if (ssl->err_code == 0) ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
      return -1;
    }
    size_t rlen[1];
    rlen[0] = 0ULL;
    i32 rr = ssl_read_next_record(ssl, 0u, &rlen[0]);
    if (rr <= 0) return rr;
    size_t out_len[1];
    out_len[0] = 0ULL;
    i32 rc = bssl_tls13_app_recv_record_cap(
        &ssl->srv.hs, ssl->srv.hs.read_buf, rlen[0],
        ssl->app_buf, &out_len[0], ssl->app_buf_cap);
    sl_consume_read_buf(&ssl->srv.hs, rlen[0]);
    if (rc == 0) {
      ssl->read_shutdown = BSSL_SHUTDOWN_CLOSE_NOTIFY;
      ssl->rwstate = BSSL_ERROR_ZERO_RETURN;
      return 0;
    }
    if (rc < 0) {
      if (out_len[0] > 0ULL && out_len[0] <= ssl->write_buf_cap) {
        bssl_memcpy_u8(ssl->write_buf, ssl->app_buf, out_len[0]);
        bssl_memzero_u8(ssl->app_buf, out_len[0]);
        ssl->write_buf_off = 0ULL;
        ssl->write_buf_len = out_len[0];
        ssl_flush_write_buf(ssl);
      }
      ssl->err_code = -rc;
      ssl->read_shutdown = BSSL_SHUTDOWN_ERROR;
      ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
      return -1;
    }
    if (rc == 2) {
      if (out_len[0] > 0ULL) {
        if (out_len[0] > ssl->write_buf_cap) {
          bssl_memzero_u8(ssl->app_buf, out_len[0]);
          ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
          return -1;
        }
        bssl_memcpy_u8(ssl->write_buf, ssl->app_buf, out_len[0]);
        bssl_memzero_u8(ssl->app_buf, out_len[0]);
        ssl->write_buf_off = 0ULL;
        ssl->write_buf_len = out_len[0];
        fl = ssl_flush_write_buf(ssl);
        if (fl <= 0) return fl;
      }
      continue;
    }
    if (out_len[0] > 0ULL) {
      ssl->app_buf_off = 0ULL;
      ssl->app_buf_len = out_len[0];
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_peek (L928-L946)
extern \"C\" i32 bssl_ssl_peek(BSSL_SSL *ssl, u8 *buf, i32 num) {
  if (ssl == nullptr || (num > 0 && buf == nullptr)) return -1;
  i32 rc = ssl_read_impl(ssl);
  if (rc <= 0) return rc;
  if (num <= 0) return num;
  size_t avail = ssl->app_buf_len - ssl->app_buf_off;
  size_t want = static_cast<size_t>(num);
  size_t take = (want < avail) ? want : avail;
  bssl_memcpy_u8(buf, ssl->app_buf + ssl->app_buf_off, take);
  return static_cast<i32>(take);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_read (L912-L926)
extern \"C\" i32 bssl_ssl_read(BSSL_SSL *ssl, u8 *buf, i32 num) {
  i32 rc = bssl_ssl_peek(ssl, buf, num);
  if (rc <= 0) return rc;
  size_t taken = static_cast<size_t>(rc);
  bssl_memzero_u8(ssl->app_buf + ssl->app_buf_off, taken);
  ssl->app_buf_off = ssl->app_buf_off + taken;
  if (ssl->app_buf_off >= ssl->app_buf_len) {
    ssl->app_buf_off = 0ULL;
    ssl->app_buf_len = 0ULL;
  }
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_write (L948-L987)
extern \"C\" i32 bssl_ssl_write(BSSL_SSL *ssl, const u8 *buf, i32 num) {
  if (ssl == nullptr || ssl->mode_set == 0u) return -1;
  ssl->rwstate = BSSL_ERROR_NONE;
  if (num < 0 || (num > 0 && buf == nullptr)) {
    ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  if (ssl->srv.hs.dead != 0u || ssl->write_shutdown != BSSL_SHUTDOWN_NONE) {
    if (ssl->err_code == 0) ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return -1;
  }
  if (bssl_ssl_in_init(ssl) != 0) {
    i32 hrc = bssl_ssl_do_handshake(ssl);
    if (hrc <= 0) return hrc;
  }
  if (num == 0) return 0;

  i32 fl = ssl_flush_write_buf(ssl);
  if (fl <= 0) return fl;
  size_t want = static_cast<size_t>(num);
  size_t off = ssl->unreported_bytes_written;
  if (ssl->pending_write_pt_len > 0ULL) {
    off = off + ssl->pending_write_pt_len;
    ssl->pending_write_pt_len = 0ULL;
    if (off >= want || (ssl->mode & BSSL_MODE_ENABLE_PARTIAL_WRITE) != 0u) {
      ssl->unreported_bytes_written = 0ULL;
      return static_cast<i32>(off);
    }
  }

  size_t max_frag = static_cast<size_t>(ssl->max_send_fragment);
  if (max_frag == 0ULL || max_frag > BSSL_MAX_PLAIN_RECORD) {
    max_frag = BSSL_MAX_PLAIN_RECORD;
  }
  while (off < want) {
    size_t rem = want - off;
    size_t chunk = (rem < max_frag) ? rem : max_frag;
    size_t rec_len[1];
    rec_len[0] = 0ULL;
    i32 src = bssl_tls13_app_send_record_cap(
        &ssl->srv.hs, buf + off, chunk, ssl->write_buf, &rec_len[0], ssl->write_buf_cap);
    if (src != 1) {
      ssl->err_code = (src < 0) ? -src : static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
      ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
      ssl->unreported_bytes_written = 0ULL;
      return -1;
    }
    ssl->write_buf_off = 0ULL;
    ssl->write_buf_len = rec_len[0];
    ssl->pending_write_pt_len = chunk;
    fl = ssl_flush_write_buf(ssl);
    if (fl <= 0) {
      ssl->unreported_bytes_written = off;
      return fl;
    }
    ssl->pending_write_pt_len = 0ULL;
    off = off + chunk;
    if ((ssl->mode & BSSL_MODE_ENABLE_PARTIAL_WRITE) != 0u) break;
  }
  ssl->unreported_bytes_written = 0ULL;
  return static_cast<i32>(off);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_key_update (L989-L1014)
extern \"C\" i32 bssl_ssl_key_update(BSSL_SSL *ssl, i32 request_type) {
  if (ssl == nullptr || ssl->mode_set == 0u || bssl_ssl_in_init(ssl) != 0) return 0;
  if (request_type < 0 || request_type > 1) return 0;
  ssl->rwstate = BSSL_ERROR_NONE;
  i32 fl = ssl_flush_write_buf(ssl);
  if (fl <= 0) return 0;
  size_t klen[1];
  klen[0] = 0ULL;
  i32 rc = bssl_tls13_send_key_update_cap(
      &ssl->srv.hs, static_cast<u8>(request_type),
      ssl->write_buf, &klen[0], ssl->write_buf_cap);
  if (rc != 1) {
    ssl->err_code = (rc < 0) ? -rc : static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
    return 0;
  }
  if (klen[0] > 0ULL) {
    ssl->write_buf_off = 0ULL;
    ssl->write_buf_len = klen[0];
    fl = ssl_flush_write_buf(ssl);
    if (fl <= 0) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_shutdown (L1016-L1080)
extern \"C\" i32 bssl_ssl_shutdown(BSSL_SSL *ssl) {
  if (ssl == nullptr || ssl->mode_set == 0u) return -1;
  ssl->rwstate = BSSL_ERROR_NONE;
  if (bssl_ssl_in_init(ssl) != 0) {
    return 1;
  }
  if (ssl->quiet_shutdown != 0u) {
    ssl->write_shutdown = BSSL_SHUTDOWN_CLOSE_NOTIFY;
    ssl->read_shutdown = BSSL_SHUTDOWN_CLOSE_NOTIFY;
    return 1;
  }
  if (ssl->write_shutdown != BSSL_SHUTDOWN_CLOSE_NOTIFY) {
    if (ssl->write_shutdown == BSSL_SHUTDOWN_ERROR || ssl->srv.hs.dead != 0u) {
      if (ssl->err_code == 0) ssl->err_code = static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
      return -1;
    }
    i32 fl = ssl_flush_write_buf(ssl);
    if (fl <= 0) return -1;
    if (ssl->close_notify_queued == 0u) {
      size_t cn_len[1];
      cn_len[0] = 0ULL;
      i32 rc = bssl_tls13_close_notify_cap(
          &ssl->srv.hs, ssl->write_buf, &cn_len[0], ssl->write_buf_cap);
      if (rc != 1) {
        ssl->err_code = (rc < 0) ? -rc : static_cast<i32>(BSSL_AD_INTERNAL_ERROR);
        ssl->write_shutdown = BSSL_SHUTDOWN_ERROR;
        return -1;
      }
      ssl->write_buf_off = 0ULL;
      ssl->write_buf_len = cn_len[0];
      ssl->close_notify_queued = 1u;
    }
    fl = ssl_flush_write_buf(ssl);
    if (fl <= 0) return -1;
    ssl->write_shutdown = BSSL_SHUTDOWN_CLOSE_NOTIFY;
    return (ssl->read_shutdown == BSSL_SHUTDOWN_CLOSE_NOTIFY) ? 1 : 0;
  }
  if (ssl->read_shutdown != BSSL_SHUTDOWN_CLOSE_NOTIFY) {
    if (ssl->app_buf_off < ssl->app_buf_len) {
      ssl->err_code = static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
      return -1;
    }
    i32 rrc = ssl_read_impl(ssl);
    if (rrc > 0) {
      ssl->err_code = static_cast<i32>(BSSL_AD_UNEXPECTED_MESSAGE);
      return -1;
    }
    if (ssl->read_shutdown != BSSL_SHUTDOWN_CLOSE_NOTIFY) {
      return -1;
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc
//   :bio_retry_reason_to_error (L1197-L1206)
static i32 ssl_bio_retry_reason_to_error(i32 reason) {
  if (reason == BSSL_BIO_RR_CONNECT) return BSSL_ERROR_WANT_CONNECT;
  if (reason == BSSL_BIO_RR_ACCEPT) return BSSL_ERROR_WANT_ACCEPT;
  return BSSL_ERROR_SYSCALL;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_lib.cc:SSL_get_error (L1208-L1289)
extern \"C\" i32 bssl_ssl_get_error(const BSSL_SSL *ssl, i32 ret_code) {
  if (ret_code > 0) return BSSL_ERROR_NONE;
  if (ssl == nullptr) return BSSL_ERROR_SSL;
  if (ssl->err_code != 0 || ssl->srv.hs.dead != 0u) {
    return BSSL_ERROR_SSL;
  }
  if (ret_code == 0) {
    if (ssl->rwstate == BSSL_ERROR_ZERO_RETURN) {
      return BSSL_ERROR_ZERO_RETURN;
    }
    return BSSL_ERROR_SYSCALL;
  }
  if (ssl->rwstate == BSSL_ERROR_WANT_READ) {
    const BSSL_BIO *bio = ssl->rbio;
    if (bio != nullptr && (bio->flags & BSSL_BIO_FLAGS_SHOULD_RETRY) != 0u) {
      if ((bio->flags & BSSL_BIO_FLAGS_READ) != 0u) return BSSL_ERROR_WANT_READ;
      if ((bio->flags & BSSL_BIO_FLAGS_WRITE) != 0u) return BSSL_ERROR_WANT_WRITE;
      if ((bio->flags & BSSL_BIO_FLAGS_IO_SPECIAL) != 0u) {
        return ssl_bio_retry_reason_to_error(bio->retry_reason);
      }
    }
    return BSSL_ERROR_SYSCALL;
  }
  if (ssl->rwstate == BSSL_ERROR_WANT_WRITE) {
    const BSSL_BIO *bio = ssl->wbio;
    if (bio != nullptr && (bio->flags & BSSL_BIO_FLAGS_SHOULD_RETRY) != 0u) {
      if ((bio->flags & BSSL_BIO_FLAGS_WRITE) != 0u) return BSSL_ERROR_WANT_WRITE;
      if ((bio->flags & BSSL_BIO_FLAGS_READ) != 0u) return BSSL_ERROR_WANT_READ;
      if ((bio->flags & BSSL_BIO_FLAGS_IO_SPECIAL) != 0u) {
        return ssl_bio_retry_reason_to_error(bio->retry_reason);
      }
    }
    return BSSL_ERROR_SYSCALL;
  }
  return BSSL_ERROR_SYSCALL;
}

static const BIO_METHOD k_bio_mem_obj_method = {
  1025,
  &bio_mem_obj_bwrite,
  &bio_mem_obj_bwrite_ex,
  &bio_mem_obj_bread,
  &bio_mem_obj_bgets,
  &bio_mem_obj_ctrl,
  &bio_mem_obj_create,
  &bio_mem_obj_destroy,
  &bio_mem_obj_callback_ctrl
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:BIO_s_mem (L231-L235)
extern \"C\" const BIO_METHOD *bssl_bio_s_mem_bio() { return &k_bio_mem_obj_method; }
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
