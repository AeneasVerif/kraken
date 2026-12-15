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
# Upstream BoringSSL `BIO_s_mem` (`BoringSsl.Src.Crypto.Bio.BioMem`)

Mirrors upstream `crypto/bio/bio_mem.cc` (`11` C++0 functions +
`.data.rel.ro` `k_bio_mem_method` `BIO_METHOD` vtable).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_bio_mem "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_new (L61-L78)
extern \"C\" i32 bssl_bio_mem_create(void *b) {
  if (b == nullptr) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  bio->buf = nullptr;
  bio->cap = 0ULL;
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 1u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_free (L79-L93)
extern \"C\" i32 bssl_bio_mem_destroy(void *b) {
  if (b == nullptr) return 1;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 0u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_new (L61-L78)
// -- intentional deviation [BSSL-DEV-009]: fixed-cap BSSL_BIO_MEM
extern \"C\" i32 bssl_bio_mem_init(BSSL_BIO_MEM *bio, u8 *buf, size_t cap) {
  if (bio == nullptr || buf == nullptr) return 0;
  bio->buf = buf;
  bio->cap = cap;
  bio->rd = 0ULL;
  bio->wr = 0ULL;
  bio->flags = 1u;
  bio->eof = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write_ex (L119-L134)
extern \"C\" i32 bssl_bio_mem_bwrite(void *b, const u8 *d, i32 l) {
  if (b == nullptr || d == nullptr || l < 0) return -1;
  if (l == 0) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr) return -1;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  if (bio->wr >= bio->cap) return -1;
  size_t avail = bio->cap - bio->wr;
  size_t want = static_cast<size_t>(l);
  size_t n = (want <= avail) ? want : avail;
  if (n == 0ULL) return -1;
  bssl_memcpy_u8(bio->buf + bio->wr, d, n);
  bio->wr = bio->wr + n;
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_read (L94-L118)
extern \"C\" i32 bssl_bio_mem_bread(void *b, u8 *d, i32 l) {
  if (b == nullptr || d == nullptr || l < 0) return -1;
  if (l == 0) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr || bio->wr < bio->rd) return -1;
  size_t avail = bio->wr - bio->rd;
  if (avail == 0ULL) {
    return (bio->eof != 0u) ? 0 : -1;
  }
  size_t want = static_cast<size_t>(l);
  size_t n = (want <= avail) ? want : avail;
  bssl_memcpy_u8(d, bio->buf + bio->rd, n);
  bio->rd = bio->rd + n;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_write (L108-L134)
extern \"C\" i32 bssl_bio_mem_bwrite_ex(void *b, const u8 *in, size_t inl, size_t *written) {
  if (written != nullptr) *written = 0ULL;
  if (inl > 2147483647ULL) return 0;
  i32 rc = bssl_bio_mem_bwrite(b, in, static_cast<i32>(inl));
  if (rc < 0) return 0;
  if (written != nullptr) *written = static_cast<size_t>(rc);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_puts (L150-L162)
extern \"C\" i32 bssl_bio_mem_bputs(void *b, const char *s) {
  if (b == nullptr || s == nullptr) return -1;
  size_t n = 0ULL;
  while (n < 65536ULL && s[n] != 0) {
    n = n + 1ULL;
  }
  return bssl_bio_mem_bwrite(b, reinterpret_cast<const u8 *>(s), static_cast<i32>(n));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_gets (L135-L149)
extern \"C\" i32 bssl_bio_mem_bgets(void *b, u8 *s, i32 l) {
  if (b == nullptr || s == nullptr || l <= 0) return -1;
  if (l == 1) {
    s[0] = 0u;
    return 0;
  }
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (bio->buf == nullptr || bio->wr < bio->rd) return -1;
  size_t avail = bio->wr - bio->rd;
  if (avail == 0ULL) {
    return (bio->eof != 0u) ? 0 : -1;
  }
  size_t max_take = static_cast<size_t>(l - 1);
  if (max_take > avail) max_take = avail;
  size_t n = 0ULL;
  while (n < max_take) {
    u8 ch = bio->buf[bio->rd + n];
    s[n] = ch;
    n = n + 1ULL;
    if (ch == 10u) break;
  }
  s[n] = 0u;
  bio->rd = bio->rd + n;
  if (bio->rd == bio->wr) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
  }
  return static_cast<i32>(n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bssl_bio_mem_ctrl(void *b, i32 cmd, i64 larg, void *parg) {
  (void)parg;
  if (b == nullptr) return 0;
  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(b);
  if (cmd == BSSL_BIO_CTRL_RESET) {
    bio->rd = 0ULL;
    bio->wr = 0ULL;
    bio->eof = 0u;
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_EOF) {
    return (bio->wr == bio->rd && bio->eof != 0u) ? 1 : 0;
  }
  if (cmd == BSSL_BIO_CTRL_SET_CLOSE) {
    bio->eof = static_cast<u32>(larg);
    return 1;
  }
  if (cmd == BSSL_BIO_CTRL_PENDING) {
    if (bio->wr < bio->rd) return 0;
    return static_cast<i64>(bio->wr - bio->rd);
  }
  if (cmd == BSSL_BIO_CTRL_FLUSH) return 1;
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:mem_ctrl (L163-L220)
extern \"C\" i64 bssl_bio_mem_callback_ctrl(void *b, i32 cmd, void *fp) {
  (void)b;
  (void)cmd;
  (void)fp;
  return 0;
}

static const BIO_METHOD k_bio_mem_method = {
  1025,
  &bssl_bio_mem_bwrite, &bssl_bio_mem_bwrite_ex, &bssl_bio_mem_bread, &bssl_bio_mem_bgets,
  &bssl_bio_mem_ctrl, &bssl_bio_mem_create, &bssl_bio_mem_destroy, &bssl_bio_mem_callback_ctrl
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bio/bio_mem.cc:BIO_s_mem (L231-L235)
extern \"C\" const BIO_METHOD *bssl_bio_s_mem() { return &k_bio_mem_method; }
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
