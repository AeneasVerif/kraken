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
# Upstream BoringSSL `CBB` Byte-Builder (`BoringSsl.Src.Crypto.Bytestring.Cbb`)

Mirrors upstream `crypto/bytestring/cbb.cc` (`14` C++0 functions):
fixed-capacity `CBB` init, iterative child framing (`flush`, `discard_child`,
`add_u{8,16,24}_length_prefixed`), `add_bytes`, `add_u{8,16,24}`, and `finish`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_cbb "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_init_fixed (L59-L63)
// -- intentional deviation [BSSL-DEV-009]: fixed-cap CBB (zero heap)
extern \"C\" i32 bssl_cbb_init_fixed(CBB *cbb, u8 *buf, size_t cap) {
  if (cbb == nullptr) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(cbb), 48ULL);
  cbb->child = nullptr;
  cbb->is_child = 0;
  cbb->u.base.buf = buf;
  cbb->u.base.len = 0ULL;
  cbb->u.base.cap = cap;
  cbb->u.base.can_resize = 0u;
  cbb->u.base.error = 0u;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:cbb_get_base (L161-L166)
static cbb_buffer_st *cbb_get_base(CBB *cbb) {
  if (cbb->is_child != 0) return cbb->u.child.base;
  return &cbb->u.base;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:cbb_on_error (L168-L189)
static void cbb_on_error(CBB *cbb) {
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != nullptr) base->error = 1u;
  cbb->child = nullptr;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_flush (L194-L286)
extern \"C\" i32 bssl_cbb_flush(CBB *cbb) {
  if (cbb == nullptr) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->error != 0u) return 0;
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    if (cur->is_child == 0 || cur->u.child.base != base ||
        cur->u.child.pending_is_asn1 != 0u) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t offset = cur->u.child.offset;
    size_t pend = static_cast<size_t>(cur->u.child.pending_len_len);
    size_t child_start = offset + pend;
    if (child_start < offset || base->len < child_start || base->cap < base->len) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t len = base->len - child_start;
    size_t rem = pend;
    while (rem > 0ULL) {
      rem = rem - 1ULL;
      base->buf[offset + rem] = static_cast<u8>(len & 0xffULL);
      len = len >> 8;
    }
    if (len != 0ULL) {
      cbb_on_error(cbb);
      return 0;
    }
    cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_discard_child (L504-L515)
extern \"C\" void bssl_cbb_discard_child(CBB *cbb) {
  if (cbb == nullptr) return;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->error != 0u || cbb->child == nullptr) return;
  if (cbb->child->is_child != 0) {
    base->len = cbb->child->u.child.offset;
  }
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    if (cur->is_child != 0) cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :cbb_add_length_prefixed (L308-L339)
static i32 cbb_add_length_prefixed(CBB *cbb, CBB *out_contents, u8 len_len) {
  if (cbb == nullptr || out_contents == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->buf == nullptr) return 0;
  size_t offset = base->len;
  size_t n = static_cast<size_t>(len_len);
  size_t newlen = offset + n;
  if (newlen < offset || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  bssl_memzero_u8(base->buf + offset, n);
  base->len = newlen;
  bssl_memzero_u8(reinterpret_cast<u8 *>(out_contents), 48ULL);
  out_contents->child = nullptr;
  out_contents->is_child = 1;
  out_contents->u.child.base = base;
  out_contents->u.child.offset = offset;
  out_contents->u.child.pending_len_len = len_len;
  out_contents->u.child.pending_is_asn1 = 0u;
  cbb->child = out_contents;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u8_length_prefixed (L341-L343)
extern \"C\" i32 bssl_cbb_add_u8_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 1u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u16_length_prefixed (L345-L347)
extern \"C\" i32 bssl_cbb_add_u16_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 2u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc
//   :CBB_add_u24_length_prefixed (L349-L351)
extern \"C\" i32 bssl_cbb_add_u24_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 3u);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_bytes (L408-L435)
extern \"C\" i32 bssl_cbb_add_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (cbb == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr) return 0;
  if (len > 0ULL && (data == nullptr || base->buf == nullptr)) {
    base->error = 1u;
    return 0;
  }
  if (base->len > base->cap || len > base->cap - base->len) {
    base->error = 1u;
    return 0;
  }
  if (len > 0ULL) {
    bssl_memcpy_u8(base->buf + base->len, data, len);
    base->len = base->len + len;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u8 (L473-L474)
extern \"C\" i32 bssl_cbb_add_u8(CBB *cbb, u8 v) {
  return bssl_cbb_add_bytes(cbb, &v, 1ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u16 (L475-L480)
extern \"C\" i32 bssl_cbb_add_u16(CBB *cbb, u16 v) {
  u8 buf[2];
  buf[0] = static_cast<u8>((v >> 8) & 0xffu);
  buf[1] = static_cast<u8>(v & 0xffu);
  return bssl_cbb_add_bytes(cbb, buf, 2ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_add_u24 (L481-L485)
extern \"C\" i32 bssl_cbb_add_u24(CBB *cbb, u32 v) {
  if (cbb == nullptr) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  if (v > 0xffffffu) {
    cbb_on_error(cbb);
    return 0;
  }
  u8 buf[3];
  buf[0] = static_cast<u8>((v >> 16) & 0xffu);
  buf[1] = static_cast<u8>((v >> 8) & 0xffu);
  buf[2] = static_cast<u8>(v & 0xffu);
  return bssl_cbb_add_bytes(cbb, buf, 3ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbb.cc:CBB_finish (L134-L159)
extern \"C\" i32 bssl_cbb_finish(CBB *cbb, u8 **out_data, size_t *out_len) {
  if (cbb == nullptr || cbb->is_child != 0) return 0;
  if (!bssl_cbb_flush(cbb)) return 0;
  if (out_data != nullptr) *out_data = cbb->u.base.buf;
  if (out_len != nullptr) *out_len = cbb->u.base.len;
  cbb->u.base.buf = nullptr;
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
