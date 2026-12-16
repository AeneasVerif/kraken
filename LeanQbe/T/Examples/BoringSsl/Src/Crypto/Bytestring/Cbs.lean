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
# Upstream BoringSSL `CBS` Byte-String Reader (`BoringSsl.Src.Crypto.Bytestring.Cbs`)

Mirrors upstream `crypto/bytestring/cbs.cc` (`8` C++0 functions):
`bssl_cbs_init`, `bssl_cbs_get_u8`, `bssl_cbs_get_u16`, `bssl_cbs_get_u24`,
`bssl_cbs_get_bytes`, and `bssl_cbs_get_u{8,16,24}_len_prefixed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_cbs "
#include \"bssl_tls13.hpp\"

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_init (L80-L97)
extern \"C\" void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len) {
  cbs->data = data;
  cbs->len = len;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u8 (L98-L106)
extern \"C\" i32 bssl_cbs_get_u8(CBS *cbs, u8 *out) {
  if (cbs->len < 1ULL) return 0;
  *out = cbs->data[0];
  cbs->data = cbs->data + 1;
  cbs->len = cbs->len - 1ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u16 (L107-L115)
extern \"C\" i32 bssl_cbs_get_u16(CBS *cbs, u16 *out) {
  if (cbs->len < 2ULL) return 0;
  *out = static_cast<u16>((static_cast<u16>(cbs->data[0]) << 8) |
                          static_cast<u16>(cbs->data[1]));
  cbs->data = cbs->data + 2;
  cbs->len = cbs->len - 2ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_u24 (L124-L134)
extern \"C\" i32 bssl_cbs_get_u24(CBS *cbs, u32 *out) {
  if (cbs->len < 3ULL) return 0;
  *out = (static_cast<u32>(cbs->data[0]) << 16) |
         (static_cast<u32>(cbs->data[1]) << 8) |
         static_cast<u32>(cbs->data[2]);
  cbs->data = cbs->data + 3;
  cbs->len = cbs->len - 3ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_bytes (L171-L185)
extern \"C\" i32 bssl_cbs_get_bytes(CBS *cbs, CBS *out, size_t n) {
  if (cbs->len < n) return 0;
  out->data = cbs->data;
  out->len = n;
  cbs->data = cbs->data + n;
  cbs->len = cbs->len - n;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u8_length_prefixed (L200-L203)
extern \"C\" i32 bssl_cbs_get_u8_len_prefixed(CBS *cbs, CBS *out) {
  if (cbs == nullptr || out == nullptr) return 0;
  const u8 *saved_data = cbs->data;
  size_t saved_len = cbs->len;
  u8 n = 0u;
  if (!bssl_cbs_get_u8(cbs, &n)) return 0;
  if (!bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n))) {
    cbs->data = saved_data;
    cbs->len = saved_len;
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u16_length_prefixed (L204-L207)
extern \"C\" i32 bssl_cbs_get_u16_len_prefixed(CBS *cbs, CBS *out) {
  if (cbs == nullptr || out == nullptr) return 0;
  const u8 *saved_data = cbs->data;
  size_t saved_len = cbs->len;
  u16 n = 0u;
  if (!bssl_cbs_get_u16(cbs, &n)) return 0;
  if (!bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n))) {
    cbs->data = saved_data;
    cbs->len = saved_len;
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_get_u24_length_prefixed (L208-L215)
extern \"C\" i32 bssl_cbs_get_u24_len_prefixed(CBS *cbs, CBS *out) {
  if (cbs == nullptr || out == nullptr) return 0;
  const u8 *saved_data = cbs->data;
  size_t saved_len = cbs->len;
  u32 n = 0u;
  if (!bssl_cbs_get_u24(cbs, &n)) return 0;
  if (!bssl_cbs_get_bytes(cbs, out, static_cast<size_t>(n))) {
    cbs->data = saved_data;
    cbs->len = saved_len;
    return 0;
  }
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
