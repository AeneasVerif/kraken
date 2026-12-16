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
# Upstream BoringSSL Memory & Constant-Time Helpers (`BoringSsl.Src.Crypto.Mem`)

Mirrors upstream `crypto/mem.cc` and `crypto/internal.h` (`6` C++0 functions):
`bssl_memcpy_u8`, `bssl_memzero_u8`, `bssl_ct_memeq`, `bssl_ct_zero_mask`,
`bssl_store_u16_be`, and `bssl_store_u64_be`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_mem "
#include \"bssl_tls13.hpp\"

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:OPENSSL_cleanse (L300-L306)
extern \"C\" void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n) {
  for (size_t i = 0; i < n; i++) {
    dst[i] = src[i];
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:OPENSSL_cleanse (L307-L320)
extern \"C\" void bssl_memzero_u8(u8 *dst, size_t n) {
  for (size_t i = 0; i < n; i++) {
    dst[i] = 0u;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:CRYPTO_memcmp (L333-L355)
// -- local bugfix: constant-time XOR reduction
extern \"C\" u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n) {
  u64 diff = 0ULL;
  for (size_t i = 0; i < n; i++) {
    diff = diff | static_cast<u64>(a[i] ^ b[i]);
  }
  u64 nz = (diff | (0ULL - diff)) >> 63;
  return 1ULL ^ nz;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:CRYPTO_memcmp (L333-L355)
// -- local bugfix: branchless arithmetic mask wipe
extern \"C\" void bssl_ct_zero_mask(u8 *buf, size_t n, u64 keep) {
  u64 nz = (keep | (0ULL - keep)) >> 63;
  u8 mask = static_cast<u8>((0ULL - nz) & 0xffULL);
  for (size_t i = 0; i < n; i++) {
    buf[i] = buf[i] & mask;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_store_u16_be (L1-L500)
extern \"C\" void bssl_store_u16_be(u8 *p, u16 v) {
  p[0] = static_cast<u8>((v >> 8) & 0xffu);
  p[1] = static_cast<u8>(v & 0xffu);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_store_u64_be (L1-L500)
extern \"C\" void bssl_store_u64_be(u8 *p, u64 v) {
  p[0] = static_cast<u8>((v >> 56) & 0xffu);
  p[1] = static_cast<u8>((v >> 48) & 0xffu);
  p[2] = static_cast<u8>((v >> 40) & 0xffu);
  p[3] = static_cast<u8>((v >> 32) & 0xffu);
  p[4] = static_cast<u8>((v >> 24) & 0xffu);
  p[5] = static_cast<u8>((v >> 16) & 0xffu);
  p[6] = static_cast<u8>((v >> 8) & 0xffu);
  p[7] = static_cast<u8>(v & 0xffu);
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
