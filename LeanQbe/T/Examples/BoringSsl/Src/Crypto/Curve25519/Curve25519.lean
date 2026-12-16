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
# Upstream BoringSSL Ed25519 Sign/Verify (`BoringSsl.Src.Crypto.Curve25519.Curve25519`)

Mirrors upstream `crypto/curve25519/curve25519.cc` (`5` C++0 functions):
canonical scalar check, 3-part SHA-512, `bssl_ed25519_verify`, and `bssl_ed25519_sign`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_curve25519 "
#include \"bssl_tls13.hpp\"

extern \"C\" {
i32 SHA512_Final(u8 *out64, u8 *sha208, const u64 *k640, u64 *w128);
i32 SHA512_Init(u8 *sha208);
i32 SHA512_Update(u8 *sha208, const u8 *data, size_t len, const u64 *k640, u64 *w128);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 ed25519_derive_pubkey_bytes(const u8 *ph, u64 lh, const u8 *u0, u64 l0,
                                u8 *pout, u64 lout);
u64 ed25519_encode_point_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                               u8 *pout, u64 lout);
u64 ed25519_point_add_bytes(const u8 *p0, u64 l0, const u8 *p1, u64 l1,
                            u8 *pout, u64 lout);
u64 ed25519_point_decode_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                               u8 *pout, u64 lout);
u64 ed25519_scalar_muladd_bytes(const u8 *pa, u64 la, const u8 *pbc, u64 lbc,
                                u8 *pout, u64 lout);
u64 ed25519_scalar_reduce_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                                u8 *pout, u64 lout);
u64 ed25519_scalarmult_base_bytes(const u8 *ps, u64 ls, const u8 *u0, u64 l0,
                                  u8 *pout, u64 lout);
u64 ed25519_scalarmult_bytes(const u8 *ps, u64 ls, const u8 *pt, u64 lt,
                             u8 *pout, u64 lout);
void sha512_init_k(u8 *k640);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:CRYPTO_load_u64_le (L1-L500)
static u64 asym_load_u64_le(const u8 *p) {
  u64 v = 0ULL;
  for (size_t i = 0ULL; i < 8ULL; i++) {
    v = v | (static_cast<u64>(p[i]) << (i * 8ULL));
  }
  return v;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/curve25519/curve25519.cc
//   :x25519_sc_reduce (L1093-L1150)
extern \"C\" i32 bssl_ed25519_scalar_is_canonical(const u8 *s32) {
  u64 s0 = asym_load_u64_le(s32);
  u64 s1 = asym_load_u64_le(s32 + 8);
  u64 s2 = asym_load_u64_le(s32 + 16);
  u64 s3 = asym_load_u64_le(s32 + 24);
  u64 l0 = 0x5812631a5cf5d3edULL;
  u64 l1 = 0x14def9dea2f79cd6ULL;
  u64 l2 = 0x0000000000000000ULL;
  u64 l3 = 0x1000000000000000ULL;
  if (s3 != l3) return (s3 < l3) ? 1 : 0;
  if (s2 != l2) return (s2 < l2) ? 1 : 0;
  if (s1 != l1) return (s1 < l1) ? 1 : 0;
  return (s0 < l0) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/curve25519/curve25519.cc
//   :ED25519_verify (L2041-L2070)
static i32 asym_sha512_3part(u8 *out64, const CRYPTO_IVEC *vecs) {
  u64 k512[80];
  u64 w128[16];
  u8 sha_ctx[208];
  u8 out_loc[64];
  sha512_init_k(reinterpret_cast<u8 *>(&k512[0]));
  i32 rc = SHA512_Init(&sha_ctx[0]);
  if (rc != 0) {
    for (size_t i = 0ULL; i < 3ULL; i++) {
      if (vecs[i].len > 0ULL &&
          SHA512_Update(&sha_ctx[0], vecs[i].in, vecs[i].len, &k512[0], &w128[0]) == 0) {
        rc = 0;
        break;
      }
    }
  }
  if (rc != 0) {
    rc = SHA512_Final(&out_loc[0], &sha_ctx[0], &k512[0], &w128[0]);
    if (rc != 0) bssl_memcpy_u8(out64, &out_loc[0], 64ULL);
  }
  bssl_memzero_u8(&out_loc[0], 64ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&k512[0]), 640ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&w128[0]), 128ULL);
  bssl_memzero_u8(&sha_ctx[0], 208ULL);
  return rc;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/curve25519/curve25519.cc
//   :ED25519_verify (L2041-L2070)
// -- intentional deviation [BSSL-DEV-007]: Ed25519 signature subset
extern \"C\" i32 bssl_ed25519_verify(const u8 *pub32, const u8 *msg,
                                     size_t msg_len, const u8 *sig64) {
  if (pub32 == nullptr || sig64 == nullptr) return 0;
  if (msg_len > 0ULL && msg == nullptr) return 0;
  if (bssl_ed25519_scalar_is_canonical(sig64 + 32) == 0) return 0;
  u8 a_ext[128];
  u8 r_ext[128];
  u8 ka_ext[128];
  u8 rhs_ext[128];
  u8 h64[64];
  u8 k32[32];
  u8 lhs_enc[32];
  u8 rhs_enc[32];
  u8 dummy = 0u;
  if (ed25519_point_decode_bytes(pub32, 32ULL, &dummy, 0ULL, &a_ext[0], 128ULL) != 1ULL) {
    return 0;
  }
  if (ed25519_point_decode_bytes(sig64, 32ULL, &dummy, 0ULL, &r_ext[0], 128ULL) != 1ULL) {
    return 0;
  }
  CRYPTO_IVEC hv[3];
  hv[0].in = sig64; hv[0].len = 32ULL;
  hv[1].in = pub32; hv[1].len = 32ULL;
  hv[2].in = msg; hv[2].len = msg_len;
  if (asym_sha512_3part(&h64[0], &hv[0]) == 0) return 0;
  if (ed25519_scalar_reduce_bytes(&h64[0], 64ULL, &dummy, 0ULL, &k32[0], 32ULL) != 1ULL) {
    return 0;
  }
  if (ed25519_scalarmult_base_bytes(sig64 + 32, 32ULL, &dummy, 0ULL,
                                    &lhs_enc[0], 32ULL) != 1ULL) {
    return 0;
  }
  if (ed25519_scalarmult_bytes(&k32[0], 32ULL, &a_ext[0], 128ULL, &ka_ext[0], 128ULL) != 1ULL) {
    return 0;
  }
  if (ed25519_point_add_bytes(&r_ext[0], 128ULL, &ka_ext[0], 128ULL,
                              &rhs_ext[0], 128ULL) != 1ULL) {
    return 0;
  }
  if (ed25519_encode_point_bytes(&rhs_ext[0], 128ULL, &dummy, 0ULL,
                                 &rhs_enc[0], 32ULL) != 1ULL) {
    return 0;
  }
  u64 eq = bssl_ct_memeq(&lhs_enc[0], &rhs_enc[0], 32ULL);
  return (eq == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/curve25519/curve25519.cc
//   :ED25519_sign (L2031-L2040)
extern \"C\" i32 bssl_ed25519_sign(const u8 *priv_seed32, const u8 *msg,
                                   size_t msg_len, u8 *out_sig64) {
  if (priv_seed32 == nullptr || out_sig64 == nullptr) return 0;
  if (msg_len > 0ULL && msg == nullptr) return 0;
  u8 az[64];
  u8 a32[32];
  u8 pub32[32];
  u8 r_hash[64];
  u8 r32[32];
  u8 k_hash[64];
  u8 bc64[64];
  u8 k32[32];
  u8 sig_r[32];
  u8 sig_s[32];
  u8 dummy = 0u;
  i32 ok = 1;
  CRYPTO_IVEC azv[3];
  azv[0].in = priv_seed32; azv[0].len = 32ULL;
  azv[1].in = &dummy; azv[1].len = 0ULL;
  azv[2].in = &dummy; azv[2].len = 0ULL;
  if (asym_sha512_3part(&az[0], &azv[0]) == 0) ok = 0;
  if (ok != 0) {
    bssl_memcpy_u8(&a32[0], &az[0], 32ULL);
    a32[0] = a32[0] & 0xf8u;
    a32[31] = (a32[31] & 0x7fu) | 0x40u;
    if (ed25519_derive_pubkey_bytes(&az[0], 32ULL, &dummy, 0ULL, &pub32[0], 32ULL) != 1ULL) {
      ok = 0;
    }
  }
  if (ok != 0) {
    CRYPTO_IVEC rv[3];
    rv[0].in = &az[32]; rv[0].len = 32ULL;
    rv[1].in = msg; rv[1].len = msg_len;
    rv[2].in = &dummy; rv[2].len = 0ULL;
    if (asym_sha512_3part(&r_hash[0], &rv[0]) == 0 ||
        ed25519_scalar_reduce_bytes(&r_hash[0], 64ULL, &dummy, 0ULL, &r32[0], 32ULL) != 1ULL ||
        ed25519_scalarmult_base_bytes(&r32[0], 32ULL, &dummy, 0ULL, &sig_r[0], 32ULL) != 1ULL) {
      ok = 0;
    }
  }
  if (ok != 0) {
    CRYPTO_IVEC kv[3];
    kv[0].in = &sig_r[0]; kv[0].len = 32ULL;
    kv[1].in = &pub32[0]; kv[1].len = 32ULL;
    kv[2].in = msg; kv[2].len = msg_len;
    if (asym_sha512_3part(&k_hash[0], &kv[0]) == 0) ok = 0;
  }
  if (ok != 0) {
    bssl_memcpy_u8(&bc64[0], &a32[0], 32ULL);
    bssl_memcpy_u8(&bc64[32], &r32[0], 32ULL);
    if (ed25519_scalar_reduce_bytes(&k_hash[0], 64ULL, &dummy, 0ULL, &k32[0], 32ULL) != 1ULL ||
        ed25519_scalar_muladd_bytes(&k32[0], 32ULL, &bc64[0], 64ULL,
                                    &sig_s[0], 32ULL) != 1ULL) {
      ok = 0;
    }
  }
  if (ok != 0) {
    bssl_memcpy_u8(out_sig64, &sig_r[0], 32ULL);
    bssl_memcpy_u8(out_sig64 + 32, &sig_s[0], 32ULL);
  }
  bssl_memzero_u8(&sig_r[0], 32ULL);
  bssl_memzero_u8(&sig_s[0], 32ULL);
  bssl_memzero_u8(&az[0], 64ULL);
  bssl_memzero_u8(&a32[0], 32ULL);
  bssl_memzero_u8(&pub32[0], 32ULL);
  bssl_memzero_u8(&r_hash[0], 64ULL);
  bssl_memzero_u8(&r32[0], 32ULL);
  bssl_memzero_u8(&k_hash[0], 64ULL);
  bssl_memzero_u8(&bc64[0], 64ULL);
  bssl_memzero_u8(&k32[0], 32ULL);
  return ok;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
