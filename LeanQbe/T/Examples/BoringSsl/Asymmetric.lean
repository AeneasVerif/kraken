/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.LibCrypto
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL RFC 8032 Ed25519 Sign/Verify & X.509 DER SPKI (`BoringSsl.Asymmetric`)

Composes the formally verified `Sha512` (`SHA512_Init`/`Update`/`Final`) and `Ed25519`
(`ed25519_*_bytes`) kernels to provide:
- Strict canonical scalar check (`S < L`), `bssl_ed25519_verify`, and `bssl_ed25519_sign`
  (`RFC 8032 §§5.1.6-5.1.7`, matching BoringSSL `ED25519_verify` / `ED25519_sign`).
- Strict ASN.1 DER TLV parser (`bssl_der_get_tlv`) and X.509 v3 `Certificate` SPKI
  extractor + signature verifier (`bssl_x509_extract_ed25519_cert`) for OID `1.3.101.112`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Asymmetric

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.LibCrypto

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_asym "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len);
i32 bssl_cbs_get_u8(CBS *cbs, u8 *out);
i32 bssl_cbs_get_bytes(CBS *cbs, CBS *out, size_t n);
void sha512_init_k(u8 *k640);
i32 SHA512_Init(u8 *sha208);
i32 SHA512_Update(u8 *sha208, const u8 *data, size_t len, const u64 *k640, u64 *w128);
i32 SHA512_Final(u8 *out64, u8 *sha208, const u64 *k640, u64 *w128);
u64 ed25519_point_decode_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                               u8 *pout, u64 lout);
u64 ed25519_encode_point_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                               u8 *pout, u64 lout);
u64 ed25519_point_add_bytes(const u8 *p0, u64 l0, const u8 *p1, u64 l1,
                            u8 *pout, u64 lout);
u64 ed25519_scalarmult_bytes(const u8 *ps, u64 ls, const u8 *pt, u64 lt,
                             u8 *pout, u64 lout);
u64 ed25519_scalarmult_base_bytes(const u8 *ps, u64 ls, const u8 *u0, u64 l0,
                                  u8 *pout, u64 lout);
u64 ed25519_derive_pubkey_bytes(const u8 *ph, u64 lh, const u8 *u0, u64 l0,
                                u8 *pout, u64 lout);
u64 ed25519_scalar_reduce_bytes(const u8 *pin, u64 lin, const u8 *u0, u64 l0,
                                u8 *pout, u64 lout);
u64 ed25519_scalar_muladd_bytes(const u8 *pa, u64 la, const u8 *pbc, u64 lbc,
                                u8 *pout, u64 lout);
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

// ---- Strict ASN.1 DER TLV & X.509 v3 Ed25519 SPKI Parser ----
// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc:CBS_get_asn1 (L500-L520)
extern \"C\" i32 bssl_der_get_tlv(CBS *cbs, u8 expected_tag, CBS *out) {
  if (cbs == nullptr || out == nullptr || cbs->data == nullptr) return 0;
  if (cbs->len < 2ULL || cbs->data[0] != expected_tag) return 0;
  u8 len0 = cbs->data[1];
  size_t hdr = 2ULL;
  size_t len = 0ULL;
  if (len0 < 0x80u) {
    len = static_cast<size_t>(len0);
  } else if (len0 == 0x81u) {
    if (cbs->len < 3ULL || cbs->data[2] < 0x80u) return 0;
    len = static_cast<size_t>(cbs->data[2]);
    hdr = 3ULL;
  } else if (len0 == 0x82u) {
    if (cbs->len < 4ULL) return 0;
    len = (static_cast<size_t>(cbs->data[2]) << 8) | static_cast<size_t>(cbs->data[3]);
    if (len < 256ULL) return 0;
    hdr = 4ULL;
  } else {
    return 0;
  }
  if (cbs->len - hdr < len) return 0;
  out->data = cbs->data + hdr;
  out->len = len;
  cbs->data = cbs->data + hdr + len;
  cbs->len = cbs->len - (hdr + len);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x509_cmp.cc:OBJ_cmp (L1-L150)
static i32 asym_is_ed25519_alg_seq(CBS alg) {
  CBS oid;
  if (!bssl_der_get_tlv(&alg, 0x06u, &oid)) return 0;
  if (alg.len != 0ULL) return 0;
  if (oid.len != 3ULL) return 0;
  if (oid.data[0] != 0x2bu || oid.data[1] != 0x65u || oid.data[2] != 0x70u) return 0;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_x509.cc:d2i_X509 (L1-L200)
// -- local helper: check DER OID bytes equality cleanly
static i32 asym_oid_eq3(CBS oid, u8 b0, u8 b1, u8 b2) {
  return (oid.len == 3ULL && oid.data[0] == b0 && oid.data[1] == b1 &&
          oid.data[2] == b2) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_is_valid_asn1_bitstring (L674-L693)
static i32 asym_is_valid_bitstring(const CBS *bs) {
  if (bs == nullptr || bs->len == 0ULL) return 0;
  u8 unused = bs->data[0];
  if (unused > 7u) return 0;
  if (bs->len == 1ULL) return (unused == 0u) ? 1 : 0;
  u8 last = bs->data[bs->len - 1ULL];
  u8 mask = static_cast<u8>((1u << unused) - 1u);
  return ((last & mask) == 0u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_is_valid_asn1_integer (L710-L732)
static i32 asym_is_valid_der_integer(const CBS *in, i32 require_nonneg) {
  if (in == nullptr || in->len == 0ULL) return 0;
  u8 b0 = in->data[0];
  if (require_nonneg != 0 && (b0 & 0x80u) != 0u) return 0;
  if (in->len >= 2ULL) {
    u8 b1 = in->data[1];
    if (b0 == 0x00u && (b1 & 0x80u) == 0u) return 0;
    if (b0 == 0xffu && (b1 & 0x80u) != 0u) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_purp.cc
//   :x509v3_cache_extensions (L284-L308)
static i32 asym_parse_der_uint64_sat(const CBS *in, u64 *out_val) {
  if (out_val == nullptr || !asym_is_valid_der_integer(in, 1)) return 0;
  size_t off = (in->len > 1ULL && in->data[0] == 0x00u) ? 1ULL : 0ULL;
  size_t rem = in->len - off;
  if (rem > 8ULL) {
    *out_val = 0xffffffffffffffffULL;
    return 1;
  }
  u64 v = 0ULL;
  for (size_t i = off; i < in->len; i++) {
    v = (v << 8) | static_cast<u64>(in->data[i]);
  }
  *out_val = v;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_name.cc
//   :x509_parse_name (L224-L261)
static i32 asym_check_der_name(const CBS *name_in) {
  if (name_in == nullptr) return 0;
  CBS name = *name_in;
  while (name.len > 0ULL) {
    CBS rdn;
    if (!bssl_der_get_tlv(&name, 0x31u, &rdn) || rdn.len == 0ULL) return 0;
    while (rdn.len > 0ULL) {
      CBS atv;
      CBS oid;
      CBS val;
      if (!bssl_der_get_tlv(&rdn, 0x30u, &atv)) return 0;
      if (!bssl_der_get_tlv(&atv, 0x06u, &oid) || oid.len == 0ULL) return 0;
      if (atv.len < 2ULL) return 0;
      u8 vtag = atv.data[0];
      if ((vtag & 0x1fu) == 0x1fu) return 0;
      if (!bssl_der_get_tlv(&atv, vtag, &val) || atv.len != 0ULL) return 0;
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_parse_rfc5280_time_internal (L904-L1003)
static i32 asym_check_der_time(CBS *v, u8 *out14) {
  CBS t;
  if (v == nullptr || out14 == nullptr || v->len == 0ULL) return 0;
  if (v->data[0] == 0x17u) {
    if (!bssl_der_get_tlv(v, 0x17u, &t) || t.len != 13ULL) return 0;
    if (t.data[12] != 0x5au) return 0;
    for (size_t i = 0ULL; i < 12ULL; i++) {
      if (t.data[i] < 0x30u || t.data[i] > 0x39u) return 0;
    }
    if (t.data[0] >= 0x35u) {
      out14[0] = 0x31u; out14[1] = 0x39u;
    } else {
      out14[0] = 0x32u; out14[1] = 0x30u;
    }
    for (size_t i = 0ULL; i < 12ULL; i++) {
      out14[i + 2ULL] = t.data[i];
    }
  } else if (v->data[0] == 0x18u) {
    if (!bssl_der_get_tlv(v, 0x18u, &t) || t.len != 15ULL) return 0;
    if (t.data[14] != 0x5au) return 0;
    for (size_t i = 0ULL; i < 14ULL; i++) {
      if (t.data[i] < 0x30u || t.data[i] > 0x39u) return 0;
      out14[i] = t.data[i];
    }
  } else {
    return 0;
  }
  u32 y_hi = static_cast<u32>(out14[0] - 0x30u) * 10u + static_cast<u32>(out14[1] - 0x30u);
  u32 y_lo = static_cast<u32>(out14[2] - 0x30u) * 10u + static_cast<u32>(out14[3] - 0x30u);
  u32 mon = static_cast<u32>(out14[4] - 0x30u) * 10u + static_cast<u32>(out14[5] - 0x30u);
  u32 day = static_cast<u32>(out14[6] - 0x30u) * 10u + static_cast<u32>(out14[7] - 0x30u);
  u32 hour = static_cast<u32>(out14[8] - 0x30u) * 10u + static_cast<u32>(out14[9] - 0x30u);
  u32 min = static_cast<u32>(out14[10] - 0x30u) * 10u + static_cast<u32>(out14[11] - 0x30u);
  u32 sec = static_cast<u32>(out14[12] - 0x30u) * 10u + static_cast<u32>(out14[13] - 0x30u);
  if (mon < 1u || mon > 12u || day < 1u || hour > 23u || min > 59u || sec > 59u) {
    return 0;
  }
  u32 max_day = 31u;
  if (mon == 4u || mon == 6u || mon == 9u || mon == 11u) {
    max_day = 30u;
  } else if (mon == 2u) {
    u32 leap = (y_lo != 0u) ? (((y_lo & 3u) == 0u) ? 1u : 0u)
                            : (((y_hi & 3u) == 0u) ? 1u : 0u);
    max_day = (leap != 0u) ? 29u : 28u;
  }
  return (day <= max_day) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/a_time.cc
//   :ASN1_TIME_diff (L189-L199)
static i32 asym_time14_le(const u8 *a14, const u8 *b14) {
  for (size_t i = 0ULL; i < 14ULL; i++) {
    if (a14[i] < b14[i]) return 1;
    if (a14[i] > b14[i]) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_bcons.cc
//   :i2d_BASIC_CONSTRAINTS (L1-L80)
// -- intentional deviation [BSSL-DEV-008]: BC/KU/critical ext subset, no EKU/SAN
static i32 asym_check_v3_extensions(const CBS *tbs_in, u8 version,
                                    i32 cert_mode, size_t depth_below) {
  if (tbs_in == nullptr) return 0;
  CBS tbs = *tbs_in;
  if (tbs.len > 0ULL && tbs.data[0] == 0x81u) {
    CBS uid;
    if (version < 1u || !bssl_der_get_tlv(&tbs, 0x81u, &uid)) return 0;
    if (!asym_is_valid_bitstring(&uid)) return 0;
  }
  if (tbs.len > 0ULL && tbs.data[0] == 0x82u) {
    CBS uid;
    if (version < 1u || !bssl_der_get_tlv(&tbs, 0x82u, &uid)) return 0;
    if (!asym_is_valid_bitstring(&uid)) return 0;
  }
  u8 seen_bc = 0u;
  u8 bc_ca = 0u;
  u8 has_pathlen = 0u;
  u64 pathlen[1];
  pathlen[0] = 0ULL;
  u8 seen_ku = 0u;
  u8 ku_byte1 = 0u;
  if (tbs.len > 0ULL) {
    if (version != 2u) return 0;
    CBS exts_wrap;
    CBS exts_seq;
    if (!bssl_der_get_tlv(&tbs, 0xa3u, &exts_wrap) || tbs.len != 0ULL) return 0;
    if (!bssl_der_get_tlv(&exts_wrap, 0x30u, &exts_seq) || exts_wrap.len != 0ULL) return 0;
    while (exts_seq.len > 0ULL) {
      CBS ext;
      CBS oid;
      CBS val;
      if (!bssl_der_get_tlv(&exts_seq, 0x30u, &ext)) return 0;
      if (!bssl_der_get_tlv(&ext, 0x06u, &oid) || oid.len == 0ULL) return 0;
      u8 crit = 0u;
      if (ext.len > 0ULL && ext.data[0] == 0x01u) {
        CBS bcrit;
        if (!bssl_der_get_tlv(&ext, 0x01u, &bcrit) || bcrit.len != 1ULL) return 0;
        if (bcrit.data[0] == 0xffu) {
          crit = 1u;
        } else if (bcrit.data[0] != 0x00u) {
          return 0;
        }
      }
      if (!bssl_der_get_tlv(&ext, 0x04u, &val) || ext.len != 0ULL) return 0;
      if (asym_oid_eq3(oid, 0x55u, 0x1du, 0x13u)) {
        if (seen_bc != 0u) return 0;
        seen_bc = 1u;
        CBS bc;
        if (!bssl_der_get_tlv(&val, 0x30u, &bc) || val.len != 0ULL) return 0;
        if (bc.len > 0ULL && bc.data[0] == 0x01u) {
          CBS ca_b;
          if (!bssl_der_get_tlv(&bc, 0x01u, &ca_b) || ca_b.len != 1ULL) return 0;
          if (ca_b.data[0] == 0xffu) {
            bc_ca = 1u;
          } else if (ca_b.data[0] != 0x00u) {
            return 0;
          }
        }
        if (bc.len > 0ULL) {
          CBS pl;
          if (bc_ca == 0u) return 0;
          if (!bssl_der_get_tlv(&bc, 0x02u, &pl) || bc.len != 0ULL) return 0;
          if (!asym_parse_der_uint64_sat(&pl, &pathlen[0])) return 0;
          has_pathlen = 1u;
        }
      } else if (asym_oid_eq3(oid, 0x55u, 0x1du, 0x0fu)) {
        if (seen_ku != 0u) return 0;
        seen_ku = 1u;
        CBS ku_bits;
        if (!bssl_der_get_tlv(&val, 0x03u, &ku_bits) || val.len != 0ULL) return 0;
        if (!asym_is_valid_bitstring(&ku_bits) || ku_bits.len < 2ULL) return 0;
        ku_byte1 = ku_bits.data[1];
      } else {
        i32 known_crit = asym_oid_eq3(oid, 0x55u, 0x1du, 0x11u) ||
                         asym_oid_eq3(oid, 0x55u, 0x1du, 0x25u);
        if (crit != 0u && known_crit == 0) return 0;
      }
    }
  }
  if (cert_mode == 1) {
    if (bc_ca == 0u) return 0;
    if (has_pathlen != 0u && depth_below > pathlen[0]) return 0;
    if (seen_ku != 0u && (ku_byte1 & 0x04u) == 0u) return 0;
  } else if (cert_mode == 0) {
    if (seen_ku != 0u && (ku_byte1 & 0x80u) == 0u) return 0;
  } else {
    if (seen_ku != 0u) {
      u8 need = (bc_ca != 0u) ? 0x84u : 0x80u;
      if ((ku_byte1 & need) == 0u) return 0;
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_x509.cc:d2i_X509 (L1-L200)
// -- intentional deviation [BSSL-DEV-008]: Ed25519 SPKI/sig X.509 subset
static i32 asym_extract_ed25519_cert_impl(const u8 *cert_der, size_t cert_len,
                                          size_t *out_meta3, u8 *out_pub32,
                                          i32 cert_mode, size_t depth_below) {
  if (cert_der == nullptr || out_pub32 == nullptr || out_meta3 == nullptr) {
    return 0;
  }
  CBS root;
  CBS cert_seq;
  CBS tbs;
  CBS sig_alg;
  CBS sig_bits;
  bssl_cbs_init(&root, cert_der, cert_len);
  if (!bssl_der_get_tlv(&root, 0x30u, &cert_seq) || root.len != 0ULL) return 0;
  if (cert_seq.len > cert_len) return 0;
  size_t tbs_off = cert_len - cert_seq.len;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &tbs)) return 0;
  size_t tbs_end = cert_len - cert_seq.len;
  if (tbs_end <= tbs_off) return 0;
  out_meta3[0] = tbs_off;
  out_meta3[1] = tbs_end - tbs_off;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &sig_alg)) return 0;
  if (!asym_is_ed25519_alg_seq(sig_alg)) return 0;
  if (!bssl_der_get_tlv(&cert_seq, 0x03u, &sig_bits) || cert_seq.len != 0ULL) return 0;
  if (sig_bits.len != 65ULL || sig_bits.data[0] != 0u) return 0;
  size_t sig_tlv_end = cert_len - cert_seq.len;
  if (sig_tlv_end < 64ULL) return 0;
  size_t sig_off = sig_tlv_end - 64ULL;
  if (sig_off < tbs_end || sig_bits.data + 1 != cert_der + sig_off) return 0;
  out_meta3[2] = sig_off;

  u8 version = 0u;
  if (tbs.len > 0ULL && tbs.data[0] == 0xa0u) {
    CBS ver_wrap;
    CBS ver_int;
    if (!bssl_der_get_tlv(&tbs, 0xa0u, &ver_wrap)) return 0;
    if (!bssl_der_get_tlv(&ver_wrap, 0x02u, &ver_int) || ver_wrap.len != 0ULL ||
        ver_int.len != 1ULL || ver_int.data[0] > 2u) {
      return 0;
    }
    version = ver_int.data[0];
  }
  CBS serial;
  if (!bssl_der_get_tlv(&tbs, 0x02u, &serial)) return 0;
  if (!asym_is_valid_der_integer(&serial, 0)) return 0;
  CBS tbs_sig_alg;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &tbs_sig_alg)) return 0;
  if (!asym_is_ed25519_alg_seq(tbs_sig_alg)) return 0;
  CBS issuer;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &issuer)) return 0;
  if (!asym_check_der_name(&issuer)) return 0;
  if (cert_mode == 1 && issuer.len == 0ULL) return 0;
  CBS validity;
  u8 nb14[14];
  u8 na14[14];
  if (!bssl_der_get_tlv(&tbs, 0x30u, &validity)) return 0;
  if (!asym_check_der_time(&validity, &nb14[0]) ||
      !asym_check_der_time(&validity, &na14[0]) ||
      validity.len != 0ULL) {
    return 0;
  }
  if (!asym_time14_le(&nb14[0], &na14[0])) return 0;
  CBS subject;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &subject)) return 0;
  if (!asym_check_der_name(&subject)) return 0;
  if (cert_mode == 1 && subject.len == 0ULL) return 0;

  CBS spki;
  CBS spki_alg;
  CBS pk_bits;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &spki)) return 0;
  if (!bssl_der_get_tlv(&spki, 0x30u, &spki_alg)) return 0;
  if (!asym_is_ed25519_alg_seq(spki_alg)) return 0;
  if (!bssl_der_get_tlv(&spki, 0x03u, &pk_bits) || spki.len != 0ULL) return 0;
  if (pk_bits.len != 33ULL || pk_bits.data[0] != 0u) return 0;
  if (!asym_check_v3_extensions(&tbs, version, cert_mode, depth_below)) return 0;
  bssl_memcpy_u8(out_pub32, pk_bits.data + 1, 32ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_cert.cc
//   :ssl_cert_extract_issuer (L286-L307)
static i32 asym_extract_tbs_names(const u8 *cert_der, size_t cert_len,
                                  CBS *out_issuer, CBS *out_subject) {
  if (cert_der == nullptr || out_issuer == nullptr || out_subject == nullptr) {
    return 0;
  }
  CBS root;
  CBS cert_seq;
  CBS tbs;
  CBS sig_alg;
  CBS sig_bits;
  bssl_cbs_init(&root, cert_der, cert_len);
  if (!bssl_der_get_tlv(&root, 0x30u, &cert_seq) || root.len != 0ULL) return 0;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &tbs)) return 0;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &sig_alg)) return 0;
  if (!bssl_der_get_tlv(&cert_seq, 0x03u, &sig_bits) || cert_seq.len != 0ULL) return 0;
  if (tbs.len > 0ULL && tbs.data[0] == 0xa0u) {
    CBS ver_wrap;
    CBS ver_int;
    if (!bssl_der_get_tlv(&tbs, 0xa0u, &ver_wrap)) return 0;
    if (!bssl_der_get_tlv(&ver_wrap, 0x02u, &ver_int) || ver_wrap.len != 0ULL ||
        ver_int.len != 1ULL || ver_int.data[0] > 2u) {
      return 0;
    }
  }
  CBS serial;
  CBS tbs_sig_alg;
  CBS validity;
  if (!bssl_der_get_tlv(&tbs, 0x02u, &serial) || !asym_is_valid_der_integer(&serial, 0)) {
    return 0;
  }
  if (!bssl_der_get_tlv(&tbs, 0x30u, &tbs_sig_alg)) return 0;
  if (!bssl_der_get_tlv(&tbs, 0x30u, out_issuer)) return 0;
  if (!asym_check_der_name(out_issuer)) return 0;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &validity)) return 0;
  if (!bssl_der_get_tlv(&tbs, 0x30u, out_subject)) return 0;
  if (!asym_check_der_name(out_subject)) return 0;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_x509.cc:d2i_X509 (L1-L200)
// -- intentional deviation [BSSL-DEV-008]: Ed25519 SPKI/sig X.509 subset
extern \"C\" i32 bssl_x509_extract_ed25519_cert(const u8 *cert_der, size_t cert_len,
                                                size_t *out_tbs_off, size_t *out_tbs_len,
                                                u8 *out_pub32, size_t *out_sig_off) {
  if (out_tbs_off == nullptr || out_tbs_len == nullptr || out_sig_off == nullptr) return 0;
  size_t meta[3];
  meta[0] = 0ULL; meta[1] = 0ULL; meta[2] = 0ULL;
  if (!asym_extract_ed25519_cert_impl(cert_der, cert_len, &meta[0], out_pub32, 2, 0ULL)) {
    return 0;
  }
  *out_tbs_off = meta[0];
  *out_tbs_len = meta[1];
  *out_sig_off = meta[2];
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_all.cc:X509_verify (L38-L52)
extern \"C\" i32 bssl_x509_verify_ed25519_der(const u8 *cert_der, size_t cert_len,
                                              const u8 *trusted_ca_pk32,
                                              u8 *out_pub32) {
  if (trusted_ca_pk32 == nullptr || out_pub32 == nullptr) return 0;
  size_t meta[3];
  meta[0] = 0ULL; meta[1] = 0ULL; meta[2] = 0ULL;
  if (!asym_extract_ed25519_cert_impl(cert_der, cert_len, &meta[0], out_pub32, 0, 0ULL)) {
    return 0;
  }
  if (!bssl_ed25519_verify(trusted_ca_pk32, cert_der + meta[0], meta[1],
                           cert_der + meta[2])) {
    bssl_memzero_u8(out_pub32, 32ULL);
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x509_vfy.cc
//   :check_chain_extensions (L160-L213)
extern \"C\" i32 bssl_x509_verify_ed25519_ca_depth_der(const u8 *cert_der, size_t cert_len,
                                                       const u8 *trusted_ca_pk32,
                                                       u8 *out_pub32,
                                                       size_t depth_below) {
  if (trusted_ca_pk32 == nullptr || out_pub32 == nullptr) return 0;
  size_t meta[3];
  meta[0] = 0ULL; meta[1] = 0ULL; meta[2] = 0ULL;
  if (!asym_extract_ed25519_cert_impl(cert_der, cert_len, &meta[0], out_pub32,
                                      1, depth_below)) {
    return 0;
  }
  if (!bssl_ed25519_verify(trusted_ca_pk32, cert_der + meta[0], meta[1],
                           cert_der + meta[2])) {
    bssl_memzero_u8(out_pub32, 32ULL);
    return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_all.cc:X509_verify (L38-L52)
extern \"C\" i32 bssl_x509_verify_ed25519_ca_der(const u8 *cert_der, size_t cert_len,
                                                 const u8 *trusted_ca_pk32,
                                                 u8 *out_pub32) {
  return bssl_x509_verify_ed25519_ca_depth_der(cert_der, cert_len,
                                               trusted_ca_pk32, out_pub32, 0ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_cert.cc
//   :ssl_cert_matches_issuer (L309-L316)
extern \"C\" i32 bssl_x509_subject_matches_issuer(const u8 *leaf_der, size_t leaf_len,
                                                  const u8 *issuer_der, size_t issuer_len) {
  CBS leaf_iss;
  CBS leaf_subj;
  CBS iss_iss;
  CBS iss_subj;
  if (!asym_extract_tbs_names(leaf_der, leaf_len, &leaf_iss, &leaf_subj)) return 0;
  if (!asym_extract_tbs_names(issuer_der, issuer_len, &iss_iss, &iss_subj)) return 0;
  if (leaf_iss.len == 0ULL || leaf_iss.len != iss_subj.len) return 0;
  return (bssl_ct_memeq(leaf_iss.data, iss_subj.data, leaf_iss.len) == 1ULL) ? 1 : 0;
}
"

public theorem bssl_asym_no_callTables :
    bsslModNoCallTables bssl_asym_module = true := by
  t_kernel_rfl

#assert_std3 bssl_asym_no_callTables

end

end LeanQbe.T.Examples.BoringSsl.Asymmetric
