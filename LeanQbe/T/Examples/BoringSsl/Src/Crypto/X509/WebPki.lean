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
public import LeanQbe.T.Examples.BoringSsl.Src.WebPkiHeader
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Examples.BoringSsl.Src.WebPkiHeader
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Standalone M7-A2 WebPKI X.509 & Wire-Cap C++0 Module (`BoringSsl.Src.Crypto.X509.WebPki`)

Strictly data-pure C++0 compilation unit (`0` theorems, `0` `Spec`/`Proof` imports) elaborating
all `46` WebPKI X.509 & TLS wire-cap hardening C++0 functions from `Src_X509_patch_draft.cpp`
(`<= 6` params, `0` heap, `100%` DOIT-safe, `<= 100` cols, `// UPSTREAM:` provenance):
- Canonical `0x83` DER TLV (`bssl_der_get_tlv`), BIT STRING / INTEGER / `uint64_sat` validators
- Mixed Ed25519 + ECDSA-P256 SPKI / sigAlg / DER `Ecdsa-Sig-Value` parsers
- Division-free DOIT-safe POSIX-to-Gregorian UTC conversion (`bssl_utc_time14_from_posix`)
- Zero-heap streaming RFC 5280 §7.1 canonical DN matcher (`bssl_x509_name_eq_canon`)
- RFC 6125 DNS wildcard, strict IPv4, RFC 4291 IPv6, SAN (`2.5.29.17`), & EKU (`2.5.29.37`)
- O(n^2) duplicate ext OID rejection & hardened v3 extension parser (zero blind critical whitelist)
- Unified X.509 cert parser, mixed sig verifier, trust-anchor extractor, & O(n^2) TLS TLV dup check.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki

open LeanQbe.T

public section

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_webpki "
#include \"bssl_webpki.hpp\"

extern \"C\" {
void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
void bssl_md_sha256_init(u8 *raw_ctx);
void bssl_md_sha256_update(u8 *raw_ctx, const u8 *data, size_t len);
void bssl_md_sha256_final(u8 *out32, u8 *raw_ctx);
i32 bssl_ed25519_verify(const u8 *pub32, const u8 *msg, size_t msg_len, const u8 *sig64);
void p256_be32_swap(u8 *dst32, const u8 *src32);
u64 p256_point_on_curve(const u8 *pt_le64, u8 *ws192);
u64 p256_scalar_valid(const u8 *scalar_le32);
i32 bssl_ecdsa_p256_verify_raw(const u8 *pub_sec1_65, const u8 *digest32, const u8 *sig_rs64);
u16 hs_read_u16(const u8 *p);
}

static const u8 k_oid_ed25519[3] = {0x2bu, 0x65u, 0x70u};
static const u8 k_oid_ec_pubkey[7] = {0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x02u, 0x01u};
static const u8 k_oid_p256[8] = {0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x03u, 0x01u, 0x07u};
static const u8 k_oid_ecdsa_sha256[8] = {
    0x2au, 0x86u, 0x48u, 0xceu, 0x3du, 0x04u, 0x03u, 0x02u};
static const u8 k_oid_eku_server[8] = {
    0x2bu, 0x06u, 0x01u, 0x05u, 0x05u, 0x07u, 0x03u, 0x01u};
static const u8 k_oid_eku_client[8] = {
    0x2bu, 0x06u, 0x01u, 0x05u, 0x05u, 0x07u, 0x03u, 0x02u};
static const u8 k_oid_eku_codesign[8] = {
    0x2bu, 0x06u, 0x01u, 0x05u, 0x05u, 0x07u, 0x03u, 0x03u};
static const u8 k_oid_eku_timestamp[8] = {
    0x2bu, 0x06u, 0x01u, 0x05u, 0x05u, 0x07u, 0x03u, 0x08u};
static const u8 k_oid_eku_ocsp[8] = {
    0x2bu, 0x06u, 0x01u, 0x05u, 0x05u, 0x07u, 0x03u, 0x09u};
static const u8 k_oid_eku_any[4] = {0x55u, 0x1du, 0x25u, 0x00u};
static const u8 k_p256_prime_be[32] = {
    0xffu, 0xffu, 0xffu, 0xffu, 0x00u, 0x00u, 0x00u, 0x01u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu};
static const u8 k_mar_mdays[12] = {
    31u, 30u, 31u, 30u, 31u, 31u, 30u, 31u, 30u, 31u, 31u, 29u};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :cbs_get_any_asn1_element (L377-L444)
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
  } else if (len0 == 0x83u) {
    if (cbs->len < 5ULL) return 0;
    len = (static_cast<size_t>(cbs->data[2]) << 16) |
          (static_cast<size_t>(cbs->data[3]) << 8) |
          static_cast<size_t>(cbs->data[4]);
    if (len < 65536ULL) return 0;
    hdr = 5ULL;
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
  for (size_t i = off; i < in->len; i = i + 1ULL) {
    v = (v << 8) | static_cast<u64>(in->data[i]);
  }
  *out_val = v;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x509_cmp.cc:OBJ_cmp (L1-L150)
static i32 asym_oid_eq_bytes(const CBS *oid, const u8 *want, size_t want_len) {
  if (oid == nullptr || oid->len != want_len) return 0;
  return (bssl_ct_memeq(oid->data, want, want_len) == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x_x509.cc:d2i_X509 (L1-L200)
static i32 asym_oid_eq3(const CBS *oid, u8 b0, u8 b1, u8 b2) {
  return (oid != nullptr && oid->len == 3ULL && oid->data[0] == b0 &&
          oid->data[1] == b1 && oid->data[2] == b2) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/signature_algorithm.cc
//   :ParseSignatureAlgorithm (L213-L247)
static u8 asym_parse_sig_alg_seq(const CBS *alg_in) {
  if (alg_in == nullptr) return BSSL_KEY_TYPE_NONE;
  CBS alg = *alg_in;
  CBS oid;
  if (!bssl_der_get_tlv(&alg, 0x06u, &oid) || alg.len != 0ULL) {
    return BSSL_KEY_TYPE_NONE;
  }
  if (asym_oid_eq_bytes(&oid, &k_oid_ed25519[0], 3ULL)) return BSSL_KEY_TYPE_ED25519;
  if (asym_oid_eq_bytes(&oid, &k_oid_ecdsa_sha256[0], 8ULL)) return BSSL_KEY_TYPE_ECDSA_P256;
  return BSSL_KEY_TYPE_NONE;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/ec/oct.cc.inc
//   :ec_GFp_simple_oct2point (L1-L160)
static i32 asym_be32_lt(const u8 *a32, const u8 *b32) {
  for (size_t i = 0ULL; i < 32ULL; i = i + 1ULL) {
    if (a32[i] < b32[i]) return 1;
    if (a32[i] > b32[i]) return 0;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/evp/p_ec.cc:eckey_pub_decode (L79-L113)
static i32 asym_check_p256_sec1_point(const u8 *sec1_65) {
  if (sec1_65 == nullptr || sec1_65[0] != 0x04u) return 0;
  if (!asym_be32_lt(sec1_65 + 1, &k_p256_prime_be[0])) return 0;
  if (!asym_be32_lt(sec1_65 + 33, &k_p256_prime_be[0])) return 0;
  u8 pt_le[64];
  u8 ws[192];
  p256_be32_swap(&pt_le[0], sec1_65 + 1);
  p256_be32_swap(&pt_le[32], sec1_65 + 33);
  u64 ok = p256_point_on_curve(&pt_le[0], &ws[0]);
  bssl_memzero_u8(&pt_le[0], 64ULL);
  bssl_memzero_u8(&ws[0], 192ULL);
  return (ok == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_signed_data.cc
//   :ParsePublicKey (L151-L169)
static i32 asym_parse_spki_mixed(const CBS *spki_in, u8 *out_key_type, u8 *out_pub65) {
  if (spki_in == nullptr || out_key_type == nullptr || out_pub65 == nullptr) return 0;
  CBS spki = *spki_in;
  CBS alg;
  CBS pk_bits;
  if (!bssl_der_get_tlv(&spki, 0x30u, &alg)) return 0;
  if (!bssl_der_get_tlv(&spki, 0x03u, &pk_bits) || spki.len != 0ULL) return 0;
  CBS alg_oid;
  if (!bssl_der_get_tlv(&alg, 0x06u, &alg_oid)) return 0;
  if (asym_oid_eq_bytes(&alg_oid, &k_oid_ed25519[0], 3ULL)) {
    if (alg.len != 0ULL) return 0;
    if (pk_bits.len != 33ULL || pk_bits.data[0] != 0u) return 0;
    bssl_memzero_u8(out_pub65, 65ULL);
    bssl_memcpy_u8(out_pub65, pk_bits.data + 1, 32ULL);
    *out_key_type = BSSL_KEY_TYPE_ED25519;
    return 1;
  }
  if (asym_oid_eq_bytes(&alg_oid, &k_oid_ec_pubkey[0], 7ULL)) {
    CBS curve_oid;
    if (!bssl_der_get_tlv(&alg, 0x06u, &curve_oid) || alg.len != 0ULL) return 0;
    if (!asym_oid_eq_bytes(&curve_oid, &k_oid_p256[0], 8ULL)) return 0;
    if (pk_bits.len != 66ULL || pk_bits.data[0] != 0u) return 0;
    if (!asym_check_p256_sec1_point(pk_bits.data + 1)) return 0;
    bssl_memcpy_u8(out_pub65, pk_bits.data + 1, 65ULL);
    *out_key_type = BSSL_KEY_TYPE_ECDSA_P256;
    return 1;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/ecdsa/ecdsa_asn1.cc
//   :ecdsa_sig_to_fixed (L55-L75)
static i32 asym_der_p256_scalar_to_be32(const CBS *in, u8 *out32) {
  if (!asym_is_valid_der_integer(in, 1)) return 0;
  size_t off = (in->len > 1ULL && in->data[0] == 0x00u) ? 1ULL : 0ULL;
  size_t mag = in->len - off;
  if (mag == 0ULL || mag > 32ULL) return 0;
  size_t pad = 32ULL - mag;
  if (pad > 0ULL) bssl_memzero_u8(out32, pad);
  bssl_memcpy_u8(out32 + pad, in->data + off, mag);
  u8 le32[32];
  p256_be32_swap(&le32[0], out32);
  u64 valid = p256_scalar_valid(&le32[0]);
  bssl_memzero_u8(&le32[0], 32ULL);
  return (valid == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/ecdsa/ecdsa_asn1.cc
//   :ECDSA_verify (L111-L141)
extern \"C\" i32 bssl_ecdsa_p256_sig_parse_der(const u8 *sig_der, size_t sig_len,
                                               u8 *out_rs64) {
  if (sig_der == nullptr || out_rs64 == nullptr || sig_len < 8ULL || sig_len > 72ULL) {
    return 0;
  }
  CBS outer;
  CBS seq;
  CBS r_cbs;
  CBS s_cbs;
  bssl_cbs_init(&outer, sig_der, sig_len);
  if (!bssl_der_get_tlv(&outer, 0x30u, &seq) || outer.len != 0ULL) return 0;
  if (!bssl_der_get_tlv(&seq, 0x02u, &r_cbs)) return 0;
  if (!bssl_der_get_tlv(&seq, 0x02u, &s_cbs) || seq.len != 0ULL) return 0;
  if (!asym_der_p256_scalar_to_be32(&r_cbs, out_rs64)) return 0;
  if (!asym_der_p256_scalar_to_be32(&s_cbs, out_rs64 + 32)) return 0;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/posix_time.cc
//   :is_valid_date (L36-L73)
static i32 asym_validate_time14(const u8 *t14) {
  if (t14 == nullptr) return 0;
  for (size_t i = 0ULL; i < 14ULL; i = i + 1ULL) {
    if (t14[i] < 0x30u || t14[i] > 0x39u) return 0;
  }
  u32 y_hi = static_cast<u32>(t14[0] - 0x30u) * 10u + static_cast<u32>(t14[1] - 0x30u);
  u32 y_lo = static_cast<u32>(t14[2] - 0x30u) * 10u + static_cast<u32>(t14[3] - 0x30u);
  u32 mon = static_cast<u32>(t14[4] - 0x30u) * 10u + static_cast<u32>(t14[5] - 0x30u);
  u32 day = static_cast<u32>(t14[6] - 0x30u) * 10u + static_cast<u32>(t14[7] - 0x30u);
  u32 hour = static_cast<u32>(t14[8] - 0x30u) * 10u + static_cast<u32>(t14[9] - 0x30u);
  u32 min = static_cast<u32>(t14[10] - 0x30u) * 10u + static_cast<u32>(t14[11] - 0x30u);
  u32 sec = static_cast<u32>(t14[12] - 0x30u) * 10u + static_cast<u32>(t14[13] - 0x30u);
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

// UPSTREAM: third_party/openssl/boringssl/src/crypto/bytestring/cbs.cc
//   :CBS_parse_rfc5280_time_internal (L904-L1003)
static i32 asym_check_der_time(CBS *v, u8 *out14) {
  CBS t;
  if (v == nullptr || out14 == nullptr || v->len == 0ULL) return 0;
  if (v->data[0] == 0x17u) {
    if (!bssl_der_get_tlv(v, 0x17u, &t) || t.len != 13ULL) return 0;
    if (t.data[12] != 0x5au) return 0;
    for (size_t i = 0ULL; i < 12ULL; i = i + 1ULL) {
      if (t.data[i] < 0x30u || t.data[i] > 0x39u) return 0;
    }
    if (t.data[0] >= 0x35u) {
      out14[0] = 0x31u; out14[1] = 0x39u;
    } else {
      out14[0] = 0x32u; out14[1] = 0x30u;
    }
    for (size_t i = 0ULL; i < 12ULL; i = i + 1ULL) {
      out14[i + 2ULL] = t.data[i];
    }
  } else if (v->data[0] == 0x18u) {
    if (!bssl_der_get_tlv(v, 0x18u, &t) || t.len != 15ULL) return 0;
    if (t.data[14] != 0x5au) return 0;
    for (size_t i = 0ULL; i < 14ULL; i = i + 1ULL) {
      out14[i] = t.data[i];
    }
  } else {
    return 0;
  }
  return asym_validate_time14(out14);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/a_time.cc
//   :ASN1_TIME_diff (L189-L199)
static i32 asym_time14_le(const u8 *a14, const u8 *b14) {
  for (size_t i = 0ULL; i < 14ULL; i = i + 1ULL) {
    if (a14[i] < b14[i]) return 1;
    if (a14[i] > b14[i]) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/posix_time.cc
//   :utc_from_posix_time (L115-L150)
static u64 asym_udivrem_bits(u64 x, u64 d, u32 bits, u64 *out_rem) {
  u64 q = 0ULL;
  u64 r = x;
  u32 b = bits;
  while (b > 0u) {
    b = b - 1u;
    u64 step = d << b;
    if (r >= step) {
      r = r - step;
      q = q | (1ULL << b);
    }
  }
  *out_rem = r;
  return q;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/posix_time.cc
//   :utc_from_posix_time (L115-L150)
static void asym_put_2digits(u8 *dst2, u64 v) {
  u64 q = 0ULL;
  u64 r = v;
  while (r >= 10ULL) {
    r = r - 10ULL;
    q = q + 1ULL;
  }
  dst2[0] = static_cast<u8>(0x30u + static_cast<u32>(q));
  dst2[1] = static_cast<u8>(0x30u + static_cast<u32>(r));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/asn1/posix_time.cc
//   :utc_from_posix_time (L115-L150)
extern \"C\" i32 bssl_utc_time14_from_posix(i64 epoch_sec, u8 *out14) {
  if (out14 == nullptr) return 0;
  if (epoch_sec < -62167219200LL || epoch_sec > 253402300799LL) return 0;
  u64 shifted = static_cast<u64>(epoch_sec + 62167219200LL);
  u64 rem_sec[1];
  rem_sec[0] = 0ULL;
  u64 days = asym_udivrem_bits(shifted, 86400ULL, 22u, &rem_sec[0]);
  u64 year = 0ULL;
  u64 mon = 1ULL;
  u64 day = 1ULL;
  if (days < 60ULL) {
    year = 0ULL;
    if (days < 31ULL) {
      mon = 1ULL;
      day = days + 1ULL;
    } else {
      mon = 2ULL;
      day = days - 30ULL;
    }
  } else {
    u64 d_mar = days - 60ULL;
    u64 r400[1];
    r400[0] = 0ULL;
    u64 c400 = asym_udivrem_bits(d_mar, 146097ULL, 5u, &r400[0]);
    u64 c100 = 0ULL;
    while (c100 < 3ULL && r400[0] >= 36524ULL) {
      r400[0] = r400[0] - 36524ULL;
      c100 = c100 + 1ULL;
    }
    u64 r4[1];
    r4[0] = 0ULL;
    u64 c4 = asym_udivrem_bits(r400[0], 1461ULL, 5u, &r4[0]);
    u64 c1 = 0ULL;
    while (c1 < 3ULL && r4[0] >= 365ULL) {
      r4[0] = r4[0] - 365ULL;
      c1 = c1 + 1ULL;
    }
    year = c400 * 400ULL + c100 * 100ULL + c4 * 4ULL + c1;
    u64 m = 0ULL;
    u64 dm = r4[0];
    while (m < 11ULL && dm >= static_cast<u64>(k_mar_mdays[m])) {
      dm = dm - static_cast<u64>(k_mar_mdays[m]);
      m = m + 1ULL;
    }
    day = dm + 1ULL;
    if (m < 10ULL) {
      mon = m + 3ULL;
    } else {
      mon = m - 9ULL;
      year = year + 1ULL;
    }
  }
  u64 y_lo[1];
  y_lo[0] = 0ULL;
  u64 y_hi = asym_udivrem_bits(year, 100ULL, 7u, &y_lo[0]);
  u64 rem_m[1];
  rem_m[0] = 0ULL;
  u64 hour = asym_udivrem_bits(rem_sec[0], 3600ULL, 5u, &rem_m[0]);
  u64 sec[1];
  sec[0] = 0ULL;
  u64 min = asym_udivrem_bits(rem_m[0], 60ULL, 6u, &sec[0]);
  asym_put_2digits(out14, y_hi);
  asym_put_2digits(out14 + 2, y_lo[0]);
  asym_put_2digits(out14 + 4, mon);
  asym_put_2digits(out14 + 6, day);
  asym_put_2digits(out14 + 8, hour);
  asym_put_2digits(out14 + 10, min);
  asym_put_2digits(out14 + 12, sec[0]);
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

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :IsNormalizableDirectoryString (L166-L184)
static i32 asym_is_norm_dir_tag(u8 tag) {
  return (tag == 0x13u || tag == 0x0cu || tag == 0x16u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :NormalizeDirectoryString (L67-L118)
static i32 asym_check_dir_charset(const CBS *s, u8 tag) {
  if (tag == 0x13u) {
    for (size_t i = 0ULL; i < s->len; i = i + 1ULL) {
      u8 c = s->data[i];
      i32 ok = (c == 0x20u) || (c >= 0x41u && c <= 0x5au) ||
               (c >= 0x61u && c <= 0x7au) || (c >= 0x27u && c <= 0x3au) ||
               (c == 0x3du) || (c == 0x3fu);
      if (ok == 0) return 0;
    }
    return 1;
  }
  if (tag == 0x16u) {
    for (size_t i = 0ULL; i < s->len; i = i + 1ULL) {
      if (s->data[i] > 0x7fu) return 0;
    }
    return 1;
  }
  return (tag == 0x0cu) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :NormalizeDirectoryString (L67-L118)
static i32 asym_next_canon_byte(const CBS *s, size_t *pos, u8 *started, u8 *out_b) {
  size_t p = *pos;
  if (*started == 0u) {
    while (p < s->len && s->data[p] == 0x20u) p = p + 1ULL;
    *started = 1u;
  }
  if (p >= s->len) {
    *pos = p;
    return 0;
  }
  u8 c = s->data[p];
  if (c == 0x20u) {
    while (p < s->len && s->data[p] == 0x20u) p = p + 1ULL;
    *pos = p;
    if (p >= s->len) return 0;
    *out_b = 0x20u;
    return 1;
  }
  *pos = p + 1ULL;
  if (c >= 0x41u && c <= 0x5au) c = static_cast<u8>(c + 0x20u);
  *out_b = c;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :VerifyValueMatch (L187-L205)
static i32 asym_atv_val_eq_canon(const CBS *a, u8 tag_a, const CBS *b, u8 tag_b) {
  if (asym_is_norm_dir_tag(tag_a) && asym_is_norm_dir_tag(tag_b)) {
    if (!asym_check_dir_charset(a, tag_a) || !asym_check_dir_charset(b, tag_b)) {
      return 0;
    }
    size_t pa = 0ULL;
    size_t pb = 0ULL;
    u8 sa = 0u;
    u8 sb = 0u;
    u8 ba = 0u;
    u8 bb = 0u;
    while (1) {
      i32 ha = asym_next_canon_byte(a, &pa, &sa, &ba);
      i32 hb = asym_next_canon_byte(b, &pb, &sb, &bb);
      if (ha != hb) return 0;
      if (ha == 0) return 1;
      if (ba != bb) return 0;
    }
  }
  if (tag_a != tag_b || a->len != b->len) return 0;
  if (a->len == 0ULL) return 1;
  return (bssl_ct_memeq(a->data, b->data, a->len) == 1ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :VerifyRdnMatch (L210-L249)
static i32 asym_parse_atv(CBS *rdn, CBS *out_oid, u8 *out_tag, CBS *out_val) {
  CBS atv;
  if (!bssl_der_get_tlv(rdn, 0x30u, &atv)) return 0;
  if (!bssl_der_get_tlv(&atv, 0x06u, out_oid) || out_oid->len == 0ULL) return 0;
  if (atv.len < 2ULL) return 0;
  u8 vtag = atv.data[0];
  if ((vtag & 0x1fu) == 0x1fu) return 0;
  if (!bssl_der_get_tlv(&atv, vtag, out_val) || atv.len != 0ULL) return 0;
  *out_tag = vtag;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :VerifyRdnMatch (L210-L249)
static i32 asym_rdn_eq_canon(const CBS *rdn_a_in, const CBS *rdn_b_in) {
  CBS ca = *rdn_a_in;
  CBS cb = *rdn_b_in;
  size_t na = 0ULL;
  size_t nb = 0ULL;
  CBS tmp;
  while (ca.len > 0ULL) {
    if (!bssl_der_get_tlv(&ca, 0x30u, &tmp)) return 0;
    na = na + 1ULL;
  }
  while (cb.len > 0ULL) {
    if (!bssl_der_get_tlv(&cb, 0x30u, &tmp)) return 0;
    nb = nb + 1ULL;
  }
  if (na == 0ULL || na != nb || na > 64ULL) return 0;
  u64 used_b = 0ULL;
  CBS iter_a = *rdn_a_in;
  while (iter_a.len > 0ULL) {
    CBS oid_a;
    CBS val_a;
    u8 tag_a = 0u;
    if (!asym_parse_atv(&iter_a, &oid_a, &tag_a, &val_a)) return 0;
    CBS iter_b = *rdn_b_in;
    size_t idx_b = 0ULL;
    i32 matched = 0;
    while (iter_b.len > 0ULL) {
      CBS oid_b;
      CBS val_b;
      u8 tag_b = 0u;
      if (!asym_parse_atv(&iter_b, &oid_b, &tag_b, &val_b)) return 0;
      u64 bit = 1ULL << idx_b;
      if ((used_b & bit) == 0ULL && oid_a.len == oid_b.len &&
          bssl_ct_memeq(oid_a.data, oid_b.data, oid_a.len) == 1ULL &&
          asym_atv_val_eq_canon(&val_a, tag_a, &val_b, tag_b) == 1) {
        used_b = used_b | bit;
        matched = 1;
        break;
      }
      idx_b = idx_b + 1ULL;
    }
    if (matched == 0) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_name_match.cc
//   :VerifyNameMatch (L271-L317)
extern \"C\" i32 bssl_x509_name_eq_canon(const CBS *a_seq, const CBS *b_seq) {
  if (a_seq == nullptr || b_seq == nullptr) return 0;
  CBS a = *a_seq;
  CBS b = *b_seq;
  while (a.len > 0ULL && b.len > 0ULL) {
    CBS rdn_a;
    CBS rdn_b;
    if (!bssl_der_get_tlv(&a, 0x31u, &rdn_a) || rdn_a.len == 0ULL) return 0;
    if (!bssl_der_get_tlv(&b, 0x31u, &rdn_b) || rdn_b.len == 0ULL) return 0;
    if (!asym_rdn_eq_canon(&rdn_a, &rdn_b)) return 0;
  }
  return (a.len == 0ULL && b.len == 0ULL) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :equal_nocase (L195-L218)
static u8 asym_ascii_lower(u8 c) {
  return (c >= 0x41u && c <= 0x5au) ? static_cast<u8>(c + 0x20u) : c;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :equal_nocase (L195-L218)
static i32 asym_is_alnum(u8 c) {
  return ((c >= 0x30u && c <= 0x39u) || (c >= 0x41u && c <= 0x5au) ||
          (c >= 0x61u && c <= 0x7au)) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :equal_nocase (L195-L218)
static i32 asym_ascii_eq_nocase(const u8 *a, const u8 *b, size_t n) {
  for (size_t i = 0ULL; i < n; i = i + 1ULL) {
    if (a[i] == 0u || a[i] > 0x7fu || b[i] == 0u || b[i] > 0x7fu) return 0;
    if (asym_ascii_lower(a[i]) != asym_ascii_lower(b[i])) return 0;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :equal_wildcard (L258-L382)
extern \"C\" i32 bssl_x509_dns_match_rfc6125(const u8 *pat, size_t pat_len,
                                             const u8 *host, size_t host_len) {
  if (pat == nullptr || host == nullptr || pat_len == 0ULL || host_len == 0ULL) {
    return 0;
  }
  if (pat_len > 255ULL || host_len > 255ULL) return 0;
  for (size_t i = 0ULL; i < host_len; i = i + 1ULL) {
    u8 c = host[i];
    if (c == 0u || c > 0x7fu || c == 0x2au) return 0;
  }
  i32 has_star = 0;
  for (size_t i = 0ULL; i < pat_len; i = i + 1ULL) {
    u8 c = pat[i];
    if (c == 0u || c > 0x7fu) return 0;
    if (c == 0x2au) has_star = 1;
  }
  if (has_star == 0) {
    if (pat_len != host_len) return 0;
    return asym_ascii_eq_nocase(pat, host, pat_len);
  }
  if (pat_len < 5ULL || pat[0] != 0x2au || pat[1] != 0x2eu) return 0;
  size_t dots = 1ULL;
  size_t lbl_len = 0ULL;
  u8 prev = 0x2eu;
  for (size_t i = 2ULL; i < pat_len; i = i + 1ULL) {
    u8 c = pat[i];
    if (c == 0x2au) return 0;
    if (c == 0x2eu) {
      if (lbl_len == 0ULL || prev == 0x2du) return 0;
      dots = dots + 1ULL;
      lbl_len = 0ULL;
      prev = c;
    } else if (asym_is_alnum(c)) {
      lbl_len = lbl_len + 1ULL;
      if (lbl_len > 63ULL) return 0;
      prev = c;
    } else if (c == 0x2du) {
      if (lbl_len == 0ULL) return 0;
      lbl_len = lbl_len + 1ULL;
      if (lbl_len > 63ULL) return 0;
      prev = c;
    } else {
      return 0;
    }
  }
  if (lbl_len == 0ULL || prev == 0x2du || dots < 2ULL) return 0;
  size_t dot = 0ULL;
  while (dot < host_len && host[dot] != 0x2eu) {
    u8 c = host[dot];
    if (!asym_is_alnum(c) && c != 0x2du) return 0;
    dot = dot + 1ULL;
  }
  if (dot == 0ULL || dot > 63ULL || dot >= host_len) return 0;
  if (host[0] == 0x2du || host[dot - 1ULL] == 0x2du) return 0;
  size_t sfx_len = pat_len - 1ULL;
  if (host_len - dot != sfx_len) return 0;
  return asym_ascii_eq_nocase(pat + 1, host + dot, sfx_len);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :ipv4_from_asc (L510-L553)
extern \"C\" i32 bssl_x509_parse_ipv4(const u8 *s, size_t len, u8 *out4) {
  if (s == nullptr || out4 == nullptr || len < 7ULL || len > 15ULL) return 0;
  size_t pos = 0ULL;
  for (size_t part = 0ULL; part < 4ULL; part = part + 1ULL) {
    if (part > 0ULL) {
      if (pos >= len || s[pos] != 0x2eu) return 0;
      pos = pos + 1ULL;
    }
    if (pos >= len || s[pos] < 0x30u || s[pos] > 0x39u) return 0;
    u32 val = 0u;
    size_t digits = 0ULL;
    while (pos < len && s[pos] >= 0x30u && s[pos] <= 0x39u) {
      if (digits > 0ULL && val == 0u) return 0;
      val = val * 10u + static_cast<u32>(s[pos] - 0x30u);
      if (val > 255u) return 0;
      pos = pos + 1ULL;
      digits = digits + 1ULL;
    }
    out4[part] = static_cast<u8>(val);
  }
  return (pos == len) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :ipv6_hex (L567-L582)
static i32 asym_parse_hex_u16(const u8 *s, size_t len, u16 *out) {
  if (len == 0ULL || len > 4ULL) return 0;
  u16 v = 0u;
  for (size_t i = 0ULL; i < len; i = i + 1ULL) {
    u8 c = s[i];
    u16 d = 0u;
    if (c >= 0x30u && c <= 0x39u) d = static_cast<u16>(c - 0x30u);
    else if (c >= 0x41u && c <= 0x46u) d = static_cast<u16>(c - 0x41u + 10u);
    else if (c >= 0x61u && c <= 0x66u) d = static_cast<u16>(c - 0x61u + 10u);
    else return 0;
    v = static_cast<u16>((v << 4) | d);
  }
  *out = v;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :ipv6_from_asc (L584-L688)
extern \"C\" i32 bssl_x509_parse_ipv6(const u8 *s, size_t len, u8 *out16) {
  if (s == nullptr || out16 == nullptr || len < 2ULL || len > 45ULL) return 0;
  u8 head[16];
  u8 tail[16];
  size_t hlen = 0ULL;
  size_t tlen = 0ULL;
  u8 seen_dc = 0u;
  u8 first = 1u;
  size_t pos = 0ULL;
  if (s[0] == 0x3au) {
    if (s[1] != 0x3au) return 0;
    seen_dc = 1u;
    pos = 2ULL;
    if (pos == len) {
      bssl_memzero_u8(out16, 16ULL);
      return 1;
    }
  }
  while (pos < len) {
    if (first == 0u) {
      if (s[pos] != 0x3au) return 0;
      pos = pos + 1ULL;
      if (pos >= len) return 0;
      if (s[pos] == 0x3au) {
        if (seen_dc != 0u) return 0;
        seen_dc = 1u;
        pos = pos + 1ULL;
        if (pos == len) break;
      }
    }
    first = 0u;
    size_t tstart = pos;
    i32 has_dot = 0;
    while (pos < len && s[pos] != 0x3au) {
      if (s[pos] == 0x2eu) has_dot = 1;
      pos = pos + 1ULL;
    }
    size_t tok_len = pos - tstart;
    if (tok_len == 0ULL) return 0;
    if (has_dot != 0) {
      if (pos != len || hlen + tlen + 4ULL > 16ULL) return 0;
      u8 v4[4];
      if (!bssl_x509_parse_ipv4(s + tstart, tok_len, &v4[0])) return 0;
      if (seen_dc == 0u) {
        bssl_memcpy_u8(&head[hlen], &v4[0], 4ULL);
        hlen = hlen + 4ULL;
      } else {
        bssl_memcpy_u8(&tail[tlen], &v4[0], 4ULL);
        tlen = tlen + 4ULL;
      }
      break;
    }
    if (hlen + tlen + 2ULL > 16ULL) return 0;
    u16 w = 0u;
    if (!asym_parse_hex_u16(s + tstart, tok_len, &w)) return 0;
    if (seen_dc == 0u) {
      head[hlen] = static_cast<u8>((w >> 8) & 0xffu);
      head[hlen + 1ULL] = static_cast<u8>(w & 0xffu);
      hlen = hlen + 2ULL;
    } else {
      tail[tlen] = static_cast<u8>((w >> 8) & 0xffu);
      tail[tlen + 1ULL] = static_cast<u8>(w & 0xffu);
      tlen = tlen + 2ULL;
    }
  }
  if (seen_dc == 0u) {
    if (hlen != 16ULL) return 0;
    bssl_memcpy_u8(out16, &head[0], 16ULL);
    return 1;
  }
  if (hlen + tlen >= 16ULL) return 0;
  size_t zlen = 16ULL - (hlen + tlen);
  if (hlen > 0ULL) bssl_memcpy_u8(out16, &head[0], hlen);
  bssl_memzero_u8(out16 + hlen, zlen);
  if (tlen > 0ULL) bssl_memcpy_u8(out16 + hlen + zlen, &tail[0], tlen);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/general_names.cc
//   :ParseGeneralName (L53-L223)
static i32 asym_validate_san_ext(const CBS *val_in, CBS *out_san_seq) {
  if (val_in == nullptr || out_san_seq == nullptr) return 0;
  CBS val = *val_in;
  CBS seq;
  if (!bssl_der_get_tlv(&val, 0x30u, &seq) || val.len != 0ULL || seq.len == 0ULL) {
    return 0;
  }
  *out_san_seq = seq;
  while (seq.len > 0ULL) {
    u8 tag = seq.data[0];
    CBS gn;
    if (!bssl_der_get_tlv(&seq, tag, &gn)) return 0;
    if (tag == 0x81u || tag == 0x82u || tag == 0x86u) {
      for (size_t i = 0ULL; i < gn.len; i = i + 1ULL) {
        if (gn.data[i] > 0x7fu) return 0;
      }
    } else if (tag == 0x87u) {
      if (gn.len != 4ULL && gn.len != 16ULL) return 0;
    } else if (tag == 0xa4u) {
      CBS dn;
      if (!bssl_der_get_tlv(&gn, 0x30u, &dn) || gn.len != 0ULL) return 0;
      if (!asym_check_der_name(&dn)) return 0;
    } else if (tag == 0x88u) {
      if (gn.len == 0ULL) return 0;
    } else if (tag != 0xa0u && tag != 0xa3u && tag != 0xa5u) {
      return 0;
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :do_x509_check (L436-L504)
extern \"C\" i32 bssl_x509_san_matches_host(const CBS *san_seq_in, const u8 *host,
                                            size_t host_len) {
  if (san_seq_in == nullptr || host == nullptr || host_len == 0ULL) return 0;
  u8 ip_buf[16];
  size_t ip_len = 0ULL;
  if (bssl_x509_parse_ipv4(host, host_len, &ip_buf[0])) {
    ip_len = 4ULL;
  } else if (host_len >= 4ULL && host[0] == 0x5bu && host[host_len - 1ULL] == 0x5du &&
             bssl_x509_parse_ipv6(host + 1, host_len - 2ULL, &ip_buf[0])) {
    ip_len = 16ULL;
  } else if (bssl_x509_parse_ipv6(host, host_len, &ip_buf[0])) {
    ip_len = 16ULL;
  }
  CBS seq = *san_seq_in;
  while (seq.len > 0ULL) {
    u8 tag = seq.data[0];
    CBS gn;
    if (!bssl_der_get_tlv(&seq, tag, &gn)) return 0;
    if (ip_len != 0ULL) {
      if (tag == 0x87u && gn.len == ip_len &&
          bssl_ct_memeq(gn.data, &ip_buf[0], ip_len) == 1ULL) {
        return 1;
      }
    } else {
      if (tag == 0x82u &&
          bssl_x509_dns_match_rfc6125(gn.data, gn.len, host, host_len) == 1) {
        return 1;
      }
    }
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/v3_utl.cc
//   :X509_check_ip (L1153-L1159)
extern \"C\" i32 bssl_x509_san_matches_ip(const CBS *san_seq_in, const u8 *ip,
                                          size_t ip_len) {
  if (san_seq_in == nullptr || ip == nullptr || (ip_len != 4ULL && ip_len != 16ULL)) {
    return 0;
  }
  CBS seq = *san_seq_in;
  while (seq.len > 0ULL) {
    u8 tag = seq.data[0];
    CBS gn;
    if (!bssl_der_get_tlv(&seq, tag, &gn)) return 0;
    if (tag == 0x87u && gn.len == ip_len &&
        bssl_ct_memeq(gn.data, ip, ip_len) == 1ULL) {
      return 1;
    }
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/extended_key_usage.cc
//   :ParseEKUExtension (L24-L53)
static i32 asym_parse_eku_ext(const CBS *val_in, u32 *out_mask) {
  if (val_in == nullptr || out_mask == nullptr) return 0;
  CBS val = *val_in;
  CBS seq;
  if (!bssl_der_get_tlv(&val, 0x30u, &seq) || val.len != 0ULL || seq.len == 0ULL) {
    return 0;
  }
  u32 mask = 0u;
  while (seq.len > 0ULL) {
    CBS oid;
    if (!bssl_der_get_tlv(&seq, 0x06u, &oid) || oid.len == 0ULL) return 0;
    if (asym_oid_eq_bytes(&oid, &k_oid_eku_server[0], 8ULL)) {
      mask = mask | BSSL_EKU_SERVER_AUTH;
    } else if (asym_oid_eq_bytes(&oid, &k_oid_eku_client[0], 8ULL)) {
      mask = mask | BSSL_EKU_CLIENT_AUTH;
    } else if (asym_oid_eq_bytes(&oid, &k_oid_eku_any[0], 4ULL)) {
      mask = mask | BSSL_EKU_ANY;
    } else if (asym_oid_eq_bytes(&oid, &k_oid_eku_codesign[0], 8ULL)) {
      mask = mask | BSSL_EKU_CODE_SIGN;
    } else if (asym_oid_eq_bytes(&oid, &k_oid_eku_timestamp[0], 8ULL)) {
      mask = mask | BSSL_EKU_TIME_STAMP;
    } else if (asym_oid_eq_bytes(&oid, &k_oid_eku_ocsp[0], 8ULL)) {
      mask = mask | BSSL_EKU_OCSP_SIGN;
    } else {
      mask = mask | BSSL_EKU_OTHER;
    }
  }
  *out_mask = mask;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_certificate_chain.cc
//   :VerifyExtendedKeyUsage (L238-L499)
static i32 asym_check_eku_purpose(u8 seen_eku, u32 eku_mask, i32 is_leaf, u32 flags) {
  u32 req = ((flags & BSSL_X509_V_FLAG_CLIENT_AUTH) != 0u)
      ? BSSL_EKU_CLIENT_AUTH : BSSL_EKU_SERVER_AUTH;
  u32 strict = flags & BSSL_X509_V_FLAG_STRICT_EKU;
  if (seen_eku == 0u) {
    return (is_leaf != 0 && strict != 0u) ? 0 : 1;
  }
  if (is_leaf != 0) {
    if (strict != 0u &&
        (eku_mask & (BSSL_EKU_CODE_SIGN | BSSL_EKU_TIME_STAMP | BSSL_EKU_OCSP_SIGN)) != 0u) {
      return 0;
    }
    return ((eku_mask & req) != 0u) ? 1 : 0;
  }
  return ((eku_mask & (req | BSSL_EKU_ANY)) != 0u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/parse_certificate.cc
//   :ParseExtensions (L678-L725)
static i32 asym_der_exts_has_dup_oid(const u8 *exts_start, size_t prefix_len,
                                     const CBS *cur_oid) {
  CBS prev;
  bssl_cbs_init(&prev, exts_start, prefix_len);
  while (prev.len > 0ULL) {
    CBS pext;
    CBS poid;
    if (!bssl_der_get_tlv(&prev, 0x30u, &pext)) return 1;
    if (!bssl_der_get_tlv(&pext, 0x06u, &poid)) return 1;
    if (poid.len == cur_oid->len &&
        bssl_ct_memeq(poid.data, cur_oid->data, poid.len) == 1ULL) {
      return 1;
    }
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_certificate_chain.cc
//   :VerifyNoUnconsumedCriticalExtensions (L52-L142)
static i32 asym_parse_v3_extensions(const CBS *tbs_tail, BSSL_X509_PARSED *out) {
  if (tbs_tail == nullptr || out == nullptr) return 0;
  CBS tbs = *tbs_tail;
  if (tbs.len > 0ULL && tbs.data[0] == 0x81u) {
    CBS uid;
    if (out->version < 1u || !bssl_der_get_tlv(&tbs, 0x81u, &uid)) return 0;
    if (!asym_is_valid_bitstring(&uid)) return 0;
  }
  if (tbs.len > 0ULL && tbs.data[0] == 0x82u) {
    CBS uid;
    if (out->version < 1u || !bssl_der_get_tlv(&tbs, 0x82u, &uid)) return 0;
    if (!asym_is_valid_bitstring(&uid)) return 0;
  }
  if (tbs.len == 0ULL) return 1;
  if (out->version != 2u) return 0;
  CBS exts_wrap;
  CBS exts_seq;
  if (!bssl_der_get_tlv(&tbs, 0xa3u, &exts_wrap) || tbs.len != 0ULL) return 0;
  if (!bssl_der_get_tlv(&exts_wrap, 0x30u, &exts_seq) || exts_wrap.len != 0ULL ||
      exts_seq.len == 0ULL) {
    return 0;
  }
  const u8 *exts_start = exts_seq.data;
  size_t exts_total = exts_seq.len;
  while (exts_seq.len > 0ULL) {
    size_t prefix_len = exts_total - exts_seq.len;
    CBS ext;
    CBS oid;
    CBS val;
    if (!bssl_der_get_tlv(&exts_seq, 0x30u, &ext)) return 0;
    if (!bssl_der_get_tlv(&ext, 0x06u, &oid) || oid.len == 0ULL) return 0;
    if (asym_der_exts_has_dup_oid(exts_start, prefix_len, &oid)) return 0;
    u8 crit = 0u;
    if (ext.len > 0ULL && ext.data[0] == 0x01u) {
      CBS bcrit;
      if (!bssl_der_get_tlv(&ext, 0x01u, &bcrit) || bcrit.len != 1ULL) return 0;
      if (bcrit.data[0] == 0xffu) crit = 1u;
      else if (bcrit.data[0] != 0x00u) return 0;
    }
    if (!bssl_der_get_tlv(&ext, 0x04u, &val) || ext.len != 0ULL) return 0;
    if (asym_oid_eq3(&oid, 0x55u, 0x1du, 0x13u)) {
      out->seen_bc = 1u;
      CBS bc;
      if (!bssl_der_get_tlv(&val, 0x30u, &bc) || val.len != 0ULL) return 0;
      if (bc.len > 0ULL && bc.data[0] == 0x01u) {
        CBS ca_b;
        if (!bssl_der_get_tlv(&bc, 0x01u, &ca_b) || ca_b.len != 1ULL) return 0;
        if (ca_b.data[0] == 0xffu) out->bc_ca = 1u;
        else if (ca_b.data[0] != 0x00u) return 0;
      }
      if (bc.len > 0ULL) {
        CBS pl;
        if (out->bc_ca == 0u) return 0;
        if (!bssl_der_get_tlv(&bc, 0x02u, &pl) || bc.len != 0ULL) return 0;
        if (!asym_parse_der_uint64_sat(&pl, &out->pathlen)) return 0;
        out->has_pathlen = 1u;
      }
    } else if (asym_oid_eq3(&oid, 0x55u, 0x1du, 0x0fu)) {
      out->seen_ku = 1u;
      CBS ku_bits;
      if (!bssl_der_get_tlv(&val, 0x03u, &ku_bits) || val.len != 0ULL) return 0;
      if (!asym_is_valid_bitstring(&ku_bits) || ku_bits.len < 2ULL) return 0;
      u8 any_nz = 0u;
      for (size_t i = 1ULL; i < ku_bits.len; i = i + 1ULL) {
        any_nz = any_nz | ku_bits.data[i];
      }
      if (any_nz == 0u) return 0;
      out->ku_byte1 = ku_bits.data[1];
    } else if (asym_oid_eq3(&oid, 0x55u, 0x1du, 0x11u)) {
      if (!asym_validate_san_ext(&val, &out->san_seq)) return 0;
      out->seen_san = 1u;
      out->san_critical = crit;
    } else if (asym_oid_eq3(&oid, 0x55u, 0x1du, 0x25u)) {
      if (!asym_parse_eku_ext(&val, &out->eku_mask)) return 0;
      out->seen_eku = 1u;
    } else {
      if (crit != 0u) return 0;
    }
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/parse_certificate.cc
//   :ParseCertificate (L365-L615)
extern \"C\" i32 bssl_x509_parse_cert(const u8 *cert_der, size_t cert_len,
                                      BSSL_X509_PARSED *out) {
  if (cert_der == nullptr || out == nullptr || cert_len < 16ULL) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(out), sizeof(BSSL_X509_PARSED));
  CBS root;
  CBS cert_seq;
  CBS tbs;
  CBS outer_alg;
  CBS sig_bits;
  bssl_cbs_init(&root, cert_der, cert_len);
  if (!bssl_der_get_tlv(&root, 0x30u, &cert_seq) || root.len != 0ULL) return 0;
  if (cert_seq.len > cert_len) return 0;
  size_t tbs_off = cert_len - cert_seq.len;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &tbs)) return 0;
  size_t tbs_end = cert_len - cert_seq.len;
  if (tbs_end <= tbs_off) return 0;
  out->tbs_off = tbs_off;
  out->tbs_len = tbs_end - tbs_off;
  if (!bssl_der_get_tlv(&cert_seq, 0x30u, &outer_alg)) return 0;
  u8 sa = asym_parse_sig_alg_seq(&outer_alg);
  if (sa == BSSL_KEY_TYPE_NONE) return 0;
  out->sig_alg = sa;
  if (!bssl_der_get_tlv(&cert_seq, 0x03u, &sig_bits) || cert_seq.len != 0ULL) return 0;
  if (!asym_is_valid_bitstring(&sig_bits) || sig_bits.data[0] != 0u) return 0;
  size_t sig_raw_len = sig_bits.len - 1ULL;
  if (sa == BSSL_KEY_TYPE_ED25519) {
    if (sig_raw_len != 64ULL) return 0;
  } else {
    if (sig_raw_len < 8ULL || sig_raw_len > 72ULL) return 0;
  }
  size_t sig_off = cert_len - sig_raw_len;
  if (sig_off < tbs_end || sig_bits.data + 1 != cert_der + sig_off) return 0;
  out->sig_off = sig_off;
  out->sig_len = sig_raw_len;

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
  out->version = version;
  CBS serial;
  if (!bssl_der_get_tlv(&tbs, 0x02u, &serial) || !asym_is_valid_der_integer(&serial, 0)) {
    return 0;
  }
  CBS inner_alg;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &inner_alg)) return 0;
  if (inner_alg.len != outer_alg.len ||
      bssl_ct_memeq(inner_alg.data, outer_alg.data, outer_alg.len) != 1ULL) {
    return 0;
  }
  if (!bssl_der_get_tlv(&tbs, 0x30u, &out->issuer) || !asym_check_der_name(&out->issuer)) {
    return 0;
  }
  if (out->issuer.len == 0ULL) return 0;
  CBS validity;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &validity)) return 0;
  if (!asym_check_der_time(&validity, &out->not_before[0]) ||
      !asym_check_der_time(&validity, &out->not_after[0]) || validity.len != 0ULL) {
    return 0;
  }
  if (!asym_time14_le(&out->not_before[0], &out->not_after[0])) return 0;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &out->subject) || !asym_check_der_name(&out->subject)) {
    return 0;
  }
  CBS spki;
  if (!bssl_der_get_tlv(&tbs, 0x30u, &spki)) return 0;
  if (!asym_parse_spki_mixed(&spki, &out->spki_key_type, &out->pubkey[0])) return 0;
  if (!asym_parse_v3_extensions(&tbs, out)) return 0;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/pki/verify_signed_data.cc
//   :VerifySignedData (L171-L320)
extern \"C\" i32 bssl_x509_verify_cert_sig(const u8 *cert_der, const BSSL_X509_PARSED *cert,
                                           u8 issuer_key_type, const u8 *issuer_pub65) {
  if (cert_der == nullptr || cert == nullptr || issuer_pub65 == nullptr) return 0;
  if (cert->sig_alg != issuer_key_type) return 0;
  if (issuer_key_type == BSSL_KEY_TYPE_ED25519) {
    if (cert->sig_len != 64ULL) return 0;
    return bssl_ed25519_verify(issuer_pub65, cert_der + cert->tbs_off,
                               cert->tbs_len, cert_der + cert->sig_off);
  }
  if (issuer_key_type == BSSL_KEY_TYPE_ECDSA_P256) {
    u8 rs64[64];
    if (!bssl_ecdsa_p256_sig_parse_der(cert_der + cert->sig_off, cert->sig_len, &rs64[0])) {
      return 0;
    }
    u8 sha_ctx[112];
    u8 digest32[32];
    bssl_md_sha256_init(&sha_ctx[0]);
    bssl_md_sha256_update(&sha_ctx[0], cert_der + cert->tbs_off, cert->tbs_len);
    bssl_md_sha256_final(&digest32[0], &sha_ctx[0]);
    i32 ok = bssl_ecdsa_p256_verify_raw(issuer_pub65, &digest32[0], &rs64[0]);
    bssl_memzero_u8(&rs64[0], 64ULL);
    bssl_memzero_u8(&digest32[0], 32ULL);
    return ok;
  }
  return 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/x509/x509_lu.cc
//   :X509_STORE_add_cert (L1-L180)
extern \"C\" i32 bssl_x509_trust_anchor_from_der(const u8 *root_der, size_t root_len,
                                                 BSSL_X509_TRUST_ANCHOR *out) {
  if (root_der == nullptr || out == nullptr) return 0;
  BSSL_X509_PARSED p;
  if (!bssl_x509_parse_cert(root_der, root_len, &p)) return 0;
  if (p.subject.len == 0ULL) return 0;
  bssl_memzero_u8(reinterpret_cast<u8 *>(out), sizeof(BSSL_X509_TRUST_ANCHOR));
  out->key_type = p.spki_key_type;
  out->has_subject = 1u;
  out->has_pathlen = p.has_pathlen;
  out->pathlen = p.pathlen;
  out->subject_der = p.subject.data;
  out->subject_len = p.subject.len;
  size_t klen = (p.spki_key_type == BSSL_KEY_TYPE_ECDSA_P256) ? 65ULL : 32ULL;
  bssl_memcpy_u8(&out->pubkey[0], &p.pubkey[0], klen);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_cert.cc
//   :ssl_cert_matches_issuer (L309-L316)
extern \"C\" i32 bssl_x509_subject_matches_issuer(const u8 *leaf_der, size_t leaf_len,
                                                  const u8 *issuer_der, size_t issuer_len) {
  BSSL_X509_PARSED leaf_p;
  BSSL_X509_PARSED iss_p;
  if (!bssl_x509_parse_cert(leaf_der, leaf_len, &leaf_p)) return 0;
  if (!bssl_x509_parse_cert(issuer_der, issuer_len, &iss_p)) return 0;
  if (leaf_p.issuer.len == 0ULL || iss_p.subject.len == 0ULL) return 0;
  return bssl_x509_name_eq_canon(&leaf_p.issuer, &iss_p.subject);
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/extensions.cc
//   :tls1_check_duplicate_extensions (L60-L107)
extern \"C\" i32 bssl_tls_check_no_dup_u16_tlv(const u8 *buf, size_t len) {
  if (len == 0ULL) return 1;
  if (buf == nullptr) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
  size_t pos = 0ULL;
  while (pos < len) {
    if (len - pos < 4ULL) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    u16 cur_id = hs_read_u16(buf + pos);
    size_t cur_len = static_cast<size_t>(hs_read_u16(buf + pos + 2ULL));
    if (len - pos - 4ULL < cur_len) return -static_cast<i32>(BSSL_AD_DECODE_ERROR);
    size_t scan = 0ULL;
    while (scan < pos) {
      u16 prev_id = hs_read_u16(buf + scan);
      size_t prev_len = static_cast<size_t>(hs_read_u16(buf + scan + 2ULL));
      if (prev_id == cur_id) return -static_cast<i32>(BSSL_AD_ILLEGAL_PARAMETER);
      scan = scan + 4ULL + prev_len;
    }
    pos = pos + 4ULL + cur_len;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/handshake_server.cc
//   :negotiate_version (L91-L155)
extern \"C\" i32 chp_check_legacy_version_tls13(u16 legacy_ver) {
  return (legacy_ver == 0x0303u) ? 1 : -static_cast<i32>(BSSL_AD_PROTOCOL_VERSION);
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
