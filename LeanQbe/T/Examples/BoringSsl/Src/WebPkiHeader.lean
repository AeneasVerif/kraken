/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Frontend.C0.RodataModule
public import LeanQbe.T.Examples.BoringSsl.Src.Header
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Standalone WebPKI X.509 LP64 Struct Layouts & Constants (`BoringSsl.Src.WebPkiHeader`)

Strictly data-pure C++0 extension header (`0` theorems, `0` `Spec`/`Proof` imports) registering
`"bssl_webpki.hpp"` on top of `"bssl_tls13.hpp"` without modifying `Src/Header.lean`, and
generating `c0_record_bytes!` layout views for:
- `BSSL_UTC_TIME` (`16` B, `0` implicit padding)
- `BSSL_X509_TRUST_ANCHOR` (`104` B, `0` implicit padding)
- `BSSL_X509_PARSED` (`200` B, `0` implicit padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src

open LeanQbe.T

public section

cpp0_header! "bssl_webpki.hpp" "
#ifndef BSSL_WEBPKI_HPP
#define BSSL_WEBPKI_HPP

#include \"bssl_tls13.hpp\"

// Key / Signature algorithm discriminants for mixed Ed25519 + ECDSA-P256 chains
static constexpr u8 BSSL_KEY_TYPE_NONE = 0u;
static constexpr u8 BSSL_KEY_TYPE_ED25519 = 1u;
static constexpr u8 BSSL_KEY_TYPE_ECDSA_P256 = 2u;

// Extended Key Usage (RFC 5280 §4.2.1.12) bitmask
static constexpr u32 BSSL_EKU_SERVER_AUTH = 0x01u;
static constexpr u32 BSSL_EKU_CLIENT_AUTH = 0x02u;
static constexpr u32 BSSL_EKU_ANY = 0x04u;
static constexpr u32 BSSL_EKU_CODE_SIGN = 0x08u;
static constexpr u32 BSSL_EKU_TIME_STAMP = 0x10u;
static constexpr u32 BSSL_EKU_OCSP_SIGN = 0x20u;
static constexpr u32 BSSL_EKU_OTHER = 0x40u;

// Caller-configurable X.509 verification flags (default 0 = strict fail-closed)
static constexpr u32 BSSL_X509_V_FLAG_NO_CHECK_TIME = 0x200000u;
static constexpr u32 BSSL_X509_V_FLAG_NO_CHECK_HOSTNAME = 0x02u;
static constexpr u32 BSSL_X509_V_FLAG_STRICT_EKU = 0x04u;
static constexpr u32 BSSL_X509_V_FLAG_CLIENT_AUTH = 0x08u;

// Raised real-world wire caps (M7B-CAP-3)
static constexpr size_t BSSL_MAX_SNI_LEN = 255ULL;
static constexpr size_t BSSL_MAX_ALPN_LEN = 64ULL;
static constexpr size_t BSSL_MAX_HRR_COOKIE_LEN = 1024ULL;

// Deterministic caller-provided wall-clock UTC time (`YYYYMMDDHHMMSS`, 16 B)
struct BSSL_UTC_TIME {
  u8 time14[14];
  u8 has_time;
  u8 _pad0;
};

// Zero-heap trust anchor entry (Ed25519 or ECDSA-P256, matching X509_STORE)
struct BSSL_X509_TRUST_ANCHOR {
  u8 key_type;
  u8 has_subject;
  u8 has_pathlen;
  u8 _pad0[5];
  u64 pathlen;
  const u8 *subject_der;
  size_t subject_len;
  u8 pubkey[65];
  u8 _pad1[7];
};

// Stack-only parsed X.509 v3 certificate view (slices point into cert_der)
struct BSSL_X509_PARSED {
  size_t tbs_off;
  size_t tbs_len;
  size_t sig_off;
  size_t sig_len;
  CBS issuer;
  CBS subject;
  CBS san_seq;
  u64 pathlen;
  u32 eku_mask;
  u8 version;
  u8 sig_alg;
  u8 spki_key_type;
  u8 seen_bc;
  u8 bc_ca;
  u8 has_pathlen;
  u8 seen_ku;
  u8 ku_byte1;
  u8 seen_san;
  u8 san_critical;
  u8 seen_eku;
  u8 _pad0;
  u8 not_before[14];
  u8 not_after[14];
  u8 pubkey[65];
  u8 _pad1[3];
};

#endif
"

cpp0_record_bytes! (real_fnptr := true)
  [BSSL_UTC_TIME, BSSL_X509_TRUST_ANCHOR, BSSL_X509_PARSED] "
#include \"bssl_webpki.hpp\"

static_assert(sizeof(BSSL_UTC_TIME) == 16ULL, \"BSSL_UTC_TIME\");
static_assert(offsetof(BSSL_UTC_TIME, has_time) == 14ULL, \"BSSL_UTC_TIME.has_time\");

static_assert(sizeof(BSSL_X509_TRUST_ANCHOR) == 104ULL, \"BSSL_X509_TRUST_ANCHOR\");
static_assert(offsetof(BSSL_X509_TRUST_ANCHOR, pathlen) == 8ULL, \"TA.pathlen\");
static_assert(offsetof(BSSL_X509_TRUST_ANCHOR, subject_der) == 16ULL, \"TA.subject_der\");
static_assert(offsetof(BSSL_X509_TRUST_ANCHOR, pubkey) == 32ULL, \"TA.pubkey\");

static_assert(sizeof(BSSL_X509_PARSED) == 200ULL, \"BSSL_X509_PARSED\");
static_assert(offsetof(BSSL_X509_PARSED, issuer) == 32ULL, \"PARSED.issuer\");
static_assert(offsetof(BSSL_X509_PARSED, subject) == 48ULL, \"PARSED.subject\");
static_assert(offsetof(BSSL_X509_PARSED, san_seq) == 64ULL, \"PARSED.san_seq\");
static_assert(offsetof(BSSL_X509_PARSED, pathlen) == 80ULL, \"PARSED.pathlen\");
static_assert(offsetof(BSSL_X509_PARSED, eku_mask) == 88ULL, \"PARSED.eku_mask\");
static_assert(offsetof(BSSL_X509_PARSED, not_before) == 104ULL, \"PARSED.not_before\");
static_assert(offsetof(BSSL_X509_PARSED, not_after) == 118ULL, \"PARSED.not_after\");
static_assert(offsetof(BSSL_X509_PARSED, pubkey) == 132ULL, \"PARSED.pubkey\");
"

end

end LeanQbe.T.Examples.BoringSsl.Src
