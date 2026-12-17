/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Doit
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_der_get_tlv
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_is_valid_bitstring
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_is_valid_der_integer
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_der_uint64_sat
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_oid_eq_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_oid_eq3
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_sig_alg_seq
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_be32_lt
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_check_p256_sec1_point
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_spki_mixed
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_der_p256_scalar_to_be32
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_ecdsa_p256_sig_parse_der
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_validate_time14
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_check_der_time
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_time14_le
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_udivrem_bits
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_put_2digits
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_utc_time14_from_posix
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_check_der_name
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_is_norm_dir_tag
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_check_dir_charset
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_next_canon_byte
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_atv_val_eq_canon
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_atv
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_rdn_eq_canon
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_name_eq_canon
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_ascii_lower
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_is_alnum
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_ascii_eq_nocase
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_dns_match_rfc6125
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_parse_ipv4
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_hex_u16
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_parse_ipv6
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_validate_san_ext
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_san_matches_host
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_san_matches_ip
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_eku_ext
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_check_eku_purpose
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_der_exts_has_dup_oid
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.asym_parse_v3_extensions
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_parse_cert
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_verify_cert_sig
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_trust_anchor_from_der
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_x509_subject_matches_issuer
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.bssl_tls_check_no_dup_u16_tlv
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.chp_check_legacy_version_tls13

/-!
# M7-A2 WebPKI X.509 & TLS 1.3 Wire-Cap Verification Hub (`46/46` = 100%)

Re-exports:
- `Doit`: `46/46` WebPKI & TLS wire-cap C++0 functions verified `fnIsDoitSafe = true`
  (`t_kernel_rfl`, `#assert_std3`).
- `Basic`: 1-to-1 signature lockstep (`specs_sigs`) across all `46` `[P-Spec]` contracts.
- `Helpers`: shared `.rodata` bundle (`WebPkiRo`), `derGetTlv24` combinators, and external crypto
  callee contracts (`<= std3`, zero `public section`).
- All `46/46` Kissat-style per-function FrameCalc V2.9 leaf WP proofs (`framecalc.check true`,
  `#assert_std3`, zero `sorry`, zero warnings, zero `public section`):
  - Canonical `0x83` 24-bit DER TLV (`bssl_der_get_tlv`), BIT STRING / INTEGER / `uint64_sat`
  - Mixed Ed25519 + ECDSA-P256 SPKI, sigAlg, SEC1 curve check, & DER `Ecdsa-Sig-Value` decoding
  - Division-free DOIT-safe POSIX-to-Gregorian UTC conversion (`bssl_utc_time14_from_posix`)
  - Zero-heap streaming RFC 5280 §7.1 canonical DN & multi-ATV RDN bijection matching
  - RFC 6125 DNS wildcard, strict IPv4, RFC 4291 IPv6, SAN (`2.5.29.17`), & EKU (`2.5.29.37`)
  - Unbounded duplicate extension OID rejection & hardened v3 extension parser (`M7A-X509-1`)
  - Unified X.509 parser (`bssl_x509_parse_cert`), mixed sig verifier, trust anchor extractor,
    canonical subject-matches-issuer, & TLS 1.3 wire-cap helpers (`M7B-CAP-2`).
-/
