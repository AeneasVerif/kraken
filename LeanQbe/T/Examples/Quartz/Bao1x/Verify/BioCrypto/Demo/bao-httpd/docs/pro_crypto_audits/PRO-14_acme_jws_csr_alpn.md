# Cryptographic Security Audit — Slice PRO-14: `acme-min` (`jws.rs`, `csr.rs`, `alpn01.rs`, `base64url.rs`)

- **Target crate:** `crates/acme-min` (`#![no_std]`, `#![forbid(unsafe_code)]`)
- **Files audited (575 LOC):**
  - `crates/acme-min/src/jws.rs` (128 lines)
  - `crates/acme-min/src/csr.rs` (88 lines)
  - `crates/acme-min/src/alpn01.rs` (137 lines)
  - `crates/acme-min/src/base64url.rs` (222 lines)
- **Trusted reference:** Google BoringSSL (`crypto/base64/`, `crypto/asn1/`, `crypto/bytestring/`, `crypto/x509/`, `pki/`, `crypto/fipsmodule/{ec,ecdsa}/`), RFC 7515, RFC 7518, RFC 7638, RFC 8555, RFC 8737, RFC 2986, RFC 5280, RFC 4648.

## Summary

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| HIGH | 2 |
| MEDIUM | 3 |
| LOW | 3 |
| INFO | 2 |

Overall, the core ASN.1 DER structures (PKCS#10 CSR, X.509 v3 `TLS-ALPN-01` certificate, `id-pe-acmeIdentifier` critical extension with double-wrapped `OCTET STRING`, `ecdsa-with-SHA256` without NULL parameters, RFC 7638 canonical JWK key ordering, and strict unpadded `decode_url`) are well-structured and free of `unsafe` code or secret-key handling. However, there are **2 HIGH** and **3 MEDIUM** protocol/encoding conformance and input-validation bugs that can cause certificate issuance failures, RFC violations, or panics on edge-case inputs.

---

## Findings

### [HIGH-1] X.509 `CommonName` exceeds RFC 5280 `ub-common-name` (64 octets) for valid domains > 64 bytes

- **Location:** `crates/acme-min/src/alpn01.rs:25,41-51`
- **BoringSSL reference:** `crypto/asn1/a_strnid.cc:51,67` (`#define ub_common_name 64`; `{NID_commonName, 1, ub_common_name, DIRSTRING_TYPE, 0}`)
- **RFC reference:** RFC 5280 Appendix A.1 (`ub-common-name INTEGER ::= 64`), RFC 8737 Section 3

**Details & Failure Scenario:**
`build_alpn01_cert_tbs` accepts any `domain` up to 253 bytes via `validate_dns_name(domain)` (`alpn01.rs:25`, `der.rs:29`), and unconditionally writes `domain` into the `CN` attribute of both `Issuer` and `Subject` (`alpn01.rs:46-47`):
```rust
atv.write_oid(OID_COMMON_NAME);
atv.write_utf8_string(domain);
```
Any valid DNS name between 65 and 253 characters (for example, a 67-character device FQDN such as `device-0123456789abcdef.region-us-west-2.iot.production.example.com`) produces an X.509 certificate violating RFC 5280's 64-character upper bound on `CommonName`. Strict ACME CAs and X.509 linters/validators reject such certificates, permanently breaking `TLS-ALPN-01` validation for long hostnames. RFC 8737 Section 3 does not require `domain` in `CN` — only in the single `dNSName` entry of `subjectAltName`.

**Minimal Fix:**
Keep `Issuer == Subject` non-empty (RFC 5280 §4.1.2.4) while capping `CN` to `<= 64` octets:
```rust
let cn = if domain.len() <= 64 {
    domain
} else {
    "acme-tls-alpn-01"
};
// ...
atv.write_oid(OID_COMMON_NAME);
atv.write_utf8_string(cn);
```

---

### [HIGH-2] Wildcard domains accepted in `TLS-ALPN-01` (violates RFC 8737 §3) and overly permissive DNS name validation

- **Location:** `crates/acme-min/src/alpn01.rs:25`, `crates/acme-min/src/csr.rs:16-18` (calling `crates/acme-min/src/der.rs:28-38`)
- **BoringSSL reference:** `pki/general_names.cc:104-120`, `pki/verify_name_match.cc` (strict ASCII DNS label syntax; leftmost-label-only wildcard)
- **RFC reference:** RFC 8737 Section 3, RFC 1035 Section 2.3.4, RFC 1123 Section 2.1

**Details & Failure Scenario:**
Both `alpn01.rs:25` and `csr.rs:17` rely on `validate_dns_name`, which only checks `1 <= len <= 253` and `b.is_ascii_alphanumeric() || b == b'-' || b == b'.' || b == b'*'`.
1. In `alpn01.rs:25`, wildcard identifiers (`*.example.com`, `*`) are accepted and embedded into the `TLS-ALPN-01` certificate's `SAN` and `CN`. **RFC 8737 Section 3 explicitly forbids wildcard domain names in `tls-alpn-01` validation certificates.**
2. In both `alpn01.rs` and `csr.rs`, malformed DNS names such as `"*"`, `"*.*"`, `"a.*.example.com"`, `"foo*bar.com"`, `".."`, `".example.com"`, `"example.com."`, `"-bad.com"`, `"bad-.com"`, and labels exceeding 63 octets pass validation and are serialized into DER `dNSName` fields.

**Minimal Fix:**
- In `alpn01.rs:25`, reject any `domain` containing `'*'` and enforce strict RFC 1035/1123 label validation (non-empty labels of `1..=63` ASCII alphanumeric/`-` bytes, not starting or ending with `-`, no leading/trailing/empty labels).
- In `csr.rs:16-18`, allow a wildcard only as a single leftmost `"*."` prefix followed by a valid non-wildcard DNS name containing at least two labels.

---

### [MEDIUM-1] `key_authorization` does not validate `token` per RFC 8555 Section 8.3

- **Location:** `crates/acme-min/src/jws.rs:36-42` (called unsanitized from `crates/acme-min/src/client.rs:652-679`)
- **BoringSSL reference:** N/A (ACME RFC 8555 requirement)
- **RFC reference:** RFC 8555 Section 8.1 & Section 8.3

**Details & Failure Scenario:**
RFC 8555 Section 8.3 mandates:
> *"Clients MUST validate that the token only contains characters from the base64url alphabet before using it."*

`key_authorization(token, thumbprint)` blindly concatenates `token + "." + thumbprint` without checking that `token` is non-empty or restricted to `[A-Za-z0-9_-]`. Its caller in `client.rs:652-679` also passes the JSON-parsed `token` directly into `key_authorization` and `challenges.set_http01(token.as_bytes(), ...)`. A malicious or compromised ACME server can supply a `token` containing `/`, `..`, `.`, `\r\n`, or an empty string, causing ambiguous `keyAuthorization` strings or path/header-injection hazards in HTTP-01 challenge handlers.

**Minimal Fix:**
Validate `token` before constructing the key authorization (e.g., return `Result<String, DerError>` or add `validate_acme_token(token)`):
```rust
pub fn validate_acme_token(token: &str) -> Result<(), DerError> {
    if token.is_empty()
        || token.len() > 128
        || !token
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(DerError::InvalidLength); // or a dedicated InvalidToken variant
    }
    Ok(())
}
```

---

### [MEDIUM-2] Unchecked `now_unix_secs + 86_400` overflow and year > 9999 truncation in `build_alpn01_cert_tbs`

- **Location:** `crates/acme-min/src/alpn01.rs:34-39` (interacting with `crates/acme-min/src/der.rs:164-204`)
- **BoringSSL reference:** `crypto/bytestring/cbb.cc:86-91` (checked arithmetic), `crypto/asn1/a_gentm.cc` (strict 4-digit year `0000..=9999`)
- **RFC reference:** RFC 5280 Section 4.1.2.5

**Details & Failure Scenario:**
At `alpn01.rs:35`:
```rust
let (not_before, not_after) = if now_unix_secs >= 3600 {
    (now_unix_secs - 3600, now_unix_secs + 86_400)
}
```
1. If `now_unix_secs > u64::MAX - 86_400` (e.g., corrupted clock/SNTP/HTTP Date source or untrusted caller), `now_unix_secs + 86_400` panics in debug builds or wraps to a 1970 timestamp in release builds (`not_after < not_before`).
2. If `now_unix_secs + 86_400 >= 253_402_300_800` (year `>= 10000`), `DerWriter::write_x509_time` (`der.rs:186`) computes `((year / 1000) % 10)`, silently wrapping the 4-digit `GeneralizedTime` year to `"0000..."` and emitting an invalid/expired certificate.

**Minimal Fix:**
```rust
const MAX_X509_UNIX_SECS: u64 = 253_402_300_799; // 9999-12-31T23:59:59Z
let (not_before, not_after) = if now_unix_secs >= 3600 {
    let not_after = now_unix_secs
        .checked_add(86_400)
        .filter(|&t| t <= MAX_X509_UNIX_SECS)
        .ok_or(DerError::InvalidTime)?;
    (now_unix_secs - 3600, not_after)
} else {
    (1_767_225_600, 1_798_761_600)
};
```

---

### [MEDIUM-3] `decode_std_pem` accepts unpadded Base64 tails and non-zero trailing bits (diverges from BoringSSL `EVP_DecodeFinal`)

- **Location:** `crates/acme-min/src/base64url.rs:154-168,173-187`
- **BoringSSL reference:** `crypto/base64/base64.cc:353-360` (`EVP_DecodeFinal` returns `-1` whenever `ctx->data_used != 0`, rejecting unpadded PEM tails)
- **RFC reference:** RFC 7468 Section 2, RFC 4648 Section 3.5 & Section 4

**Details & Failure Scenario:**
Unlike `decode_url` (`base64url.rs:98-100,107-109`), which strictly rejects non-zero trailing bits, `decode_std_pem`:
1. Explicitly accepts unpadded 2-character and 3-character tails at lines 154-168 (`if qlen != 0`), whereas BoringSSL's `EVP_DecodeFinal` rejects any non-multiple-of-4 PEM body (`ctx->data_used != 0`). A truncated PEM block whose length happens to be `2` or `3 mod 4` is silently decoded into truncated bytes instead of failing Base64 decoding.
2. Does not check `(b & 0x0f) != 0` or `(c & 0x03) != 0` in either `decode_std_quad` (lines 177-187) or the unpadded tail (lines 161-167), making PEM encodings malleable.

**Minimal Fix:**
Reject `qlen != 0` at `base64url.rs:154` (matching BoringSSL `EVP_DecodeFinal`), and reject non-zero trailing bits in `decode_std_quad`:
```rust
if qlen != 0 {
    return Err(Base64Error::InvalidLength);
}
```
And in `decode_std_quad`:
```rust
(b'=', b'=') => {
    if (b & 0x0f) != 0 {
        return Err(Base64Error::NonZeroTrailingBits);
    }
    out.push((a << 2) | (b >> 4));
    Ok(())
}
(c_byte, b'=') => {
    let c = decode_std_val(c_byte).ok_or(Base64Error::InvalidByte)?;
    if (c & 0x03) != 0 {
        return Err(Base64Error::NonZeroTrailingBits);
    }
    out.push((a << 2) | (b >> 4));
    out.push((b << 4) | (c >> 2));
    Ok(())
}
```

---

### [LOW-1] P-256 public key validation only checks the `0x04` prefix (no field-bound or on-curve check)

- **Location:** `crates/acme-min/src/jws.rs:10-13`, `crates/acme-min/src/csr.rs:38`, `crates/acme-min/src/alpn01.rs:86` (via `der.rs:142-145`)
- **BoringSSL reference:** `crypto/fipsmodule/ec/oct.cc.inc:69-82` (`ec_point_from_uncompressed` validates `0x04`, `x < p`, `y < p`, and the curve equation via `ec_point_set_affine_coordinates`)

**Details & Failure Scenario:**
`canonical_jwk_p256` and `DerWriter::write_p256_spki` only check `pubkey_sec1[0] != 0x04`. An all-zero coordinate buffer `[0x04, 0, ..., 0]` or corrupted NV-stored public key with `x >= p` or off-curve `(x, y)` is silently encoded into a JWK thumbprint, CSR, or `TLS-ALPN-01` certificate.

**Minimal Fix:**
At minimum reject `(x == 0 && y == 0)` and coordinates `>= p` (`0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff`), and ideally validate `y^2 ≡ x^3 - 3x + b (mod p)` in a shared `validate_p256_pubkey_sec1` helper.

---

### [LOW-2] `PendingJws::prepare` accepts empty `nonce`/`url`/`kid`; `PendingJws::finish` does not consume `self` or check zero `(r, s)`

- **Location:** `crates/acme-min/src/jws.rs:63-91,114-127`
- **BoringSSL reference:** `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:74-81` (`ec_scalar_is_zero` rejects `r == 0` or `s == 0`)
- **RFC reference:** RFC 8555 Sections 6.2, 6.4, 6.5.2; RFC 7518 Section 3.4

**Details & Failure Scenario:**
1. `PendingJws::prepare` accepts empty `nonce`, empty `url`, or empty `kid`, and does not verify that `nonce` contains only base64url characters (RFC 8555 §6.5.2).
2. `PendingJws::finish(&self, sig_raw64)` borrows `&self` rather than consuming `self`, permitting accidental reuse of a single-use ACME `nonce` if called twice.
3. Neither `PendingJws::finish`, `assemble_csr` (`csr.rs:63`), nor `assemble_alpn01_cert` (`alpn01.rs:109`) rejects degenerate all-zero `r` or `s` in `sig_raw64` (e.g., from a faulted signer).

**Minimal Fix:**
Validate `!nonce.is_empty()`, `!url.is_empty()`, base64url characters in `nonce`, and non-empty `kid` in `PendingJws::prepare`. Consider taking `self` by value in `PendingJws::finish(self, ...)` and rejecting `sig_raw64[..32] == [0; 32] || sig_raw64[32..] == [0; 32]`.

---

### [LOW-3] Unchecked `input.len() * 4` / `input.len() * 3` capacity arithmetic on 32-bit RV32IMAC

- **Location:** `crates/acme-min/src/base64url.rs:17,80,120`
- **BoringSSL reference:** `crypto/base64/base64.cc:62-81` (`EVP_EncodedLength`), `207-214` (`EVP_DecodedLength` computes `(len / 4) * 3`)

**Details & Failure Scenario:**
On Baochip-1x's 32-bit RV32IMAC target (`usize` is 32 bits), `(input.len() * 4).div_ceil(3)` (`base64url.rs:17`) and `(input.len() * 3) / 4` (`base64url.rs:80,120`) overflow `usize` if `input.len() > usize::MAX / 4` (or `/ 3`). Although SRAM limits prevent 1 GiB allocations on-device, host/fuzz harnesses or 32-bit builds can hit overflow panics or under-allocation.

**Minimal Fix:**
Use `(input.len() / 3).saturating_mul(4).saturating_add(4)` in `encode_url` and `(input.len() / 4).saturating_mul(3)` in `decode_url` and `decode_std_pem`.

---

### [INFO-1] Non-constant-time Base64 encoding and decoding (`base64url.rs`)

- **Location:** `crates/acme-min/src/base64url.rs:25-73`
- **BoringSSL reference:** `crypto/base64/base64.cc:46-57,220-242` (`conv_bin2ascii`, `base64_ascii_to_bin`)

**Details:**
`encode_url_into` uses secret-dependent table indexing (`URL_ALPHABET[...]`), and `decode_url_val` / `decode_std_val` use value-dependent branches. BoringSSL implements Base64 in constant time specifically because PEM/Base64 helpers are frequently reused to encode/decode private keys. In `acme-min`, all current callers pass only public values (public keys, JWS headers/payloads, ECDSA signatures, public certificates), so there is no secret leak today. Document clearly on `base64url` functions that they are **not constant-time** and must not be used on private keys, or switch to branchless arithmetic if private-key PEM support is ever added.

---

### [INFO-2] Hardcoded `TLS-ALPN-01` fallback validity window expires in 2027; CSR SAN `critical` omitted with empty Subject

- **Location:** `crates/acme-min/src/alpn01.rs:37-39`, `crates/acme-min/src/csr.rs:36,48-51`
- **RFC reference:** RFC 5280 Section 4.2.1.6

**Details:**
1. `alpn01.rs:38` falls back to `2026-01-01T00:00:00Z .. 2027-01-01T00:00:00Z` when `now_unix_secs < 3600`. After 2027-01-01, any device that attempts `TLS-ALPN-01` before SNTP/HTTP Date sync completes will serve an already-expired validation certificate.
2. `csr.rs:36,48-51` emits an empty `Subject` (`30 00`) with a non-critical `subjectAltName` extension. RFC 5280 §4.2.1.6 requires `SAN` to be marked `critical = TRUE` when `Subject` is empty in issued certificates; while ACME CAs (e.g., Boulder/Pebble) ignore the `critical` flag in CSRs and set it on the issued cert, setting `ext.write_bool(true)` in `csr.rs:50` aligns strictly with RFC 5280.

---

## Verified Correct Behaviors

- **RFC 7638 canonical JWK (`jws.rs:10-23`):** Exact key order `{"crv":"P-256","kty":"EC","x":"...","y":"..."}`, no whitespace, fixed 32-byte big-endian `x` and `y` coordinates base64url-encoded without padding.
- **RFC 8555 JWS (`jws.rs:45-106`):** `JwsAuth` enum enforces strict mutual exclusivity between `jwk` and `kid`; `push_json_string` escapes `"`, `\`, and control chars `< 0x20` preventing JSON injection; POST-as-GET (`payload = b""`) produces `<protected_b64>.`.
- **OIDs & AlgorithmIdentifiers (`csr.rs`, `alpn01.rs`, `der.rs:6-13`):** All 7 OID byte encodings (`2.5.4.3`, `2.5.29.17`, `1.2.840.10045.2.1`, `1.2.840.10045.3.1.7`, `1.2.840.10045.4.3.2`, `1.2.840.113549.1.9.14`, `1.3.6.1.5.5.7.1.31`) are byte-exact; `ecdsa-with-SHA256` omits the `NULL` parameter per RFC 5758 §3.2.
- **RFC 8737 `id-pe-acmeIdentifier` (`alpn01.rs:60-63,95-100`):** Properly marked `critical = TRUE` (`01 01 ff`) and properly double-wrapped as `OCTET STRING` (`extnValue`) containing DER `OCTET STRING (SIZE (32))` (`04 22 04 20 <32 bytes>`).
- **Serial number (`alpn01.rs:28-31`):** Guaranteed strictly positive (`>= 1`), `<= 16` octets (within RFC 5280's 20-octet maximum), minimal positive DER integer encoding.
- **Strict `decode_url` (`base64url.rs:76-116`):** Rejects `len % 4 == 1`, `=` padding, whitespace, non-base64url bytes, and non-zero trailing bits.
- **Zeroization & Silicon Errata:** No private keys or secrets are processed in these 4 modules (`AsyncP256Sign` isolates private keys), `#![forbid(unsafe_code)]` is enforced, and no Baochip-1x peripheral/errata (`BLEP-001`..`007`, `RRC_CR`, `WFI`) interactions occur here.
