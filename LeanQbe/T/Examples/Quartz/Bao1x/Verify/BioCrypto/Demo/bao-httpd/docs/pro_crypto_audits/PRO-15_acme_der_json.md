# Security Audit Report — Slice PRO-15 (`acme-min`: `der.rs` & `json.rs`)

- **Scope**:
  - `crates/acme-min/src/der.rs` (470 LOC)
  - `crates/acme-min/src/json.rs` (370 LOC)
- **Trusted Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)
  - `crypto/bytestring/cbs.cc`, `crypto/bytestring/cbb.cc`
  - `crypto/asn1/a_utctm.cc`, `crypto/asn1/a_gentm.cc`, `crypto/asn1/posix_time.cc`
  - `crypto/x509/x509_vfy.cc`
  - `crypto/pem/pem_lib.cc`
- **Target Architecture**: Baochip-1x (RV32IMAC, 32-bit `usize`, constrained SRAM, `#![no_std]` + `alloc`)

## Executive Summary

| Severity | Count |
|----------|-------|
| CRITICAL | 0 |
| HIGH     | 0 |
| MEDIUM   | 3 |
| LOW      | 5 |
| INFO     | 1 |

Both modules are compact, well-structured, and handle Y2038/Y2106 timestamps in 64-bit arithmetic without 32-bit `time_t` truncation. However, line-by-line comparison against BoringSSL and RFCs 5280 / 7468 / 8259 / ITU-T X.690 reveals **3 MEDIUM** and **5 LOW** findings involving non-canonical BER length acceptance, missing trailing-bytes and validity-order checks in X.509 parsing, leap-second (`sec == 60`) acceptance, early-exit JSON parsing on truncated/duplicate-key objects, a public-API panic on empty slices in `write_positive_integer_be`, and unbounded timestamp conversion in `civil_from_unix`/`write_x509_time`.

---

## Findings

### [PRO-15-01] MEDIUM — `DerReader::read_tlv` accepts non-canonical BER lengths and does not reject high-tag-number / `[UNIVERSAL 0]` tags

- **Location**: `crates/acme-min/src/der.rs:240-266`
- **BoringSSL Reference**: `crypto/bytestring/cbs.cc:319-339` (`parse_asn1_tag`), `crypto/bytestring/cbs.cc:416-431` (`cbs_get_any_asn1_element`)
- **Description**:
  `DerReader::read_tlv` decodes long-form ASN.1 lengths (`(b1 & 0x80) != 0`) with `nbytes` in `1..=4`, but fails to enforce ITU-T X.690 §10.1 minimal DER length encoding:
  1. Long-form lengths encoding values `< 128` (e.g., `0x81 0x05`) are accepted.
  2. Multi-byte lengths with leading zero octets (e.g., `0x82 0x00 0x80` or `0x84 0x00 0x00 0x00 0x01`) are accepted.
  3. High-tag-number tags (`(tag & 0x1f) == 0x1f`) and reserved `[UNIVERSAL 0]` (`(tag & ~0x20) == 0`) are not rejected; for `0x1f`, `self.data[1]` is misinterpreted as a length byte rather than a tag continuation byte.

  BoringSSL's strict DER parser rejects both non-minimal length forms (`cbs.cc:416-431`) and `[UNIVERSAL 0]` (`cbs.cc:337-339`).
- **Failure / Exploit Scenario**:
  A malformed or non-DER (BER-encoded) certificate returned by a buggy or compromised ACME endpoint is accepted by `parse_x509_validity` and installed into the Baochip-1x TLS server, causing strict TLS clients (Chrome/BoringSSL) to reject the certificate on handshake, or creating parser differentials between `acme-min` and downstream X.509 consumers.
- **Minimal Fix**:
  In `crates/acme-min/src/der.rs:240-266`, reject `(tag & 0x1f) == 0x1f` and `(tag & !0x20) == 0`, and enforce minimal long-form lengths:
  ```rust
  let tag = self.data[0];
  if (tag & 0x1f) == 0x1f || (tag & !0x20) == 0 {
      return Err(DerError::UnexpectedTag);
  }
  ...
  let mut len = 0usize;
  for i in 0..nbytes {
      len = (len << 8) | (self.data[2 + i] as usize);
  }
  // ITU-T X.690 §10.1: DER lengths must be minimal
  if len < 0x80 || (len >> ((nbytes - 1) * 8)) == 0 {
      return Err(DerError::InvalidLength);
  }
  ```

---

### [PRO-15-02] MEDIUM — `parse_x509_validity` ignores trailing bytes, skips `not_before <= not_after`, and accepts invalid leap-second `sec == 60`

- **Location**: `crates/acme-min/src/der.rs:278-303`, `crates/acme-min/src/der.rs:380`, `crates/acme-min/src/der.rs:413`
- **BoringSSL Reference**:
  - `crypto/bytestring/cbs.cc:941` (`CBS_parse_rfc5280_time_internal`: rejects `sec > 59`)
  - `crypto/asn1/posix_time.cc:65-73` (`is_valid_time`: explicitly rejects leap seconds `60`)
  - `crypto/x509/x509_vfy.cc:854-888` (`check_cert_time`)
- **Description**:
  Three divergences from BoringSSL / RFC 5280 in certificate validity extraction:
  1. **No trailing-bytes check on `outer` (`cert_der`) or `val_r` (`validity_seq`)**: `parse_x509_validity` does not verify `outer.data.is_empty()` or `val_r.data.is_empty()`. Extra garbage bytes appended to the DER certificate or inside `Validity SEQUENCE` are silently ignored, and `client.rs:854-868` installs the unvalidated `chain_der[0]` as the active server certificate.
  2. **No `not_before <= not_after` check**: An inverted validity window (`not_before > not_after`) is accepted without error, risking underflow or broken renewal scheduling in callers.
  3. **Leap second `sec == 60` accepted and clamped**: `unix_from_civil` allows `sec == 60` (`sec > 60` at line 380) and clamps it via `sec.min(59)` (line 413). Both BoringSSL (`cbs.cc:941`, `posix_time.cc:69`) and RFC 5280 §4.1.2.5 reject `sec > 59`.
- **Failure / Exploit Scenario**:
  An ACME certificate containing trailing garbage in the PEM-decoded DER, an inverted validity period, or a non-compliant `60` second field is accepted by `acme-min` and persisted/served, causing BoringSSL/browser TLS clients to reject the device's certificate or causing broken auto-renewal intervals.
- **Minimal Fix**:
  1. In `parse_x509_validity` (`der.rs:278-303`):
     - Require `outer.data.is_empty()` after reading `cert_seq`.
     - Require `val_r.data.is_empty()` after reading `notAfter`.
     - Require `not_before <= not_after` (return `Err(DerError::InvalidTime)` otherwise).
  2. In `unix_from_civil` (`der.rs:380, 413`): change `sec > 60` to `sec > 59` and `sec.min(59)` to `sec`.

---

### [PRO-15-03] MEDIUM — `json::find_raw_field` returns early without validating remainder of object (accepts truncated JSON & first-wins duplicate-key differential)

- **Location**: `crates/acme-min/src/json.rs:241-268`
- **BoringSSL / Standard Reference**: RFC 8259 §2 & §4 (complete JSON grammar and duplicate member name ambiguity)
- **Description**:
  In `find_raw_field`:
  ```rust
  let val = cur.skip_value(0)?;
  if k == key {
      return Some(val);
  }
  ```
  As soon as a matching key is encountered, `find_raw_field` returns `Some(val)` without scanning to the closing `}` or verifying EOF:
  1. **Truncated / corrupted JSON accepted**: A response truncated mid-body after the target field (e.g., `{"status":"valid", "cert...`) is treated as valid JSON and returns `Some("valid")`.
  2. **Duplicate-key differential**: If an object contains duplicate keys (`{"status":"valid","status":"invalid"}`), `find_raw_field` returns the *first* value, whereas standard JSON parsers (JS, Python, Go, `serde_json` maps) return the *last* value.
  3. **Trailing garbage**: Trailing non-whitespace bytes after the closing `}` are never rejected.
- **Failure / Exploit Scenario**:
  A truncated HTTP response from an ACME endpoint (e.g., network drop mid-body without Content-Length enforcement) containing `"status": "valid"` before the cut-off is parsed as a successful status rather than a parse error. In multi-component JSON processing, duplicate keys cause parser-differential confusion.
- **Minimal Fix**:
  Scan the entire object to its closing `}` and verify only trailing whitespace remains; reject duplicate occurrences of `key` (or reject any duplicate keys):
  ```rust
  let mut found: Option<&'a [u8]> = None;
  loop {
      let k = cur.parse_string()?;
      cur.skip_ws();
      if cur.next()? != b':' {
          return None;
      }
      let val = cur.skip_value(0)?;
      if k == key {
          if found.is_some() {
              return None; // Reject duplicate target key
          }
          found = Some(val);
      }
      cur.skip_ws();
      match cur.next()? {
          b',' => continue,
          b'}' => break,
          _ => return None,
      }
  }
  cur.skip_ws();
  if cur.peek().is_some() {
      return None;
  }
  found
  ```

---

### [PRO-15-04] LOW — `DerWriter::write_positive_integer_be` panics on empty input slice

- **Location**: `crates/acme-min/src/der.rs:100-113`
- **BoringSSL Reference**: `crypto/bytestring/cbb.cc` (`CBB_add_asn1_uint64`)
- **Description**:
  `write_positive_integer_be` is a `pub` method. When `be` is empty (`&[]`), `start + 1 < be.len()` is false, `slice` is `&[]`, and `slice[0]` at line 106 panics with an index-out-of-bounds error.
- **Failure / Exploit Scenario**:
  Any caller passing an empty big-endian byte slice (representing 0) triggers a runtime panic on the embedded target instead of encoding `0x02 0x01 0x00`. (Current internal callers pass fixed-size `[u8; 8]` / `[u8; 16]`, so not reachable from untrusted network data today.)
- **Minimal Fix**:
  Handle empty input at the top of `write_positive_integer_be`:
  ```rust
  if be.is_empty() {
      self.write_tlv(0x02, &[0x00]);
      return;
  }
  ```

---

### [PRO-15-05] LOW — `civil_from_unix` / `write_x509_time` overflow `i32` and corrupt/panic on timestamps beyond year 9999

- **Location**: `crates/acme-min/src/der.rs:164-204`, `crates/acme-min/src/der.rs:345-364`
- **BoringSSL Reference**:
  - `crypto/asn1/posix_time.cc:78, 118-120` (`MAX_POSIX_TIME = 253402300799`, `9999-12-31 23:59:59 UTC`)
  - `crypto/asn1/a_gentm.cc:101-104` (rejects `year > 9999`)
- **Description**:
  `civil_from_unix(unix_secs: u64)` does not clamp or reject `unix_secs > 253_402_300_799`:
  - For years `10000..=i32::MAX`, `write_x509_time` computes `(year / 1000) % 10`, silently dropping high digits and emitting a bogus 4-digit `GeneralizedTime`.
  - For very large `u64` values (`year > i32::MAX`), `(y + ...) as i32` wraps negative; `((year / 1000) % 10) as u8` becomes `>= 247`, and `b'0' + ...` panics with arithmetic overflow in debug builds or writes non-ASCII bytes in release builds.
- **Failure / Exploit Scenario**:
  A corrupted or unsynchronized clock value passed to `write_x509_time` (e.g., via `build_alpn01_cert_tbs`) emits an invalid X.509 `GeneralizedTime` or panics.
- **Minimal Fix**:
  Cap `unix_secs` to `MAX_POSIX_TIME = 253_402_300_799` (or make `write_x509_time` return `Result<(), DerError>` rejecting values `> 253_402_300_799`), matching BoringSSL `posix_time.cc:78`.

---

### [PRO-15-06] LOW — `parse_pem_cert_chain` lacks line-boundary enforcement, chain-length cap, and silently skips malformed trailing PEM blocks

- **Location**: `crates/acme-min/src/der.rs:418-451` (and interaction with `crates/acme-min/src/base64url.rs:119-171`)
- **BoringSSL Reference**: `crypto/pem/pem_lib.cc:541-546, 631-635` (line-oriented `-----BEGIN ` / `-----END ` matching)
- **Description**:
  1. `find_subslice` matches `-----BEGIN CERTIFICATE-----` and `-----END CERTIFICATE-----` anywhere on a line (not anchored to start-of-line / end-of-line as required by RFC 7468 §2 and BoringSSL `pem_lib.cc`).
  2. If a subsequent certificate in the chain has a corrupted header (e.g., `-----BEGIN X509 CERTIFICATE-----` or truncated marker), `find_subslice` stops and returns `Ok` with a silently truncated chain.
  3. No upper bound is enforced on the number of certificates in `certs` (e.g., max 8–16), allowing a large response with many tiny PEM blocks to trigger excessive `Vec` allocations on constrained SRAM.
  4. Cross-file note: `decode_std_pem` (`base64url.rs:154-197`) accepts unpadded base64 tails and does not check that trailing padding bits are zero, unlike BoringSSL's `EVP_DecodeUpdate`/`EVP_DecodeFinal`.
- **Failure / Exploit Scenario**:
  A misconfigured or hostile PEM response with a malformed intermediate block silently results in an incomplete certificate chain being served by `bao-httpd`, breaking TLS validation for clients.
- **Minimal Fix**:
  Require `BEGIN`/`END` markers to appear on their own lines (preceded by BOF/`\n` and followed by optional `\r`/`\n`/EOF), cap `certs.len()` (e.g., `const MAX_PEM_CERTS: usize = 16`), and reject unexpected `-----BEGIN ` headers.

---

### [PRO-15-07] LOW — `DerWriter` encoding edge cases (`write_der_len` truncation, `write_context_*` tag masking, permissive `validate_dns_name`)

- **Location**: `crates/acme-min/src/der.rs:28-38`, `81-88`, `207-223`
- **BoringSSL Reference**: `crypto/bytestring/cbb.cc:234-254` (4-byte length support & overflow rejection)
- **Description**:
  1. `write_der_len` (`der.rs:217-222`) hardcodes `0x83` (3-byte length) in the `else` branch; if `len > 0xff_ffff`, it silently truncates `len` to 24 bits and emits corrupt DER.
  2. `write_context_constructed` / `write_context_primitive` (`der.rs:81-88`) compute `0xa0 | (tag_num & 0x1f)` / `0x80 | (tag_num & 0x1f)`. If `tag_num == 31`, this emits the high-tag-number marker `0x1f` without continuation bytes; if `tag_num >= 32`, it silently wraps.
  3. `validate_dns_name` (`der.rs:28-38`) only checks character set and total length `1..=253`, allowing empty labels (`..`), leading/trailing `.` or `-`, labels `> 63` bytes, and wildcards `*` in non-leftmost positions (including in `TLS-ALPN-01`, where RFC 8737 §3 forbids wildcards).
- **Failure / Exploit Scenario**:
  Misconfigured domain names (e.g., `*.example.com` for TLS-ALPN-01 or `foo..bar`) pass local validation and fail at the CA; reuse of `DerWriter` with `len > 16 MiB` or `tag_num >= 31` produces silently malformed DER.
- **Minimal Fix**:
  - In `write_der_len`: add a `len <= 0xff_ffff` branch and a 4-byte `0x84` branch (or return `Result`).
  - In `write_context_*`: assert `tag_num < 31`.
  - In `validate_dns_name`: split on `.`, verify each label is `1..=63` bytes, does not start/end with `-`, and allow `*` only as the entire first label (and disallow `*` for TLS-ALPN-01).

---

### [PRO-15-08] LOW — `json.rs` RFC 8259 grammar divergences (surrogate pairs, `skip_string_raw` escapes/control bytes, malformed numbers)

- **Location**: `crates/acme-min/src/json.rs:80-87`, `135-151`, `225-233`
- **BoringSSL / Standard Reference**: RFC 8259 §6 (Numbers), §7 (Strings)
- **Description**:
  1. `parse_string` (`json.rs:80-87`) rejects valid UTF-16 surrogate pairs (`\uD800..\uDBFF` followed by `\uDC00..\uDFFF`) because `char::from_u32` fails on the high surrogate alone. (Lone surrogates are properly rejected.)
  2. `skip_string_raw` (`json.rs:135-151`) accepts unescaped control characters (`< 0x20`), invalid escape sequences (`\a`, `\x`, etc.), and invalid UTF-8 bytes inside skipped strings/keys, diverging from `parse_string` and RFC 8259 §7.
  3. `skip_value` (`json.rs:225-233`) accepts arbitrary sequences of `[0-9\-+\.eE]` as numbers (e.g., `---`, `00`, `1..2`, `1e+-e`), diverging from RFC 8259 §6.
- **Failure / Exploit Scenario**:
  An ACME server returning a non-BMP character via UTF-16 surrogate pair in a string field causes `parse_string` to fail; malformed strings/numbers in non-target fields are silently accepted.
- **Minimal Fix**:
  - In `parse_string`: when `0xD800..=0xDBFF`, require a following `\u` + low surrogate `0xDC00..=0xDFFF` and combine to `0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)`.
  - In `skip_string_raw`: reject `b < 0x20` and validate the escape byte against `"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`, `u`.
  - In `skip_value` number branch: enforce RFC 8259 §6 grammar (`-? (0 | [1-9][0-9]*) (\.[0-9]+)? ([eE][+-]?[0-9]+)?`).

---

### [PRO-15-09] INFO — Allocation behavior & verified security invariants

- **Location**: `crates/acme-min/src/json.rs:252, 315-318`, `crates/acme-min/src/der.rs`
- **Observations**:
  - `find_raw_field` (`json.rs:252`) heap-allocates a `String` for every skipped top-level key; a zero-copy fast path for unescaped keys avoids unnecessary heap churn on Baochip-1x.
  - `find_array_objects` (`json.rs:315-318`) silently drops non-object elements in the target array rather than rejecting them.
  - **Verified Invariants**:
    - **Zero-panic on untrusted network input**: `json.rs` and `der.rs` parsing paths (`DerReader`, `parse_x509_validity`, `parse_pem_cert_chain`) have no reachable panics, OOB slices, or integer overflows on RV32IMAC (32-bit `usize`) or 64-bit targets.
    - **JSON recursion depth**: `MAX_DEPTH = 16` (`json.rs:4, 155`) bounds recursion safely for small embedded stacks.
    - **Y2038 / Y2106**: All timestamp math uses 64-bit `i64`/`u64` (Howard Hinnant's algorithm matching BoringSSL `posix_time.cc`), avoiding 32-bit `time_t` overflow.
    - **Secret handling**: Neither `der.rs` nor `json.rs` processes private keys or secret material (only public keys, CSRs, X.509 certs, and public ACME JSON metadata), so no secret zeroization or timing side-channel gaps exist in this slice.
