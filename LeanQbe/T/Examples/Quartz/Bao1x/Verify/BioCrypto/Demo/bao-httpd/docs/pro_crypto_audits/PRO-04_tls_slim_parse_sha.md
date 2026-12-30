# PRO-04 Cryptographic Security Audit: `tls-slim` (`parse.rs` & `sha256.rs`)

- **Scope**:
  - `crates/tls-slim/src/parse.rs` (360 LOC) — Zero-alloc RFC 8446 ClientHello parser
  - `crates/tls-slim/src/sha256.rs` (277 LOC) — Streaming SHA-256, HMAC-SHA256, TLS 1.3 HKDF, `ct_eq`, `zeroize`
- **Total**: 637 LOC
- **Reference Baseline**: Google BoringSSL (`ssl/extensions.cc`, `ssl/handshake_server.cc`, `ssl/tls13_server.cc`, `ssl/tls13_enc.cc`, `crypto/fipsmodule/sha/sha256.cc.inc`, `crypto/fipsmodule/hmac/hmac.cc.inc`, `crypto/mem.cc`, `crypto/internal.h`)

## Executive Summary

| Severity | Count |
| :--- | :---: |
| **CRITICAL** | 0 |
| **HIGH** | 0 |
| **MEDIUM** | 1 |
| **LOW** | 6 |
| **INFO** | 1 |

Both files are remarkably clean, compact, and well-engineered for RV32IMAC (`no_std`, zero heap allocations, no unaligned multi-byte accesses, no Baochip-1x `BLEP` / atomic / `WFI` hazards). Core cryptographic primitives — SHA-256 round constants `K[64]`, FIPS 180-4 message schedule and compression, HMAC-SHA256, HKDF-Extract/Expand-Label wire encoding, PSK binder truncation offset math, PQ key-share skipping (`X25519MLKEM768` + `X25519`), `ct_eq` with `core::hint::black_box`, and volatile `zeroize` — are sound and match BoringSSL.

The findings below are RFC 8446 / BoringSSL ClientHello parser divergences (one mandatory `MUST` abort violation on `pre_shared_key` without `psk_key_exchange_modes`, plus four strict-parsing divergences) and two defensive-hardening / zeroization gaps in `sha256.rs`.

---

## Verified-Correct Components (BoringSSL Parity Confirmed)

1. **`Reader` bounds safety (`parse.rs:44-99`)**: All slice operations check `self.remaining() < n` before indexing `&self.buf[self.pos..self.pos + n]`. `self.pos <= self.buf.len()` is an invariant, preventing arithmetic overflow/underflow and panics on arbitrary untrusted wire input.
2. **PQ + Classical Key Share Handling (`parse.rs:204-228`)**: Cleanly skips unknown / post-quantum key shares (e.g., `X25519MLKEM768` = `0x11ec`, 1216 B) in-place with zero allocation and extracts `X25519` (`0x001d`, 32 B), rejecting duplicate `X25519` shares and non-32-byte `X25519` shares with `IllegalParameter`.
3. **PSK Binder Truncation Offset (`parse.rs:283-295`)**: `ext_data_offset_in_msg + er.pos` points to the exact byte preceding the 2-byte `binders` vector length prefix in `ch_msg`. Combined with the `seen_psk` last-extension check (`parse.rs:178-181`) and trailing-byte checks (`parse.rs:154, 293`), `ch_msg[..psk_binders_offset]` matches BoringSSL `ssl/extensions.cc:2183-2184` and `ssl/tls13_enc.cc:526-575` byte-for-byte.
4. **SHA-256 Implementation (`sha256.rs:5-143`)**: `EMPTY_SHA256`, initial chaining state `H0..H7`, all 64 round constants `K[0..64]`, message schedule expansion, padding (`0x80 || 0x00* || uint64_be(bit_len)`), and compression rounds match FIPS 180-4 and BoringSSL `crypto/fipsmodule/sha/sha256.cc.inc:130-177`. Pure constant-time arithmetic with no secret-dependent branches or table lookups.
5. **TLS 1.3 Key Schedule & Nonce (`sha256.rs:189-249`)**: `hkdf_extract`, `derive_secret`, `traffic_keys`, and `make_nonce` match RFC 8446 §§5.3, 7.1, 7.3 and BoringSSL `ssl/tls13_enc.cc:53-205`.
6. **Constant-Time Comparison (`sha256.rs:252-262`)**: `#[inline(never)]` + OR-accumulation + `core::hint::black_box(diff) == 0` prevents LLVM from optimizing the loop into short-circuiting `memcmp`/`bcmp`.
7. **Volatile Zeroization (`sha256.rs:269-277`)**: `#[inline(never)]` + byte-wise `core::ptr::write_volatile` + `compiler_fence(Ordering::SeqCst)` prevents dead-store elimination and is safe on RV32IMAC without emitting atomic instructions.

---

## Findings

### [PRO-04-01] MEDIUM — `pre_shared_key` Accepted Without Mandatory `psk_key_exchange_modes` Extension

- **Location**: `crates/tls-slim/src/parse.rs:283-332` (and caller `crates/tls-slim/src/handshake.rs:381-410`)
- **BoringSSL Reference**: `ssl/tls13_server.cc:505-513` (`select_session`):
  ```cpp
  // Per RFC 8446, section 4.2.9, servers MUST abort the handshake if the client
  // sends pre_shared_key without psk_key_exchange_modes.
  CBS unused;
  if (!ssl_client_hello_get_extension(client_hello, &unused,
                                      TLSEXT_TYPE_psk_key_exchange_modes)) {
    *out_alert = SSL_AD_MISSING_EXTENSION;
    OPENSSL_PUT_ERROR(SSL, SSL_R_MISSING_EXTENSION);
    return ssl_ticket_aead_error;
  }
  ```
- **Failure / Exploit Scenario**:
  RFC 8446 §4.2.9 mandates: *"A client MUST provide a 'psk_key_exchange_modes' extension if it offers a 'pre_shared_key' extension. If clients offer 'pre_shared_key' without a 'psk_key_exchange_modes' extension, servers MUST abort the handshake."*
  `parse_client_hello` parses `EXT_PRE_SHARED_KEY` without checking whether `EXT_PSK_KEY_EXCHANGE_MODES` (`seen_mask & 0x10`) was present. When a client sends `pre_shared_key` without `psk_key_exchange_modes`, `parse_client_hello` returns `Ok(out)` with `psk_ke = false, psk_dhe_ke = false`, and `handshake.rs` silently falls back to a full handshake (or skips PSK handling entirely when `config.ticket_key` is `None`) instead of aborting with a fatal `missing_extension` (109) alert. This violates RFC 8446 §4.2.9 and fails BoringSSL/BoGo TLS 1.3 conformance tests.
- **Minimal Exact Fix**:
  Since `EXT_PRE_SHARED_KEY` MUST be the last extension, enforce `(seen_mask & 0x10) != 0` inside the `EXT_PRE_SHARED_KEY` arm (and add `TlsError::MissingExtension` mapping to alert `109` in `lib.rs`, or return `TlsError::MissingExtension` / `TlsError::IllegalParameter`):
  ```rust
  EXT_PRE_SHARED_KEY => {
      if (seen_mask & 0x10) == 0 {
          return Err(TlsError::MissingExtension); // alert 109 (RFC 8446 §4.2.9)
      }
      seen_psk = true;
      ...
  ```

---

### [PRO-04-02] LOW — `legacy_compression_methods` Accepts Non-Null Compression Methods in TLS 1.3

- **Location**: `crates/tls-slim/src/parse.rs:133-145`
- **BoringSSL Reference**: `ssl/handshake_server.cc:588-597`:
  ```cpp
  // Only null compression is supported. TLS 1.3 further requires the peer
  // advertise no other compression.
  if (OPENSSL_memchr(client_hello.compression_methods, 0,
                     client_hello.compression_methods_len) == nullptr ||
      (ssl_protocol_version(ssl) >= TLS1_3_VERSION &&
       client_hello.compression_methods_len != 1)) {
    OPENSSL_PUT_ERROR(SSL, SSL_R_INVALID_COMPRESSION_LIST);
    ssl_send_alert(ssl, SSL3_AL_FATAL, SSL_AD_ILLEGAL_PARAMETER);
    return ssl_hs_error;
  }
  ```
- **Failure / Exploit Scenario**:
  `parse.rs:137-145` loops over `comp` and accepts any list that *contains* `0x00` (e.g., `[0x00, 0x01]` or `[0x01, 0x00]`). Because `tls-slim` is a TLS 1.3-only server, RFC 8446 §4.1.2 requires `legacy_compression_methods` to contain **exactly one byte, set to zero** (`[0x00]`), and otherwise abort with `illegal_parameter` (47).
- **Minimal Exact Fix**:
  ```rust
  let mut comp = r.sub_u8()?;
  if comp.is_empty() {
      return Err(TlsError::DecodeError);
  }
  if comp.remaining() != 1 || comp.u8()? != 0x00 {
      return Err(TlsError::IllegalParameter);
  }
  ```

---

### [PRO-04-03] LOW — Duplicate Unrecognized / GREASE Extensions Not Rejected

- **Location**: `crates/tls-slim/src/parse.rs:174-186, 353-355`
- **BoringSSL Reference**: `ssl/extensions.cc:60-107` (`tls1_check_duplicate_extensions`), called at `ssl/extensions.cc:173-176`.
- **Failure / Exploit Scenario**:
  `seen_mask: u8` only tracks duplicates for the 6 recognized non-PSK extensions (and `seen_psk` rejects anything after `EXT_PRE_SHARED_KEY`). A malformed ClientHello containing duplicate unknown extensions (e.g., two `supported_groups` `0x000a`, two `early_data` `0x002a`, or two identical GREASE extensions) is silently accepted, violating RFC 8446 §4.2 (*"There MUST NOT be more than one extension of the same type in a given extension block"*) and diverging from BoringSSL.
- **Minimal Exact Fix**:
  Perform a zero-alloc scan over the already-parsed prefix of `ext_slice` (typically <20 extensions) before processing each extension:
  ```rust
  let cur_ext_offset = exts.pos;
  let ext_type = exts.u16()?;
  // Zero-alloc duplicate check across ALL extension types (RFC 8446 §4.2).
  let mut prev = Reader::new(&ext_slice[..cur_ext_offset]);
  while !prev.is_empty() {
      let prev_type = prev.u16()?;
      let prev_len = prev.u16()? as usize;
      let _ = prev.take(prev_len)?;
      if prev_type == ext_type {
          return Err(TlsError::IllegalParameter);
      }
  }
  ```

---

### [PRO-04-04] LOW — `EXT_KEY_SHARE` Allows Zero-Length `key_exchange` and Misclassifies Alert

- **Location**: `crates/tls-slim/src/parse.rs:213-227`
- **BoringSSL Reference**: `ssl/extensions.cc:2592-2597` (`ssl_ext_key_share_parse_clienthello`):
  ```cpp
  if (!CBS_get_u16(&key_shares, &id) ||
      !CBS_get_u16_length_prefixed(&key_shares, &peer_key_tmp) ||
      CBS_len(&peer_key_tmp) == 0) {
    OPENSSL_PUT_ERROR(SSL, SSL_R_DECODE_ERROR);
    return false;
  }
  ```
- **Failure / Exploit Scenario**:
  Per RFC 8446 §4.2.8, `KeyShareEntry.key_exchange` has minimum length 1 (`opaque key_exchange<1..2^16-1>`). `parse.rs:215-216` permits `key_len == 0` for any non-X25519 group (silently skipping it) and returns `IllegalParameter` instead of `DecodeError` when `group == GROUP_X25519 && key_len == 0`.
- **Minimal Exact Fix**:
  ```rust
  let group = kr.u16()?;
  let key_len = kr.u16()? as usize;
  if key_len == 0 {
      return Err(TlsError::DecodeError);
  }
  let key_bytes = kr.take(key_len)?;
  ```

---

### [PRO-04-05] LOW — `EXT_SERVER_NAME` Accepts Empty Extension and Empty `server_name_list` in ClientHello

- **Location**: `crates/tls-slim/src/parse.rs:333-352`
- **BoringSSL Reference**: `ssl/handshake_server.cc:443-458` (`extract_sni`):
  ```cpp
  if (!CBS_get_u16_length_prefixed(&sni, &server_name_list) ||
      !CBS_get_u8(&server_name_list, &name_type) ||
      !CBS_get_u16_length_prefixed(&server_name_list, &host_name) ||
      CBS_len(&server_name_list) != 0 ||
      CBS_len(&sni) != 0) {
    *out_alert = SSL_AD_DECODE_ERROR;
    return false;
  }
  ```
- **Failure / Exploit Scenario**:
  Per RFC 6066 §3, a ClientHello `server_name` extension MUST contain a non-empty `ServerNameList` (`<1..2^16-1>`); an empty extension body is only valid in ServerHello/EncryptedExtensions. `parse.rs:338-342` accepts both a 0-byte extension (`if !er.is_empty()`) and an empty 2-byte list (`0x00, 0x00`) without returning `TlsError::DecodeError`.
- **Minimal Exact Fix**:
  ```rust
  EXT_SERVER_NAME => {
      if (seen_mask & 0x20) != 0 {
          return Err(TlsError::IllegalParameter);
      }
      seen_mask |= 0x20;
      let mut list = er.sub_u16()?;
      if list.is_empty() || !er.is_empty() {
          return Err(TlsError::DecodeError);
      }
      while !list.is_empty() {
          let _name_type = list.u8()?;
          let nlen = list.u16()? as usize;
          if nlen == 0 {
              return Err(TlsError::DecodeError);
          }
          let _name = list.take(nlen)?;
      }
  }
  ```

---

### [PRO-04-06] LOW — Unzeroized HMAC Inner State and SHA-256 Schedule on Stack (`msg.len() > 128`)

- **Location**: `crates/tls-slim/src/sha256.rs:165-175`, `70-92`, `94-142`
- **BoringSSL Reference**: `crypto/fipsmodule/hmac/hmac.cc.inc` (`HMAC_CTX_cleanup` calls `OPENSSL_cleanse` on `i_ctx`, `o_ctx`, `md_ctx`, and `key`).
- **Failure / Exploit Scenario**:
  When `hmac_sha256` is called with `msg.len() > 128`, it hashes `ipad = k_pad ^ 0x36` using the software `Sha256` struct (`h`). Although `ipad` is zeroized at line 173:
  1. `h.state` (the intermediate SHA-256 chaining value after compressing `K ^ 0x36`, which is equivalent to the HMAC inner key) and `h.buf` are never zeroized.
  2. `h.finalize_clone()` creates a stack copy `copy = *self` that is never zeroized.
  3. `Sha256::compress` places `K ^ 0x36` directly into `w[0..16]` and derived schedule words into `w[16..64]` on the stack without zeroizing `w`.
  (Currently all TLS 1.3 handshake callers pass `msg.len() <= 128`, so this branch is only reached by external/future callers of `pub fn hmac_sha256`.)
- **Minimal Exact Fix**:
  Add a `Sha256::zeroize(&mut self)` method (zeroizing `self.state` via `write_volatile` and `self.buf` via `zeroize(&mut self.buf)`) and call it on `h` in `hmac_sha256` (and consume `self` in a `finalize_and_zeroize(mut self)` variant, or zeroize `copy` in `finalize_clone` when used with secrets).

---

### [PRO-04-07] LOW — `pub fn hkdf_expand_label` Can Panic on Oversized `N`, `label`, or `context` in Release Builds

- **Location**: `crates/tls-slim/src/sha256.rs:195-222`
- **BoringSSL Reference**: `ssl/tls13_enc.cc:88-135` (`hkdf_expand_label_with_prefix` / `CRYPTO_tls13_hkdf_expand_label`), which validates length bounds and returns `false` on overflow rather than panicking.
- **Failure / Exploit Scenario**:
  `hkdf_expand_label` is `pub fn` in `pub mod sha256`, uses `debug_assert!(N <= 32)` (elided in release builds), and packs `HkdfLabel` into a fixed `[0u8; 96]` buffer without checking `11 + label.len() + context.len() <= 96`. Any caller passing `N > 32` or `label.len() + context.len() > 85` (for example, a future TLS 1.3 exporter or a ticket nonce >74 bytes, which RFC 8446 §4.6.1 allows up to 255 bytes) triggers a runtime OOB slice panic. Additionally, `info` is not zeroized before returning.
  (All current callers in `tls-slim`, `bao-server`, and `bao1x-outbound` pass fixed labels `<= 12` B and contexts `<= 32` B, so this is not currently reachable from untrusted wire input.)
- **Minimal Exact Fix**:
  Enforce `N <= 32` at compile time (`const { assert!(N <= 32); }`), assert `label.len() + context.len() <= 85` explicitly (or expand `info` / return `Result`), and call `zeroize(&mut info)` before returning:
  ```rust
  const { assert!(N <= 32); }
  assert!(label.len() + context.len() <= 85, "hkdf_expand_label info overflow");
  ...
  zeroize(&mut info);
  zeroize(&mut t1);
  out
  ```

---

### [PRO-04-08] INFO — ALPN Parsing Does Not Distinguish Absent ALPN From Unmatched ALPN

- **Location**: `crates/tls-slim/src/parse.rs:244-265` (and `crates/tls-slim/src/handshake.rs:367-373`)
- **BoringSSL Reference**: `ssl/extensions.cc:1503-1609` (`default_alpn_select_cb` / `ssl_negotiate_alpn` returns `SSL_AD_NO_APPLICATION_PROTOCOL` (120) when ALPN is offered with no overlap, unless callback explicitly returns `SSL_TLSEXT_ERR_NOACK`).
- **Details**:
  `ParsedClientHello` stores only `alpn_http11: bool` and `alpn_acme_tls1: bool`, not `has_alpn: bool`. If a client offers ALPN `["h2"]` only, `handshake.rs` selects `SelectedAlpn::None` and omits ALPN from `EncryptedExtensions` rather than aborting with `no_application_protocol` (120) per RFC 7301 §3.2. While permissive omission is intentional in some HTTP/1.1-fallback servers, tracking `has_alpn` would allow strict RFC 7301 / BoringSSL default behavior if desired.
