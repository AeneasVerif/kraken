# PRO-03 Cryptographic Security Audit: `tls-slim` Record Layer (`lib.rs`)

- **Target**: `/usr/local/google/home/andreser/.gemini/jetski/scratch/bao-httpd/crates/tls-slim/src/lib.rs` (498 LOC)
- **Trusted Reference**: Google BoringSSL (`ssl/tls_record.cc`, `ssl/tls13_both.cc`, `ssl/tls13_enc.cc`, `ssl/ssl_aead_ctx.cc`, `crypto/mem.cc`) & RFC 8446 / RFC 8737
- **Scope**: Record framing, AES-128-GCM nonce/sequence overflow, inner content type & padding stripping, plaintext/encrypted alerts, `KeyUpdate`, `CloseNotify`, `AcmeTls1` app-data isolation, secret zeroization, RV32IMAC / Baochip-1x safety.

## Executive Summary

| Severity | Count |
|----------|-------|
| CRITICAL | 0 |
| HIGH     | 0 |
| MEDIUM   | 4 |
| LOW      | 4 |
| INFO     | 1 |

The core TLS 1.3 AES-128-GCM record encryption/decryption construction, 64-bit sequence-number overflow guards (`u64::MAX`), `AcmeTls1` (RFC 8737) application-data and `KeyUpdate` isolation, post-handshake plaintext/CCS rejection, and zero-panic slice indexing on RV32IMAC are solid. However, line-by-line comparison against BoringSSL identified **4 MEDIUM** and **4 LOW** findings covering RFC 8446 §5.4 `TLSInnerPlaintext` length enforcement, unbounded empty-record DoS, unenforced post-`close_notify` state flags, swallowed hardware `CryptoError` codes, missing `legacy_record_version` validation, alert-handling divergences, and secret zeroization gaps.

---

## Findings

### [PRO-03-01] MEDIUM — `TLSInnerPlaintext` length limit (`2^14 + 1`) not enforced before stripping zero padding

- **Location**: `crates/tls-slim/src/lib.rs:241, 261, 277-280`
- **BoringSSL Reference**: `ssl/tls_record.cc:202-210`
- **Details**:
  `decrypt_record` bounds outer `rec_len <= MAX_TLS_CIPHERTEXT` (`16640`), giving `ct_len = rec_len - 16` up to `16624` bytes. It then strips trailing zero padding via `strip_inner_plaintext(&scratch.buf[..ct_len])` and only checks `pt_len > MAX_TLS_PLAINTEXT` (`16384`) *after* padding removal.
  RFC 8446 §5.4 mandates that the full encoded `TLSInnerPlaintext` (`content || ContentType || zeros`) MUST NOT exceed `2^14 + 1` (`16385`) octets. BoringSSL explicitly enforces this on the unstripped AEAD output in `ssl/tls_record.cc:204-210`:
  ```cpp
  size_t plaintext_limit =
      has_padding ? SSL3_RT_MAX_PLAIN_LENGTH + 1 : SSL3_RT_MAX_PLAIN_LENGTH;
  if (out->size() > plaintext_limit) {
    *out_alert = SSL_AD_RECORD_OVERFLOW;
    return ssl_open_record_error;
  }
  ```
- **Exploit / Failure Scenario**: A peer can send a `16384`-byte plaintext + `1`-byte `ContentType` + `239` bytes of zero padding (`ct_len = 16624`, `rec_len = 16640`), violating RFC 8446 §5.4 and breaking conformance with BoringSSL/TLS 1.3 test suites (e.g., BoGo).
- **Minimal Fix**: Check `ct_len > MAX_TLS_PLAINTEXT + 1` immediately after AEAD decryption (matching BoringSSL `tls_record.cc:206`):
  ```rust
  if ct_len > MAX_TLS_PLAINTEXT + 1 {
      return Err(TlsError::RecordOverflow);
  }
  let (inner_type, pt_len) = strip_inner_plaintext(&scratch.buf[..ct_len])?;
  ```

---

### [PRO-03-02] MEDIUM — Missing consecutive empty record limit enables CPU / AEAD DoS

- **Location**: `crates/tls-slim/src/lib.rs:173-185, 282-292`
- **BoringSSL Reference**: `ssl/tls_record.cc:30-34, 231-241, 255-260`
- **Details**:
  `EstablishedConn::decrypt_record` accepts an unlimited number of consecutive zero-length encrypted `CT_APPLICATION_DATA` records (`pt_len == 0`), returning `Ok(DecryptEvent::AppData { consumed: total, len: 0 })` every time.
  BoringSSL bounds consecutive empty records to `kMaxEmptyRecords = 32` (`ssl/tls_record.cc:34, 232-238`) and rejects excess empty records with `SSL_AD_UNEXPECTED_MESSAGE`, resetting the counter only when `!out->empty()` (`ssl/tls_record.cc:257-260`).
- **Exploit / Failure Scenario**: On the single-core RV32IMAC Baochip-1x MCU, a malicious client can stream minimal 22-byte empty TLS 1.3 `AppData` records (5-byte header + 1-byte `0x17` + 16-byte tag), pinning the CPU and SCE AES-GCM engine in an unbounded decrypt loop without ever advancing HTTP state or triggering read timeouts.
- **Minimal Fix**: Add `pub const MAX_EMPTY_RECORDS: u8 = 32;` and `empty_records_rx: u8` to `EstablishedConn`. In `decrypt_record`, after `strip_inner_plaintext`:
  ```rust
  if pt_len == 0 {
      if self.empty_records_rx >= MAX_EMPTY_RECORDS {
          return Err(TlsError::UnexpectedMessage);
      }
      self.empty_records_rx += 1;
  } else {
      self.empty_records_rx = 0;
  }
  ```

---

### [PRO-03-03] MEDIUM — Post-`close_notify` flags (`FLAG_PEER_CLOSED` / `FLAG_LOCAL_CLOSED`) are not enforced, and `FLAG_LOCAL_CLOSED` is set before encryption succeeds

- **Location**: `crates/tls-slim/src/lib.rs:230-235, 298-300, 369-376, 403-430`
- **BoringSSL Reference**: `ssl/tls_record.cc:95-97`
- **Details**:
  1. `decrypt_record` sets `FLAG_PEER_CLOSED` on `close_notify` (line 299) but never checks `self.is_peer_closed()` at entry. BoringSSL immediately short-circuits at `ssl/tls_record.cc:95-97`:
     ```cpp
     if (ssl->s3->read_shutdown == ssl_shutdown_close_notify) {
       return ssl_open_record_close_notify;
     }
     ```
     RFC 8446 §6.1 requires that any data received after `close_notify` MUST be ignored.
  2. `encrypt_inner` never checks `self.is_local_closed()`, permitting callers to encrypt and transmit application data or `KeyUpdate` records after sending `close_notify` (violating RFC 8446 §6.1).
  3. `encrypt_close_notify` sets `self.flags |= FLAG_LOCAL_CLOSED;` at line 374 *before* calling `self.encrypt_inner(...)`. If `encrypt_inner` fails with `BufferTooSmall`, `CryptoBusy`, or `SequenceOverflow`, `FLAG_LOCAL_CLOSED` is permanently latched even though no `close_notify` was emitted.
- **Exploit / Failure Scenario**: A peer sending `close_notify` followed by pipelined `AppData` or `KeyUpdate` records will have post-close data processed if the server driver loops on `decrypt_record`. Conversely, a transient `CryptoBusy`/`BufferTooSmall` during `encrypt_close_notify` falsely marks the connection locally closed.
- **Minimal Fix**:
  - At the top of `decrypt_record`:
    ```rust
    if self.is_peer_closed() {
        return Ok(DecryptEvent::CloseNotify { consumed: 0 });
    }
    ```
  - At the top of `encrypt_inner`:
    ```rust
    if self.is_local_closed() {
        return Err(TlsError::UnexpectedMessage);
    }
    ```
  - In `encrypt_close_notify`:
    ```rust
    let n = self.encrypt_inner(CT_ALERT, &[1, 0], tx_out, sym)?;
    self.flags |= FLAG_LOCAL_CLOSED;
    Ok(n)
    ```

---

### [PRO-03-04] MEDIUM — `decrypt_record` swallows `CryptoError::QueueFull` and `CryptoError::HardwareFault` as `TlsError::BadRecordMac`

- **Location**: `crates/tls-slim/src/lib.rs:92-100, 267-274`
- **BoringSSL Reference**: `ssl/tls_record.cc:182-193` (compare `lib.rs:495`)
- **Details**:
  `lib.rs:92-100` defines `impl From<CryptoError> for TlsError` to map `QueueFull => CryptoBusy`, `AuthFailed => BadRecordMac`, and `_ => CryptoFault`. While `encrypt_record_with_key` (line 495) uses `?` to preserve these distinctions, `decrypt_record` (line 274) uses `.map_err(|_| TlsError::BadRecordMac)?`.
- **Exploit / Failure Scenario**: Under load on Baochip-1x, if the SCE AES-GCM peripheral returns `CryptoError::QueueFull` or `CryptoError::HardwareFault`, `decrypt_record` converts it into `TlsError::BadRecordMac` (fatal alert 20), aborting a valid TLS connection instead of letting the async runtime retry on `CryptoBusy` (note `self.client_seq` has not yet been incremented, so retry would be completely safe).
- **Minimal Fix**: Replace `.map_err(|_| TlsError::BadRecordMac)?;` on line 274 with `?;`.

---

### [PRO-03-05] LOW — Missing `legacy_record_version` (`0x0303`) check on incoming encrypted records

- **Location**: `crates/tls-slim/src/lib.rs:236-256`
- **BoringSSL Reference**: `ssl/tls_record.cc:87, 117-130`
- **Details**:
  `decrypt_record` never checks `wire[1..3]` (`legacy_record_version`). RFC 8446 §5.2 specifies that `legacy_record_version` is always `0x0303` for TLS 1.3 `TLSCiphertext`, and BoringSSL enforces `version == TLS1_2_VERSION` (`0x0303`) at `ssl/tls_record.cc:123-130`, returning `SSL_AD_PROTOCOL_VERSION` (alert 70) on mismatch.
- **Exploit / Failure Scenario**: Because `wire[..5]` is passed as AAD to AES-128-GCM, an active MITM cannot tamper with `wire[1..3]` without failing authentication; however, a non-conformant peer or compliance test sending an invalid record version (e.g., `0x0301` or `0x0000`) with a matching GCM tag is erroneously accepted.
- **Minimal Fix**: Right after `if wire.len() < 5`:
  ```rust
  if wire[1] != 0x03 || wire[2] != 0x03 {
      return Err(TlsError::ProtocolVersion);
  }
  ```

---

### [PRO-03-06] LOW — Alert handling divergences: `close_notify` ignores `level` byte, and `PeerAlert::alert_description()` emits `internal_error` (80)

- **Location**: `crates/tls-slim/src/lib.rs:77-89, 293-304`
- **BoringSSL Reference**: `ssl/tls_record.cc:462-499`
- **Details**:
  1. At lines 297-303, `if desc == 0` treats any `level` (including `level == 2` fatal or invalid values like `0` or `0xff`) as a normal `CloseNotify`. BoringSSL (`ssl/tls_record.cc:462-499`) only accepts `level == 1` (`SSL3_AL_WARNING`) for `close_notify`, treats `level == 2` (`SSL3_AL_FATAL`) as a fatal error, and rejects any other `level` with `SSL_AD_ILLEGAL_PARAMETER` (47).
  2. `TlsError::alert_description()` (lines 77-89) returns `u8` with a catch-all `_ => 80` (`internal_error`). If a caller sends an alert using `err.alert_description()` on `Err(TlsError::PeerAlert(..))`, it will transmit an `internal_error` alert in reply to a peer's fatal alert, violating RFC 8446 §6.2 and BoringSSL `ssl/tls_record.cc:493` (`*out_alert = 0; // No alert to send back`).
- **Exploit / Failure Scenario**: Invalid alert levels are misclassified as clean shutdowns, and callers translating `TlsError` to fatal alerts can trigger alert-on-alert loops upon receiving peer fatal alerts.
- **Minimal Fix**:
  - In `CT_ALERT`:
    ```rust
    match (level, desc) {
        (1, 0) => {
            self.flags |= FLAG_PEER_CLOSED;
            Ok(DecryptEvent::CloseNotify { consumed: total })
        }
        (1 | 2, _) => Err(TlsError::PeerAlert(level, desc)),
        _ => Err(TlsError::IllegalParameter),
    }
    ```
  - Change `alert_description(self) -> Option<u8>`, returning `None` for `Self::PeerAlert(_, _)` and `Self::CryptoBusy`.

---

### [PRO-03-07] LOW — Secret zeroization gaps (`ServerConfig` `Copy` ticket key, `RecordScratch`, key-rotation stack temporaries, TX plaintext on error)

- **Location**: `crates/tls-slim/src/lib.rs:103-110, 133-149, 195-209, 262-274, 325-333, 390-398, 491-495`
- **BoringSSL Reference**: `crypto/mem.cc` (`OPENSSL_cleanse`)
- **Details**:
  1. `ServerConfig<'a>` derives `Clone, Copy` while owning `pub ticket_key: Option<[u8; 16]>` by value. Every by-value pass/copy duplicates the long-lived AES-128-GCM session-ticket key on the stack, and `Copy` prevents implementing `Drop` to zeroize it.
  2. `RecordScratch` (shared across all connections, holding decrypted HTTP plaintext/cookies/tokens) does not implement `Drop` with `zeroize(&mut self.buf)`, and `decrypt_record` does not scrub `scratch.buf[..ct_len]` if `aes128_gcm_decrypt_in_place` fails or if post-decrypt validation fails (`AcmeTls1`, `RecordOverflow`, `strip_inner_plaintext`).
  3. In `decrypt_record` (lines 325-333) and `encrypt_key_update` (lines 390-398), stack temporaries `next_secret`, `k`, and `iv` are copied into `self` and left unzeroized on the stack.
  4. In `encrypt_record_with_key` (lines 491-495), `plaintext` is copied into `tx_out[5..5 + inner_len]` before `aes128_gcm_encrypt_in_place`; if encryption returns `Err`, unencrypted plaintext remains in the TX buffer.
- **Exploit / Failure Scenario**: Memory disclosure / post-mortem RAM dump or stack-reuse bugs can recover the long-lived `ticket_key` (allowing ticket forgery/decryption), rotated traffic keys, or previous connections' decrypted HTTP payloads from `RecordScratch`.
- **Minimal Fix**:
  - Change `ServerConfig::ticket_key` to `Option<&'a [u8; 16]>` (so the owner can zeroize it on drop/rotation without `Copy` duplicating key bytes).
  - Implement `Drop for RecordScratch { fn drop(&mut self) { zeroize(&mut self.buf); } }` and zeroize `scratch.buf[..ct_len]` on decrypt error.
  - Zeroize `mut next_secret`, `mut k`, and `mut iv` immediately after assigning to `self`.
  - On `aes128_gcm_encrypt_in_place` error in `encrypt_record_with_key`, zeroize `tx_out[5..5 + inner_len]`.

---

### [PRO-03-08] LOW — `encrypt_record_with_key` lacks internal `MAX_TLS_PLAINTEXT` guard; malformed `KeyUpdate` returns `UnexpectedMessage` instead of `DecodeError`

- **Location**: `crates/tls-slim/src/lib.rs:310-341, 468-498`
- **BoringSSL Reference**: `ssl/ssl_aead_ctx.cc:155`, `ssl/tls13_both.cc:716-726`
- **Details**:
  1. `encrypt_record_with_key` is `pub(crate)` and computes `rec_len = plaintext.len() + 17` without checking `plaintext.len() <= MAX_TLS_PLAINTEXT`. Any crate-internal caller passing `> 65518` bytes would silently truncate `(rec_len >> 8) as u8` in the 16-bit TLS record length header (or overflow `usize` on 32-bit RV32IMAC if near `usize::MAX`).
  2. In `decrypt_record`'s `CT_HANDSHAKE` arm (lines 310-341), a message with `scratch.buf[0] == 0x18` (`KeyUpdate`) but wrong length (`pt_len != 5` or 24-bit handshake length `!= 1`) falls through to `Err(TlsError::UnexpectedMessage)` (alert 10) instead of `Err(TlsError::DecodeError)` (alert 50), diverging from BoringSSL `ssl/tls13_both.cc:719-725` and RFC 8446.
- **Exploit / Failure Scenario**: A future internal caller of `encrypt_record_with_key` could emit malformed/truncated TLS headers; malformed `KeyUpdate` messages emit the wrong TLS alert code.
- **Minimal Fix**:
  - Add at the top of `encrypt_record_with_key`:
    ```rust
    if plaintext.len() > MAX_TLS_PLAINTEXT {
        return Err(TlsError::RecordOverflow);
    }
    ```
  - In `CT_HANDSHAKE`, check `if pt_len >= 1 && scratch.buf[0] == 0x18` first, returning `TlsError::DecodeError` if `pt_len != 5 || scratch.buf[1..4] != [0, 0, 1]`.

---

### [PRO-03-09] INFO — Minor intentional / RFC-compliant divergences from BoringSSL

- `strip_inner_plaintext` (line 462) returns `UnexpectedMessage` (10) on all-zero inner plaintext, which follows RFC 8446 §5.4 verbatim (BoringSSL `ssl/tls_record.cc:223` sends `SSL_AD_DECRYPT_ERROR` = 51).
- `KeyUpdate` with `req > 1` (line 318) returns `IllegalParameter` (47), which follows RFC 8446 §4.6.3 verbatim (BoringSSL `ssl/tls13_both.cc:724` sends `SSL_AD_DECODE_ERROR` = 50).
- `rec_type != CT_APPLICATION_DATA` (line 252) returns `UnexpectedMessage` (10) vs BoringSSL `SSL_AD_DECODE_ERROR` (50, `ssl/tls_record.cc:216`); `rec_len < 17` (line 255) returns `DecodeError` (50) vs BoringSSL `SSL_AD_BAD_RECORD_MAC` (20) / `SSL_AD_DECRYPT_ERROR` (51).
- `user_canceled` warning alert `(1, 90)` terminates the connection rather than being skipped as in BoringSSL `ssl/tls_record.cc:468-487` (JDK11 workaround).
- Post-handshake `KeyUpdate` must fit in a single TLS record (unfragmented) and is capped at `MAX_PEER_KEY_UPDATES = 4` per connection (vs BoringSSL `kMaxKeyUpdates = 32` consecutive) — both are reasonable DoS/footprint tradeoffs for an embedded MCU.
- Sequence number overflow guard (`u64::MAX`, lines 257 & 416) matches BoringSSL `ssl/tls_record.cc:175, 303`; RFC 8446 §5.5 recommends initiating `KeyUpdate` before `2^24.5` full-size AES-128-GCM records.
