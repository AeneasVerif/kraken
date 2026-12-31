# BSSL-DIFF-3: `crates/tls-slim` TLS 1.3 Record Layer, AEAD Framing, Nonce/Sequence Numbers, Padding & Fragmentation Audit

- **Auditor**: BSSL-DIFF-3 (Cryptographic Security Auditor)
- **Target**:
  - `crates/tls-slim/src/lib.rs` (lines 1–590)
  - `crates/tls-slim/src/handshake.rs` (lines 1–1133)
  - `crates/tls-slim/src/sha256.rs` (lines 206–281: `hkdf_expand_label`, `traffic_keys`, `make_nonce`, `ct_eq`, `zeroize`)
- **Trusted Behavioral Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`):
  - `ssl/tls_record.cc`
  - `ssl/ssl_aead_ctx.cc`
  - `ssl/tls13_enc.cc`
  - `ssl/tls_method.cc`
  - `ssl/s3_both.cc`
  - `ssl/s3_pkt.cc`
  - `ssl/tls13_both.cc`
  - `ssl/tls13_server.cc`
  - `ssl/handshake.cc`
  - `ssl/handshake_server.cc`
  - `ssl/ssl_lib.cc`
  - `ssl/ssl_buffer.cc`
  - `ssl/ssl_cipher.cc`
  - `include/openssl/ssl3.h`
  - `crypto/fipsmodule/cipher/e_aes.cc.inc`
- **Mode**: Strictly READ-ONLY on all source code.

---

## Executive Summary

| Classification | CRITICAL | HIGH | MEDIUM | LOW | INFO | Total |
|---|---:|---:|---:|---:|---:|---:|
| **REMOVE (Fix to match BoringSSL)** | 0 | 5 | 6 | 1 | 0 | **12** |
| **JUSTIFIED DIFFERENCE** | — | — | — | — | — | **12** |

### Verified Cryptographic & Framing Parity (Matches BoringSSL)
Before detailing every divergence, the following core cryptographic and framing primitives were verified line-by-line against BoringSSL and **match exactly**:
1. **AEAD AAD**: Exact 5-byte `TLSCiphertext` outer header `[23, 0x03, 0x03, hi, lo]` (`lib.rs:300, 567-574`, `handshake.rs:800` ↔ BoringSSL `tls_record.cc:146, 289-300`, `ssl_aead_ctx.cc:210-212`).
2. **Nonce Construction (`iv ^ be64(seq)`)**: `make_nonce` (`sha256.rs:262-269`) left-pads big-endian 64-bit `seq` with 4 zero bytes and XORs with 12-byte `iv`, bit-for-bit identical to BoringSSL (`ssl_aead_ctx.cc:257-286, 334-373`) and RFC 8446 §5.3.
3. **Traffic Key & Label Derivation**: `hkdf_expand_label` (`sha256.rs:207-242`) and `traffic_keys` (`sha256.rs:255-259`) use exact `"tls13 "` prefix and labels (`"key"`, `"iv"`, `"traffic upd"`, `"c hs traffic"`, `"s hs traffic"`, `"c ap traffic"`, `"s ap traffic"`, `"derived"`, `"finished"`, `"res master"`, `"res binder"`, `"resumption"`), matching BoringSSL `tls13_enc.cc:103-135, 198-204, 339-465`.
4. **Sequence Number Reset & Hard Wraparound Guard**: `client_seq` and `server_seq` initialize to `0` on handshake→application switch (`lib.rs:224-225`), `NewSessionTicket` consumes `server_seq = 0` (`handshake.rs:868`), `KeyUpdate` resets `client_seq = 0` (`lib.rs:402`) and `server_seq = 0` after encrypting `KeyUpdate` under the old key (`lib.rs:462, 475`), and both directions reject `seq == u64::MAX` with `SequenceOverflow` (alert 80 = `internal_error`), matching BoringSSL `tls_record.cc:175-178, 303-305`, `tls_method.cc:70, 99`, and `e_aes.cc.inc:1192`.
5. **Initial `ClientHello` Record Version & Established Encrypted Record Version**: `0x03xx` accepted in null-cipher `AwaitClientHello` (`handshake.rs:198` ↔ `tls_record.cc:118-121`); strict `0x0303` enforced in `EstablishedConn::decrypt_record` (`lib.rs:265` ↔ `tls_record.cc:123`) and on all emitted records (`lib.rs:569-570`, `handshake.rs:688-689, 704-705` ↔ `tls_record.cc:87`).
6. **`TLSInnerPlaintext` Max Length (`16385` B) Checked After AEAD Auth**: `lib.rs:311-314` enforces `ct_len <= 16384 + 1` *after* GCM tag verification (`RecordOverflow` = 22), matching BoringSSL `tls_record.cc:204-210` (passing all `LargePlaintext-TLS13-Padded-*` boundary cases: `8192+1+8192=16385` OK, `16384+1+1=16386` rejected).
7. **Consecutive Empty Encrypted AppData Cap (`kMaxEmptyRecords = 32`)**: `lib.rs:30, 328-333` permits 32 consecutive 0-byte records and rejects the 33rd with `UnexpectedMessage` (10), matching BoringSSL `tls_record.cc:34, 232-238`.
8. **Invalid Inner `ContentType` Rejection**: Unknown inner types (including encrypted `CT_CHANGE_CIPHER_SPEC = 20`) are rejected with `UnexpectedMessage` (10) (`lib.rs:411-414`, `handshake.rs:818-820` ↔ `s3_pkt.cc:268-271`, `s3_both.cc:517-521`).
9. **Half-Close & Post-`close_notify` Behavior**: `is_peer_closed()` returns `CloseNotify { consumed: 0 }` without decrypting further records (`lib.rs:258-260` ↔ `tls_record.cc:95-97`); `is_local_closed()` blocks further TX only after `encrypt_close_notify` succeeds (`lib.rs:446-447, 487-489` ↔ `s3_pkt.cc:45-48, 338-344`).
10. **Memory Safety, Panic-Freedom & Baochip-1x Silicon Errata**: `#![no_std]`, `#![forbid(unsafe_code)]`, zero MMIO/atomics/inline assembly/unaligned casts, zero integer overflows or OOB slice panics on untrusted wire inputs across RV32IMAC, and no Baochip-1x hardware errata (`BLEP-001`..`007`, `RRC_CR`, `WFI`) triggered in `tls-slim`.

---

## Part I: REMOVE (Fix to Match BoringSSL)

### DIFF-R01 [HIGH] — Unauthenticated plaintext `CT_ALERT` accepted in `AwaitClientFinished` after handshake keys are active
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/handshake.rs:280-286, 326-328`
- **BoringSSL Reference**: `ssl/tls13_server.cc:1253, 1289` (`tls13_set_traffic_key` installs `client_handshake_secret` for `evp_aead_open` before reading `ClientFinished`); `ssl/tls_record.cc:151-193` (once `!aead_read_ctx->is_null_cipher()`, ONLY exact middlebox CCS `{0x01}` bypasses AEAD; all other records—including plaintext `CT_ALERT`—are passed to `aead_read_ctx->Open()` and fail with `SSL_AD_BAD_RECORD_MAC` (20)).
- **Divergence**:
  In `HsState::AwaitClientFinished`, the server has already sent `ServerHello` and derived `client_handshake_secret`. However, `feed_wire_inner` explicitly accepts plaintext `CT_ALERT` records (`rlen == 2`, version `0x03xx`) and returns `Err(TlsError::PeerAlert(self.buf[0], self.buf[1]))` without authenticating the record or even checking that `level ∈ {1, 2}`:
  ```rust
  CT_ALERT => {
      if rlen != 2 {
          return Err(TlsError::DecodeError);
      }
      self.rec_rem = 2;
      self.buf_len = 0;
  }
  // ...
  CT_ALERT => {
      return Err(TlsError::PeerAlert(self.buf[0], self.buf[1]));
  }
  ```
- **Exploit / Failure Scenario**:
  1. An unauthenticated on-path attacker injects a 7-byte plaintext record `[21, 0x03, 0x00, 0x00, 0x02, 0x02, 0x28]` after `ServerHello`; `tls-slim` treats it as a legitimate `PeerAlert` (and `alert_to_send()` returns `None`, suppressing the `bad_record_mac` alert).
  2. A malformed alert with an invalid level (e.g., `level = 0` or `level = 99`) or an invalid TLS 1.3 warning alert (e.g., `(1, 42)`) is reported as `PeerAlert` instead of failing with `BadRecordMac` / `IllegalParameter` / `DecodeError`.
- **Minimal Exact Fix**:
  Remove the `CT_ALERT` bypass arm in `HsState::AwaitClientFinished` (`handshake.rs:280-286, 326-328`). Once handshake keys are active, only exact middlebox `ChangeCipherSpec` (`{0x01}` with version `0x0303`) bypasses AEAD; all other records go through AEAD open (failing with `BadRecordMac` if unencrypted or `< 16` bytes), matching BoringSSL `tls_record.cc:153-193`.

---

### DIFF-R02 [HIGH] — `AwaitClientFinished` cannot reassemble fragmented `ClientFinished`, hardcodes `client_hs_seq = 0`, and rejects padded `ClientFinished` > 4096 B
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/handshake.rs:252-338, 786-839`
- **BoringSSL Reference**: `ssl/tls_record.cc:133, 182-229` (records up to `SSL3_RT_MAX_ENCRYPTED_LENGTH`, inner plaintext up to `16385` B, `read_sequence++` per record); `ssl/s3_both.cc:380-462, 510-530` (`tls_open_handshake` reassembles arbitrary multi-record handshake fragments, tested with 1-byte fragments in `ssl/test/runner/state_machine_tests.go:1503`); `ssl/tls13_server.cc:1446-1489`.
- **Divergence**:
  `AwaitClientFinished` assumes `ClientFinished` arrives in **one** encrypted record of `<= 4096` bytes (`MAX_HANDSHAKE_BUF`) at hardcoded sequence number `0`:
  1. `handshake.rs:295`: `if (rlen as usize) > MAX_HANDSHAKE_BUF { return Err(TlsError::RecordOverflow); }` rejects any legitimately RFC 8446 §5.4 padded `ClientFinished` record in `4097..=16401` bytes (even a 4096-byte padded record `4096 + 1 + 16 = 4113` B fails with `RecordOverflow`).
  2. `handshake.rs:329-332, 796, 828`: `feed_wire_inner` latches `HS_FLAG_CF_READY` after the first `CT_APPLICATION_DATA` record, `process_client_finished` hardcodes `make_nonce(&c_iv, 0)`, and rejects `pt_len != 36` with `DecodeError`. Any client that fragments the 36-byte `ClientFinished` across ≥ 2 records (e.g., 4-byte header + 32-byte MAC, or BoringSSL's `MaxHandshakeRecordLength = 1` test) or sends a `user_canceled` alert before `ClientFinished` fails the handshake.
  3. Because `process_client_finished` lacks a `ct_len > MAX_TLS_PLAINTEXT + 1` check after decryption, raising `MAX_HANDSHAKE_BUF` without adding that check would violate RFC 8446 §5.4.
- **Exploit / Failure Scenario**:
  Interop failure against any conformant TLS 1.3 client that pads handshake records to ≥ 4096 bytes (traffic-analysis resistance) or fragments `ClientFinished` across two TLS records (RFC 8446 §5.1 explicitly permits splitting any handshake message across records of ≥ 1 byte).
- **Minimal Exact Fix**:
  1. Add `client_hs_seq: u64` and `cf_len: u8` (plus `cf_buf: [u8; 36]` or reuse `self.buf[..36]`) to `HandshakeSlot`.
  2. In `AwaitClientFinished`, accept encrypted records up to `MAX_TLS_CIPHERTEXT` (`16640`) — streaming the ciphertext directly into `RecordScratch` (or if `feed_wire` must remain independent of `RecordScratch`, accept up to `MAX_TLS_CIPHERTEXT` when `poll` passes `RecordScratch` to a `feed_and_poll` / record-decrypt step; if keeping `HandshakeSlot` at 4 KiB without `RecordScratch` in `feed_wire`, at minimum track `client_hs_seq` and reassemble multi-record fragmented `ClientFinished` into `cf_buf[..36]`, resetting `HS_FLAG_CF_READY` after each partial fragment until `cf_len == 36` and enforcing `ct_len <= MAX_TLS_PLAINTEXT + 1`).
  3. Increment `client_hs_seq` on every decrypted handshake-epoch record (guarding `u64::MAX` -> `SequenceOverflow`), and reject non-handshake inner record types (other than alerts) if `cf_len > 0` (`UnexpectedMessage`, matching `tls_record.cc:247-253`).

---

### DIFF-R03 [HIGH] — Post-handshake `KeyUpdate` cannot be fragmented across records AND `MAX_PEER_KEY_UPDATES = 4` is a lifetime cap instead of consecutive `kMaxKeyUpdates = 32`
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:28, 366-410`
- **BoringSSL Reference**: `ssl/s3_pkt.cc:251-266` (`tls_append_handshake_data` on `SSL3_RT_HANDSHAKE`); `ssl/s3_both.cc:380-462`; `ssl/handshake.cc:155-159` (`ssl_max_handshake_message_len` returns `1` for TLS 1.3 server → 5-byte `KeyUpdate` reassembly buffer); `ssl/tls_record.cc:247-253` (rejects non-handshake records interleaved mid-fragment); `ssl/tls13_both.cc:41, 747-752` (`kMaxKeyUpdates = 32` consecutive); `ssl/ssl_lib.cc:905` (`key_update_count = 0` on non-empty AppData); `ssl/test/runner/key_update_tests.go:32-39` (`KeyUpdate-ToServer` sends 10 KeyUpdates).
- **Divergence**:
  1. **No fragmentation support (`lib.rs:373-380`)**: Requires the entire 5-byte `KeyUpdate` message (`[0x18, 0, 0, 1, req]`) in a single TLS record (`pt_len == 5`), rejecting any fragmented `KeyUpdate` (e.g., 4+1 or 1-byte records permitted by RFC 8446 §5.1) with `DecodeError`.
  2. **Lifetime cap of 4 instead of consecutive cap of 32 (`lib.rs:28, 385-388`)**: `self.key_updates_rx` is incremented on every `KeyUpdate` and **never reset** when application data is received.
- **Exploit / Failure Scenario**:
  1. Any long-lived HTTP/1.1 keep-alive connection that rotates traffic keys periodically (or before reaching RFC 8446 §5.5's AES-128-GCM $2^{24.5}$ record confidentiality bound) is forcibly killed with `UnexpectedMessage` on the 5th `KeyUpdate` — directly conflicting with RFC 8446 §5.5 cryptographic hygiene and failing BoringSSL's `KeyUpdate-ToServer` (10 KeyUpdates).
  2. A client splitting a 5-byte `KeyUpdate` across 2 records (valid per RFC 8446 §5.1) is disconnected with `DecodeError`.
- **Minimal Exact Fix**:
  1. Change `MAX_PEER_KEY_UPDATES` to `32` (matching BoringSSL `kMaxKeyUpdates = 32`) and reset `self.key_updates_rx = 0;` in the `CT_APPLICATION_DATA` arm whenever `pt_len > 0` (matching `ssl_lib.cc:905`).
  2. Add `ku_buf: [u8; 5]` + `ku_len: u8` to `EstablishedConn` (6 bytes; note `EstablishedConn` currently has 4 bytes of struct padding at 140→144 B, so this costs only 8 B total -> 152 B). Reassemble partial `CT_HANDSHAKE` fragments into `ku_buf`: reject `ku_buf[0] != 0x18` immediately (`UnexpectedMessage`), reject non-`CT_HANDSHAKE` (non-alert) records while `ku_len > 0` (`UnexpectedMessage`, `tls_record.cc:248`), and once 5 bytes are assembled, reject any trailing bytes in that final record with `UnexpectedMessage` (`tls_method.cc:47-50`).

---

### DIFF-R04 [HIGH] — `EstablishedConn` does not poison connection state or zeroize traffic keys on fatal record/AEAD errors
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:186-205, 251-416, 479-510`
- **BoringSSL Reference**: `ssl/ssl_buffer.cc:236-240` → `ssl/s3_pkt.cc:348` (`write_shutdown = ssl_shutdown_error`), `ssl/ssl_lib.cc:842, 887` (`read_shutdown = ssl_shutdown_error`); RFC 8446 §5.2 (*"If the decryption fails, the receiver MUST terminate the connection with a `bad_record_mac` alert"*) & §5.5. Compare also `HandshakeSlot::feed_wire` (`handshake.rs:170-175`), which *does* poison state and zeroize secrets on error (`PRO-01 MEDIUM-03`).
- **Divergence**:
  `EstablishedConn` has no `FLAG_FATAL_ERROR` state and never scrubs its keys when returning a fatal error from `decrypt_record` or `encrypt_inner`.
- **Exploit / Failure Scenario**:
  Although `bao-server` currently drops the connection on `decrypt_record` errors (`bao-server/src/lib.rs:1452`), `tls-slim` is a standalone public crate (and note `bao-server/src/lib.rs:1424-1425` actually ignores errors from `encrypt_key_update(...).ok()`!):
  1. **Unlimited GCM forgery retries**: If a caller ignores `Err(TlsError::BadRecordMac)` and calls `decrypt_record` again, `self.client_seq` was not incremented and `client_key`/`client_iv` remain live, permitting unlimited forgery attempts against the same `(client_key, nonce)` (violating RFC 8446 §5.2 and §5.5 integrity limits).
  2. **Nonce reuse on `CryptoFault`**: If `sym.aes128_gcm_encrypt_in_place` fails with `CryptoFault` after emitting partial output (or hardware fault), `self.server_seq` is not incremented and `server_key`/`server_iv` remain live; retrying with different plaintext reuses the AES-GCM `(key, nonce)` pair, breaking confidentiality (plaintext XOR recovery) and GHASH authenticity (key `H` recovery).
- **Minimal Exact Fix**:
  Add `const FLAG_FATAL: u8 = 0x08;` and a helper `fn poison(&mut self)` that sets `FLAG_FATAL` and zeroizes `client_key`, `client_iv`, `server_key`, `server_iv`, `client_app_secret`, `server_app_secret`. Reject all calls to `decrypt_record` and `encrypt_inner` if `(self.flags & FLAG_FATAL) != 0` with `Err(TlsError::UnexpectedMessage)` (or sticky error), and call `self.poison()` on every returned `Err(e)` except retryable/caller-buffer errors (`TlsError::CryptoBusy`, `TlsError::BufferTooSmall`).

---

### DIFF-R05 [HIGH] — Short encrypted records (`rec_len < 16` and `rec_len == 16`) return wrong alerts before AEAD tag verification
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:283-285`, `crates/tls-slim/src/handshake.rs:289-294, 787-789`
- **BoringSSL Reference**: `ssl/ssl_aead_ctx.cc:238-245` (`in.size() < overhead (16)` → `Open()` returns `false`); `ssl/tls_record.cc:182-193` (ALL `Open()` failures—including `< 16` B and unauthenticated `== 16` B records—return `SSL_AD_BAD_RECORD_MAC` (20)); `ssl/tls_record.cc:220-228` (ONLY after `Open()` verifies the 16-byte GCM tag over 0-byte `TLSInnerPlaintext` does `out->empty()` trigger the empty-inner-plaintext error).
- **Divergence**:
  1. `lib.rs:283-285` (`EstablishedConn::decrypt_record`):
     ```rust
     if rec_len < 17 {
         return Err(TlsError::DecodeError);
     }
     ```
     Returns `DecodeError` (50) for ALL `rec_len < 17` (`0..=16`), diverging from BoringSSL (`BadRecordMac` 20 for `0..=15` and for forged `16`-byte records) AND contradicting `handshake.rs:289-294`.
  2. `handshake.rs:292-294` (`AwaitClientFinished`):
     ```rust
     if rlen == 16 {
         return Err(TlsError::DecryptError);
     }
     ```
     Returns `DecryptError` (51) **without verifying the 16-byte AEAD tag**! A forged/corrupted 16-byte record gets `DecryptError` (51) instead of `BadRecordMac` (20). Furthermore, `handshake.rs:787-789` still contains unreachable `if rec_len < 17 { return Err(TlsError::DecodeError); }`.
  3. Across `tls-slim`, a 0-byte `TLSInnerPlaintext` yields three different alerts depending on path and padding length: `DecodeError` (`lib.rs:284`), `DecryptError` (`handshake.rs:293`), and `UnexpectedMessage` (`lib.rs:542` for ≥ 1 zero bytes).
- **Exploit / Failure Scenario**:
  An active attacker injecting an unauthenticated 16-byte ciphertext in `AwaitClientFinished` receives `decrypt_error` (51) instead of `bad_record_mac` (20); in `EstablishedConn`, short truncated records (`0..=16` bytes) receive `decode_error` (50) instead of `bad_record_mac` (20).
- **Minimal Exact Fix**:
  In both `lib.rs:283` and `handshake.rs:289, 787`:
  ```rust
  if rec_len < 16 {
      return Err(TlsError::BadRecordMac);
  }
  ```
  Allow `rec_len == 16` (`ct_len == 0`) to pass `&mut scratch.buf[..0]` to `sym.aes128_gcm_decrypt_in_place` (verified safe in `bao1x-zkne-sym` and `aes-gcm`), so forged 16-byte tags return `BadRecordMac` (20) and authenticated 0-byte `TLSInnerPlaintext` flows cleanly into `strip_inner_plaintext(&scratch.buf[..0])`!

---

### DIFF-R06 [MEDIUM] — Outer `content_type != CT_APPLICATION_DATA` checked before AEAD decryption with wrong alert (`UnexpectedMessage` vs `BadRecordMac` / `DecodeError`)
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:280-282`, `crates/tls-slim/src/handshake.rs:301`
- **BoringSSL Reference**: `ssl/tls_record.cc:182-218` and `ssl/test/runner/tls13_tests.go:63-75` (`TLS13-WrongOuterRecord`).
- **Divergence**:
  In BoringSSL, once encryption is active (`!aead_read_ctx->is_null_cipher()`), `tls_open_record` runs `aead_read_ctx->Open(...)` **first** using the 5-byte `header` (including the outer `type` byte) as AAD:
  - If AEAD authentication fails (unencrypted plaintext record, or MITM flipped outer byte 0): BoringSSL sends **`SSL_AD_BAD_RECORD_MAC` (20)** (`tls_record.cc:191`).
  - If AEAD authentication succeeds (peer validly encrypted the record with a wrong outer `type != 23` in the AAD): BoringSSL checks `if (type != SSL3_RT_APPLICATION_DATA)` at `tls_record.cc:214-217` and sends **`SSL_AD_DECODE_ERROR` (50)** (`SSL_R_INVALID_OUTER_RECORD_TYPE`).
  In `tls-slim`, `lib.rs:280-282` (and `handshake.rs:301`) checks `if rec_type != CT_APPLICATION_DATA` *before* AEAD and returns `TlsError::UnexpectedMessage` (10) in both cases.
- **Exploit / Failure Scenario**:
  Divergent alert behavior on BoringSSL's `TLS13-WrongOuterRecord` (expects `DECODE_ERROR`) and on tampered/unencrypted records post-handshake (expects `BAD_RECORD_MAC`, e.g., `UnencryptedEncryptedExtensions` at `basic_tests.go:580-592`).
- **Minimal Exact Fix**:
  Remove the pre-AEAD `if rec_type != CT_APPLICATION_DATA` check in `lib.rs:280-282` (and in `AwaitClientFinished` for all non-CCS records). Run `sym.aes128_gcm_decrypt_in_place` with `&wire[..5]` as AAD first (returning `BadRecordMac` on `< 16` B or tag mismatch), and immediately after `ct_len > MAX_TLS_PLAINTEXT + 1` check:
  ```rust
  if rec_type != CT_APPLICATION_DATA {
      zeroize(&mut scratch.buf[..ct_len]);
      return Err(TlsError::DecodeError);
  }
  ```

---

### DIFF-R07 [MEDIUM] — Wrong alert codes on RFC 8446 §5.1 key-change boundary violations, malformed `ClientFinished`, and oversized `ClientHello`
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/handshake.rs:216-218, 231-233, 822-830`, `crates/tls-slim/src/lib.rs:374-379`
- **BoringSSL Reference**:
  - Key-change boundary excess handshake data: `ssl/tls_method.cc:46-51` (`tls_has_unprocessed_handshake_data` → `SSL_AD_UNEXPECTED_MESSAGE` (10), `SSL_R_EXCESS_HANDSHAKE_DATA`); `ssl/handshake_server.cc:500-504`; `ssl/test/runner/end_of_flight_tests.go:106-136` (`TrailingDataWithFinished`); `ssl/test/runner/key_update_tests.go:398-440` (`KeyUpdate-ExtraMessage`).
  - Oversized handshake message: `ssl/s3_both.cc:433-436` (`SSL_R_EXCESSIVE_MESSAGE_SIZE` → `SSL_AD_ILLEGAL_PARAMETER` (47)).
  - Wrong `Finished` verify_data length: `ssl/tls13_both.cc:425-434` (`CBS_mem_equal` → `SSL_AD_DECRYPT_ERROR` (51)).
- **Divergence**:
  While `tls-slim` properly rejects trailing handshake bytes across key changes (preventing smuggling across encryption epochs), it emits the **wrong TLS alert** in five cases:
  1. **Coalesced trailing bytes after `ClientFinished` (`handshake.rs:828-830`)**: Record containing `[0x14, 0, 0, 32, <32B MAC>, <extra>]` (`pt_len > 36`) returns `DecodeError` (50) instead of `UnexpectedMessage` (10).
  2. **Coalesced trailing bytes after `KeyUpdate` (`lib.rs:374-379`)**: Record containing `[0x18, 0, 0, 1, 0|1, <extra>]` (`pt_len > 5`) returns `DecodeError` (50) instead of `UnexpectedMessage` (10).
  3. **Wrong `ClientFinished` body length (`handshake.rs:828-830`)**: Record `[0x14, 0, 0, 16, <16B>]` returns `DecodeError` (50) instead of BoringSSL's `DecryptError` (51) (`tls13_both.cc:431`).
  4. **Zero-length encrypted `CT_HANDSHAKE` in `AwaitClientFinished` (`handshake.rs:822`)**: `pt_len == 0` hits `if pt_len < 4` → `DecodeError` (50), inconsistent with `UnexpectedMessage` (10) in `AwaitClientHello` (`handshake.rs:206`) and `EstablishedConn` (`lib.rs:408`).
  5. **Oversized `ClientHello` / 4096-byte `ClientHello` + trailing byte (`handshake.rs:216-218, 231-233`)**: A valid-record `ClientHello` (`rlen <= 16384`) exceeding `MAX_HANDSHAKE_BUF` (4096) returns `RecordOverflow` (22) instead of `IllegalParameter` (47) (`s3_both.cc:435`); and a 4096-byte `ClientHello` with 1 trailing byte in the same record hits line 217 (`RecordOverflow`) before line 237 (`UnexpectedMessage`).
- **Minimal Exact Fix**:
  - In `process_client_finished`: reject `pt_len == 0` with `UnexpectedMessage`; verify `buf[0] == 0x14` (`UnexpectedMessage`); parse 24-bit `body_len`; if `body_len != 32` return `DecryptError`; verify Finished MAC (`DecryptError`); if `pt_len > 36` return `UnexpectedMessage` (matching BoringSSL's exact check order: type → MAC → key-change excess data!).
  - In `EstablishedConn` `CT_HANDSHAKE`: if `pt_len > 5 && scratch.buf[1..4] == [0, 0, 1]` return `UnexpectedMessage` (10) after validating `req` (or immediately on excess bytes after the 5-byte `KeyUpdate`).
  - In `AwaitClientHello`: if `self.buf_len >= 4`, check `ch_len` before copying beyond `ch_len` (returning `UnexpectedMessage` if `bl + take > ch_len`), and return `IllegalParameter` (47) when `ch_len > MAX_HANDSHAKE_BUF` (for `rlen <= MAX_TLS_PLAINTEXT`).

---

### DIFF-R08 [MEDIUM] — Alert record validation divergences (`level == 1` TLS 1.3 warnings, `user_canceled`, unvalidated handshake alert levels, `AwaitClientHello` alerts, `empty_records_rx` reset)
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:328-336, 350-365`, `crates/tls-slim/src/handshake.rs:201-203, 812-817`
- **BoringSSL Reference**: `ssl/tls_record.cc:45, 231-260, 445-500` (`ssl_process_alert`, `kMaxWarningAlerts = 4`); `ssl/test/runner/basic_tests.go:1135-1163, 1184-1217` (`SendWarningAlerts-TLS13`, `SendUserCanceledAlerts-TLS13`, `AlternateTooManyEmptyRecordsAndWarningAlerts`, `SendBogusAlertType`).
- **Divergence**:
  1. **Illegal TLS 1.3 warning alerts (`lib.rs:362`)**: For `(level == 1, desc != 0, desc != 90)` (e.g., warning `unrecognized_name`), `tls-slim` returns `Err(TlsError::PeerAlert(1, desc))` (`alert_to_send() == None`), whereas BoringSSL (`tls_record.cc:473-479`) sends fatal **`SSL_AD_DECODE_ERROR` (50)**.
  2. **`user_canceled` warning alert `(1, 90)` (`lib.rs:362`, `handshake.rs:814`)**: RFC 8446 §6.1 permits `user_canceled` as a warning alert; BoringSSL (`tls_record.cc:475-487`, matching OpenSSL & NSS for JDK11 interop) discards up to `kMaxWarningAlerts = 4` consecutive `user_canceled` alerts (5th → `SSL_AD_UNEXPECTED_MESSAGE` (10)). `tls-slim` immediately aborts with `PeerAlert(1, 90)`.
  3. **Unvalidated alert `level` in `process_client_finished` (`handshake.rs:812-817`)**: Accepts ANY `(buf[0], buf[1])`—including bogus `level == 0` or `level == 99`—as `PeerAlert` instead of rejecting invalid levels with `IllegalParameter` (47) (`tls_record.cc:497`) and invalid warning alerts with `DecodeError` (50) (`tls_record.cc:476`).
  4. **Plaintext `CT_ALERT` during `AwaitClientHello` (`handshake.rs:201-203`)**: Rejects peer fatal alerts arriving before/between fragmented `ClientHello` records with `UnexpectedMessage` (`alert_to_send() == Some(10)`), violating RFC 8446 §6.2 / BoringSSL `tls_record.cc:243-245, 493` (which processes the alert and sends NO alert back on fatal peer alerts).
  5. **`empty_records_rx` reset before checking `inner_type` (`lib.rs:328-336`)**: Resets `self.empty_records_rx = 0` on ANY non-empty record (including 2-byte `CT_ALERT`). In BoringSSL (`tls_record.cc:243-260`), alerts return *before* resetting `empty_record_count` so alternating empty records and warning alerts (`user_canceled`) cannot bypass `kMaxEmptyRecords`.
- **Minimal Exact Fix**:
  Implement a unified `process_tls13_alert(level: u8, desc: u8, warning_count: &mut u8)` matching `ssl_process_alert` (`tls_record.cc:462-500`):
  - `(1, 0)` → `CloseNotify`
  - `(1, 90)` → increment `warning_count`; if `> 4` return `Err(UnexpectedMessage)`, else discard (add `DecryptEvent::Ignored { consumed }` or continue loop)
  - `(1, _)` → `Err(DecodeError)`
  - `(2, d)` → `Err(PeerAlert(2, d))` (`alert_to_send() == None`)
  - `(_, _)` → `Err(IllegalParameter)`
  Use it in `EstablishedConn::decrypt_record`, `process_client_finished`, and plaintext `CT_ALERT` in `AwaitClientHello` (with `rlen != 2` → `DecodeError`). Move `self.empty_records_rx = 0;` (and `warning_alerts_rx = 0;`) after the `CT_ALERT` arm (matching `tls_record.cc:257-260`).

---

### DIFF-R09 [MEDIUM] — `ChangeCipherSpec` in `AwaitClientFinished` accepts non-`0x0303` `legacy_record_version` and diverges on malformed CCS alerts / cap
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/handshake.rs:266-279, 319-325`
- **BoringSSL Reference**: `ssl/tls_record.cc:117-130` (once `!aead_read_ctx->is_null_cipher()`, `version == 0x0303` is enforced for ALL records *before* the CCS check); `ssl/tls_record.cc:151-164` (skips exact `{0x01}` CCS up to `kMaxEmptyRecords = 32` times; any malformed CCS falls through to `aead_read_ctx->Open()` → `SSL_AD_BAD_RECORD_MAC` (20)).
- **Divergence**:
  1. `handshake.rs:266-268`:
     ```rust
     if self.rec_hdr[1] != 0x03
         || (rtype == CT_APPLICATION_DATA && self.rec_hdr[2] != 0x03)
     ```
     Permits `CT_CHANGE_CIPHER_SPEC` with any `0x03xx` version (e.g., `0x0300`, `0x0301`, `0x03ff`) in `AwaitClientFinished`, whereas BoringSSL (`tls_record.cc:123`) and RFC 8446 §5.1 / Appendix D.4 require `0x0303` once encryption is active.
  2. `handshake.rs:274-276, 320-322`: Rejects CCS with `rlen != 1` as `UnexpectedMessage` (10) and `buf[0] != 0x01` as `IllegalParameter` (47), whereas BoringSSL falls through to AEAD open → `BadRecordMac` (20) (and RFC 8446 §5 specifies `unexpected_message`).
  3. `handshake.rs:274`: Allows at most 1 CCS (`HS_FLAG_CCS_SEEN`), whereas BoringSSL allows up to `kMaxEmptyRecords = 32` (`TooManyChangeCipherSpec-Server-TLS13` sends 33; note 1 CCS is stricter and matches single-flight non-HRR RFC 8446 Appendix D.4, though different from BoringSSL).
- **Exploit / Failure Scenario**:
  Accepts non-compliant `0x0300`/`0x03ff` record versions on CCS after `ServerHello`, and emits inconsistent alerts (`IllegalParameter` vs `UnexpectedMessage` vs `BadRecordMac`) for malformed CCS payloads.
- **Minimal Exact Fix**:
  Enforce `if self.rec_hdr[1] != 0x03 || self.rec_hdr[2] != 0x03 { return Err(TlsError::ProtocolVersion); }` unconditionally in `AwaitClientFinished`. Only skip `CT_CHANGE_CIPHER_SPEC` when `rlen == 1 && payload == [0x01]` (matching `tls_record.cc:155-156`), letting any other CCS payload fall through to AEAD open → `BadRecordMac` (20) (or consistently `UnexpectedMessage` if choosing RFC 8446 §5 over BoringSSL).

---

### DIFF-R10 [MEDIUM] — Shared `RecordScratch` and stack secret zeroization gaps across `decrypt_record`, `emit_server_flight`, `process_client_finished`, `EstablishedConn::new`, and `ServerConfig`
- **Classification**: **REMOVE (Fix to match BoringSSL / Hardened Zeroization Semantics)**
- **Location**:
  - `crates/tls-slim/src/lib.rs:116-123` (`#[derive(Clone, Copy)] ServerConfig` with `ticket_key: Option<[u8; 16]>`)
  - `crates/tls-slim/src/lib.rs:208-231` (`EstablishedConn::new`)
  - `crates/tls-slim/src/lib.rs:355-410` (`EstablishedConn::decrypt_record` `CT_ALERT` & `CT_HANDSHAKE` paths)
  - `crates/tls-slim/src/handshake.rs:713-776` (`emit_server_flight`)
  - `crates/tls-slim/src/handshake.rs:779-874` (`process_client_finished`)
- **BoringSSL Reference**: `crypto/mem.cc` (`OPENSSL_cleanse`); BoringSSL allocates per-connection buffers rather than a server-wide shared scratch buffer.
- **Divergence / Gap**:
  Because `RecordScratch` is a **single 16.5 KiB buffer shared across all concurrent TLS connections** (`lib.rs:145`), any unscrubbed decrypted plaintext or handshake message left in `scratch.buf` persists across connections:
  1. `lib.rs:358-364, 373-410`: `scratch.buf[..ct_len]` is NOT zeroized on `CT_ALERT` (`CloseNotify`, `PeerAlert`, `IllegalParameter`) or `CT_HANDSHAKE` (`KeyUpdated`, `DecodeError`, `IllegalParameter`, `UnexpectedMessage`), unlike the sibling branches at lines 304, 312, 318, 323, 330, 342, 352, 369, 412.
  2. `handshake.rs:713-776`: `emit_server_flight` writes plaintext `EE || Certificate || CertificateVerify || ServerFinished` into shared `scratch.buf` and never scrubs `scratch.buf[..pt_len]` on success or `?` error returns (and retains `self.server_hs_secret` until handshake end even though server handshake TX is finished).
  3. `handshake.rs:779-874`: `process_client_finished` decrypts `ClientFinished` (or arbitrary attacker-encrypted payload on error) into shared `scratch.buf` and never scrubs `scratch.buf[..ct_len]` on either success or any error return (`811, 814, 816, 819, 823, 826, 829, 837`).
  4. `lib.rs:208-231`: `EstablishedConn::new` takes `client_app_secret` and `server_app_secret` by value (creating unzeroized stack copies of the traffic master secrets from `handshake.rs:845-846`) and does not scrub stack temporaries from `traffic_keys(...)` (inconsistent with `lib.rs:397-401, 470-474`).
  5. `lib.rs:116-123`: `ServerConfig` is `#[derive(Clone, Copy)]` while holding `pub ticket_key: Option<[u8; 16]>` by value, silently duplicating the ticket AES-128-GCM master key on stack copies without `Drop` zeroization.
- **Minimal Exact Fix**:
  - Scrub `scratch.buf[..ct_len]` before returning from every non-`AppData` arm of `decrypt_record`, and wrap `emit_server_flight` / `process_client_finished` so `scratch.buf[..used]` is unconditionally zeroized on both `Ok` and `Err`.
  - Pass `client_app_secret: &[u8; 32], server_app_secret: &[u8; 32]` to `EstablishedConn::new` and construct `Self` in-place (or zeroize stack temporaries `k`/`iv`).
  - Change `ServerConfig::ticket_key` to `Option<&'a [u8; 16]>`.

---

### DIFF-R11 [MEDIUM] — No sequence-number observability (`client_seq`/`server_seq`) and no RFC 8446 §5.5 AES-128-GCM confidentiality limit ($2^{24.5}$) guard
- **Classification**: **REMOVE (Fix to match BoringSSL API + RFC 8446 §5.5)**
- **Location**: `crates/tls-slim/src/lib.rs:192-248, 286, 496`
- **BoringSSL Reference**: `ssl/ssl_lib.cc:3115-3137` (`SSL_get_read_sequence` / `SSL_get_write_sequence` allow callers to invoke `SSL_key_update` before hitting the RFC 8446 §5.5 $2^{24.5} \approx 23{,}726{,}566$ AES-128-GCM record confidentiality bound); `ssl/tls_record.cc:175, 303` + `crypto/fipsmodule/cipher/e_aes.cc.inc:1192` enforce the hard `UINT64_MAX` wraparound stop.
- **Divergence**:
  While `tls-slim` matches BoringSSL's `u64::MAX` overflow check (`lib.rs:286, 496`), `EstablishedConn` exposes **no public accessors** for `client_seq` / `server_seq` (only `Debug` formatting at `lib.rs:518-519`) and enforces **no RFC 8446 §5.5 AES-128-GCM confidentiality bound** ($2^{24.5} \approx 23{,}726{,}566$ records; or conservative $2^{24} = 16{,}777{,}216$). Because `tls-slim` only supports `TLS_AES_128_GCM_SHA256`, callers cannot monitor record counts to trigger `encrypt_key_update(true, ...)` before confidentiality degrades below RFC 8446 §5.5 bounds.
- **Exploit / Failure Scenario**:
  On a long-lived streaming / telemetry / keep-alive HTTPS connection transmitting > $2^{24.5}$ full-sized records under one AES-128-GCM key without rekeying, ciphertext distinguishing advantage exceeds RFC 8446 §5.5 limits (`2^{-57}` multi-user / `2^{-60}` single-key). Combined with `DIFF-R03` (`MAX_PEER_KEY_UPDATES = 4`), even peer-driven rotation cannot sustain long-lived traffic safely.
- **Minimal Exact Fix**:
  Add `pub const AES128_GCM_RECORD_LIMIT: u64 = 1 << 24;` (or `23_726_566`, strictly `< 2^{24.5}`), expose `pub const fn client_seq(&self) -> u64`, `pub const fn server_seq(&self) -> u64`, and `pub const fn needs_key_update(&self) -> bool { self.server_seq >= (1 << 23) }`, and optionally reject encrypting/decrypting past `AES128_GCM_RECORD_LIMIT` with `SequenceOverflow` (forcing a `KeyUpdate` before the limit is reached).

---

### DIFF-R12 [LOW] — Missing `encrypt_fatal_alert` API on `EstablishedConn` and `HandshakeSlot` (and `BufferTooSmall` mapped to `alert_to_send() == Some(80)`)
- **Classification**: **REMOVE (Fix to match BoringSSL)**
- **Location**: `crates/tls-slim/src/lib.rs:97-102, 440-449`, `crates/tls-slim/src/handshake.rs:779-874`
- **BoringSSL Reference**: `ssl/ssl_buffer.cc:236-240`, `ssl/s3_pkt.cc:319-394` (`ssl_send_alert` / `tls_dispatch_alert`), `ssl/tls13_server.cc:1171` (after `ServerFinished`, server write keys are switched to `server_traffic_secret_0` so fatal alerts during `ClientFinished` are encrypted under `server_app_secret` at `seq = 0`).
- **Divergence**:
  `TlsError::alert_to_send(self)` (`lib.rs:97-102`) returns `Some(alert_code)` for fatal errors (including erroneously `Some(80)` for the local caller API error `TlsError::BufferTooSmall`), yet neither `EstablishedConn` nor `HandshakeSlot` provides a public method to encrypt a fatal TLS 1.3 alert record (`[2, desc]`). Consequently, callers (`bao-server`) can only emit plaintext alerts before `ServerHello` and must silently RST/close TCP sockets on all post-`ServerHello` and established-connection errors, violating RFC 8446 §6.2 and failing BoringSSL/BoGo alert-expectation tests.
- **Minimal Exact Fix**:
  1. Exclude `TlsError::BufferTooSmall` from `alert_to_send()` (`Self::PeerAlert(_, _) | Self::CryptoBusy | Self::BufferTooSmall => None`).
  2. Add `EstablishedConn::encrypt_fatal_alert(&mut self, desc: u8, tx_out: &mut [u8], sym: &dyn SymCrypto) -> Result<usize, TlsError>` (encrypts `[2, desc]` with `CT_ALERT` if not yet locally closed/poisoned, then latches `FLAG_FATAL` and zeroizes keys).
  3. Add `HandshakeSlot::encrypt_fatal_alert(&mut self, desc: u8, tx_out: &mut [u8], sym: &dyn SymCrypto) -> Result<usize, TlsError>` that emits a plaintext alert in `AwaitClientHello`/`WaitingCrypto` (version `0x0303`) and an encrypted alert under `server_app_secret` (`seq = 0`) in `AwaitClientFinished` (before `clear_secrets()`).

---

## Part II: JUSTIFIED DIFFERENCES

| ID | Area | `tls-slim` Location | BoringSSL Reference | Behavioral Difference & Justification |
|---|---|---|---|---|
| **DIFF-J01** | Outer ciphertext length bound | `lib.rs:24, 270` (`MAX_TLS_CIPHERTEXT = 16_640`) | `include/openssl/ssl3.h:78,89,102`, `ssl/tls_record.cc:133` (`SSL3_RT_MAX_ENCRYPTED_LENGTH = 16_704`) | BoringSSL's `16704` (`16384 + 256 + 64`) accommodates legacy TLS 1.0–1.2 CBC+SHA-512. `tls-slim` is TLS 1.3-only and enforces the exact RFC 8446 §5.2 limit `2^14 + 256 = 16640`. Both enforce `TLSInnerPlaintext <= 16385` after AEAD auth (`16401` B max valid AES-128-GCM record). Saves RX scratch SRAM. |
| **DIFF-J02** | Authenticated all-zero `TLSInnerPlaintext` alert code | `lib.rs:541-543` (`UnexpectedMessage` = 10) | `ssl/tls_record.cc:221-225` (`SSL_AD_DECRYPT_ERROR` = 51) | RFC 8446 §5.4 explicitly mandates `unexpected_message` (10) when no non-zero content-type byte is found in decrypted `TLSInnerPlaintext`. BoringSSL's `decrypt_error` is a legacy TLS 1.3 draft carryover. *(Justified once DIFF-R05 unifies `rec_len == 16` through AEAD + `strip_inner_plaintext`.)* |
| **DIFF-J03** | Zero-length handshake records | `handshake.rs:205-207`, `lib.rs:373, 408` (immediate `UnexpectedMessage`) | `ssl/tls_record.cc:231-241`, `ssl/s3_both.cc:524` (accepts up to 32 consecutive empty handshake records) | RFC 8446 §5.1 forbids sending zero-length handshake fragments (even with padding). Immediate rejection with `UnexpectedMessage` is stricter RFC 8446 §5.1 compliance and eliminates empty-handshake DoS amplification. *(Must also align `handshake.rs:822` per DIFF-R07.)* |
| **DIFF-J04** | Invalid `KeyUpdate.request_update > 1` alert code | `lib.rs:382-384` (`IllegalParameter` = 47) | `ssl/tls13_both.cc:719-725` (`SSL_AD_DECODE_ERROR` = 50), `key_update_tests.go:58-66` | RFC 8446 §4.6.3 explicitly mandates `illegal_parameter` (47) for any value other than `0` or `1`. `tls-slim` follows final RFC 8446 rather than BoringSSL's `decode_error`. |
| **DIFF-J05** | `ClientHello` reassembly cap | `handshake.rs:27, 216, 231` (`MAX_HANDSHAKE_BUF = 4096`) | `ssl/handshake.cc:138` (`kMaxMessageLen = 16384`) | Embedded Baochip-1x pre-allocates 16–32 fixed `HandshakeSlot`s in SRAM with zero heap allocation; 4 KiB holds modern PQ hybrid `ClientHello`s (`X25519MLKEM768` ~1.6–2.5 KiB) while saving ~384 KiB SRAM vs 16 KiB slots. *(Must fix alert code per DIFF-R07 and decouple padded `ClientFinished` per DIFF-R02.)* |
| **DIFF-J06** | Single-record coalesced server handshake flight | `handshake.rs:713-776` (max 16384 B in 1 record at `seq = 0`) | `ssl/s3_both.cc:113-137` (splits >16384 B across multiple records) | ECDSA P-256-only embedded server flight (`EE + Cert + CV + SF`) is 1.5–4 KiB (`<< 16 KiB`); single-record coalescing minimizes GCM overhead and SRAM/flash size, cleanly failing with `RecordOverflow` if misconfigured. |
| **DIFF-J07** | Conditional middlebox CCS emission | `handshake.rs:698-711` (emits CCS iff `legacy_session_id_len > 0`) | `ssl/tls13_server.cc:1073-1076` (always emits CCS unless HRR sent) | Strictly compliant with RFC 8446 Appendix D.4 middlebox compatibility mode; saves 6 wire bytes when the client omits `legacy_session_id`. |
| **DIFF-J08** | No V2ClientHello, no HTTP-verb probe detection, no 0-RTT `skip_early_data` | `handshake.rs:182-251, 1088` | `ssl/s3_both.cc:258-378, 468-508`, `ssl/tls_record.cc:62-76, 166-195` | TLS 1.3-only server cannot negotiate TLS 1.3 over V2ClientHello (RFC 8446 Appendix D.2), never advertises `early_data` in `NewSessionTicket` (so RFC 8446 §4.2.10 forbids clients from sending 0-RTT), and omits plaintext-HTTP sniffing to keep embedded code footprint minimal. |
| **DIFF-J09** | Sans-I/O single-record API (`AppData { len: 0 }`, `encrypt_app_data(b"")`, caller-side `KeyUpdate` TX backpressure) | `lib.rs:345-348, 419-426, 452-477` | `ssl/s3_pkt.cc:178-192, 284-286`, `ssl/tls13_both.cc:681-683, 708-711` | `tls-slim` is a zero-alloc sans-I/O library that does not own sockets or TX buffers: returning `AppData { consumed, len: 0 }` lets callers drain RX rings cleanly (and `bao-server` enforces an even tighter cap of 4 empty records), and TX backpressure/coalescing of `KeyUpdate` replies belongs to the I/O driver. *(Note: callers should avoid invoking `encrypt_app_data(&[])` unnecessarily.)* |
| **DIFF-J10** | Fail-fast `buf[0] != 0x01` & plaintext `rlen > 16384` checks prior to full body buffering | `handshake.rs:208-210, 224-226` | `ssl/tls_record.cc:133-209`, `ssl/s3_both.cc:391-405`, `ssl/handshake_server.cc:487` | Rejects malformed initial plaintext records immediately without wasting SRAM/RX cycles buffering 4–16 KiB of invalid data, while emitting the exact same alerts (`RecordOverflow` / `UnexpectedMessage`). |
| **DIFF-J11** | Variable-time `O(pad_len)` backward padding scan (**Matches BoringSSL**, INFO side-channel note) | `lib.rs:536-545` | `ssl/tls_record.cc:220-228` | Both `tls-slim` and BoringSSL scan backward from the end stopping at the first non-zero byte. Because AEAD GCM verification runs *before* scanning, there is **no chosen-ciphertext padding oracle**. **Embedded RV32IMAC note (`INFO`)**: on deterministic Baochip-1x hardware without OoO/cache jitter, scanning up to 16 KiB of zero padding leaks `pad_len` (~50k–100k cycles ≈ 0.15–1 ms) via response latency or power/EM if a peer uses large RFC 8446 §5.4 padding for traffic-analysis concealment. Matches BoringSSL; optional constant-time scan can be added if padding-length secrecy is required. |
| **DIFF-J12** | Record-layer enforcement of RFC 8737 `acme-tls/1` prohibition on `AppData` and `KeyUpdate` | `lib.rs:341, 368, 458, 490` (`UnexpectedMessage`) | Application-layer policy in BoringSSL | Hardens ACME TLS-ALPN-01 validation connections inside the TLS state machine itself so `acme-tls/1` can never accidentally carry HTTP application data or post-handshake key updates, strictly enforcing RFC 8737 §3. |

---

## Summary of Priority Remediation Order

1. **P0 (Security & Spec Correctness)**:
   - `DIFF-R01`: Remove unauthenticated plaintext `CT_ALERT` bypass in `AwaitClientFinished`.
   - `DIFF-R04`: Add `FLAG_FATAL` state poisoning + key zeroization on fatal errors in `EstablishedConn`.
   - `DIFF-R05` & `DIFF-R06`: Run AEAD authentication *before* checking `rec_len == 16` and `rec_type != CT_APPLICATION_DATA` (with `< 16` → `BadRecordMac`, authenticated wrong outer type → `DecodeError`).
   - `DIFF-R10`: Scrub shared `RecordScratch` on all non-`AppData` decrypt paths and handshake paths, pass secrets by reference into `EstablishedConn::new`, and borrow `ticket_key` in `ServerConfig`.
2. **P1 (RFC 8446 / BoringSSL Interop & Cryptographic Hygiene)**:
   - `DIFF-R02`: Support fragmented and padded (> 4096 B) `ClientFinished` with tracked `client_hs_seq`.
   - `DIFF-R03`: Support fragmented post-handshake `KeyUpdate` and change `MAX_PEER_KEY_UPDATES` to consecutive `32` reset on non-empty `AppData`.
   - `DIFF-R11`: Expose `client_seq()` / `server_seq()` and RFC 8446 §5.5 AES-128-GCM $2^{24.5}$ confidentiality limit check.
3. **P2 (Alert Code & Framing Parity with BoringSSL)**:
   - `DIFF-R07`: Align key-change boundary excess-data alerts (`UnexpectedMessage`), `ClientFinished` length alert (`DecryptError`), and oversized `ClientHello` alert (`IllegalParameter`).
   - `DIFF-R08`: Unify TLS 1.3 alert processing (`ssl_process_alert` parity: warning alerts → `DecodeError`, `user_canceled` discarded up to 4, unknown level → `IllegalParameter`, `AwaitClientHello` alerts, `empty_records_rx` reset order).
   - `DIFF-R09`: Enforce strict `0x0303` version on CCS in `AwaitClientFinished` and align malformed CCS rejection.
   - `DIFF-R12`: Add `encrypt_fatal_alert` on `EstablishedConn` and `HandshakeSlot` and exclude `BufferTooSmall` from `alert_to_send()`.
