# BSSL-DIFF-2: TLS 1.3 Server State Machine, Handshake Sequencing, Alerts, CCS & Post-Handshake Audit

- **Auditor:** BSSL-DIFF-2 (Cryptographic Security Auditor)
- **Target (`tls-slim`):**
  - `crates/tls-slim/src/handshake.rs` (lines 1–1133)
  - `crates/tls-slim/src/lib.rs` (lines 1–590)
  - `crates/tls-slim/src/parse.rs` (lines 1–377)
- **Trusted Reference (Google BoringSSL):**
  - `third_party/openssl/boringssl/src/ssl/tls13_server.cc`
  - `third_party/openssl/boringssl/src/ssl/tls13_both.cc`
  - `third_party/openssl/boringssl/src/ssl/handshake.cc`
  - Supporting record/alert/extension/lifecycle reference: `tls_record.cc`, `s3_pkt.cc`, `s3_both.cc`, `handshake_server.cc`, `ssl_lib.cc`, `ssl_buffer.cc`, `tls_method.cc`, `extensions.cc`, `tls13_enc.cc`, `ssl_versions.cc`, `ssl_key_share.cc`, `ssl_session.cc`
- **Audit Mode:** Strictly read-only on all source code.

---

## Executive Summary

| Classification | Count | Breakdown |
|---|---|---|
| **REMOVE (Fix to match BoringSSL)** | **16** | **0 CRITICAL, 3 HIGH, 6 MEDIUM, 7 LOW** |
| **JUSTIFIED DIFFERENCE** | **12** | Intentional, security-proven divergences |

### Verified Exact Matches with BoringSSL (No Divergence)
- **`CertificateVerify` signature input (`handshake.rs:519-523` vs `tls13_both.cc:59-103`):** 64 × `0x20` || `"TLS 1.3, server CertificateVerify"` (33 B) || `0x00` || `SHA256(CH || SH || EE || Cert)` (32 B) = 130 bytes, hashed with SHA-256 for `ecdsa_secp256r1_sha256` (`0x0403`). Bit-for-bit identical.
- **`ServerFinished` & `ClientFinished` MACs and transcript schedule (`handshake.rs:497-511, 638-647, 743-761, 832-842` vs `tls13_enc.cc:361-453`, `tls13_both.cc:409-437, 658-678`):** Labels (`"derived"`, `"c hs traffic"`, `"s hs traffic"`, `"finished"`, `"c ap traffic"`, `"s ap traffic"`, `"res master"`, `"resumption"`, `"res binder"`, `"traffic upd"`, `"key"`, `"iv"`), transcript boundaries (`CH..SH`, `CH..Cert`, `CH..CV`, `CH..SF`, `CH..CF`), and constant-time `Finished` verification (`subtle::ConstantTimeEq` -> `DecryptError` 51) match BoringSSL bit-for-bit.
- **`ServerHello.random` downgrade canary (`handshake.rs:494, 899` vs `tls13_server.cc:1021`, `handshake_server.cc:891-907`):** Pure 32 random bytes when negotiating TLS 1.3 (downgrade sentinels apply only when downgrading to TLS <= 1.2). Exact match.
- **Post-handshake unexpected handshake messages (`lib.rs:366-410`, `handshake.rs:825-827` vs `tls13_both.cc:741-762`, `tls13_server.cc:1452`):** `KeyUpdate` before `ClientFinished` -> `UnexpectedMessage` (10); post-handshake `NewSessionTicket` (`0x04`), `CertificateRequest` (`0x0d`), `ClientHello` (`0x01`), `EndOfEarlyData` (`0x05`), `Certificate` (`0x0b`), `CertificateVerify` (`0x0f`), `Finished` (`0x14`) -> `UnexpectedMessage` (10). Exact match.
- **Sequence number overflow guard (`lib.rs:286-288, 496-498` vs `tls_record.cc:175-179, 303-306`):** Rejects `seq == u64::MAX` before wrapping to `0` with `internal_error` (80). Exact match.
- **Consecutive empty `AppData` record cap (`lib.rs:30, 328-336` vs `tls_record.cc:34, 232-241`):** Permits 32 consecutive empty records and rejects the 33rd with `UnexpectedMessage` (10). Exact match.
- **Post-`close_notify` idempotence & write shutdown (`lib.rs:258-260, 445-449, 487-489` vs `tls_record.cc:95-97`, `s3_pkt.cc:45-48, 343-344`):** Post-`close_notify` reads return `CloseNotify { consumed: 0 }`; post-local-`close_notify` writes are forbidden. Exact match.
- **RV32IMAC / Baochip-1x safety:** `#![no_std]`, `#![forbid(unsafe_code)]`, all wire decoding via `from_be_bytes` (zero unaligned access), zero direct MMIO/`WFI`/`RRC_CR` usage, zero panic paths on untrusted wire input.

---

## Part 1: `REMOVE` Findings (Fix to Match BoringSSL)

---

### [REMOVE-01] Plaintext unauthenticated `CT_ALERT` records accepted in `AwaitClientFinished` after handshake encryption activates, without alert-level validation

- **Classification:** `REMOVE`
- **Severity:** **HIGH**
- **Location:** `crates/tls-slim/src/handshake.rs:265-286, 326-328`
- **BoringSSL Reference:**
  - `ssl/tls13_server.cc:1289-1293` (immediately installs `client_handshake_secret` as read AEAD key before reading client flight)
  - `ssl/tls_record.cc:118-130, 151-193, 462-499` (no plaintext alert exception once `aead_read_ctx` is non-null; enforces `0x0303`; fails plaintext alert with `SSL_AD_BAD_RECORD_MAC`)

#### Behavioral Divergence
In `HsState::AwaitClientFinished`, after the server has sent `ServerHello..ServerFinished` and enabled handshake encryption (`client_hs_secret`), `feed_wire_inner` still accepts unencrypted plaintext `CT_ALERT` records (with *any* `0x03xx` record version!) and returns `Err(TlsError::PeerAlert(self.buf[0], self.buf[1]))`:
```rust
// handshake.rs:266-286, 326-328
if self.rec_hdr[1] != 0x03
    || (rtype == CT_APPLICATION_DATA && self.rec_hdr[2] != 0x03)
{
    return Err(TlsError::ProtocolVersion);
}
...
CT_ALERT => {
    if rlen != 2 {
        return Err(TlsError::DecodeError);
    }
    self.rec_rem = 2;
    self.buf_len = 0;
}
...
CT_ALERT => {
    return Err(TlsError::PeerAlert(self.buf[0], self.buf[1]));
}
```
Furthermore, `self.buf[0]` (`alert_level`) is never validated: an invalid level (`0` or `3..=255`) returns `PeerAlert` (`alert_to_send() == None`) rather than `IllegalParameter` (47).

In BoringSSL, once `tls13_set_traffic_key(..., ssl_encryption_handshake, evp_aead_open, ...)` runs (`tls13_server.cc:1289-1293`), `aead_read_ctx->is_null_cipher()` is `false`. Only `{0x01}` `ChangeCipherSpec` records (with `version == 0x0303`) are exempted (`tls_record.cc:123, 153-164`); any plaintext `CT_ALERT` record fails AEAD decryption with `SSL_AD_BAD_RECORD_MAC` (20).

#### Attack / Interop Impact
- An active attacker or off-path record injector can inject a 7-byte unauthenticated plaintext alert (e.g. `15 03 01 00 02 01 00` or `15 03 00 00 02 ff ff`) after `ServerHello` and silently abort the handshake as a spoofed `PeerAlert` without triggering AEAD failure (`BadRecordMac`), without sending a fatal alert, and bypassing alert-level validation.
- Violates the TLS 1.3 invariant enforced by BoringSSL that all non-CCS records after handshake encryption activation are authenticated under `client_hs_secret`.

#### Minimal Exact Fix
Remove the `CT_ALERT` branch from `HsState::AwaitClientFinished` in `handshake.rs:280-286` and `326-328`. Require `self.rec_hdr[1] == 0x03 && self.rec_hdr[2] == 0x03` for all records in `AwaitClientFinished`, and reject any non-CCS, non-`CT_APPLICATION_DATA` outer record type with `TlsError::BadRecordMac` (matching BoringSSL `tls_record.cc:191`) or `TlsError::UnexpectedMessage`.

---

### [REMOVE-02] `EstablishedConn` does NOT poison connection state or zeroize traffic keys after fatal peer alerts or fatal protocol/AEAD errors

- **Classification:** `REMOVE`
- **Severity:** **HIGH**
- **Location:** `crates/tls-slim/src/lib.rs:186-205, 251-416, 479-510` (demonstrated in `tests/openssl_interop.rs:2100-2121, 2393-2424`)
- **BoringSSL Reference:**
  - `ssl/ssl_lib.cc:83-94, 135-148` (`ssl_set_read_error` latches `read_shutdown = ssl_shutdown_error` on every `ssl_open_record_error`; `check_read_error` permanently blocks further reads)
  - `ssl/s3_pkt.cc:45-48, 338-349` (`write_shutdown = ssl_shutdown_error` permanently blocks further writes)
  - `ssl/tls_record.cc:490-495`

#### Behavioral Divergence
`EstablishedConn` only defines `FLAG_RESUMED`, `FLAG_PEER_CLOSED` (set solely on warning `close_notify`), and `FLAG_LOCAL_CLOSED` (set solely on `encrypt_close_notify`). When `decrypt_record` returns a fatal error — including `PeerAlert(2, _)`, `BadRecordMac`, `RecordOverflow`, `UnexpectedMessage`, `DecodeError`, `IllegalParameter`, `ProtocolVersion`, or `SequenceOverflow` — `EstablishedConn`:
1. Does **not** latch a fatal-error flag on either read or write paths;
2. Does **not** zeroize `client_key`, `client_iv`, `server_key`, `server_iv`, `client_app_secret`, or `server_app_secret`;
3. Has **already incremented `self.client_seq += 1`** (`lib.rs:307`) on post-AEAD fatal errors (`RecordOverflow`, `PeerAlert`, invalid `KeyUpdate`, `AcmeTls1` violation), leaving the connection alive and usable for future `decrypt_record` / `encrypt_app_data` / `encrypt_close_notify` calls!

By contrast, `HandshakeSlot` already poisons itself (`self.state = HsState::Done; self.clear_secrets()`) on error (`handshake.rs:172-174, 371-373`), and BoringSSL enforces fail-closed sticky `ssl_shutdown_error` inside `libssl` itself.

#### Attack / Interop Impact
- Direct violation of RFC 8446 §6.2: *"Upon transmission or receipt of a fatal alert message, both parties MUST immediately close the connection."*
- Any caller that fails to immediately drop `EstablishedConn` on error (or tries to send `close_notify` / flush queued HTTP responses after a fatal peer alert or `BadRecordMac`) continues encrypting/decrypting with keys that should have been immediately destroyed.

#### Minimal Exact Fix
Add `const FLAG_FATAL_READ: u8 = 0x08;` and `const FLAG_FATAL_WRITE: u8 = 0x10;` (or a single `FLAG_FATAL: u8 = 0x08` plus an optional one-shot `encrypt_fatal_alert` that seals `[2, desc]` before latching `FLAG_FATAL` and zeroizing all keys):
1. At the start of `decrypt_record`, if `(self.flags & FLAG_FATAL_READ) != 0`, return `Err(TlsError::UnexpectedMessage)` (or stored fatal error).
2. On any error in `decrypt_record` other than `TlsError::CryptoBusy`, latch `FLAG_FATAL_READ` and zeroize `client_key`, `client_iv`, `client_app_secret` (and on `PeerAlert(2, _)`, also latch `FLAG_FATAL_WRITE` and zeroize `server_key`, `server_iv`, `server_app_secret` immediately because no alert will be sent back).
3. In `encrypt_inner`, reject all non-alert calls if `(self.flags & (FLAG_FATAL_READ | FLAG_FATAL_WRITE)) != 0` (allowing only a single `encrypt_fatal_alert` when `FLAG_FATAL_WRITE == 0`, after which `FLAG_FATAL_WRITE` is latched and server keys are zeroized). On fatal TX errors (other than `CryptoBusy` and `BufferTooSmall`), latch both fatal flags and zeroize all keys.

---

### [REMOVE-03] Mid-handshake hot-reload/rotation of `config.cert_chain` or `config.acme_alpn_cert_der` desynchronizes wire `Certificate` from hashed transcript & `CertificateVerify` signature

- **Classification:** `REMOVE`
- **Severity:** **HIGH**
- **Location:** `crates/tls-slim/src/handshake.rs:512-525` vs `crates/tls-slim/src/handshake.rs:720-741` (and `handshake.rs:963-1015`)
- **BoringSSL Reference:**
  - `ssl/tls13_server.cc:462, 1128-1157` (`hs->credential = UpRef(cred)` pinned in `do_select_parameters`; `tls13_add_certificate` writes `Certificate` once into both flight buffer and transcript before async `tls13_add_certificate_verify`)
  - `ssl/tls13_both.cc:199` (forbids 0-length `cert_data` entry)

#### Behavioral Divergence
To overlap `AsyncX25519` and `AsyncP256Sign`, `process_client_hello` serializes `Certificate` from the borrowed `config: &ServerConfig<'_>` at `handshake.rs:515` into the shared `RecordScratch`, hashes it into `self.transcript`, computes `self.cv_digest`, and returns `PendingX25519` / `PendingP256Sign`. Because `RecordScratch` is shared server-wide, the serialized `Certificate` is discarded.

When async crypto finishes in a subsequent `poll()` call, `emit_server_flight` calls `write_certificate_message(config, ...)` a **second time** (`handshake.rs:721`) using a freshly constructed `ServerConfig` (e.g., `bao-server/src/lib.rs:1074-1084`, explicitly designed for "instant hot-reload").
- While `handshake.rs:972` prevents falling back to `cert_chain` if `acme_alpn_cert_der` becomes `None`, it does **not** detect `acme_alpn_cert_der` being replaced by a *different* ACME validation cert or `config.cert_chain` being hot-reloaded mid-handshake!
- Additionally, `write_certificate_message` (`handshake.rs:985-1013`) does not check `cert.is_empty()` (RFC 8446 §4.4.2 requires `opaque cert_data<1..2^24-1>`).

#### Attack / Interop Impact
- If a cert renewal or ACME TLS-ALPN-01 challenge update occurs while a handshake is in `WaitingCrypto`, the server transmits `Certificate_new` on the wire while `CertificateVerify` signs `TranscriptHash(CH || SH || EE || Certificate_old)` and `ServerFinished` authenticates `Certificate_old`, causing clients to abort with `decrypt_error` / signature verification failure (or serving a mismatched ACME validation cert).

#### Minimal Exact Fix
1. Store `cert_msg_hash: [u8; 32]` in `HandshakeSlot`.
2. At `handshake.rs:516`, set `self.cert_msg_hash = sym.sha256(&scratch.buf[..cert_len]);`.
3. At `handshake.rs:721`, capture `let cert_start = pt_len; let cert_len = self.write_certificate_message(config, &mut scratch.buf[pt_len..])?;` and verify `sym.sha256(&scratch.buf[cert_start..cert_start + cert_len]) == self.cert_msg_hash`; if mismatched, return `Err(TlsError::HandshakeFailure)`.
4. In `write_certificate_message` (`handshake.rs:985`), reject any `cert.is_empty()` with `Err(TlsError::HandshakeFailure)`.

---

### [REMOVE-04] Encrypted alert handling diverges on invalid alert levels during handshake, TLS 1.3 warning alerts, and `user_canceled` (RFC 8446 §6.1 / JDK 11+ interop)

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/handshake.rs:812-817`, `crates/tls-slim/src/lib.rs:350-365`
- **BoringSSL Reference:**
  - `ssl/tls_record.cc:43-45, 445-500` (`ssl_process_alert`, `kMaxWarningAlerts = 4`)
  - `ssl/test/runner/basic_tests.go:1135-1163` (`SendWarningAlerts-TLS13`, `SendUserCanceledAlerts-TLS13`, `SendBogusAlertType`)

#### Behavioral Divergence
| Encrypted Alert `(level, desc)` | BoringSSL (`tls_record.cc:462-499`) | `tls-slim` `HandshakeSlot` (`handshake.rs:812-817`) | `tls-slim` `EstablishedConn` (`lib.rs:350-365`) |
|---|---|---|---|
| `(1, 0)` `close_notify` | `ssl_open_record_close_notify` (clean EOF, no alert sent) | `Err(PeerAlert(1, 0))` (no alert sent) | `Ok(CloseNotify)` (matches) |
| `(1, 90)` `user_canceled` | **Discarded** up to `kMaxWarningAlerts = 4` consecutive; 5th -> fatal `unexpected_message` (10) | `Err(PeerAlert(1, 90))` (aborts handshake!) | `Err(PeerAlert(1, 90))` (aborts connection!) |
| `(1, other)` warning alert in TLS 1.3 | Fatal **`SSL_AD_DECODE_ERROR` (50)** (sends `decode_error` alert!) | `Err(PeerAlert(1, other))` (sends NO alert) | `Err(PeerAlert(1, other))` (sends NO alert) |
| `(2, any)` fatal alert (incl. `(2, 0)` and unrecognized `desc`) | Fatal peer alert, `*out_alert = 0` (sends NO alert) | `Err(PeerAlert(2, any))` (matches) | `Err(PeerAlert(2, any))` (matches) |
| `(0 \| 3..=255, any)` invalid level | Fatal **`SSL_AD_ILLEGAL_PARAMETER` (47)** | **`Err(PeerAlert(lvl, desc))` (BUG: sends NO alert!)** | `Err(IllegalParameter)` (matches) |

#### Attack / Interop Impact
- **JDK 11+ & RFC 8446 §6.1 interop breakage:** Clients that send `warning(1) / user_canceled(90)` before `close_notify` (standard in JDK 11+ full-duplex close and RFC 8446 §6.1 handshake cancellation) hit a spurious fatal `PeerAlert(1, 90)` error instead of ignoring `user_canceled` and cleanly processing `close_notify`.
- **Protocol violation during handshake:** Invalid alert levels (`0`, `3..=255`) in `process_client_finished` bypass `IllegalParameter` (47) and suppress fatal alert generation (`alert_to_send() == None`).
- **Warning alert alert-code divergence:** Non-`close_notify`/non-`user_canceled` warning alerts fail to return `DecodeError` (50) as BoringSSL requires (`tls_record.cc:476`). *(Note: RFC 8446 §6 allows treating received error alerts regardless of level as fatal peer alerts, whereas BoringSSL strictly sends `decode_error` (50) for warning-level alerts in TLS 1.3.)*

#### Minimal Exact Fix
Add `warning_alerts_rx: u8` (reset to `0` on non-empty `AppData` alongside `empty_records_rx`, matching `tls_record.cc:259`) and share one `classify_tls13_alert` helper in both `HandshakeSlot::process_client_finished` and `EstablishedConn::decrypt_record`:
- `(1, 0)` -> `CloseNotify` (in `EstablishedConn`) / clean peer close error (in `HandshakeSlot`, no alert sent)
- `(1, 90)` -> increment `warning_alerts_rx`; if `> 4` return `Err(TlsError::UnexpectedMessage)`, else ignore and continue reading (`DecryptEvent::Ignored { consumed }` or discard loop)
- `(1, _)` -> `Err(TlsError::DecodeError)`
- `(2, desc)` -> `Err(TlsError::PeerAlert(2, desc))`
- `(_, _)` -> `Err(TlsError::IllegalParameter)`

---

### [REMOVE-05] `KeyUpdate` cap (`MAX_PEER_KEY_UPDATES = 4`) is lifetime-global (never reset on `AppData`) vs BoringSSL `kMaxKeyUpdates = 32` consecutive; lacks `key_update_pending` coalescing and half-closed handling

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/lib.rs:28, 203, 339-349, 385-389, 451-477`
- **BoringSSL Reference:**
  - `ssl/tls13_both.cc:38-41, 680-714, 746-757` (`kMaxKeyUpdates = 32` consecutive; `key_update_pending` reply suppression)
  - `ssl/ssl_lib.cc:905` (`ssl->s3->key_update_count = 0` on non-empty `AppData`)
  - `ssl/s3_pkt.cc:219` (`ssl->s3->key_update_pending = false` when flushed)
  - `ssl/test/runner/key_update_tests.go:31-39, 67-97`

#### Behavioral Divergence
1. **Lifetime cap of 4 vs consecutive cap of 32:** `EstablishedConn::key_updates_rx` is incremented on every peer `KeyUpdate` (`lib.rs:388`) and **never reset** when application data flows (`lib.rs:339-349`), killing the connection with `UnexpectedMessage` on the 5th `KeyUpdate` regardless of how much legitimate traffic occurred between rotations. BoringSSL caps *consecutive* `KeyUpdate`s at `32` and resets `key_update_count = 0` on every non-empty `AppData` record (`ssl_lib.cc:905`).
2. **Check order:** BoringSSL checks `key_update_count > kMaxKeyUpdates` (`tls13_both.cc:748`) *before* decoding the `KeyUpdate` body; `tls-slim` validates the body before checking `key_updates_rx`.
3. **Missing `key_update_pending` coalescing:** Without a `key_update_pending` latch (RFC 8446 §4.6.3, `tls13_both.cc:681, 711`), a peer sending multiple back-to-back `KeyUpdate(update_requested=1)` messages while stalling TCP reads causes callers (`bao-server/src/lib.rs:1420-1439`) to enqueue a separate encrypted reply per request rather than coalescing into one pending reply.
4. **Half-closed reply request:** If the server has already sent `close_notify` (`self.is_local_closed() == true`), `decrypt_record` still returns `reply_requested: true` (`lib.rs:389, 405`), causing a subsequent `encrypt_key_update` call to fail with `Err(TlsError::UnexpectedMessage)` (`lib.rs:487`).

#### Attack / Interop Impact
- Breaks long-lived HTTP/1.1 keep-alive / streaming connections that periodically rekey (per RFC 8446 §5.5 AEAD limits) and fails BoringSSL's `KeyUpdate-ToServer` interop test (which sends 10 `KeyUpdate`s).
- Back-to-back `KeyUpdate(update_requested=1)` bursts under TCP zero-window stall amplify server TX queue memory.

#### Minimal Exact Fix
1. Raise `MAX_PEER_KEY_UPDATES` to `32` (matching `kMaxKeyUpdates`) and reset `self.key_updates_rx = 0` whenever `CT_APPLICATION_DATA` has `pt_len > 0` (`lib.rs:345`).
2. Check `self.key_updates_rx >= MAX_PEER_KEY_UPDATES` before body validation (matching `tls13_both.cc:747-755`).
3. Set `reply_requested: (req == 1) && !self.is_local_closed() && !self.is_key_update_pending()` and track a `FLAG_KEY_UPDATE_PENDING` bit (cleared via a tiny `mark_tx_flushed()` or on the next `encrypt_inner` after `encrypt_key_update`).

---

### [REMOVE-06] Missing `HelloRetryRequest` (HRR) path and unparsed `EXT_SUPPORTED_GROUPS` (`0x000a`) cause wrong alerts and reject P-256-first / PQ-only-share clients

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/parse.rs:212-240, 370-372`, `crates/tls-slim/src/handshake.rs:474-476`, `crates/tls-slim/src/lib.rs:85`
- **BoringSSL Reference:**
  - `ssl/tls13_server.cc:681-702, 804-811, 837-1008` (HRR state machine, `kHelloRetryRequest`, `UpdateForHelloRetryRequest`, `SSL_AD_MISSING_EXTENSION` when `supported_groups` or `key_share` absent)
  - `ssl/extensions.cc:2564-2616` (`ssl_ext_key_share_parse_clienthello` -> `SSL_AD_MISSING_EXTENSION` if `key_share` missing)
  - `ssl/test/runner/tls13_tests.go:108-120` (`MissingKeyShare-Server-TLS13` expects `missing_extension` 109)

#### Behavioral Divergence
1. **`EXT_SUPPORTED_GROUPS` (`0x000a`) is completely ignored:**
   - Malformed `supported_groups` (empty or odd byte length) is silently skipped instead of returning `DecodeError` (50).
   - Missing `supported_groups` in a non-PSK handshake is accepted if `key_share` has X25519 (violating RFC 8446 §9.2; BoringSSL sends `SSL_AD_MISSING_EXTENSION` (109) at `tls13_server.cc:688-691`).
   - A ClientHello listing only `secp256r1` in `supported_groups` while sending an `X25519` key share is accepted (violating RFC 8446 §4.2.8; BoringSSL sends `SSL_AD_HANDSHAKE_FAILURE` (40)).
2. **Missing `EXT_KEY_SHARE` returns wrong alert:** When `key_share` is completely absent (not merely missing X25519), `tls-slim` returns `MissingX25519Share` -> alert `40` (`handshake_failure`) instead of BoringSSL's `SSL_AD_MISSING_EXTENSION` (109) (`extensions.cc:2574`).
3. **No `HelloRetryRequest` (HRR) state:** Any client that advertises `X25519` in `supported_groups` but only predicts a `X25519MLKEM768` share (OpenSSL 3.5+ PQ default!) or a `secp256r1` share (Java/Schannel/custom curve preference) or an empty `key_share` list in `ClientHello1` is immediately rejected with `handshake_failure` instead of receiving an HRR requesting `X25519`.

#### Attack / Interop Impact
- Hard interop failure with OpenSSL 3.5+ default clients (which send only `X25519MLKEM768` in `ClientHello1` and list `X25519` in `supported_groups`), P-256-first TLS 1.3 clients, and BoringSSL's `MissingKeyShare-Server-TLS13` / `TLS13-HelloRetryRequest-Server` tests.

#### Minimal Exact Fix
1. Parse `EXT_SUPPORTED_GROUPS` (`0x000a`) in `parse.rs`: validate non-empty even-length list (`DecodeError`), set `has_supported_groups: bool` and `supports_x25519: bool`, and track `has_key_share: bool`.
2. When DHE is required (`!psk_only`), return `TlsError::MissingExtension` (109) if `!parsed.has_supported_groups || !parsed.has_key_share`, and `TlsError::HandshakeFailure` (40) if `!parsed.supports_x25519`.
3. Add a single `HsState::AwaitClientHello2` state (reusing `self.buf` with zero heap/SRAM increase): when `parsed.supports_x25519 && parsed.x25519_key_share.is_none()`, replace transcript with `message_hash = [254, 0, 0, 32] || SHA256(CH1)`, emit `ServerHello` with `kHelloRetryRequest` random + `supported_versions(0x0304)` + `key_share(0x001d)` (+ middlebox CCS if `legacy_session_id_len > 0`), hash HRR, and accept `CH2` (re-verifying PSK binder if resumed and rejecting a second HRR with `IllegalParameter`, matching `tls13_server.cc:978-1007`).

---

### [REMOVE-07] ALPN mismatch (including `acme-tls/1` when disarmed) silently falls back to `SelectedAlpn::None` instead of fatal `no_application_protocol` (120)

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/parse.rs:256-277`, `crates/tls-slim/src/handshake.rs:396-403`, `crates/tls-slim/src/lib.rs:60-93`
- **BoringSSL Reference:**
  - `ssl/extensions.cc:1530-1609` (`SSL_TLSEXT_ERR_ALERT_FATAL` -> `SSL_AD_NO_APPLICATION_PROTOCOL = 120`)
  - RFC 7301 §3.2 & RFC 8737 §3–4

#### Behavioral Divergence
```rust
// handshake.rs:397-403
self.alpn = if parsed.alpn_acme_tls1 && config.acme_alpn_cert_der.is_some() {
    SelectedAlpn::AcmeTls1
} else if parsed.alpn_http11 {
    SelectedAlpn::Http11
} else {
    SelectedAlpn::None
};
```
When a client sends an ALPN extension advertising protocols with **no overlap** with the server (e.g., an ACME validator offering `["acme-tls/1"]` when `config.acme_alpn_cert_der` is `None`, or a client offering `["h2"]` only), `tls-slim` silently selects `SelectedAlpn::None`, completes the handshake with the production `config.cert_chain`, omits the ALPN extension in `EncryptedExtensions`, issues a `NewSessionTicket`, and allows HTTP application data! `TlsError` does not even define `NoApplicationProtocol` (alert 120).

#### Attack / Interop Impact
- Violates RFC 7301 §3.2 (*"the server SHALL respond with a fatal 'no_application_protocol' alert"*) and RFC 8737 §3 (an `acme-tls/1` validation attempt when no challenge is armed completes as a normal HTTPS connection with the production cert and mints a resumable session ticket rather than failing with alert `120`).
- Causes protocol confusion with clients offering only unsupported protocols (e.g., `h2`-only clients).

#### Minimal Exact Fix
1. Add `pub has_alpn: bool` to `ParsedClientHello` (set when `EXT_ALPN` is present).
2. Add `TlsError::NoApplicationProtocol` mapping to alert description `120`.
3. In `handshake.rs:397-403`: if `parsed.has_alpn` and neither `acme-tls/1` (armed) nor `http/1.1` matched, return `Err(TlsError::NoApplicationProtocol)`. (If `!parsed.has_alpn`, keep `SelectedAlpn::None` as in BoringSSL `extensions.cc:1547-1556`.)

---

### [REMOVE-08] Unauthenticated `rec_len <= 16` length checks run BEFORE AEAD decryption and emit inconsistent alerts across `HandshakeSlot`, `EstablishedConn`, and BoringSSL

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/handshake.rs:287-295`, `crates/tls-slim/src/lib.rs:280-285`
- **BoringSSL Reference:**
  - `ssl/tls_record.cc:182-229` (`Open()` always runs first -> `SSL_AD_BAD_RECORD_MAC` (20) on `< 16` or invalid 16-byte tag; `SSL_AD_DECODE_ERROR` (50) on authentic wrong outer type; `SSL_AD_DECRYPT_ERROR` (51) on authentic 0-byte inner plaintext)
  - `ssl/test/runner/tls13_tests.go:34-76` (`TLS13-EmptyRecords`, `TLS13-WrongOuterRecord`)

#### Behavioral Divergence
1. **`HandshakeSlot` (`handshake.rs:289-294`):** Rejects `rlen == 16` with `Err(TlsError::DecryptError)` (51) **before verifying the 16-byte AEAD tag**. Any unauthenticated 16-byte garbage record receives `decrypt_error` (51) instead of BoringSSL's `bad_record_mac` (20)! BoringSSL only returns `SSL_AD_DECRYPT_ERROR` at `tls_record.cc:223` if `EVP_AEAD_CTX_open` *succeeded* on a 16-byte authentic tag over 0 bytes of plaintext.
2. **`EstablishedConn` (`lib.rs:283-285`):** Rejects `rec_len < 17` with `Err(TlsError::DecodeError)` (50) — contradicting **both** BoringSSL (`BadRecordMac` for `< 16` or invalid tag at `16`, `DecryptError` for authentic 0-byte plaintext at `16`) **and** `HandshakeSlot` (`handshake.rs:289-294`).
3. **Outer record type != `CT_APPLICATION_DATA` in `EstablishedConn` (`lib.rs:280-282`):** Checked before AEAD decryption and returns `UnexpectedMessage` (10). BoringSSL calls `Open()` first (`BadRecordMac` on unencrypted garbage, `SSL_AD_DECODE_ERROR` on authentic record with wrong outer type at `tls_record.cc:216`). *(Note: RFC 8446 §5 explicitly requires `unexpected_message` (10) for post-Finished `ChangeCipherSpec` (`20`), so keeping `UnexpectedMessage` specifically for `rec_type == CT_CHANGE_CIPHER_SPEC` is RFC-required; other non-`23` outer types diverge from BoringSSL's `tls_record.cc:182-218`.)*

#### Attack / Interop Impact
- Creates an unauthenticated length-dependent alert oracle (`BadRecordMac` vs `DecryptError` vs `DecodeError`) before AEAD verification and breaks BoringSSL/test-runner alert parity (`TLS13-EmptyRecords-tls`).

#### Minimal Exact Fix
In both `HandshakeSlot` and `EstablishedConn`:
1. Reject `rec_len < 16` with `Err(TlsError::BadRecordMac)`.
2. For `rec_len >= 16` (including `rec_len == 16`, where `ct_len = 0`), ALWAYS invoke `sym.aes128_gcm_decrypt_in_place` first so forged 16-byte records fail with `Err(TlsError::BadRecordMac)` and authentic 0-byte inner plaintexts proceed to `strip_inner_plaintext`.

---

### [REMOVE-09] `HandshakeSlot::process_client_finished` cannot reassemble fragmented `ClientFinished`, rejects >4 KiB padded `ClientFinished` records, and hardcodes read sequence number `0`

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/handshake.rs:287-300, 329-332, 779-831`
- **BoringSSL Reference:**
  - `ssl/tls13_server.cc:1446-1489`
  - `ssl/s3_both.cc:380-462, 510-530` (multi-record handshake reassembly into `hs_buf`)
  - `ssl/tls_record.cc:133, 196, 204-205` (full 16 KiB padded records + incrementing `read_sequence`)
  - `ssl/test/runner/state_machine_tests.go:53` (`splitHandshake: true`)

#### Behavioral Divergence
`HandshakeSlot` buffers the encrypted `ClientFinished` record inside its 4096-byte `buf` (`handshake.rs:295`) and decrypts exactly **one** record using a hardcoded sequence number `0` (`let nonce = make_nonce(&c_iv, 0);` at `handshake.rs:796`), requiring `pt_len == 36` in that single record.
- A client fragmenting the 36-byte `ClientFinished` across 2+ TLS records (legal per RFC 8446 §5.1) fails with `DecodeError`.
- A client applying TLS 1.3 record padding (RFC 8446 §5.4) so `ClientFinished`'s record length exceeds 4096 bytes (legal up to 16,401 bytes) fails with `RecordOverflow`.
- A client sending a valid encrypted `user_canceled` alert (see REMOVE-04) before `ClientFinished` cannot advance to `seq = 1`.

#### Attack / Interop Impact
- Interop failure with TLS 1.3 clients employing >4 KiB record padding, handshake record splitting, or pre-Finished `user_canceled` alerts.

#### Minimal Exact Fix
Add `client_hs_seq: u16` (and `cf_reasm_len: u8`) to `HandshakeSlot`. Keep a small 36-byte `cf_buf` (or decrypt each encrypted record via `RecordScratch` directly when `wire` has a full record, allowing up to `MAX_TLS_CIPHERTEXT = 16_640` bytes with zero RAM growth in `HandshakeSlot`!), increment `client_hs_seq` after each authentic AEAD open, skip up to 4 `user_canceled` alerts, and accumulate `CT_HANDSHAKE` fragments up to 36 bytes before verifying `ClientFinished` (rejecting any > 36 bytes across the key-change boundary with `UnexpectedMessage`!).

---

### [REMOVE-10] Shared server-wide `RecordScratch` not zeroized on `process_client_finished` and `EstablishedConn` alert/handshake paths; `ServerConfig` derives `Copy` with raw `ticket_key: Option<[u8; 16]>`

- **Classification:** `REMOVE`
- **Severity:** **MEDIUM**
- **Location:** `crates/tls-slim/src/handshake.rs:811-840, 873`, `crates/tls-slim/src/lib.rs:116-123, 208-231, 355-410`
- **BoringSSL Reference:**
  - `crypto/mem.cc` (`OPENSSL_cleanse` discipline), `ssl/ssl_lib.cc` (no shared cross-connection plaintext scratch; ticket keys never copied by value in `Copy` config structs)

#### Behavioral Divergence / Secret Hygiene Gap
1. **`process_client_finished` (`handshake.rs:811-840, 873`):** `scratch` is a single shared `RecordScratch` reused across *all* connections. Every early `?` / `return Err(...)` after AEAD open — including if a client erroneously sends premature encrypted `CT_APPLICATION_DATA` (with HTTP cookies/auth tokens) before `ClientFinished` (`handshake.rs:818-820`) — and the success path leave decrypted plaintext sitting in `scratch.buf[..ct_len]`.
2. **`EstablishedConn::decrypt_record` (`lib.rs:355-410`):** While error paths at lines 304, 312, 318, 323, 330, 342, 352, 369, and 412 zeroize `scratch.buf[..ct_len]`, the `CT_ALERT` paths (`lib.rs:357-364`) and `CT_HANDSHAKE` (`KeyUpdate` / error) paths (`lib.rs:373-409`) omit `zeroize(&mut scratch.buf[..ct_len])`.
3. **`ServerConfig<'a>` (`lib.rs:116-123`):** Derives `#[derive(Clone, Copy)]` while storing `pub ticket_key: Option<[u8; 16]>` by value, duplicating the AES-128-GCM ticket master key onto the stack on every handshake `poll()` with no `Drop` zeroization. Similarly, `EstablishedConn::new` (`lib.rs:208-214`) takes `client_app_secret: [u8; 32]` and `server_app_secret: [u8; 32]` by value (`Copy`), leaving transient stack copies.

#### Attack / Interop Impact
- Cross-connection plaintext residue in the shared `RecordScratch` and persistent unzeroized stack copies of the ticket encryption master key and initial application traffic secrets.

#### Minimal Exact Fix
1. Always `zeroize(&mut scratch.buf[..ct_len])` on every exit path of `process_client_finished` and every non-`AppData` branch of `EstablishedConn::decrypt_record` (e.g., via a small `defer`/wrapper closure).
2. Change `ServerConfig::ticket_key` from `Option<[u8; 16]>` to `Option<&'a [u8; 16]>`.
3. Pass `&[u8; 32]` references to `EstablishedConn::new` so secrets are copied directly into `self` once without extra by-value parameter copies.

---

### [REMOVE-11] Excess handshake data packed after `ClientFinished` or `KeyUpdate` sends `DecodeError` (50) instead of `UnexpectedMessage` (10)

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/handshake.rs:828-830`, `crates/tls-slim/src/lib.rs:374-380`
- **BoringSSL Reference:**
  - `ssl/handshake.cc:436-441`, `ssl/tls_method.cc:47-51` (`SSL_R_EXCESS_HANDSHAKE_DATA` -> `SSL_AD_UNEXPECTED_MESSAGE = 10`)
  - `ssl/tls13_both.cc:425-434` (wrong `Finished.verify_data` length -> `SSL_AD_DECRYPT_ERROR = 51`)
  - `ssl/test/runner/end_of_flight_tests.go:108-135` (`TrailingDataWithFinished-Server-TLS13`)

#### Behavioral Divergence
When a valid `ClientFinished` (header `0x14 00 00 20`, 36 bytes) or `KeyUpdate` (header `0x18 00 00 01`, 5 bytes) is followed by trailing handshake bytes in the same record (`pt_len > 36` or `pt_len > 5`), `tls-slim` returns `DecodeError` (50) instead of BoringSSL's `UnexpectedMessage` (10). Additionally, for `ClientFinished` with an exact-fit but wrong `verify_data` length (e.g. `0x14 00 00 10` + 16 bytes), BoringSSL returns `SSL_AD_DECRYPT_ERROR` (51) whereas `tls-slim` returns `DecodeError` (50).

#### Attack / Interop Impact
Alert-code mismatch against BoringSSL's end-of-flight / key-change boundary tests (`TrailingDataWithFinished-Server-TLS13`); security enforcement (rejection) is intact.

#### Minimal Exact Fix
Parse the 24-bit handshake body length first (`msg_len = 4 + body_len`):
- If `pt_len > msg_len`: return `Err(TlsError::UnexpectedMessage)` (10) (excess handshake data across key change).
- For `ClientFinished`: if `pt_len < msg_len` -> `DecodeError` (50); if `body_len != 32` -> `DecryptError` (51) (matching `tls13_both.cc:431`).
- For `KeyUpdate`: if `pt_len != msg_len || body_len != 1` -> `DecodeError` (50).

---

### [REMOVE-12] `ChangeCipherSpec` in `AwaitClientFinished` accepts non-`0x0303` `legacy_record_version` (`0x03xx`)

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/handshake.rs:265-279`
- **BoringSSL Reference:**
  - `ssl/tls_record.cc:118-130, 151-164` (`!is_null_cipher()` enforces `version == 0x0303` on ALL records including CCS; up to `kMaxEmptyRecords = 32` `{0x01}` CCS records allowed in handshake)

#### Behavioral Divergence
1. `handshake.rs:266-268` only checks `self.rec_hdr[2] == 0x03` when `rtype == CT_APPLICATION_DATA`, allowing `0x0300`, `0x0301`, `0x0302`, `0x03ff` on `CT_CHANGE_CIPHER_SPEC` in `AwaitClientFinished`. In BoringSSL, once `client_handshake_secret` is installed, `tls_record.cc:123` enforces `version == 0x0303` on all records including CCS.
2. `tls-slim` caps handshake CCS at **1** (`HS_FLAG_CCS_SEEN`) vs BoringSSL's `kMaxEmptyRecords = 32` (`tls_record.cc:158`, `tls13_tests.go:1545-1556`). *(Without HRR, a compliant RFC 8446 §D.4 client sends at most 1 CCS, so capping at 1 is DoS-tighter; once HRR [REMOVE-06] is added, a client may legitimately send CCS before CH2 and/or before ClientFinished, so capping at `<= 2` or `kMaxEmptyRecords` will be needed.)*
3. Malformed CCS in `AwaitClientFinished` (`rlen != 1` -> `UnexpectedMessage`, `buf[0] != 0x01` -> `IllegalParameter`) differs slightly from BoringSSL falling through to AEAD open (`BadRecordMac`), though both terminate fatally.

#### Attack / Interop Impact
Minor record-layer version check relaxation on CCS in `AwaitClientFinished`; potential interop failure if a second CCS is sent after implementing HRR.

#### Minimal Exact Fix
Enforce `self.rec_hdr[1] == 0x03 && self.rec_hdr[2] == 0x03` unconditionally in `HsState::AwaitClientFinished` (matching `tls_record.cc:123`). If HRR is added, allow up to 1 CCS per flight (or count CCS against a small cap <= 32).

---

### [REMOVE-13] `NewSessionTicket` emitted even when client did not offer `psk_key_exchange_modes` (`psk_dhe_ke`), and `try_open_ticket` ignores stored `tkt_alpn`

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/handshake.rs:434, 855-869, 1115-1130`
- **BoringSSL Reference:**
  - `ssl/tls13_server.cc:161-163` (skips `NewSessionTicket` when `!hs->accept_psk_mode`)
  - `ssl/extensions.cc:2284-2286` (`hs->accept_psk_mode` requires `SSL_PSK_DHE_KE`)

#### Behavioral Divergence
1. `handshake.rs:856-869` emits a `NewSessionTicket` on every full non-ACME handshake whenever `ticket_key` is set, even if the client omitted `psk_key_exchange_modes` (or offered no server-supported mode). BoringSSL skips ticket issuance when `!hs->accept_psk_mode`.
2. `build_new_session_ticket` writes `pt[1] = alpn as u8` (`handshake.rs:1061`), and `try_open_ticket` returns `pt[1]`, which `process_client_hello` discards (`_tkt_alpn`, `handshake.rs:434`) without checking that `pt[1] != SelectedAlpn::AcmeTls1 as u8`. (Defense-in-depth: while `tls-slim` never mints `AcmeTls1` tickets, explicitly rejecting `pt[1] == SelectedAlpn::AcmeTls1 as u8 || pt[1] > 2` in `try_open_ticket` protects against shared-key cross-version bugs.)

#### Attack / Interop Impact
Unnecessary 123-byte ticket TX + HKDF/GCM overhead to clients that disabled PSK resumption; minor defense-in-depth gap on ticket ALPN tag validation.

#### Minimal Exact Fix
Add `HS_FLAG_CLIENT_PSK_MODE` in `HandshakeSlot`, set when `parsed.psk_dhe_ke || (config.allow_psk_ke && parsed.psk_ke)`, and require `(self.flags & HS_FLAG_CLIENT_PSK_MODE) != 0` in `handshake.rs:856`. In `try_open_ticket` (`handshake.rs:1115`), also reject `pt[1] == SelectedAlpn::AcmeTls1 as u8 || pt[1] > 2`.

---

### [REMOVE-14] `parse.rs` checks `psk_key_exchange_modes` presence before verifying `pre_shared_key` is last and before checking TLS 1.3 `supported_versions`

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/parse.rs:135-141, 175-178, 296-301`, `crates/tls-slim/src/handshake.rs:389-394, 410-412`
- **BoringSSL Reference:**
  - `ssl/handshake_server.cc:575-597` (`negotiate_version` runs before TLS 1.3 `compression_methods_len != 1`)
  - `ssl/tls13_server.cc:374-382, 402-409, 505-519` & `ssl/extensions.cc:2128-2133` (version -> cipher -> `pre_shared_key` last -> `psk_key_exchange_modes` present)

#### Behavioral Divergence
1. If a ClientHello places `EXT_PRE_SHARED_KEY` *before* `EXT_PSK_KEY_EXCHANGE_MODES`, `parse.rs:299-301` immediately returns `MissingExtension` (109) instead of `IllegalParameter` (47) (`pre_shared_key` must be last, `extensions.cc:2131`).
2. If a non-TLS-1.3 ClientHello contains `EXT_PRE_SHARED_KEY` without `psk_key_exchange_modes`, or offers TLS 1.2 compression `[0x01, 0x00]` without TLS 1.3, `parse.rs` returns `MissingExtension` / `IllegalParameter` instead of `ProtocolVersion` (70).

#### Attack / Interop Impact
Alert-code divergence on malformed / legacy ClientHellos (note `handshake.rs:410-412` *already* performs the `MissingExtension` check in the right place after `has_tls13`!).

#### Minimal Exact Fix
Remove the premature check at `parse.rs:299-301` (keeping `handshake.rs:410-412`), and defer the TLS 1.3-specific `comp != [0x00]` `IllegalParameter` check until after `if !parsed.has_tls13 { return Err(TlsError::ProtocolVersion); }` (only returning `DecodeError` in `parse.rs` if `comp.is_empty()`).

---

### [REMOVE-15] Plaintext `CT_ALERT` received in `AwaitClientHello` returns `UnexpectedMessage` (triggering fatal alert TX) instead of `ssl_process_alert`

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/handshake.rs:201-203`
- **BoringSSL Reference:**
  - `ssl/s3_both.cc:512`, `ssl/tls_record.cc:243-245, 445-500`

#### Behavioral Divergence
If a peer sends a plaintext alert record before `ClientHello`, BoringSSL processes it in `ssl_process_alert`: a fatal peer alert returns an error with `*out_alert = 0` (no fatal alert echoed back per RFC 8446 §6.2). `tls-slim` rejects `rtype != CT_HANDSHAKE` with `Err(TlsError::UnexpectedMessage)`, for which `alert_to_send()` returns `Some(10)` (causing callers to transmit a fatal alert in response to a peer's fatal alert).

#### Attack / Interop Impact
Alert-loop violation (RFC 8446 §6.2 forbids sending an alert in response to a fatal alert) if a client aborts with a plaintext alert prior to `ClientHello`.

#### Minimal Exact Fix
In `HsState::AwaitClientHello` (`handshake.rs:201-203`), if `rtype == CT_ALERT` and `self.buf_len == 0` (not mid-fragmented `ClientHello`), read the 2-byte alert (`rlen != 2` -> `DecodeError`) and classify via `classify_tls13_alert` (returning `PeerAlert(2, desc)` with `alert_to_send() == None` for fatal peer alerts, `IllegalParameter` for invalid levels).

---

### [REMOVE-16] Missing `EstablishedConn::encrypt_fatal_alert` API, `BufferTooSmall.alert_to_send()` returns `Some(80)`, `feed_wire` on `HsState::Done` returns `Ok(0)`, and minor ClientHello alert mismatches

- **Classification:** `REMOVE`
- **Severity:** **LOW**
- **Location:** `crates/tls-slim/src/lib.rs:97-102, 439-477`, `crates/tls-slim/src/handshake.rs:216-218, 231-233, 339`, `crates/tls-slim/src/parse.rs:188, 198, 213, 242, 257, 279, 352-369`
- **BoringSSL Reference:**
  - `ssl/s3_pkt.cc:319-394`, `ssl/ssl_lib.cc:1082-1095` (`SSL_send_fatal_alert`)
  - `ssl/tls_record.cc:430` (`SSL_R_BUFFER_TOO_SMALL` sends no alert)
  - `ssl/handshake_server.cc:441-467, 492-496` (duplicate extensions -> `SSL_AD_DECODE_ERROR` (50); strict SNI validation)
  - `ssl/s3_both.cc:433-436` (oversized handshake message -> `SSL_AD_ILLEGAL_PARAMETER` (47))

#### Behavioral Divergence
1. **No encrypted fatal alert TX API:** `TlsError::alert_to_send()` exists (`lib.rs:97`), yet `EstablishedConn` exposes no `encrypt_fatal_alert` method (and `encrypt_inner` is `pub(crate)`), preventing callers from sending RFC 8446 §6.2 encrypted fatal alerts upon post-handshake errors.
2. **`TlsError::BufferTooSmall.alert_to_send()` returns `Some(80)`:** Local output-buffer undersizing is an API error, not a peer protocol error; BoringSSL sends no alert (`tls_record.cc:430`).
3. **`HandshakeSlot::feed_wire` on `HsState::Done` (`handshake.rs:339`)** silently returns `Ok(0)` instead of `Err(TlsError::UnexpectedMessage)` (inconsistent with `poll()` at `handshake.rs:369`).
4. **Duplicate ClientHello extensions (`parse.rs:188`)** return `IllegalParameter` (47) vs BoringSSL's `SSL_AD_DECODE_ERROR` (50) (`handshake_server.cc:494`); the `seen_mask` duplicate checks at lines 198, 213, 242, 257, 279, 352 are unreachable dead code.
5. **Oversized ClientHello (`ch_len > MAX_HANDSHAKE_BUF`, `handshake.rs:231-233`)** returns `RecordOverflow` (22) instead of BoringSSL's `SSL_AD_ILLEGAL_PARAMETER` (47) (`s3_both.cc:435`).
6. **`EXT_SERVER_NAME` (`parse.rs:351-369`)** permits multiple entries, `name_type != 0`, NUL bytes, and >255-byte hostnames vs BoringSSL (`handshake_server.cc:441-467`). *(Low impact because `tls-slim` does not route on SNI.)*

#### Attack / Interop Impact
Callers cannot transmit RFC 8446 §6.2 encrypted fatal alerts on established connections; minor alert-code and API-state inconsistencies.

#### Minimal Exact Fix
1. Add `pub fn encrypt_fatal_alert(&mut self, desc: u8, tx_out: &mut [u8], sym: &dyn SymCrypto) -> Result<usize, TlsError>` on `EstablishedConn` (seals `[2, desc]`, latches fatal shutdown, zeroizes keys).
2. Add `Self::BufferTooSmall` to the `None` arm of `TlsError::alert_to_send()`.
3. Return `Err(TlsError::UnexpectedMessage)` when `self.state == HsState::Done` in `feed_wire_inner`.
4. Return `DecodeError` at `parse.rs:188` (removing redundant `seen_mask` duplicate checks) and `IllegalParameter` at `handshake.rs:232` when `ch_len > MAX_HANDSHAKE_BUF` (while keeping `RecordOverflow` for `rlen > MAX_TLS_PLAINTEXT`).

---

## Part 2: `JUSTIFIED DIFFERENCE` Items (Security-Proven Divergences)

| ID | Area | `tls-slim` Behavior (`file:line`) | BoringSSL Behavior (`file:line`) | Security Proof |
|---|---|---|---|---|
| **JUSTIFIED-01** | **TLS 1.3-only / No Downgrade Canary / No `V2ClientHello`** | Rejects all versions `< 0x0304` with `ProtocolVersion` (70); pure 32-byte `ServerHello.random`; no SSLv2 hello (`handshake.rs:389-391, 494`, `parse.rs:106, 145`). | Supports TLS 1.0–1.2, `V2ClientHello` (`s3_both.cc:258-378`), and writes `kTLS13DowngradeRandom`/`kTLS12DowngradeRandom` only when negotiating TLS <= 1.2 (`handshake_server.cc:891-907`); pure random in TLS 1.3 (`tls13_server.cc:1021`). | RFC 8446 §4.1.3 requires downgrade sentinels *only* when downgrading below TLS 1.3. A TLS 1.3-only server cannot downgrade, eliminating downgrade and legacy CBC/RSA-PKCS#1v1.5 oracle surfaces completely. In TLS 1.3, `ServerHello.random` matches BoringSSL verbatim. |
| **JUSTIFIED-02** | **Single-suite / Minimal 4-State Machine (No 0-RTT, mTLS, ECH, PAKE, ALPS, ChannelID, Cert Compression)** | Single suite `0x1301`, `X25519`, `ecdsa_secp256r1_sha256`; 4 states (`handshake.rs:58-64`); never requests client certs or accepts 0-RTT; rejects `Certificate`/`CertificateVerify`/`EndOfEarlyData`/`EncryptedExtensions` in `AwaitClientFinished` with `UnexpectedMessage` (`handshake.rs:825-827`). | 17 server TLS 1.3 states (`tls13_server.cc:39-57`) + `skip_early_data` trial decryption (`tls_record.cc:168-195`). | Eliminates 0-RTT replay risk, X.509 client-cert parsing attack surface, and cert decompression bombs. Because `tls-slim` never advertises `early_data` in NSTs or sends `CertificateRequest`, RFC 8446 forbids clients from sending those messages; failing closed with `UnexpectedMessage`/`BadRecordMac` preserves full protocol security. |
| **JUSTIFIED-03** | **`KeyUpdate` `request_update > 1` Alert Code** | Returns `IllegalParameter` (47) (`lib.rs:381-384`). | Returns `SSL_AD_DECODE_ERROR` (50) (`tls13_both.cc:719-725`, `key_update_tests.go:58-66`). | **RFC 8446 §4.6.3 explicitly mandates `illegal_parameter` (47)** for any `request_update` value other than `0` or `1`. `tls-slim` follows the RFC normatively; both implementations terminate fatally prior to key rotation. |
| **JUSTIFIED-04** | **All-Zero `TLSInnerPlaintext` (Missing ContentType) Alert Code** | Returns `UnexpectedMessage` (10) (`lib.rs:536-545`). | Returns `SSL_AD_DECRYPT_ERROR` (51) (`tls_record.cc:220-228`). | **RFC 8446 §5.4 explicitly mandates `unexpected_message` (10)** when no non-zero inner content-type byte exists. Once `REMOVE-08` ensures AEAD authentication always runs first, returning `UnexpectedMessage` strictly obeys RFC 8446 §5.4 with zero oracle leakage. |
| **JUSTIFIED-05** | **Immediate Rejection of Zero-Length Handshake Records** | Rejects `rlen == 0` in `AwaitClientHello` (`handshake.rs:205-207`) and `pt_len == 0` `CT_HANDSHAKE` in `EstablishedConn` (`lib.rs:373, 408`) immediately with `UnexpectedMessage` (10). | Accepts up to `kMaxEmptyRecords = 32` consecutive empty handshake records before `SSL_AD_UNEXPECTED_MESSAGE` (`tls_record.cc:232-241`, `s3_both.cc:524`). | **RFC 8446 §5.1 explicitly forbids zero-length Handshake fragments** (*"MUST NOT send zero-length fragments of Handshake types, even if those fragments contain padding"*). Immediate rejection is strictly safer against DoS and 100% RFC-compliant. |
| **JUSTIFIED-06** | **Server Middlebox CCS Conditional on Non-Empty `legacy_session_id`** | Emits dummy CCS after `ServerHello` iff `legacy_session_id_len > 0` (`handshake.rs:698-711`). | Unconditionally emits dummy CCS in TLS 1.3 even when `legacy_session_id` is empty (`tls13_server.cc:1073-1076`, `tls13_tests.go:472-486`). | RFC 8446 §D.4 conditions middlebox compatibility mode on a non-empty `legacy_session_id`. All compliant TLS 1.3 clients (including BoringSSL's `SkipChangeCipherSpec-Client-TLS13`) accept servers without CCS when `legacy_session_id` is empty; saves 6 bytes with zero security impact. |
| **JUSTIFIED-07** | **No Chained Ticket Renewal, Single Ticket, No GREASE Ticket Ext, Clock-Synced Gate** | Emits 1 NST on full handshakes only (`handshake.rs:856-869`), refuses ticket issue/accept when `now_unix_secs == 0` (`handshake.rs:423, 858, 1102`), clamps lifetime `<= 604_800 s` (`handshake.rs:1076, 1101`). | Issues `num_tickets` (default 2) with GREASE extension and renews on resumed handshakes (`tls13_server.cc:159-265, 628-647`). | Prevents unbounded ticket-renewal chaining (`PRO-02-02`) without re-authentication, bounds exposure if `ticket_key` is compromised, and fails closed on embedded hardware before RTC/NTP sync. |
| **JUSTIFIED-08** | **In-Library RFC 8737 `acme-tls/1` Isolation** | Enforces zero PSK resumption (`handshake.rs:420`), zero NST (`handshake.rs:857`), no cert fallback (`handshake.rs:969-977`), and zero AppData/KeyUpdate RX & TX (`lib.rs:341-344, 368-371, 458-460, 490-492`) inside `tls-slim` (and `bao-server` queues immediate `close_notify` at `bao-server/src/lib.rs:1141-1143`). | Leaves RFC 8737 enforcement to the application layer. | Defense-in-depth inside the TLS state machine guarantees a temporary self-signed ACME validation cert can never authenticate HTTP data or mint resumable tickets. *(Subject to `REMOVE-07` fixing the disarmed-ACME fallback.)* |
| **JUSTIFIED-09** | **Parallel `X25519` ∥ `P-256` Signing, Zero-Alloc 144 B `EstablishedConn`, 4 KiB `ClientHello` Cap** | Launches `AsyncX25519` and `AsyncP256Sign` concurrently (`handshake.rs:501-579`); single-record server flight (`handshake.rs:713-776`); no heap reassembly buffer for fragmented 5-byte `KeyUpdate` (`lib.rs:373-380`); `MAX_HANDSHAKE_BUF = 4096` (`handshake.rs:27`). | Sequential ECDHE then async sign (`tls13_server.cc:826, 1142`); heap `BUF_MEM` for 16 KiB handshake & post-handshake reassembly (`handshake.cc:138`, `s3_pkt.cc:261`). | `CertificateVerify` depends solely on `Transcript-Hash(CH \|\| SH \|\| EE \|\| Cert)`, which contains `server_pk` and is completely independent of the X25519 shared secret — producing a bit-for-bit identical transcript and signature while halving Baochip-1x BIO latency *(once `REMOVE-03` pins `Certificate`)*. Zero-alloc 144 B `EstablishedConn` is required by Baochip-1x SRAM budgets; fragmented 5-byte `KeyUpdate`s fail closed with `DecodeError`. |
| **JUSTIFIED-10** | **Strict RFC 8446 §4.2.11 PSK Binder Length (`>= 32`), Multi-PSK Scan (up to 4), Opt-In `allow_psk_ke` (default `false`), PSK-Only `signature_algorithms` Check** | Rejects `blen < 32` with `DecodeError` (`parse.rs:333`); checks up to 4 PSK identities (`parse.rs:20`, `handshake.rs:430-459`); `allow_psk_ke` defaults `false` (`lib.rs:129`); checks `has_ecdsa_p256_sha256` only on full handshakes (`handshake.rs:471`). | Checks `blen == 0` in syntax pass (`extensions.cc:2116`); checks first PSK only (`tls13_server.cc:532`); never allows `psk_ke` (`extensions.cc:2284`); checks credential sigalg even before resumption (`tls13_server.cc:468`). | `blen >= 32` enforces RFC 8446 §4.2.11 strictly; bounded 4-offer scan is RFC-compliant and zero-alloc; default `allow_psk_ke = false` preserves BoringSSL's PFS guarantee (callers enabling `allow_psk_ke = true` explicitly trade PFS for zero-asymmetric resumption); allowing PSK resumption without `signature_algorithms` matches RFC 8446 §9.2. |
| **JUSTIFIED-11** | **TLS 1.3 Ciphertext Length Limit `16_640` (`2^14 + 256`)** | Enforces `rec_len <= 16_640` (`lib.rs:24, 270`) before buffering and `ct_len <= 16_385` (`lib.rs:311`) after AEAD open. | Enforces `ciphertext_len <= 16_704` (`ssl3.h:102`, `tls_record.cc:133`) for TLS 1.2 CBC compat, then `out->size() <= 16_385` (`tls_record.cc:205`) after AEAD open. | Strictly enforces RFC 8446 §5.2 (`TLSCiphertext.length <= 2^14 + 256`) and §5.4 (`TLSInnerPlaintext <= 2^14 + 1`), matching BoringSSL's post-AEAD limit while saving scratch space. |
| **JUSTIFIED-12** | **Sans-I/O Truncation Detection via `is_peer_closed()`** | Exposes `is_peer_closed()` (true iff authentic `(1, 0)` `close_notify` received) and `NeedMoreData` (`lib.rs:241, 258-260, 358-360`). | Maps `read_shutdown == ssl_shutdown_close_notify` to `SSL_ERROR_ZERO_RETURN` and unauthenticated transport EOF to `SSL_ERROR_SYSCALL` (`ssl_lib.cc:1054-1079, 1224-1232`). | Sans-I/O design has no socket/BIO; exposing `is_peer_closed()` provides the exact equivalent of BoringSSL's `read_shutdown` state so callers (`bao-server`) MUST treat TCP EOF while `!conn.is_peer_closed()` as an unclean truncation attack rather than a clean TLS shutdown. |

---

## Summary Remediation Checklist (Priority Order)

1. **[HIGH] `REMOVE-01` (`handshake.rs:265-286, 326-328`):** Reject plaintext `CT_ALERT` records in `AwaitClientFinished`; enforce `0x0303` on all records after server flight.
2. **[HIGH] `REMOVE-02` (`lib.rs:186-205, 251-416, 479-510`):** Add terminal fatal-error poison latch + immediate key zeroization to `EstablishedConn` on fatal alerts and AEAD/protocol errors.
3. **[HIGH] `REMOVE-03` (`handshake.rs:512-525, 720-741, 985`):** Pin `cert_msg_hash` across `WaitingCrypto` so hot-reloaded certs cannot diverge from `CertificateVerify` / transcript; reject empty cert entries.
4. **[MEDIUM] `REMOVE-04` (`handshake.rs:812-817`, `lib.rs:350-365`):** Unify TLS 1.3 alert processing (`user_canceled` discard cap = 4, warning -> `DecodeError`, invalid level -> `IllegalParameter`, fatal -> `PeerAlert` with no alert back).
5. **[MEDIUM] `REMOVE-05` (`lib.rs:28, 345, 385-389, 451-477`):** Make `KeyUpdate` cap consecutive (`32`, reset on non-empty `AppData`), suppress duplicate `KeyUpdate` replies while pending, and suppress `reply_requested` when `is_local_closed()`.
6. **[MEDIUM] `REMOVE-06` (`parse.rs:212-240`, `handshake.rs:474-476`):** Parse `EXT_SUPPORTED_GROUPS`, send `MissingExtension` (109) when `key_share`/`supported_groups` absent, and add zero-alloc `HelloRetryRequest` (`AwaitClientHello2`) for `X25519`.
7. **[MEDIUM] `REMOVE-07` (`parse.rs:256-277`, `handshake.rs:396-403`):** Add `TlsError::NoApplicationProtocol` (120) and abort when client ALPN has no server match (preventing disarmed `acme-tls/1` fallback).
8. **[MEDIUM] `REMOVE-08` (`handshake.rs:289-294`, `lib.rs:283-285`):** Always run AEAD open on `rec_len >= 16` before checking empty inner plaintext; reject `rec_len < 16` uniformly with `BadRecordMac` (20).
9. **[MEDIUM] `REMOVE-09` (`handshake.rs:287-300, 779-831`):** Support multi-record `ClientFinished` reassembly, >4 KiB padded records via `RecordScratch`, and incrementing `client_hs_seq`.
10. **[MEDIUM] `REMOVE-10` (`handshake.rs:811-873`, `lib.rs:116-123, 208-231, 355-410`):** Zeroize shared `RecordScratch` on all `process_client_finished` and non-`AppData` `decrypt_record` paths; borrow `ticket_key: Option<&'a [u8; 16]>` in `ServerConfig`.
11. **[LOW] `REMOVE-11` through `REMOVE-16`:** Fix excess-data alert codes (`UnexpectedMessage`), CCS `0x0303` check, gate NST on `psk_key_exchange_modes`, fix `pre_shared_key` check order, handle plaintext alerts before `ClientHello`, add `EstablishedConn::encrypt_fatal_alert`, exclude `BufferTooSmall` from `alert_to_send()`, poison `feed_wire` on `Done`, and align duplicate-extension / oversized-ClientHello alert codes.
