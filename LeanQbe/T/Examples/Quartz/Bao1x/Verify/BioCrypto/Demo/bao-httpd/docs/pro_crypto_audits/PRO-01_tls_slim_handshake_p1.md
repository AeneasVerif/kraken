# Cryptographic Security Audit — Slice PRO-01

- **Target**: `crates/tls-slim/src/handshake.rs` (lines 1–550)
- **Trusted Reference**: BoringSSL (`ssl/tls13_server.cc`, `ssl/handshake_server.cc`, `ssl/tls_record.cc`, `ssl/extensions.cc`, `ssl/tls13_both.cc`, `ssl/ssl_key_share.cc`, `crypto/mem.cc`)
- **Scope**: `HandshakeSlot` data model, `cancel()`, `feed_wire()` (ClientHello & ClientFinished deframing, CCS handling), `poll()`, `process_client_hello()` (version/cipher/ALPN/PSK/key_share selection, ServerHello/EE/Certificate transcript hashing, `CertificateVerify` digest construction), and `poll_waiting_crypto()` (parallel X25519 || P-256 submission, queue-full retry, all-zero X25519 shared-secret rejection).

## Severity Summary

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| HIGH | 1 |
| MEDIUM | 3 |
| LOW | 3 |
| INFO | 1 |

---

## Findings

### [HIGH-01] PSK Ticket Resumption Allowed When `now_unix_secs == 0`, Enabling Unbounded Ticket Lifetime
- **Severity**: `HIGH`
- **Location**: `crates/tls-slim/src/handshake.rs:381-394` (interacts with `ServerConfig::now_unix_secs` in `crates/tls-slim/src/lib.rs:113-114` and `try_open_ticket` at `crates/tls-slim/src/handshake.rs:1033-1039`)
- **BoringSSL Reference**: `ssl/tls13_server.cc:557-578` (`ssl_session_is_resumable` & `server_ticket_age` check against `ssl_ctx_get_current_time`)
- **Analysis & Failure Scenario**:
  `ServerConfig::now_unix_secs` explicitly documents a fail-closed contract:
  > `Current wall-clock Unix seconds (0 = clock unsynced; refuses issuing and accepting tickets).`
  However, `process_client_hello` at lines 381–384 does **not** check `config.now_unix_secs > 0` before entering the PSK resumption loop and calling `try_open_ticket`:
  ```rust
  if self.alpn != SelectedAlpn::AcmeTls1
      && parsed.psk_offer_count > 0
      && let Some(ticket_key) = config.ticket_key
  ```
  Because `try_open_ticket` (line 1033) only checks expiration when `config.now_unix_secs > 0 && issued_at > 0`, any caller with an unsynced clock (`now_unix_secs == 0`, which is also the default in `ServerConfig::new`) will **accept arbitrarily expired tickets indefinitely**. Worse, any ticket issued while `now_unix_secs == 0` embeds `issued_at = 0`, causing `issued_at > 0` to remain false even **after** wall-clock time is synced—granting that ticket an infinite lifetime (violating RFC 8446 §4.6.1's 7-day maximum lifetime and BoringSSL's unconditional lifetime enforcement).
- **Minimal Exact Fix**:
  Add `&& config.now_unix_secs > 0` to the guard at `handshake.rs:381-384` (and ensure `try_open_ticket` returns `None` whenever `config.now_unix_secs == 0 || issued_at == 0`, and `process_client_finished` skips ticket issuance when `config.now_unix_secs == 0`):
  ```rust
  if self.alpn != SelectedAlpn::AcmeTls1
      && config.now_unix_secs > 0
      && parsed.psk_offer_count > 0
      && let Some(ref ticket_key) = config.ticket_key
  ```

---

### [MEDIUM-01] RFC 8446 §4.2.9 Violation: Missing `psk_key_exchange_modes` When `pre_shared_key` Is Offered
- **Severity**: `MEDIUM`
- **Location**: `crates/tls-slim/src/handshake.rs:380-411`
- **BoringSSL Reference**: `ssl/tls13_server.cc:505-513` (`if (!ssl_client_hello_get_extension(client_hello, &unused, TLSEXT_TYPE_psk_key_exchange_modes)) { *out_alert = SSL_AD_MISSING_EXTENSION; return ssl_ticket_aead_error; }`)
- **Analysis & Failure Scenario**:
  RFC 8446 §4.2.9 mandates: *"If clients offer `pre_shared_key` without a `psk_key_exchange_modes` extension, servers MUST abort the handshake."* BoringSSL enforces this unconditionally with `SSL_AD_MISSING_EXTENSION` (alert 109) before decrypting tickets or verifying binders.
  In `handshake.rs:380-411`, if a client sends `pre_shared_key` without `psk_key_exchange_modes`, `parsed.psk_offer_count > 0` while `parsed.psk_ke == false` and `parsed.psk_dhe_ke == false`. `process_client_hello` still decrypts tickets and verifies binders, and then silently falls back to a full handshake (or skips the check entirely when `ticket_key` is `None` or ALPN is `acme-tls/1`) instead of aborting with `missing_extension`.
- **Minimal Exact Fix**:
  Record `has_psk_key_exchange_modes: bool` in `ParsedClientHello`, and add before line 380 in `process_client_hello`:
  ```rust
  if parsed.psk_offer_count > 0 && !parsed.has_psk_key_exchange_modes {
      return Err(TlsError::MissingExtension); // alert 109
  }
  ```
  Additionally, skip the PSK ticket decryption loop early if neither `(parsed.psk_dhe_ke && parsed.x25519_key_share.is_some())` nor `(config.allow_psk_ke && parsed.psk_ke)` holds (matching `ssl/tls13_server.cc:522`).

---

### [MEDIUM-02] Unzeroized Stack Copies of Ephemeral, PSK, and Ticket Key Material
- **Severity**: `MEDIUM`
- **Location**: `crates/tls-slim/src/handshake.rs:383, 393-408, 438-439, 539-551`
- **BoringSSL Reference**: `crypto/mem.cc` (`OPENSSL_cleanse`), `ssl/tls13_enc.cc` (cleansing temporary HKDF/binder buffers), `ssl/ssl_key_share.cc:192`
- **Analysis & Failure Scenario**:
  Although `HandshakeSlot::clear_secrets()` zeroizes struct fields via `write_volatile`, multiple stack-resident copies of sensitive key material are never zeroized before their frames return:
  1. **Line 383**: `let Some(ticket_key) = config.ticket_key` copies the 16-byte AES-128-GCM ticket encryption key by value onto `process_client_hello`'s stack frame and never wipes it.
  2. **Lines 393–408**: `psk: [u8; 32]`, `early: [u8; 32]`, `binder_key: [u8; 32]`, and `fin_key: [u8; 32]` remain on the stack on both normal loop completion and early `Err(TlsError::DecryptError)` return at line 400.
  3. **Line 438**: `let (server_sk, server_pk) = x25519.generate_ephemeral()?;` leaves the local `server_sk: [u8; 32]` on the stack even though `self.server_sk` is later zeroized at line 504.
  4. **Line 539**: `CryptoPoll::Ready(Ok(shared))` leaves the local `shared: [u8; 32]` on `poll_waiting_crypto`'s stack even though `self.shared_secret` is later zeroized at line 590.
- **Minimal Exact Fix**:
  - At line 383, borrow instead of copying: `&& let Some(ref ticket_key) = config.ticket_key`.
  - Bind `mut psk`, `mut early`, `mut binder_key`, `mut fin_key`, `mut server_sk`, and `mut shared`, and call `zeroize(&mut ...)` immediately after use and on every early error path.

---

### [MEDIUM-03] Non-Poisoned State and Unzeroized `HandshakeSlot` Secrets on Fatal Errors in `feed_wire` and `process_client_hello`
- **Severity**: `MEDIUM`
- **Location**: `crates/tls-slim/src/handshake.rs:186-223, 252-308, 413-465`
- **BoringSSL Reference**: `ssl/tls13_server.cc` / `ssl/tls_record.cc` (fatal errors transition the connection into a terminal error state so partial handshake state cannot be reused)
- **Analysis & Failure Scenario**:
  `poll_waiting_crypto` properly calls `self.cancel(x25519, p256)` on every fatal error (setting `self.state = HsState::Done` and calling `self.clear_secrets()`). By contrast:
  - In `process_client_hello`, if `sym.fill_random(&mut self.server_random)?` (line 443) or `self.write_certificate_message(...)` (line 464) returns `Err(...)`, `self.early_secret`, `self.server_sk`, and `self.flags` (`HS_FLAG_PSK_RESUMED` / `HS_FLAG_USE_DHE`) have already been populated, yet `self.state` remains `HsState::AwaitClientHello` with `HS_FLAG_CH_READY` still set and secrets unzeroized.
  - In `feed_wire` under `HsState::AwaitClientFinished` (lines 252–308), all handshake and application traffic secrets (`early_secret`, `master_secret`, `client_hs_secret`, `server_hs_secret`, `client_app_secret`, `server_app_secret`) are live in `self`. Returning `Err(...)` (e.g., on `PeerAlert`, malformed CCS, or `RecordOverflow`) leaves `self.state == HsState::AwaitClientFinished` and all secrets live in RAM until the caller explicitly invokes `cancel()` or drops the slot.
- **Minimal Exact Fix**:
  Introduce a small helper `fn fail(&mut self, err: TlsError) -> Result<..., TlsError>` (or clear on error) that sets `self.state = HsState::Done` and calls `self.clear_secrets()` before returning `Err(err)` in both `feed_wire` and `process_client_hello`.

---

### [LOW-01] Record `legacy_record_version` Handling Diverges from BoringSSL
- **Severity**: `LOW`
- **Location**: `crates/tls-slim/src/handshake.rs:186-188` and `248-276`
- **BoringSSL Reference**: `ssl/tls_record.cc:117-130`
- **Analysis & Failure Scenario**:
  - In `AwaitClientHello` (line 186), `if ver_hi != 0x03 || ver_lo > 0x03` rejects `0x0304`, whereas RFC 8446 §5.1 requires ignoring `legacy_record_version` and BoringSSL (`ssl/tls_record.cc:121`) accepts any `0x03xx` while in null-cipher mode.
  - In `AwaitClientFinished` (lines 248–276), `self.rec_hdr[1..3]` is never validated at all—allowing arbitrary record version bytes (e.g. `0x0000` or `0xffff`) on plaintext `CT_CHANGE_CIPHER_SPEC` and `CT_ALERT` records (for `CT_APPLICATION_DATA`, `rec_hdr` is authenticated as AEAD AAD, though BoringSSL still enforces `version == 0x0303` at `ssl/tls_record.cc:123` with `SSL_AD_PROTOCOL_VERSION`).
- **Minimal Exact Fix**:
  In `AwaitClientHello`, check only `if ver_hi != 0x03`. In `AwaitClientFinished`, check `self.rec_hdr[1] == 0x03` (and `self.rec_hdr[2] == 0x03` for `CT_APPLICATION_DATA`), returning `Err(TlsError::ProtocolVersion)` otherwise.

---

### [LOW-02] Alert-Code Divergences on Zero-Length Handshake Record, Short Ciphertext, and Missing Extensions
- **Severity**: `LOW`
- **Location**: `crates/tls-slim/src/handshake.rs:192-194, 266-268, 421-426`
- **BoringSSL Reference**: `ssl/tls13_server.cc:688-691`, `ssl/extensions.cc:2574`, `ssl/tls_record.cc:182-192, 223`
- **Analysis & Failure Scenario**:
  1. **Line 192**: A zero-length `CT_HANDSHAKE` record (`rlen == 0`) returns `TlsError::RecordOverflow` (alert 22) instead of `TlsError::UnexpectedMessage` (alert 10) per RFC 8446 §5.1.
  2. **Line 266**: An encrypted `CT_APPLICATION_DATA` record with `rlen < 17` returns `TlsError::DecodeError` (alert 50) instead of `BadRecordMac` (20) / `DecryptError` (51) as in BoringSSL `ssl/tls_record.cc:191, 223`.
  3. **Lines 421–426**: Missing `signature_algorithms` or `key_share` extension in a full handshake returns `HandshakeFailure` / `MissingX25519Share` (alert 40) instead of `missing_extension` (alert 109) per RFC 8446 §9.2 and BoringSSL `ssl/tls13_server.cc:690` / `ssl/extensions.cc:2574`. (Additionally, `supported_groups` is not parsed, so clients that support X25519 via HelloRetryRequest receive `handshake_failure` rather than an HRR.)
- **Minimal Exact Fix**:
  Split `if rlen == 0 { return Err(TlsError::UnexpectedMessage); }`, map `rlen < 16` -> `BadRecordMac` and `rlen == 16` -> `DecryptError`, and add a `TlsError::MissingExtension` (alert 109) variant for absent mandatory extensions.

---

### [LOW-03] `AwaitClientFinished` Rejects Valid Fragmented or Heavily Padded `ClientFinished` Records
- **Severity**: `LOW`
- **Location**: `crates/tls-slim/src/handshake.rs:265-274, 303-306`
- **BoringSSL Reference**: `ssl/tls_record.cc:133, 204-205` (supports up to `16384 + 256` encrypted length and multi-record handshake reassembly)
- **Analysis & Failure Scenario**:
  `feed_wire` rejects any encrypted `CT_APPLICATION_DATA` record in `AwaitClientFinished` with `rlen > MAX_HANDSHAKE_BUF` (4096 bytes) with `RecordOverflow`, even though RFC 8446 §5.2 allows TLS 1.3 ciphertext records up to `16640` bytes (`MAX_TLS_CIPHERTEXT`). It also stops immediately after the first `CT_APPLICATION_DATA` record (`HS_FLAG_CF_READY`), which prevents reassembling a valid `ClientFinished` fragmented across two encrypted records.
- **Minimal Exact Fix**:
  Document this explicitly as an intentional Baochip-1x SRAM constraint (4 KiB `HandshakeSlot::buf`), or stream/reassemble decrypted handshake fragments if compatibility with padding/fragmenting TLS 1.3 clients is required.

---

### [INFO-01] Verification of Parallel X25519 || P-256 Submission & All-Zero Shared-Secret Check
- **Severity**: `INFO`
- **Location**: `crates/tls-slim/src/handshake.rs:450-488, 500-550`
- **BoringSSL Reference**: `ssl/tls13_server.cc:826, 1010-1157`, `ssl/tls13_both.cc:59-103`, `ssl/ssl_key_share.cc:159-177`
- **Analysis**:
  - **Parallel X25519 || P-256 soundness**: Confirmed cryptographically sound. `ServerHello`, `EncryptedExtensions`, and `Certificate` contain no fields derived from the X25519 shared secret, so `TranscriptHash(CH || SH || EE || Cert)` and the 130-byte `CertificateVerify` input (`0x20 * 64 || "TLS 1.3, server CertificateVerify\0" || th_cert`) match RFC 8446 §4.4.3 and BoringSSL `ssl/tls13_both.cc:59-103` byte-for-byte. If X25519 returns an all-zero shared secret (low-order peer point), `poll_waiting_crypto` calls `self.cancel(x25519, p256)` and returns `TlsError::IllegalParameter` before `emit_server_flight`, ensuring neither `ServerHello` nor `CertificateVerify` is ever transmitted.
  - **Queue-full & error cancellation**: Confirmed safe—`self.server_sk` is only zeroized after `submit_x25519` succeeds (retained across `QueueFull` retries and wiped by `cancel()` on fatal error), and `self.x25519_op = X25519Op::NotNeeded` is set prior to `self.cancel()` on X25519 completion error to avoid double-cancelling the finished job.
  - **Minor hardening**: At lines 543–547, wrap the all-zero accumulator check in `core::hint::black_box(acc) == 0` (matching `sha256::ct_eq`) so LLVM cannot transform the 32-byte OR loop into a short-circuiting branch.
  - **RV32IMAC / Baochip-1x checks**: `#![deny(unsafe_code)]`, no unaligned casts, no integer overflows across all `u16`/`usize` conversions on 32-bit `usize`, and `encode_server_hello` (max 128 B ≤ 144 B) / `encode_encrypted_extensions` (max 23 B ≤ 32 B) cannot panic.
