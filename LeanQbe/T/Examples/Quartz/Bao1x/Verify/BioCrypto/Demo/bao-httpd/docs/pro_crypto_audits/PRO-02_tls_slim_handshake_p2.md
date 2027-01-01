# PRO-02 Cryptographic Security Audit: `tls-slim/src/handshake.rs` (lines 551–1045)

- **Target**: `/usr/local/google/home/andreser/.gemini/jetski/scratch/bao-httpd/crates/tls-slim/src/handshake.rs` (lines 551–1045; ~495 LOC)
- **Scope**: `poll_waiting_crypto` completion & key schedule, `emit_server_flight`, `Certificate`/`CertificateVerify`/`ServerFinished`, `process_client_finished`, `encode_server_hello`, `encode_encrypted_extensions`, `write_certificate_message`, `acme-tls/1`, `NewSessionTicket` issuance & opening (`build_new_session_ticket`, `try_open_ticket`), secret zeroization & `Drop`.
- **Trusted Reference**: BoringSSL (`ssl/tls13_server.cc`, `ssl/tls13_both.cc`, `ssl/tls13_enc.cc`, `ssl/ssl_session.cc`, `crypto/mem.cc`).

## Severity Summary

| Severity | Count |
|---|---:|
| CRITICAL | 0 |
| HIGH | 1 |
| MEDIUM | 3 |
| LOW | 4 |
| INFO | 0 |

---

## Findings

### [HIGH] PRO-02-01: Broken session ticket expiration & unsynced-clock enforcement (`issued_at == 0` never expires; `ticket_lifetime_secs` unclamped)

- **Location**:
  - `crates/tls-slim/src/handshake.rs:793-801` (`process_client_finished`)
  - `crates/tls-slim/src/handshake.rs:986, 993` (`build_new_session_ticket`)
  - `crates/tls-slim/src/handshake.rs:1030-1039` (`try_open_ticket`)
  - Doc contract mismatch: `crates/tls-slim/src/lib.rs:30, 111-114`
- **BoringSSL Reference**:
  - `ssl/ssl_session.cc:480-493` (`ssl_session_is_time_valid` unconditionally rejects `now < session->time` and `!(session->timeout > now - session->time)`)
  - `ssl/tls13_server.cc:213` (encodes bounded `session->timeout`, capped per RFC 8446 §4.6.1 at 604,800 s)
- **Vulnerability**:
  1. `ServerConfig::now_unix_secs` documents `` `0` = clock unsynced; refuses issuing and accepting tickets ``. However, `process_client_finished` (`handshake.rs:793-795`) does **not** check `config.now_unix_secs > 0` or `config.ticket_lifetime_secs > 0`. When `now_unix_secs == 0` (default in `ServerConfig::new` and on boot before SNTP sync), `build_new_session_ticket` still issues tickets with `issued_at = 0`.
  2. In `try_open_ticket` (`handshake.rs:1033-1039`):
     ```rust
     if config.now_unix_secs > 0 && issued_at > 0 {
         if config.now_unix_secs < issued_at
             || config.now_unix_secs - issued_at > config.ticket_lifetime_secs as u64
         {
             return None;
         }
     }
     ```
     - Any ticket issued before SNTP sync (`issued_at == 0`) skips the expiration check **forever**, even after `config.now_unix_secs` becomes nonzero.
     - Whenever `config.now_unix_secs == 0`, `try_open_ticket` accepts **all** tickets, including expired ones.
  3. `config.ticket_lifetime_secs` is neither clamped to `MAX_TICKET_LIFETIME_SECS` (`604_800`, 7 days) on issuance (`handshake.rs:993`) nor on verification (`handshake.rs:1035`), violating RFC 8446 §4.6.1 ("Servers MUST NOT use any value greater than 604800 seconds") and `lib.rs:111`.
- **Exploit / Failure Scenario**:
  An attacker completes a single TLS handshake before SNTP syncs (`now_unix_secs == 0`) and receives a ticket with `issued_at == 0`. Months later, after SNTP syncs and long after `ticket_lifetime_secs` has elapsed, the attacker can still resume indefinitely until `ticket_key` is rotated. Likewise, if the clock is ever unsynced (`0`), expired tickets are accepted.
- **Minimal Exact Fix**:
  1. In `process_client_finished` (`handshake.rs:793`):
     ```rust
     if self.alpn != SelectedAlpn::AcmeTls1
         && config.now_unix_secs > 0
         && config.ticket_lifetime_secs > 0
         && let Some(ref ticket_key) = config.ticket_key
     ```
  2. In `build_new_session_ticket` (`handshake.rs:993`):
     ```rust
     let lifetime = config.ticket_lifetime_secs.min(crate::MAX_TICKET_LIFETIME_SECS);
     out[4..8].copy_from_slice(&lifetime.to_be_bytes());
     ```
  3. In `try_open_ticket` (`handshake.rs:1033-1039`):
     ```rust
     let lifetime = config.ticket_lifetime_secs.min(crate::MAX_TICKET_LIFETIME_SECS) as u64;
     if config.now_unix_secs == 0
         || issued_at == 0
         || lifetime == 0
         || config.now_unix_secs < issued_at
         || config.now_unix_secs - issued_at >= lifetime
     {
         zeroize(&mut pt);
         return None;
     }
     ```

---

### [MEDIUM] PRO-02-02: Unbounded ticket renewal chaining (missing absolute authentication timeout)

- **Location**:
  - `crates/tls-slim/src/handshake.rs:793-801` (`process_client_finished`)
  - `crates/tls-slim/src/handshake.rs:982-988` (`build_new_session_ticket`)
  - `crates/tls-slim/src/handshake.rs:1030-1039` (`try_open_ticket`)
- **BoringSSL Reference**:
  - `ssl/ssl_session.cc:131-132, 197-210, 254-260` (`session->auth_timeout = SSL_DEFAULT_SESSION_AUTH_TIMEOUT` = 7 days; `ssl_session_renew_timeout` clamps `session->timeout <= session->auth_timeout`)
- **Vulnerability**:
  Every resumed handshake emits a brand-new `NewSessionTicket` with a fresh `issued_at = config.now_unix_secs` and full `ticket_lifetime_secs`. Because no original authentication timestamp (`auth_time`) is stored or enforced, a client can chain resumptions indefinitely without ever performing a full handshake, violating the 7-day authentication lifetime bound of RFC 8446 §4.6.1.
- **Exploit / Failure Scenario**:
  A client that authenticated once keeps resuming before each `ticket_lifetime_secs` window expires and remains authenticated indefinitely (bypassing certificate renewal/revocation) as long as `ticket_key` is unchanged.
- **Minimal Exact Fix**:
  Either skip issuing a new `NewSessionTicket` on resumed connections (`(self.flags & HS_FLAG_PSK_RESUMED) == 0`), or store `auth_time: u64` from the original full handshake inside the ticket plaintext and clamp renewed ticket lifetime to `(auth_time + MAX_TICKET_LIFETIME_SECS as u64).saturating_sub(config.now_unix_secs)`, skipping issuance once expired.

---

### [MEDIUM] PRO-02-03: Error paths in `poll_waiting_crypto` and `process_client_finished` leave `HandshakeSlot` re-enterable with zeroed `shared_secret` / mutated transcript

- **Location**:
  - `crates/tls-slim/src/handshake.rs:588-607` (`poll_waiting_crypto`)
  - `crates/tls-slim/src/handshake.rs:725-806` (`process_client_finished`)
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:1174, 1460` (fatal handshake errors permanently abort the handshake state machine)
- **Vulnerability**:
  1. In `poll_waiting_crypto`: line 590 zeroes `self.shared_secret`, then line 603 calls `self.emit_server_flight(...)?` which mutates `self.transcript` (lines 688, 702) and sets `client_app_secret`/`server_app_secret`. If `emit_server_flight` returns `Err(TlsError::BufferTooSmall)` or `Err(TlsError::RecordOverflow)` or `Err(TlsError::CryptoFault)`, lines 604–606 are skipped: `self.state` stays `HsState::WaitingCrypto` with `x25519_op == Ready`, `p256_op == Ready`, and `self.shared_secret == [0u8; 32]`.
  2. In `process_client_finished`: any `?` error (lines 734, 752, 754, 757, 759, 762, 770, 777, 798, 800) leaves `self.state == HsState::AwaitClientFinished` with `HS_FLAG_CF_READY` set and secrets uncleared (and if line 798/800 fails, `self.transcript` has already hashed `ClientFinished` on line 780).
- **Exploit / Failure Scenario**:
  If a caller retries `poll()` after `TlsError::BufferTooSmall` (e.g., after flushing/growing `tx_out`), `poll_waiting_crypto` re-runs key derivation with **`shared_secret = [0u8; 32]`** (destroying ECDHE confidentiality!) and double-hashes `CertificateVerify`/`ServerFinished` into `self.transcript`.
- **Minimal Exact Fix**:
  On any `Err` from `emit_server_flight` in `poll_waiting_crypto` or any `Err` in `process_client_finished`, immediately set `self.x25519_op = X25519Op::NotNeeded; self.p256_op = P256Op::NotNeeded; self.state = HsState::Done; self.clear_secrets();` before returning `Err`.

---

### [MEDIUM] PRO-02-04: Secret zeroization gaps on stack intermediates and early `?`/`None` returns

- **Location**:
  - `crates/tls-slim/src/handshake.rs:588, 593` (`derived_early`, `derived_hs` never zeroized; `derived_hs` alone derives `master_secret`)
  - `crates/tls-slim/src/handshake.rs:693, 710-720` (`sf_key` never zeroized; `s_key`/`s_iv` not zeroized if `encrypt_record_with_key` returns `Err` on line 718)
  - `crates/tls-slim/src/handshake.rs:774` (`cf_key` never zeroized)
  - `crates/tls-slim/src/handshake.rs:794, 796-799` (`ticket_key` copied by value onto stack; `rms` not zeroized if `build_new_session_ticket` returns `Err` on line 798)
  - `crates/tls-slim/src/handshake.rs:974, 981, 989` (`psk` local `[u8; 32]` in `build_new_session_ticket` is **never zeroized**; `rnd` not zeroized; `pt` still holds plaintext `psk` if `aes128_gcm_encrypt_in_place` fails on line 989)
  - `crates/tls-slim/src/handshake.rs:1025, 1028, 1037` (`pt` containing decrypted `psk` in `try_open_ticket` is **not zeroized** on early `return None` paths)
- **BoringSSL Reference**:
  - `crypto/mem.cc` (`OPENSSL_cleanse` across all key material and stack buffers)
- **Exploit / Failure Scenario**:
  On bare-metal RV32IMAC (`bao-httpd`) without OS memory isolation, residual stack copies of `psk`, `derived_hs`, `rms`, `sf_key`, `cf_key`, `s_key`, and `ticket_key` persist in SRAM and can be recovered via crash dumps, debug interfaces, or stack-memory reuse.
- **Minimal Exact Fix**:
  - Make `derived_early`, `derived_hs`, `sf_key`, `cf_key`, `psk`, `rnd` mutable and call `zeroize(&mut ...)` immediately after last use.
  - Capture `Result` of `encrypt_record_with_key` (`handshake.rs:710`), `build_new_session_ticket` (`handshake.rs:798`), and `aes128_gcm_encrypt_in_place` (`handshake.rs:989`) before `?`, zeroizing `s_key`/`s_iv`, `rms`, and `psk`/`pt`/`rnd` unconditionally.
  - Use `if let Some(ref ticket_key) = config.ticket_key` on line 794 to avoid copying `ticket_key` onto the stack.
  - Zeroize `pt` on all `None` return paths in `try_open_ticket`.

---

### [LOW] PRO-02-05: Single static `ticket_key` with random 96-bit AES-GCM nonces and no key ID / graceful rotation

- **Location**:
  - `crates/tls-slim/src/handshake.rs:978-989` (`build_new_session_ticket`)
  - `crates/tls-slim/src/handshake.rs:1005-1026` (`try_open_ticket`)
- **BoringSSL Reference**:
  - `ssl/ssl_session.cc:325-407` (`ssl_encrypt_ticket_with_cipher_ctx`: 16-byte `key_name` prefix supporting multi-key rotation via `SSL_CTX_set_tlsext_ticket_key_cb`)
- **Vulnerability**:
  Tickets are encrypted with AES-128-GCM using a single static `ticket_key` and random 96-bit nonces (`gcm_nonce`), with no key identifier (`key_id`) or previous-key fallback. Per NIST SP 800-38D §8.3, a single AES-GCM key with random 96-bit IVs must not exceed $2^{32}$ encryptions (any nonce collision leaks PSK XORs and enables GHASH key recovery / arbitrary ticket forgery). Without a previous-key slot, rotating `ticket_key` immediately invalidates all active tickets.
- **Minimal Exact Fix**:
  Add a `key_id` (authenticated in `TICKET_AAD` or ticket header) and optional `prev_ticket_key` in `ServerConfig`, and rotate `ticket_key` periodically well below $2^{32}$ tickets.

---

### [LOW] PRO-02-06: Alert code divergence on wrong handshake message type in `process_client_finished`

- **Location**: `crates/tls-slim/src/handshake.rs:764-771`
- **BoringSSL Reference**: `ssl/tls13_server.cc:1452` (`ssl_check_message_type(ssl, msg, SSL3_MT_FINISHED)` sends `SSL_AD_UNEXPECTED_MESSAGE` = 10)
- **Vulnerability**:
  If the peer sends a non-`Finished` handshake message (e.g., `Certificate` `0x0b`, `EndOfEarlyData` `0x05`, `KeyUpdate` `0x18`), lines 764–771 return `TlsError::DecodeError` (alert 50) instead of `TlsError::UnexpectedMessage` (alert 10).
- **Minimal Exact Fix**:
  ```rust
  if pt_len < 4 {
      return Err(TlsError::DecodeError);
  }
  if scratch.buf[0] != 0x14 {
      return Err(TlsError::UnexpectedMessage);
  }
  if pt_len != 36 || scratch.buf[1] != 0 || scratch.buf[2] != 0 || scratch.buf[3] != 32 {
      return Err(TlsError::DecodeError);
  }
  ```

---

### [LOW] PRO-02-07: `NewSessionTicket` emitted when client did not offer compatible `psk_key_exchange_modes`

- **Location**: `crates/tls-slim/src/handshake.rs:793-801`
- **BoringSSL Reference**: `ssl/tls13_server.cc:161-163` (`if (!hs->accept_psk_mode || ...) { *out_sent_tickets = false; return true; }`)
- **Vulnerability**:
  `process_client_finished` emits a `NewSessionTicket` even if the client omitted `psk_key_exchange_modes` (or offered no supported mode) in `ClientHello`, diverging from BoringSSL and wasting entropy/bandwidth on unusable tickets.
- **Minimal Exact Fix**:
  Track a `HS_FLAG_CLIENT_ACCEPTS_PSK` flag in `process_client_hello` when `parsed.psk_dhe_ke || (config.allow_psk_ke && parsed.psk_ke)`, and require it before emitting `NewSessionTicket`.

---

### [LOW] PRO-02-08: `write_certificate_message` permits empty `cert_chain` and can silently fall back if `ServerConfig` mutates across `poll()` calls

- **Location**: `crates/tls-slim/src/handshake.rs:668-669, 895-940`
- **BoringSSL Reference**: `ssl/tls13_both.cc:439-480` (`tls13_add_certificate` encodes once from pinned `hs->credential`)
- **Vulnerability**:
  1. `write_certificate_message` does not reject `certs.is_empty()`, violating RFC 8446 §4.4.2 (server MUST NOT send an empty `certificate_list`).
  2. Because `config: &ServerConfig<'_>` is passed fresh on each `poll()`, if `config.acme_alpn_cert_der` is cleared to `None` while async X25519/P-256 is in flight, `write_certificate_message` in `emit_server_flight` silently falls back to `config.cert_chain`, sending a different `Certificate` message than the one hashed into `self.transcript` and signed in `CertificateVerify`.
- **Minimal Exact Fix**:
  In `write_certificate_message`:
  ```rust
  let certs: &[&[u8]] = if self.alpn == SelectedAlpn::AcmeTls1 {
      let acme = config.acme_alpn_cert_der.ok_or(TlsError::HandshakeFailure)?;
      single_arr = [acme];
      &single_arr
  } else {
      config.cert_chain
  };
  if certs.is_empty() {
      return Err(TlsError::HandshakeFailure);
  }
  ```

---

## Verified Clean Areas
- **TLS 1.3 Key Schedule Labels & Transcript Order**: `derived`, `c hs traffic`, `s hs traffic`, `c ap traffic`, `s ap traffic`, `res master`, `resumption`, `finished`, `key`, `iv` all match RFC 8446 §7.1 and BoringSSL `ssl/tls13_enc.cc`.
- **ServerHello / EncryptedExtensions / CertificateVerify / NewSessionTicket Wire Encodings**: All lengths, headers, extension orderings, and `ecdsa_raw64_to_der` bounds (`<= 72` bytes) are exact and panic-free.
- **ClientFinished MAC Verification**: Uses constant-time `ct_eq` and returns `TlsError::DecryptError` (alert 51) on mismatch, matching BoringSSL `ssl/tls13_both.cc:425-434`.
- **`acme-tls/1` Isolation**: Properly excludes `SelectedAlpn::AcmeTls1` from `NewSessionTicket` issuance (`handshake.rs:793`) and PSK resumption (`handshake.rs:381`).
