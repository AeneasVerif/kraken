# BSSL-DIFF-W2-B: Wave-2 Re-Audit of `tls-slim` & `bao-server` (Record Layer, AEAD, Dual-Key Tickets, HKDF, `KeyUpdate` & Zeroization)

- **Auditor**: BSSL-DIFF-W2-B (Wave-2 Re-Auditor vs. Google BoringSSL)
- **Mode**: Strictly READ-ONLY on all source code.
- **Target Files Audited**:
  - `crates/tls-slim/src/lib.rs` (lines 1–853)
  - `crates/tls-slim/src/handshake.rs` (lines 1–1932)
  - `crates/tls-slim/src/sha256.rs` (lines 1–284)
  - `crates/bao-server/src/lib.rs` (ticket rotation, `KeyUpdate`, fatal alerts, zeroization, handshake/established paths)
  - `crates/bao-server/src/conn.rs` (lines 1–402)
  - `crates/bao-server/src/config.rs` (lines 1–269)
- **Trusted Behavioral Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`):
  - `ssl/tls_record.cc`
  - `ssl/tls13_enc.cc`
  - `ssl/ssl_aead_ctx.cc`
  - `ssl/ssl_session.cc`
  - `ssl/tls13_both.cc`
  - `ssl/tls13_server.cc`
  - `ssl/s3_both.cc`
  - `ssl/extensions.cc`
  - `crypto/mem.cc`

---

## 1. Convergence Verdict & Executive Summary

**Verdict: NOT CONVERGED** — **0 CRITICAL / 0 HIGH / 5 MEDIUM / 2 LOW / 2 INFO** remaining `REMOVE` findings.

Wave-1 (`FIX-TLS-BSSL`) successfully closed **100% of Wave-1 CRITICAL and HIGH findings** across `BSSL-DIFF-3`, `BSSL-DIFF-4`, and `XAUD-03`:
- AEAD-first verification (`rec_len < 16` → `BadRecordMac`, `rec_len == 16` authenticates tag before empty-plaintext check, wrong outer record type authenticates tag before `DecodeError`) matches `ssl/tls_record.cc:182-229` and `ssl/ssl_aead_ctx.cc:238-245`.
- Plaintext `CT_ALERT` bypass in `AwaitClientFinished` is removed; only exact `{0x01}` middlebox CCS with `0x0303` bypasses AEAD.
- Fragmented `ClientFinished`, `process_client_finished_wire` (up to 16 KiB padded), and `client_hs_seq` tracking are implemented cleanly.
- `EstablishedConn` dual-flag poison latch (`FLAG_FATAL_READ` / `FLAG_FATAL_WRITE`), one-shot `encrypt_fatal_alert` on both `HandshakeSlot` and `EstablishedConn`, and key zeroization on fatal error / `CryptoFault` / `SequenceOverflow` are solid.
- Dual-key rotating session ticket v2 format (`key_id` in wire & AAD, per-ticket `HMAC-SHA256(master_key, salt_nonce)[..16]` subkey eliminating global GCM nonce-reuse exposure, cipher/ALPN/`issued_lifetime` binding, strict `>=` expiry check, `MAX_TICKETS_PER_KEY = 2^20`, PFS-only `psk_dhe_ke` gating) is cryptographically sound.
- Proactive `needs_server_key_update()` ($2^{23} - 1024$) and hard $2^{23}$ AES-GCM record limit on both TX and RX, consecutive `MAX_PEER_KEY_UPDATES = 32` reset on non-empty `AppData`, and `cert_hash` pinning across async BIO yield are verified.
- Curve25519 low-order point rejection (all 7 masked u-coordinates mathematically verified) and constant-time P-256 `(r, s)` scalar range validation (`1 <= x < n`) are exact.

However, the line-by-line Wave-2 re-audit uncovered **5 surgical MEDIUM bugs** (mostly in new Wave-1 code paths, including a 4 KiB RV32IMAC stack-spike regression, a 0-byte skipped 0-RTT spin loop, a `CryptoFault` nonce-reuse edge case on `NewSessionTicket`, HRR PSK re-open/substitution, and a 4-byte malformed `KeyUpdate` stall) plus **2 LOW** hygiene items.

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 0 | — |
| **MEDIUM** | 5 | `W2B-01`, `W2B-02`, `W2B-03`, `W2B-04`, `W2B-05` |
| **LOW** | 2 | `W2B-06`, `W2B-07` |
| **INFO** | 2 | `W2B-I01`, `W2B-I02` |

---

## 2. Wave-1 Closure Verification Matrix

| Wave-1 Item | Verification Status | Notes |
|---|---|---|
| Dual-key rotating ticket format (`key_id`, `prev_ticket_key`, per-ticket subkey, ALPN/cipher/`issued_lifetime` binding, `MAX_TICKETS_PER_KEY`) | **CLOSED (minor follow-ups)** | Core crypto & format verified exact; see `W2B-04` (HRR CH2 re-open) & `W2B-06` (rotation sentinel / stale `prev` retention). |
| `FLAG_FATAL_READ`/`FLAG_FATAL_WRITE` poison latch + traffic-key zeroize + `encrypt_fatal_alert` on `HandshakeSlot` & `EstablishedConn` | **CLOSED (1 edge case)** | Verified across read/write fatal errors, peer alerts, and `CryptoFault`; see `W2B-03` for `NewSessionTicket` `CryptoFault` edge case. |
| AEAD-first short-record (`< 16`, `== 16`) & outer-type checks | **CLOSED** | Exact match to BoringSSL `tls_record.cc:182-229` and `ssl_aead_ctx.cc:238-245`. |
| `needs_server_key_update()` ($2^{23}$ AES-GCM limit) & `bao-server` `maybe_proactive_key_update` | **CLOSED** | Enforced on all 3 `bao-server` TX paths (`flush_established_stream`, `begin_borrowed_prebaked_response`, `begin_dynamic_response`); wire order preserved even when TX ring partially fills. |
| Consecutive `KeyUpdate` cap (`32`) reset on non-empty `AppData` + fragmentation | **CLOSED (1 edge case)** | Cap & reset match `tls13_both.cc:747-750` & `ssl_lib.cc:905`; see `W2B-05` for 4-byte `body_len == 0` `KeyUpdate`. |
| `cert_hash` pinning across async BIO yield | **CLOSED** | `cert_hash` computed before BIO yield and verified in CT before emitting `Certificate`; `acme-tls/1` never falls back to primary cert chain. |
| Exhaustive secret & `RecordScratch` / `EstablishedState` zeroization | **MOSTLY CLOSED** | `RecordScratch`, `Sha256`, `hmac_sha256`, `hkdf_expand_label`, `HandshakeSlot`, `EstablishedConn`, `TxStream`, `EstablishedState::rx_http` all scrubbed; see `W2B-03` (`nst_msg` on `?`) and `W2B-07` (`config.rs`/`lib.rs` hygiene). |
| RV32IMAC bare-metal stack discipline (`DIFF-5-13`) | **REGRESSED** | `HandshakeEntry::reset` fixed, but `process_client_finished_buffered` introduced a new 4 KiB stack array (`W2B-01`). |

---

## 3. Remaining `REMOVE` Findings

### `W2B-01` [MEDIUM — REMOVE]: 4,096-Byte Stack Frame Spike Regression in `HandshakeSlot::process_client_finished_buffered` on RV32IMAC

- **Location**: `crates/tls-slim/src/handshake.rs:1281-1305` (specifically line `1290`)
- **BoringSSL / Platform Reference**: N/A (Baochip-1x RV32IMAC bare-metal stack-depth invariant; regression of `BSSL-DIFF-5` `DIFF-5-13`)
- **Details**:
  Wave-1 fixed `DIFF-5-13` (a ~4.7 KiB stack temporary in `HandshakeEntry::reset()`), but the Wave-1 `process_client_finished_buffered` refactor introduced a **new 4,096-byte stack allocation** on every single TLS 1.3 handshake:
  ```rust
  let mut body_copy = [0u8; MAX_HANDSHAKE_BUF]; // 4,096 bytes on RV32IMAC stack!
  body_copy[..rec_len].copy_from_slice(&self.buf[..rec_len]);
  ```
  This executes at maximum call depth (`poll_step_inner -> step_https_slot -> drive_handshake -> HandshakeSlot::poll -> process_client_finished_buffered -> decrypt_and_handle_hs_record -> build_new_session_ticket`), spiking stack usage by >4 KiB on Baochip-1x's bare-metal 8–16 KiB stack and performing an unnecessary 4 KiB copy + 4 KiB volatile zeroize on every handshake, even though `decrypt_and_handle_hs_record` immediately copies `body[..ct_len]` into `scratch.buf[..ct_len]` anyway.
- **Concrete Failure Scenario**:
  Stack overflow into adjacent SRAM on Baochip-1x bare-metal RV32IMAC firmware during TLS 1.3 `ClientFinished` processing + `NewSessionTicket` minting.
- **Minimal Exact Fix**:
  Split `decrypt_and_handle_hs_record` into a helper `decrypt_hs_record_in_scratch(&mut self, hdr: &[u8; 5], rec_len: usize, tag: &[u8; 16], ...)` that assumes ciphertext is already copied into `scratch.buf[..rec_len - 16]` when `rec_len >= 16`. In `process_client_finished_buffered`, copy `self.buf[..ct_len]` directly into `scratch.buf[..ct_len]` and `self.buf[ct_len..rec_len]` into a 16-byte `tag`, zeroize `self.buf[..rec_len]`, and call `decrypt_hs_record_in_scratch`. Eliminates the 4,096-byte stack array completely.

---

### `W2B-02` [MEDIUM — REMOVE]: 0-Byte Rejected 0-RTT `CT_APPLICATION_DATA` Record in `AwaitSecondClientHello` Fails to Reset `rec_hdr_len`, Causing a 3,277-Iteration Spin Loop

- **Location**: `crates/tls-slim/src/handshake.rs:430-449` (specifically line `447`)
- **BoringSSL Reference**: `ssl/tls_record.cc:168-172` (`skip_early_data` consumes the 5-byte 0-length record once, accounts 5 bytes, and resets framing to read the next record)
- **Details**:
  When skipping rejected 0-RTT early data before `ClientHello2` (`HsState::AwaitSecondClientHello`), a 0-length `CT_APPLICATION_DATA` record (`[23, 0x03, 0x03, 0x00, 0x00]`) sets `self.rec_rem = 0` and executes `continue` **without resetting `self.rec_hdr_len = 0`**:
  ```rust
  self.early_data_skipped = total_skip as u16;
  self.rec_rem = rlen; // BUG when rlen == 0: rec_hdr_len remains 5!
  continue;
  ```
- **Concrete Exploit / Failure Scenario**:
  An attacker (or a conformant client/test sending an empty 0-RTT record after HRR) sends `[23, 0x03, 0x03, 0x00, 0x00]` followed by any byte (e.g., `ClientHello2`). On the next `while` iteration, `self.rec_rem == 0` is true, `need = 5 - self.rec_hdr_len = 0`, `take = 0`, `off` does not advance, and `self.rec_hdr` still holds the same 0-byte header. The loop spins **3,277 iterations** incrementing `early_data_skipped` by 5 per iteration until `total_skip > 16384`, wasting CPU on Baochip-1x and falsely aborting the handshake with `TlsError::UnexpectedMessage`.
- **Minimal Exact Fix**:
  At `crates/tls-slim/src/handshake.rs:447`:
  ```rust
  if rlen == 0 {
      self.rec_hdr_len = 0;
  } else {
      self.rec_rem = rlen;
  }
  ```

---

### `W2B-03` [MEDIUM — REMOVE]: Potential AES-128-GCM Nonce Reuse (`server_app_secret`, `seq = 0`) & Unscrubbed `nst_msg` on `NewSessionTicket` Encryption `CryptoFault`

- **Location**: `crates/tls-slim/src/handshake.rs:351-375, 1480-1495`
- **BoringSSL Reference**: `ssl/ssl_buffer.cc:236-240`, `ssl/s3_pkt.cc:348` (write AEAD failure sets `write_shutdown = ssl_shutdown_error`, forbidding any further record encryption under the same traffic key)
- **Details**:
  At `handshake.rs:1493-1494`:
  ```rust
  build_res?;
  written = conn.encrypt_inner(CT_HANDSHAKE, &nst_msg, tx_out, sym, false)?;
  zeroize(&mut nst_msg);
  ```
  Two bugs occur if `conn.encrypt_inner` returns `Err(TlsError::CryptoFault)` (e.g., hardware AES-GCM fault after starting encryption with `(server_app_key, server_app_iv, seq = 0)`):
  1. The `?` early return bypasses `zeroize(&mut nst_msg)` on line 1494.
  2. `HandshakeSlot::poll` calls `self.poison_on_error(TlsError::CryptoFault, ...)`. Because `CryptoFault.alert_to_send()` is `Some(80)` (`internal_error`) and `HS_FLAG_SERVER_APP_TX_ACTIVE` is still set, `poison_on_error` retains `self.server_app_secret` and sets `HS_FLAG_CAN_SEND_ALERT`. `bao-server::abort_handshake_error` then calls `slot.encrypt_fatal_alert(80, ...)`, which re-derives `(s_key, s_iv)` from `self.server_app_secret` and encrypts `[2, 80]` at **`seq = 0`** — reusing the exact `(key, nonce)` pair on which AES-GCM just faulted.
- **Concrete Exploit / Failure Scenario**:
  Under a hardware SCE AES-GCM fault during `NewSessionTicket` sealing, the server encrypts an `internal_error` alert with the identical `(server_app_key, server_app_iv ^ 0)` nonce, violating AES-GCM nonce uniqueness (potentially leaking `NewSessionTicket` plaintext XOR and GHASH key `H`) and leaving `nst_msg` unscrubbed on the stack.
- **Minimal Exact Fix**:
  Add `const HS_FLAG_TX_POISONED: u16 = 0x0200;` (checked in `poison_on_error`: when set, never set `HS_FLAG_CAN_SEND_ALERT` and always call `self.clear_secrets()`). In `handshake.rs:1492-1495`:
  ```rust
  build_res?;
  let enc_res = conn.encrypt_inner(CT_HANDSHAKE, &nst_msg, tx_out, sym, false);
  zeroize(&mut nst_msg);
  match enc_res {
      Ok(n) => written = n,
      Err(e) => {
          if !matches!(e, TlsError::BufferTooSmall | TlsError::CryptoBusy) {
              self.flags |= HS_FLAG_TX_POISONED;
          }
          return Err(e);
      }
  }
  ```

---

### `W2B-04` [MEDIUM — REMOVE]: HRR `ClientHello2` Re-Opens PSK Ticket & Overwrites `self.early_secret` Instead of Binding to CH1-Selected Identity

- **Location**: `crates/tls-slim/src/handshake.rs:807-867`
- **BoringSSL Reference**: `ssl/tls13_server.cc:978-984`, `ssl/extensions.cc:2166-2223` (`ssl_verify_psk_binder` compares `offered_psk->identity == identity` from CH1 and verifies the CH2 binder against the CH1-selected PSK without re-decrypting the ticket)
- **Details**:
  When `is_hrr == true` and `(self.flags & HS_FLAG_PSK_RESUMED) != 0`, `process_client_hello` calls `try_open_ticket()` a second time on CH2's `offer.identity`, derives a fresh `early`, verifies CH2's binder against the fresh `early`, and overwrites `self.early_secret = early`.
- **Concrete Exploit / Failure Scenario**:
  1. **Cross-HRR PSK identity substitution**: A client offers valid Ticket A in CH1 (with valid CH1 binder) and swaps in a different valid Ticket B in CH2 (with valid CH2 binder for Ticket B). `tls-slim` accepts Ticket B and switches `self.early_secret` to Ticket B's PSK, diverging from BoringSSL (`ssl/extensions.cc:2190-2196` → `SSL_AD_ILLEGAL_PARAMETER`) and RFC 8446 §4.1.2.
  2. **Spurious HRR failure on 1-second expiry boundary / key rotation**: If Ticket A was valid during CH1, and during the HRR round-trip `now_unix_secs` ticks past `max_age` (or `prev_ticket_key` is rotated out), `try_open_ticket` fails in CH2 and `tls-slim` aborts the handshake with `IllegalParameter` (47), whereas BoringSSL completes resumption with the CH1-accepted PSK.
- **Minimal Exact Fix**:
  On CH1 PSK selection (`handshake.rs:850-855`), store `self.cert_hash = sym.sha256(offer.identity);` (`cert_hash` is unused for PSK resumptions — 0 bytes extra RAM). On CH2 (`is_hrr && (self.flags & HS_FLAG_PSK_RESUMED) != 0`), skip `try_open_ticket`:
  1. If `parsed.psk_offer_count == 0`, return `Err(TlsError::MissingExtension)`.
  2. Require `parsed.psk_dhe_ke` and `let Some(offer) = parsed.psk_offer_0` with `ct_eq(&sym.sha256(offer.identity), &self.cert_hash)`, else return `Err(TlsError::IllegalParameter)`.
  3. Verify `offer.binder` against `self.early_secret` over `SHA256(message_hash || HRR || CH2[..psk_binders_offset])`, returning `Err(TlsError::DecryptError)` on mismatch.

---

### `W2B-05` [MEDIUM — REMOVE]: 4-Byte Malformed `KeyUpdate` (`body_len == 0`) Stalls as `DecryptEvent::Ignored` Instead of Failing Immediately with `DecodeError`

- **Location**: `crates/tls-slim/src/lib.rs:585-594`
- **BoringSSL Reference**: `ssl/s3_both.cc:391-405` (`parse_message` completes a 0-length handshake message as soon as 4 header bytes arrive) and `ssl/tls13_both.cc:719-725` (`!CBS_get_u8(&body, &key_update_request)` immediately sends `SSL_AD_DECODE_ERROR` (50))
- **Details**:
  In `EstablishedConn::handle_post_hs_handshake`:
  ```rust
  self.ku_buf[cur..cur + pt_len].copy_from_slice(pt);
  self.ku_len = (cur + pt_len) as u8;
  if self.ku_len < 5 {
      return Ok(DecryptEvent::Ignored { consumed: total });
  }
  self.ku_len = 0;
  if self.ku_buf[1] != 0 || self.ku_buf[2] != 0 || self.ku_buf[3] != 1 {
      return Err(TlsError::DecodeError);
  }
  ```
  Unlike `ClientFinished` (`handshake.rs:1426-1440`), `handle_post_hs_handshake` does not inspect the 3-byte handshake length field once `self.ku_len == 4`.
- **Concrete Failure Scenario**:
  A peer sends an encrypted `CT_HANDSHAKE` record containing the 4-byte malformed `KeyUpdate` `[0x18, 0x00, 0x00, 0x00]` (declared body length = `0`). `tls-slim` returns `Ok(DecryptEvent::Ignored)` instead of `Err(TlsError::DecodeError)`. The connection hangs waiting for a 5th byte that will never arrive, or if the peer next sends `AppData`, `tls-slim` sends `UnexpectedMessage` (10) instead of `DecodeError` (50).
- **Minimal Exact Fix**:
  Immediately after `self.ku_len = (cur + pt_len) as u8;` (`lib.rs:586`), validate the 3-byte length field as soon as 4 bytes are available:
  ```rust
  if self.ku_len >= 4 && (self.ku_buf[1] != 0 || self.ku_buf[2] != 0 || self.ku_buf[3] != 1) {
      self.ku_len = 0;
      return Err(TlsError::DecodeError);
  }
  if self.ku_len < 5 {
      return Ok(DecryptEvent::Ignored { consumed: total });
  }
  ```

---

### `W2B-06` [LOW — REMOVE]: Ticket Key Rotation Timestamp Sentinel (`0`), Stale `prev_ticket_key` Retention After Long Idle, & Key-ID Collision Guard

- **Location**: `crates/bao-server/src/lib.rs:254-285, 632-645`
- **BoringSSL Reference**: `ssl/ssl_session.cc:292-321` (explicit rotation timestamps; immediately drops `ticket_key_prev` if `>= 2 * interval` has elapsed; 16-byte `key_name`)
- **Details**:
  1. `self.ticket_key_rotated_ms == 0` is used as an "uninitialized" sentinel (`lib.rs:271, 284, 633`). If `clock.now_ms() == 0` at boot or right after manual `rotate_ticket_key`/`set_ticket_key`, the `if` branch at line 633 bypasses the `ticket_key_issued_count >= MAX_TICKETS_PER_KEY` rotation check on that tick, and if the first poll happens at `now_ms >= 3_600_000`, the first rotation is delayed to 2 hours.
  2. If the server is idle for `>= 2 * DEFAULT_TICKET_KEY_ROTATION_SECS` (or the clock jumps forward), `poll_step_inner` rotates once and moves the already-expired key into `prev_ticket_key`, retaining it in RAM for an extra hour past its forward-secrecy window (whereas BoringSSL `ssl_session.cc:317-320` immediately resets `ticket_key_prev`).
  3. `rotate_ticket_key` picks a random 4-byte `id` without guarding against `next.id == cur.id` (which would cause `cur` to shadow `prev` in `try_open_ticket`).
- **Minimal Exact Fix**:
  1. Change `ticket_key_rotated_ms` to `Option<u64>` (initialized to `Some(now_ms)` in `new()`, `None` in manual `rotate_ticket_key`/`set_ticket_key`).
  2. Always check `self.ticket_key_issued_count >= MAX_TICKETS_PER_KEY` independently of `ticket_key_rotated_ms`.
  3. After rotation in `poll_step_inner`, if `elapsed_ms >= DEFAULT_TICKET_KEY_ROTATION_SECS.saturating_mul(2_000)`, immediately drop `self.prev_ticket_key = None;`.
  4. In `rotate_ticket_key`, if `self.ticket_key.as_ref().is_some_and(|k| k.id == id)`, flip `id[0] ^= 0x01;`.

---

### `W2B-07` [LOW — REMOVE]: Secret & Plaintext Zeroization Hygiene Gaps in `bao-server`

- **Locations**:
  1. `crates/bao-server/src/config.rs:236-238` (`BaoServerConfig::drop`)
  2. `crates/bao-server/src/lib.rs:174-178, 276-285` (`BaoWebServer::new`, `BaoWebServer::set_ticket_key`)
  3. `crates/bao-server/src/lib.rs:2487-2564` (`BaoWebServer::begin_dynamic_response`)
  4. `crates/bao-server/src/lib.rs:1952-1982` (`BaoWebServer::maybe_send_close_notify`)
- **BoringSSL Reference**: `crypto/mem.cc:361` (`OPENSSL_cleanse` in-place volatile zeroization)
- **Details**:
  1. `BaoServerConfig::drop` (`config.rs:236-238`) runs `let mut seed_bytes = self.random_seed.to_ne_bytes(); tls_slim::sha256::zeroize(&mut seed_bytes); self.random_seed = 0;` — this scrubs a temporary stack copy while leaving `self.random_seed = 0` as an optimizable dead store.
  2. `config.ticket_key.take()` (`lib.rs:174`) and `key.take()` (`lib.rs:278`) copy `[u8; 16]` out of `Option<[u8; 16]>` and overwrite only the `Option` discriminant with `None`, leaving the 16 raw key bytes unscrubbed inside `self.config.ticket_key` (and `BaoServerConfig::drop` subsequently sees `None` and skips scrubbing).
  3. `self.http_scratch[..len]` retains plaintext dynamic HTTP response bytes between requests (only scrubbed in `BaoWebServer::drop`).
  4. In `maybe_send_close_notify` (`lib.rs:1952-1982`), once `state.closing = true` and `finish_and_close` is called, `drive_established` returns early at line 1363 without ever using `state.conn` again, yet `EstablishedConn`'s traffic keys remain in RAM until TCP exits `FIN_WAIT` (`closing_timeout_ms`).
- **Minimal Exact Fix**:
  1. Expose `pub fn zeroize_u64(v: &mut u64) { v.zeroize(); }` in `tls_slim::sha256` and call it on `&mut self.random_seed` in `BaoServerConfig::drop`.
  2. Zeroize `if let Some(ref mut k) = config.ticket_key { let tk = TicketKey::from_raw_key(*k); zeroize(k); config.ticket_key = None; Some(tk) }` (same in `set_ticket_key`).
  3. Scrub `tls_slim::sha256::zeroize(&mut self.http_scratch[..len]);` before returning in both fast and slow paths of `begin_dynamic_response`.
  4. Once `encrypt_close_notify` is sent and `finish_and_close` / `sock.close()` runs in `maybe_send_close_notify`, replace `self.https_slots[idx] = HttpsSlotState::Empty` (immediately invoking `EstablishedState::drop` → `EstablishedConn::drop` → `poison_all()`).

---

## 4. Informational Observations (`INFO`)

- **`W2B-I01` (`crates/bao-server/src/config.rs:100-101, 146, 226`)**: `BaoServerConfig::allow_psk_ke` is now a dead/ignored configuration field since `tls-slim` enforces PFS-only (`psk_dhe_ke` only). It safely defaults to `false`, but should be removed to prevent operator confusion.
- **`W2B-I02` (`crates/tls-slim/src/lib.rs:454, 841`, `crates/tls-slim/src/handshake.rs:1339`)**: Local 12-byte `nonce = make_nonce(...)` buffers are not zeroized on the stack after AEAD calls (low risk since `iv` without `key` does not break AES-GCM, though trivial to scrub for uniformity with `s_iv`/`c_iv`).

---

## 5. Justified Differences Confirmed Retained (No Action Needed)

1. **`KeyUpdate` invalid `request_update > 1` → `IllegalParameter` (47)** (`crates/tls-slim/src/lib.rs:596-598`): RFC 8446 §4.6.3 mandates `illegal_parameter` (47); BoringSSL `ssl/tls13_both.cc:724` sends `SSL_AD_DECODE_ERROR` (50). Retained per RFC 8446 §4.6.3.
2. **All-zero / empty `TLSInnerPlaintext` → `UnexpectedMessage` (10)** (`crates/tls-slim/src/lib.rs:800-808`): RFC 8446 §5.4 mandates `unexpected_message` (10); BoringSSL `ssl/tls_record.cc:223` sends `SSL_AD_DECRYPT_ERROR` (51). Retained per RFC 8446 §5.4 (verified compatible with all 155/155 BoGo tests).
3. **`bao-server` 4 KiB record reassembly cap (`MAX_TLS_RECORD_REASM = 4096`)**: Justified by Baochip-1x's 1.2 MiB hard SRAM budget; `tls-slim` itself supports full 16,385 B `TLSInnerPlaintext` via `EstablishedConn::decrypt_record` and `HandshakeSlot::process_client_finished_wire`.
4. **Baochip-1x Silicon Errata (`BLEP-001`..`007`, `RRC_CR`, `WFI`, RV32IMAC alignment/atomics)**: `#![forbid(unsafe_code)]`, zero MMIO/atomics/inline asm/unaligned casts across all audited files. Only the RV32IMAC stack-depth regression `W2B-01` needs fixing.
