# BSSL-DIFF-W3: Wave-3 Final Convergence Audit of `tls-slim` + `bao-server` vs. Google BoringSSL

- **Auditor**: BSSL-DIFF-W3 (Wave-3 Final Convergence Auditor — Strictly Read-Only)
- **Date**: 2026-12-26
- **Trusted Behavioral Reference**: Google BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/ssl/{tls13_server.cc,tls13_both.cc,tls13_enc.cc,tls_record.cc,extensions.cc,handshake_server.cc,ssl_aead_ctx.cc,ssl_session.cc,s3_both.cc,s3_pkt.cc,ssl_buffer.cc}`, `crypto/mem.cc`)
- **Audited Files**:
  - `crates/tls-slim/src/lib.rs` (860 lines)
  - `crates/tls-slim/src/handshake.rs` (1,991 lines)
  - `crates/tls-slim/src/parse.rs` (463 lines)
  - `crates/tls-slim/src/sha256.rs` (290 lines)
  - `crates/bao-server/src/lib.rs` (3,640 lines)
  - `crates/bao-server/src/conn.rs` (402 lines)
  - `crates/bao-server/src/config.rs` (269 lines)
- **Test Verification**:
  - Independently re-ran `tls-slim` (`17/17 PASS`) and `bao-server --lib` (`5/5 PASS`, including `w2b_ticket_rotation_and_zeroization_regressions`), alongside `FIX-BSSL-W2`'s verified **155/155 BoGo + 9/9 supplemental + 1,597/1,597 Wycheproof = 100.0% PASS**.

---

## 1. Final Convergence Verdict

> **VERDICT: CONVERGED — 0 CRITICAL / 0 HIGH / 0 significant MEDIUM**

`tls-slim` + `bao-server` has reached full **CONVERGED** status against Google BoringSSL for Baochip-1x (`bao-httpd`).

| Severity | Count | Findings |
|---|---:|---|
| **CRITICAL** | **0** | — |
| **HIGH** | **0** | — |
| **MEDIUM** | **0** | — |
| **LOW** | **0** | — |
| **INFO (Non-Blocking)** | **4** | `W2A-06` (carried over), `W3-I01`, `W3-I02`, `W3-I03` |

Every single Wave-2 finding across both `BSSL-DIFF-W2-A` (`W2A-01..06`) and `BSSL-DIFF-W2-B` (`W2B-01..07`, plus `W2B-I02`) has been **verified closed** with zero regressions introduced, `#![forbid(unsafe_code)]` enforced across both crates, zero heap allocations in `tls-slim`, fallible `try_reserve_exact` OOM safety across all runtime per-connection `Vec`s in `bao-server`, complete secret/scratch zeroization, and clean RV32IMAC stack discipline.

---

## 2. Wave-2 Closure Verification Matrix (`W2A-01..06`, `W2B-01..07`)

| Finding ID | Severity | Verified Status | Exact Implementation Location | BoringSSL Reference & Line-by-Line Verification |
|---|---|---|---|---|
| **`W2A-01` / `W2B-04`** | MEDIUM | **VERIFIED CLOSED** | `crates/tls-slim/src/handshake.rs:824-908` | **BoringSSL `ssl/tls13_server.cc:545, 978-984`, `ssl/extensions.cc:2166-2223`**: On `CH1`, selecting a PSK pins `SHA-256(offer.identity)` in `self.cert_hash` (unused during PSK resumption, 0 extra RAM) and writes `early` directly to `self.early_secret`. On `CH2` (`is_hrr && HS_FLAG_PSK_RESUMED != 0`), `try_open_ticket()` is **never re-called**: missing PSK returns `MissingExtension`, missing `psk_dhe_ke` or `ct_eq(&sym.sha256(offer.identity), &self.cert_hash) == false` returns `IllegalParameter`, and `offer.binder` is verified directly against `self.early_secret` over `SHA256(message_hash \|\| HRR \|\| CH2[..psk_binders_offset])` (`DecryptError` on mismatch). `self.cert_hash` is zeroized immediately after match (and in `clear_secrets()`/`clear_secrets_keep_alert_tx()`). Eliminates cross-ticket HRR substitution and RTT expiry/rotation aborts. |
| **`W2A-02` / `W2B-02`** | MEDIUM | **VERIFIED CLOSED** | `crates/tls-slim/src/handshake.rs:431-456` | **BoringSSL `ssl/tls_record.cc:168-172`**: When skipping rejected 0-RTT `CT_APPLICATION_DATA` records in `AwaitSecondClientHello`, `if rlen == 0 { self.rec_hdr_len = 0; } else { self.rec_rem = rlen; }` immediately resets header framing for 0-length records (`[0x17, 0x03, 0x03, 0x00, 0x00]`), accounting 5 bytes once against `MAX_EARLY_DATA_SKIPPED` (16,384 B) and cleanly advancing to the next record even across 1-byte TCP splits. |
| **`W2A-03` / `W2B-01`** | MEDIUM | **VERIFIED CLOSED** | `crates/tls-slim/src/handshake.rs:688-705, 1324-1397` | **RV32IMAC Stack Budget (`DIFF-5-13`)**: `process_client_finished_buffered` no longer allocates `[0u8; 4096]` on the stack. Both `process_client_finished_buffered` and `process_client_finished_wire` copy ciphertext directly into `scratch.buf[..ct_len]` plus a 16-byte stack `tag`, immediately `zeroize(&mut self.buf[..rec_len])`, and delegate to `decrypt_and_handle_hs_record_in_scratch`. `scratch.buf[..ct_len]` is scrubbed on every exit path (lines `1374`, `1392`, `1564`). |
| **`W2B-03`** | MEDIUM | **VERIFIED CLOSED** | `crates/tls-slim/src/handshake.rs:111, 369-375, 1533-1551` | **BoringSSL `ssl/ssl_buffer.cc:236-240`, `ssl/s3_pkt.cc:348`**: Added `HS_FLAG_TX_POISONED = 0x0200`. In `NewSessionTicket` emission, `nst_msg` is unconditionally zeroized on both `build_res` error (line `1534`) and `conn.encrypt_inner` Ok/Err (line `1542`). Any non-transient `encrypt_inner` error (`CryptoFault`, `SequenceOverflow`, etc.) latches `HS_FLAG_TX_POISONED`; `poison_on_error` checks `(self.flags & HS_FLAG_TX_POISONED) == 0` before setting `HS_FLAG_CAN_SEND_ALERT`, forcing `self.clear_secrets()` and preventing any `(server_app_secret, seq = 0)` AES-GCM nonce reuse. |
| **`W2B-05`** | MEDIUM | **VERIFIED CLOSED** | `crates/tls-slim/src/lib.rs:587-598` | **BoringSSL `ssl/s3_both.cc:391-405`, `ssl/tls13_both.cc:719-725`**: Immediately after updating `self.ku_len`, `if self.ku_len >= 4 && (self.ku_buf[1] != 0 \|\| self.ku_buf[2] != 0 \|\| self.ku_buf[3] != 1)` resets `self.ku_len = 0` and returns `Err(TlsError::DecodeError)` (50). Both single-record and fragmented 4-byte `body_len == 0` `KeyUpdate` messages fail immediately instead of stalling as `Ignored`. |
| **`W2A-04`** | LOW | **VERIFIED CLOSED** | `crates/tls-slim/src/handshake.rs:514-517` | **BoringSSL `ssl/tls_record.cc:155` -> `ssl/s3_both.cc:517-520`**: Malformed 1-byte plaintext CCS (`self.cf_buf[0] != 0x01`) in `AwaitSecondClientHello` now returns `Err(TlsError::UnexpectedMessage)` (10), matching `rlen != 1` and BoringSSL. |
| **`W2A-05`** | LOW | **VERIFIED CLOSED** | `crates/tls-slim/src/sha256.rs:286-290`, `crates/bao-server/src/config.rs:100-102, 232-240` | `zeroize_u64` scrubs `self.random_seed` in-place via `zeroize::Zeroize` in `BaoServerConfig::drop`; `allow_psk_ke` is explicitly documented as deprecated/ignored (strict PFS-only `psk_dhe_ke`). |
| **`W2B-06`** | LOW | **VERIFIED CLOSED** | `crates/bao-server/src/lib.rs:107, 184, 271-298, 646-664` | **BoringSSL `ssl/ssl_session.cc:292-321`**: `ticket_key_rotated_ms` changed to `Option<u64>` (eliminating the `0` sentinel bug at `now_ms == 0`); `MAX_TICKETS_PER_KEY` is always evaluated regardless of timestamp initialization; `elapsed_ms >= 2 * interval_ms` immediately drops `self.prev_ticket_key = None`; `rotate_ticket_key` flips `id[0] ^= 0x01` if `next.id == cur.id` so `cur` never shadows `prev`. Covered by unit test `w2b_ticket_rotation_and_zeroization_regressions`. |
| **`W2B-07`** | LOW | **VERIFIED CLOSED** | `crates/bao-server/src/config.rs:237-238`, `crates/bao-server/src/lib.rs:175-183, 286-298, 1958-1961, 1999-2001, 2509-2521, 2691-2698` | **BoringSSL `crypto/mem.cc:361`**: (1) `BaoServerConfig::drop` uses `zeroize_u64(&mut self.random_seed)`. (2) `BaoWebServer::new` and `set_ticket_key` zeroize the raw `[u8; 16]` payload in place before setting `None`. (3) `begin_dynamic_response` wraps `begin_dynamic_response_inner` and unconditionally scrubs `self.http_scratch[..scrub_len]`. (4) `maybe_send_close_notify` calls `drop_established_slot(idx)` immediately after queueing `close_notify` + TCP FIN (or on `!sock.can_send()`), triggering `EstablishedConn::drop` -> `poison_all()` without waiting for `FIN_WAIT`. Verified against `bao-sim-host/src/net_pool.rs:489-527, 672-696` that `pool_slot.phase` is `Active`/`Closing` (never `Handshaking`), so `step_https_slot` cannot spuriously re-allocate a `HandshakeSlot` on a closing socket. |
| **`W2B-I02`** | INFO | **VERIFIED CLOSED** | `crates/tls-slim/src/lib.rs:462, 849`, `crates/tls-slim/src/handshake.rs:1389` | All local 12-byte `nonce` buffers are now explicitly zeroized immediately after AEAD operations. |

---

## 3. Deep-Dive Wave-3 Regression & Residual Hunt Summary

A fresh line-by-line review was performed across all 7 audited files (`~7,715` lines total) plus `crates/bao-sim-host/src/net_pool.rs` socket lifecycle transitions to verify that no `CRITICAL`, `HIGH`, or significant `MEDIUM` issue remains:

1. **ClientHello Parsing & Phase Order (`crates/tls-slim/src/parse.rs`)**:
   - Exact phase ordering matches BoringSSL (`handshake_server.cc`, `extensions.cc:2107-2164`): upfront framing & bounded O(N log N) `[u16; 64]` duplicate-extension check -> SNI strict single-entry check -> `supported_versions` TLS 1.3 lock -> `legacy_compression_methods == [0x00]` -> remaining extensions (`supported_groups`, `key_share`, `signature_algorithms`, `alpn`, `psk_key_exchange_modes`, empty `early_data`, QUIC `0x0039` rejection, last-extension lockstep `pre_shared_key`).
   - Verified `psk_binders_offset = ext_data_offset_in_msg + er.pos` points to the exact 2-byte `binders` length prefix inside `ch_msg`, matching RFC 8446 §4.2.11.2 and BoringSSL `extensions.cc:2183`.
2. **Handshake State Machine, HRR, 0-RTT Skipping, & Fragmentation (`crates/tls-slim/src/handshake.rs`)**:
   - Verified 1-byte TCP splits across record headers (including exact 5-byte header splits where `off == input.len()` and `take == 0`), fragmented `ClientHello`s, trailing bytes after `ClientHello` (`UnexpectedMessage`), middlebox CCS limits, 0-length skipped 0-RTT records, and fragmented/padded `ClientFinished` (both 4 KiB buffered and 16 KiB `process_client_finished_wire` paths).
   - Verified `emit_hello_retry_request` (`message_hash`, `HRR_RANDOM`, single CCS per handshake via `!HS_FLAG_HRR_SENT` guard in `emit_server_flight`), `HS_FLAG_SKIP_EARLY_DATA` cleared upon `CH2`, and `cert_hash` pinning across async BIO X25519/P-256 yields.
   - Verified all 7 Curve25519 low-order masked u-coordinates, defense-in-depth all-zero shared-secret CT check, and bit-exact NIST P-256 order `n` constant-time scalar check (`1 <= r, s < n`).
3. **Record Layer, AEAD, `KeyUpdate`, Alerts, & Dual-Key Tickets (`crates/tls-slim/src/lib.rs`, `handshake.rs`, `sha256.rs`)**:
   - AEAD-first validation (`rec_len < 16` -> `BadRecordMac`, `rec_len == 16` authenticates before empty check, wrong outer type authenticates before `DecodeError`) matches BoringSSL `tls_record.cc:182-229`.
   - Dual-flag poison latch (`FLAG_FATAL_READ` / `FLAG_FATAL_WRITE`), one-shot `encrypt_fatal_alert`, proactive `needs_server_key_update()` ($2^{23} - 1024$) and hard $2^{23}$ AES-GCM cap, per-ticket `HMAC-SHA256(master_key, salt_nonce)[..16]` subkeys, and wire-order preservation when `maybe_proactive_key_update` partially fills the TX ring all verified intact.
   - Zero secret-dependent branches or table lookups; `ct_eq` delegates to `subtle::ConstantTimeEq` and `zeroize`/`zeroize_u64` delegate to `zeroize::Zeroize`.
4. **Memory, OOM, & Baochip-1x Silicon Errata (`BLEP-001`..`007`, `RRC_CR`, `WFI`, RV32IMAC)**:
   - `#![forbid(unsafe_code)]` across `tls-slim` and `bao-server`; zero MMIO, atomics, inline assembly, `WFI`, or unaligned pointer casts.
   - Every `.unwrap()` in `tls-slim` (`sha256.rs:60`, `handshake.rs:1140-1141, 1884`) and `assert!` (`sha256.rs:217`) is provably infallible across all untrusted inputs.
   - All runtime per-connection `Vec` allocations in `bao-server` use `try_extend_vec` / `try_vec_from_slice` (`try_reserve_exact`).

---

## 4. Non-Blocking Informational Notes (`INFO`)

None of the items below impact security, interoperability, or BoGo/Wycheproof conformance; they are recorded solely for completeness:

1. **`W2A-06` (Carried Over — `INFO`) — Pre-`ServerHello` Fatal Alert Record Version**:
   - `crates/tls-slim/src/handshake.rs:340-345` vs. BoringSSL `ssl/tls_record.cc:78-89`.
   - `HandshakeSlot::encrypt_fatal_alert` writes record version `0x0301` before `HS_FLAG_HRR_SENT` and `0x0303` after HRR, whereas BoringSSL switches to `0x0303` immediately after TLS 1.3 version negotiation on `CH1`. RFC 8446 §5.1 requires clients to ignore pre-`ServerHello` record versions; 155/155 BoGo tests pass.
2. **`W3-I01` (`INFO`) — `EXT_KEY_SHARE` Duplicate Unknown-Group Tracking Cap (`32`)**:
   - `crates/tls-slim/src/parse.rs:310-328` vs. BoringSSL `ssl/extensions.cc` (unbounded duplicate group scan).
   - `seen_groups = [0u16; 32]` stops recording additional distinct unknown groups after 32 entries (duplicate `GROUP_X25519` is always detected regardless via `x25519_slice.is_some()`). Zero security impact.
3. **`W3-I02` (`INFO`) — `warning_alerts_rx` Budget Shared Across Pre-`CH` and `AwaitClientFinished`**:
   - `crates/tls-slim/src/handshake.rs:1185-1195` vs. BoringSSL `ssl/tls_record.cc:257-260`.
   - `enter_await_client_finished` does not reset `warning_alerts_rx`, so `user_canceled` warning alerts received before `CH1`/`CH2` and before `ClientFinished` share a single 4-alert cap rather than resetting on each non-empty handshake message. Slightly stricter; zero security impact.
4. **`W3-I03` (`INFO`) — Double-Fault Alert Code on Short `ClientFinished` With Trailing Bytes**:
   - `crates/tls-slim/src/handshake.rs:1474-1476` vs. BoringSSL `ssl/tls13_server.cc:1455`.
   - If a malformed `ClientFinished` simultaneously declares `body_len < 32` AND includes trailing bytes in the same record, `tls-slim` returns `UnexpectedMessage` (10) while BoringSSL rejects the short `Finished` first with `DecryptError` (51). Malformed-on-malformed double-fault; zero security impact.

---

## 5. Justified Architectural Differences Confirmed Retained

- **`KeyUpdate` invalid `request_update > 1` -> `IllegalParameter` (47)** (`crates/tls-slim/src/lib.rs:602-604`): RFC 8446 §4.6.3 mandates `illegal_parameter` (47) (BoringSSL `ssl/tls13_both.cc:724` sends `SSL_AD_DECODE_ERROR`).
- **All-zero / empty `TLSInnerPlaintext` -> `UnexpectedMessage` (10)** (`crates/tls-slim/src/lib.rs:811-813`): RFC 8446 §5.4 mandates `unexpected_message` (10) (BoringSSL `ssl/tls_record.cc:223` sends `SSL_AD_DECRYPT_ERROR`).
- **`bao-server` 4 KiB record reassembly cap (`MAX_TLS_RECORD_REASM = 4096`)**: Hardware-mandated by Baochip-1x's 1.2 MiB SRAM budget; `tls-slim` itself supports full 16,385 B `TLSInnerPlaintext` via `EstablishedConn::decrypt_record` and `HandshakeSlot::process_client_finished_wire`.
