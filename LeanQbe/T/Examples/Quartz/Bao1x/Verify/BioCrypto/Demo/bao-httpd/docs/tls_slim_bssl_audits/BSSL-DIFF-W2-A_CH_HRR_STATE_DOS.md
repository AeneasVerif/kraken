# BSSL-DIFF-W2-A Wave-2 Re-Audit: `tls-slim` & `bao-server` (ClientHello, HRR, State Machine, Fragmented Finished, Alerts & DoS)

- **Auditor**: BSSL-DIFF-W2-A (Wave-2 Re-Auditor — Read-Only)
- **Date**: 2026-12-26
- **Trusted Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/ssl/{extensions.cc,handshake_server.cc,tls13_server.cc,tls13_both.cc,tls_record.cc,s3_both.cc,tls13_enc.cc}`)
- **Audited Files**:
  - `crates/tls-slim/src/parse.rs` (463 lines)
  - `crates/tls-slim/src/handshake.rs` (1,932 lines)
  - `crates/tls-slim/src/lib.rs` (853 lines)
  - `crates/bao-server/src/lib.rs` (TLS driving, OOM paths, `on_client_hello`, alerts)
  - `crates/bao-server/src/conn.rs` (402 lines)
  - `crates/bao-server/src/config.rs` (269 lines)

---

## 1. Verdict & Severity Summary

**Status: NOT YET CONVERGED (3 surgical `MEDIUM` `REMOVE` findings in newly added Wave-1 code)**

| Severity | Count | Findings |
|----------|-------|----------|
| **CRITICAL** | 0 | — |
| **HIGH** | 0 | — |
| **MEDIUM (`REMOVE`)** | **3** | `W2A-01` (PSK ticket swap & RTT expiry abort across HRR), `W2A-02` (0-length rejected 0-RTT record stale `rec_hdr_len` spin/desync before `CH2`), `W2A-03` (4 KiB stack temporary `body_copy` in `process_client_finished_buffered`) |
| **LOW** | 3 | `W2A-04` (malformed CCS payload alert code before `CH2`), `W2A-05` (`BaoServerConfig::drop` `random_seed` zeroization & dead `allow_psk_ke` field), `W2A-06` (pre-HRR post-version-lock alert record version `0x0301` vs `0x0303`) |
| **INFO / JUSTIFIED** | 1 | `W2A-07` (`bao-server` 4 KiB handshake record cap vs `tls-slim` 16 KiB `process_client_finished_wire`) |

All Wave-1 `CRITICAL` and `HIGH` findings from `BSSL-DIFF-1`, `BSSL-DIFF-2`, and `BSSL-DIFF-5` are **confirmed closed**, with **0 panics on untrusted input**, **0 unsafe code**, **0 heap allocations in `tls-slim`**, and full `try_reserve_exact` OOM safety in `bao-server`. Fixing the 3 surgical `MEDIUM` bugs (~30 lines total) in the newly introduced HRR / early-data / fragmented-Finished code will bring Wave-2-A to full **CONVERGED** status.

---

## 2. Wave-1 Closure Verification Matrix

| Wave-1 Area | Code Location | Status | Notes |
|---|---|---|---|
| `HelloRetryRequest` (`HRR`) flow, `message_hash` (`0xfe \|\| u24(32) \|\| SHA256(CH1)`), `HRR_RANDOM`, `legacy_session_id` echo, duplicate-HRR rejection (`IllegalParameter`), single middlebox CCS | `handshake.rs:734-999, 1183, 1521-1559` | **PARTIAL** | Core HRR transcript, framing, and duplicate-HRR rejection match BoringSSL (`tls13_server.cc:804-1008`). Remaining issues: `W2A-01` (PSK across HRR), `W2A-02` (0-len early data before `CH2`), `W2A-04` (malformed CCS before `CH2`). |
| Fragmented `ClientFinished` reassembly (`client_hs_seq`, 0-len fragment rejection, `RecordScratch` 16 KiB path, trailing bytes -> `UnexpectedMessage`) | `handshake.rs:564-689, 1281-1509` | **PARTIAL** | Protocol state machine, `client_hs_seq` tracking, 0-length fragment rejection, and trailing-data alert (`UnexpectedMessage`) match BoringSSL (`tls13_server.cc:1446-1489`). Remaining issue: `W2A-03` (4 KiB stack temporary `body_copy`). |
| Bounded `[u16; 64]` duplicate extension check (O(N log N), `DecodeError` upfront) | `parse.rs:26, 179-208` | **VERIFIED CLOSED** | Safe bounds (`seen_count >= 64` checked before `copy_within`), kills $O(N^2)$ CPU DoS, matches BoringSSL `extensions.cc:60-107, 174`. |
| `EXT_EARLY_DATA` empty body check & rejected 0-RTT skipping (`MAX_EARLY_DATA_SKIPPED = 16_384`) | `parse.rs:391-397`, `handshake.rs:430-449, 1318-1359, 1511-1519` | **PARTIAL** | `AwaitClientFinished` trial-decrypt skip & cap match BoringSSL (`tls_record.cc:62-76, 182-196`). Pre-`CH2` null-cipher skip has `W2A-02` on `rlen == 0`. |
| Strict ALPN & RFC 8737 `acme-tls/1` sole-protocol isolation (`saturating_add` count, `NoApplicationProtocol` 120) | `parse.rs:357-376`, `handshake.rs:749-761, 1650-1658`, `lib.rs:510, 549, 708, 742` | **VERIFIED CLOSED** | Unmatched ALPN, unarmed `acme-tls/1`, and multi-protocol `["acme-tls/1", "http/1.1"]` all abort with `NoApplicationProtocol` (120); `alpn_proto_count` saturates at 255. |
| `supported_groups` + `key_share` validation, X25519 low-order CT rejection, P-256 `(r, s)` CT range check, `cert_hash` pinning | `parse.rs:291-345`, `handshake.rs:54-100, 790-799, 872, 884-886, 924-927, 1097-1102, 1211-1214, 1747-1769` | **VERIFIED CLOSED** | All 7 Curve25519 low-order u-coordinates verified bit-exact; P-256 order `n` verified bit-exact; CT `subtle` checks; `cert_hash` prevents mid-handshake cert hot-reload desync. |
| `bao-server` `try_reserve_exact` OOM safety across all runtime per-connection `Vec`s | `conn.rs:25-42, 83-87, 313-319, 385-390`, `bao-server/src/lib.rs:1226, 1257, 1444, 1510, 1589, 1857, 2097, 2124, 2177, 2441, 2464, 2531, 2552, 2597, 2746, 2765` | **VERIFIED CLOSED** | Every runtime per-connection `Vec` allocation/growth uses `try_extend_vec` / `try_vec_from_slice` and cleanly aborts the single offending connection on OOM. |
| `bao-server` defragmented pre-crypto `on_client_hello` hook (`DIFF-5-03`) | `handshake.rs:284-290`, `bao-server/src/lib.rs:1104-1186` | **VERIFIED CLOSED** | `feed_wire` defragments `ClientHello` completely before `reassembled_client_hello()` returns `Some`, wrapping it in a single synthetic TLS record for `on_client_hello` before `poll()` ever touches asymmetric crypto. |
| Plaintext & encrypted fatal alert emission, fail-closed poisoning, secret zeroization | `handshake.rs:318-375, 1705-1744`, `lib.rs:112-117, 132-172, 367-415, 663-699, 773-776`, `bao-server/src/lib.rs:1295-1332, 2617-2653` | **VERIFIED CLOSED** | `ServerConfig` borrows `&TicketKey`, `TicketKey` is non-`Copy` + `Drop` zeroized, `RecordScratch` scrubbed on every path, `EstablishedConn` poisons read/write keys properly. Minor note in `W2A-05`. |

---

## 3. Detailed Findings (`REMOVE` — Must Fix to Converge)

### `W2A-01` — [MEDIUM] [REMOVE] Cross-Ticket PSK Substitution & Spurious RTT Expiry/Rotation Abort Across `HelloRetryRequest`

- **Location**: `crates/tls-slim/src/handshake.rs:807-867`
- **BoringSSL Reference**: `ssl/tls13_server.cc:545` (`save_ticket=true`), `ssl/tls13_server.cc:978-984`, `ssl/extensions.cc:2186-2222` (`ssl_verify_psk_binder`)
- **Vulnerability / Divergence**:
  When a PSK ticket `T1` is selected during `ClientHello1` and `tls-slim` sends `HelloRetryRequest`, `HS_FLAG_PSK_RESUMED` is set and `self.early_secret` already holds `HKDF-Extract(0, psk_T1)`. However, when `ClientHello2` arrives (`is_hrr == true`), `process_client_hello` re-runs `try_open_ticket(sym, config, self.alpn, offer.identity, &mut psk)` (`handshake.rs:821`) on `CH2`'s `psk_offer_0`, derives a brand-new `early`, and unconditionally overwrites `self.early_secret = early` (`handshake.rs:851`) without verifying that `CH2`'s PSK identity equals the identity selected in `CH1`.
- **Concrete Exploit / Failure Scenarios**:
  1. **Cross-ticket PSK substitution across HRR (violates RFC 8446 §4.1.2 / §4.1.4 and BoringSSL `extensions.cc:2195`)**: A client holding two valid tickets `T1` and `T2` offers `T1` in `CH1` (without an X25519 share, with a valid `T1` binder), receives `HRR`, and sends `CH2` offering `T2` (with a valid `T2` binder over `message_hash || HRR || CH2_trunc`). `tls-slim` decrypts `T2`, overwrites `self.early_secret` with `HKDF-Extract(0, psk_T2)`, and completes resumption under `T2` even though `CH1` committed to `T1`. BoringSSL explicitly prevents this by storing the selected ticket from `CH1` and matching `offered_psk->identity == ssl_pre_shared_key_identity(*hs->pre_shared_key)` (`extensions.cc:2195`), aborting with `SSL_AD_ILLEGAL_PARAMETER` (47) on mismatch.
  2. **Spurious handshake abort on ticket expiry / key rotation across HRR RTT**: If `config.now_unix_secs` ticks past `issued_at + max_age` or `rotate_ticket_key()` evicts `prev_ticket_key` during the HRR round-trip, `try_open_ticket()` returns `false` on `CH2` and line 866 aborts an already-accepted resumption with `IllegalParameter` (47), even though `self.early_secret` was already validly established in `CH1`.
- **Minimal Exact Fix**:
  Add `psk_id_hash: [u8; 32]` to `HandshakeSlot` (zeroed in `new()`, `reset()`, and `clear_secrets()`).
  - On `CH1` (`!is_hrr`), when `try_open_ticket` and binder verification succeed, record `self.psk_id_hash = sym.sha256(offer.identity);`.
  - On `CH2` (`is_hrr`), when `(self.flags & HS_FLAG_PSK_RESUMED) != 0`, DO NOT call `try_open_ticket()` again:
    1. If `parsed.psk_offer_count == 0`, return `Err(TlsError::MissingExtension)`.
    2. If `!parsed.psk_dhe_ke`, or `parsed.psk_offer_0` is `None`, or `!ct_eq(&sym.sha256(offer.identity), &self.psk_id_hash)`, return `Err(TlsError::IllegalParameter)`.
    3. Compute `binder_key = derive_secret(sym, &self.early_secret, b"res binder", &EMPTY_SHA256)` directly from the saved `self.early_secret` and verify `offer.binder` against `SHA256(self.transcript || CH2[..parsed.psk_binders_offset])` in constant time (returning `Err(TlsError::DecryptError)` on failure).

---

### `W2A-02` — [MEDIUM] [REMOVE] Stale `rec_hdr_len` Tight Spin & Framing Desync on 0-Length Rejected 0-RTT Record Before `ClientHello2`

- **Location**: `crates/tls-slim/src/handshake.rs:430-449`
- **BoringSSL Reference**: `ssl/tls_record.cc:168-172` (`skip_early_data` cleanly consumes 0-length skipped records and resets record-header parsing for the next record)
- **Vulnerability / Divergence**:
  In `HandshakeSlot::feed_wire_inner` during `HsState::AwaitSecondClientHello`, lines 396-405 assemble the 5-byte TLS record header and increment `self.rec_hdr_len` to `5`. When skipping a rejected 0-RTT `CT_APPLICATION_DATA` record (`handshake.rs:430-449`):
  ```rust
  self.early_data_skipped = total_skip as u16;
  self.rec_rem = rlen;
  continue;
  ```
  If `rlen == 0` (a 5-byte record `[0x17, 0x03, 0x03, 0x00, 0x00]`), `self.rec_rem` is set to `0` and `continue` jumps back to line 395 **without resetting `self.rec_hdr_len = 0`** (the only reset for `CT_APPLICATION_DATA` is at line 480, which is skipped because `self.rec_rem == 0`).
- **Concrete Exploit / Failure Scenario**:
  1. Client sends `CH1` with `early_data` (no X25519 share) -> server sends `HRR` (`HS_FLAG_SKIP_EARLY_DATA` set, `HsState::AwaitSecondClientHello`).
  2. Client sends a 5-byte 0-length `CT_APPLICATION_DATA` record `[0x17, 0x03, 0x03, 0x00, 0x00]` followed by `CH2` (in the same TCP packet or a subsequent packet).
  3. On the next loop iteration (or next `feed_wire()` call), `self.rec_rem == 0` and `need = 5 - 5 = 0`, so `take = 0`, `off` does not advance, and `feed_wire_inner` re-parses the stale `[0x17, 0x03, 0x03, 0x00, 0x00]` header **3,277 consecutive times**, adding 5 to `early_data_skipped` on every iteration until `total_skip > 16_384`, wasting ~3,277 loop iterations on 5 bytes and spuriously aborting the handshake with `UnexpectedMessage` (10).
- **Minimal Exact Fix**:
  In `crates/tls-slim/src/handshake.rs:446-449`:
  ```rust
  self.early_data_skipped = total_skip as u16;
  if rlen == 0 {
      self.rec_hdr_len = 0;
  } else {
      self.rec_rem = rlen;
  }
  continue;
  ```

---

### `W2A-03` — [MEDIUM] [REMOVE] 4,096-Byte Stack Temporary (`body_copy`) in `process_client_finished_buffered`

- **Location**: `crates/tls-slim/src/handshake.rs:1281-1305` (specifically line `1290`)
- **BoringSSL Reference**: N/A (Baochip-1x RV32IMAC embedded stack budget; directly regresses Wave-1 `DIFF-5-13`)
- **Vulnerability / Issue**:
  `process_client_finished_buffered` allocates a 4 KiB array directly on the stack solely to avoid borrowing `self.buf` across `&mut self`:
  ```rust
  let mut body_copy = [0u8; MAX_HANDSHAKE_BUF]; // 4,096 bytes on stack!
  body_copy[..rec_len].copy_from_slice(&self.buf[..rec_len]);
  ```
  It then passes `&body_copy[..rec_len]` to `decrypt_and_handle_hs_record`, which immediately copies `body_copy[..ct_len]` a second time into `scratch.buf[..ct_len]`.
- **Concrete Failure Scenario**:
  On Baochip-1x's RV32IMAC bare-metal/Xous stacks (typically 8–16 KiB), `poll_step -> step_https_slot -> drive_handshake -> HandshakeSlot::poll -> process_client_finished_buffered -> decrypt_and_handle_hs_record -> build_new_session_ticket -> aes128_gcm/sha256` is already the deepest call frame in the firmware. Adding a 4,096-byte stack temporary on every handshake risks **stack overflow / silent SRAM corruption** and wastes an unnecessary 4 KiB memcpy + 4 KiB volatile zeroize per handshake.
- **Minimal Exact Fix**:
  Change `decrypt_and_handle_hs_record` to accept ciphertext already staged in `scratch.buf[..ct_len]` plus `rec_len: usize` and `tag: &[u8; 16]`. Both `process_client_finished_buffered` and `process_client_finished_wire` copy directly from `self.buf` / `wire` into `scratch.buf` and a 16-byte `tag`:
  ```rust
  fn process_client_finished_buffered(
      &mut self,
      config: &ServerConfig<'_>,
      sym: &mut dyn SymCrypto,
      scratch: &mut RecordScratch,
      tx_out: &mut [u8],
  ) -> Result<HandshakePoll, TlsError> {
      let rec_len = self.buf_len as usize;
      let hdr = self.rec_hdr;
      let mut tag = [0u8; 16];
      if rec_len >= 16 {
          let ct_len = rec_len - 16;
          scratch.buf[..ct_len].copy_from_slice(&self.buf[..ct_len]);
          tag.copy_from_slice(&self.buf[ct_len..rec_len]);
      }
      zeroize(&mut self.buf[..rec_len]);
      self.buf_len = 0;
      self.flags &= !HS_FLAG_CF_READY;
      self.decrypt_and_handle_hs_record_in_scratch(&hdr, rec_len, &tag, config, sym, scratch, tx_out)
  }
  ```

---

## 4. Residual `LOW` & `INFO` Observations (Non-Blocking)

### `W2A-04` — [LOW] Malformed 1-Byte Plaintext CCS Payload Before `CH2` Returns `IllegalParameter` Instead of `UnexpectedMessage`
- **Location**: `crates/tls-slim/src/handshake.rs:507-508`
- **BoringSSL Reference**: `ssl/tls_record.cc:155` -> `ssl/s3_both.cc:517-520` (`SSL_AD_UNEXPECTED_MESSAGE`)
- **Details**: In `AwaitSecondClientHello`, a 1-byte `CT_CHANGE_CIPHER_SPEC` record with payload `!= 0x01` returns `IllegalParameter` (47), whereas `rlen != 1` (line 425) returns `UnexpectedMessage` (10) and BoringSSL returns `SSL_AD_UNEXPECTED_MESSAGE` (10) for any non-`{0x01}` CCS in null-cipher state.
- **Minimal Fix**: Change `return Err(TlsError::IllegalParameter);` at `handshake.rs:508` to `return Err(TlsError::UnexpectedMessage);`.

### `W2A-05` — [LOW] `BaoServerConfig::drop` `random_seed` Zeroization Copy & Unused `allow_psk_ke` Config Field
- **Location**: `crates/bao-server/src/config.rs:101, 236-238`
- **Details**:
  1. `BaoServerConfig::drop` copies `self.random_seed` to a local `seed_bytes`, zeroizes the stack copy, and writes `self.random_seed = 0` with a non-volatile store (which LLVM can dead-store eliminate). `random_seed` is a non-cryptographic TCP ISN seed, so impact is minimal; if volatile scrubbing is desired, zeroize `self.random_seed` directly via `zeroize::Zeroize` (or drop the misleading stack-copy zeroize).
  2. `BaoServerConfig::allow_psk_ke` defaults to `false` and is never wired to `tls-slim` (which is strictly PFS-only `psk_dhe_ke`). Document it as deprecated / ignored so callers do not assume setting `allow_psk_ke = true` enables `psk_ke`.

### `W2A-06` — [LOW] Pre-`ServerHello` Fatal Alert Record Version After TLS 1.3 Negotiation on `CH1`
- **Location**: `crates/tls-slim/src/handshake.rs:339-344`
- **BoringSSL Reference**: `ssl/tls_record.cc:78-89` (`tls_record_version` returns `0x0303` as soon as `negotiate_version` locks TLS 1.3)
- **Details**: `encrypt_fatal_alert` uses `0x0301` until `HS_FLAG_HRR_SENT` is set and `0x0303` after HRR, whereas BoringSSL emits `0x0303` for post-version-negotiation `CH1` failures too. RFC 8446 §5.1 requires clients to ignore pre-`ServerHello` record versions, and all 155 `bogo` tests pass; no interoperability impact.

### `W2A-07` — [INFO / JUSTIFIED] `bao-server` `drive_handshake` Uses 4 KiB `feed_wire` Cap Rather Than 16 KiB `process_client_finished_wire`
- **Location**: `crates/bao-server/src/lib.rs:1104-1132`, `crates/tls-slim/src/handshake.rs:585-589, 640-689`
- **Details**: `tls-slim` supports full 16 KiB RFC 8446 §5.4 padded `ClientFinished` records via `process_client_finished_wire` (verified by `bogo`), while `bao-server` uses `feed_wire` (4 KiB `MAX_HANDSHAKE_BUF`), consistent with `bao-server`'s 2 KiB `DEFAULT_HTTPS_RX_BUF` and 4 KiB `MAX_TLS_RECORD_REASM` Baochip-1x 1.2 MiB SRAM budget.

---

## 5. Summary of Actionable Patches Required for Wave-2-A Convergence

1. **`W2A-01` (`crates/tls-slim/src/handshake.rs:807-867`)**: Save `psk_id_hash = sym.sha256(offer.identity)` on `CH1`; on `CH2`, verify `offer.identity` matches `psk_id_hash` and verify `CH2`'s binder directly against the already-derived `self.early_secret` without re-calling `try_open_ticket()`.
2. **`W2A-02` (`crates/tls-slim/src/handshake.rs:446-449`)**: Reset `self.rec_hdr_len = 0` when skipping a 0-length `CT_APPLICATION_DATA` early-data record (`rlen == 0`) in `AwaitSecondClientHello`.
3. **`W2A-03` (`crates/tls-slim/src/handshake.rs:1281-1356`)**: Eliminate the 4,096-byte stack temporary `body_copy` in `process_client_finished_buffered` by staging ciphertext directly into `scratch.buf` and a 16-byte `tag`.
4. *(Optional LOW cleanup)* **`W2A-04` (`crates/tls-slim/src/handshake.rs:508`)**: Return `UnexpectedMessage` instead of `IllegalParameter` for malformed 1-byte plaintext CCS before `CH2`.
