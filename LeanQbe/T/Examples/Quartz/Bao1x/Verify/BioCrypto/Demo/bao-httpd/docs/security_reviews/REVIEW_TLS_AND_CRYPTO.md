# Cryptographic & TLS 1.3 Security Review (`REV-2B`)

**Date:** 2026-12-26
**Scope (read-only audit):**
1. `crates/tls-slim/src/{lib,handshake,parse,sha256}.rs` (custom RFC 8446 TLS 1.3 server)
2. `crates/bao1x-zkne-sym/src/{aes128,ghash,gcm,sha256,lib}.rs` (RV32 `Zkne` AES-128-GCM, CT `bmul32` GHASH, SHA-256, `Aes128CtrDrbg`)
3. `crates/bao1x-p256-bio/src/{rfc6979,engine,hal}.rs` (RFC 6979 + BIO P-256 ECDSA engine & MMIO HAL)
4. `bins/bao1x-httpd/src/crypto.rs` (async SCE PKE `X25519` + SCE TRNG seeder, with caller context from `bins/bao1x-httpd/src/main.rs` and `crates/bao-server/src/lib.rs`)

---

## Executive Summary

The core cryptographic primitives (`Zkne` inline assembly, BearSSL `bmul32` + Karatsuba GHASH, verify-before-decrypt AES-128-GCM, RFC 6979 §3.2 DRBG + retry + constant-time low-S, TLS 1.3 key schedule / transcript hashing, `BLEP-002`/`BLEP-003` SFR discipline, and `MIMMCR=0`) are **mathematically sound and cleanly implemented**.

However, the audit identified **1 CRITICAL**, **4 HIGH**, **6 MEDIUM**, and **4 LOW** findings that must be remediated before public internet exposure:

| ID | Severity | Location | Summary |
|---|---|---|---|
| **CRYPTO-01** | **CRITICAL** | `bins/bao1x-httpd/src/crypto.rs:830-856, 1049-1062` | Silent fallback to predictable boot-timer seed on SCE TRNG failure (used to seed TLS RNG, X25519, `ticket_key`, and persistent RRAM leaf key) |
| **TLS-01** | **HIGH** | `crates/tls-slim/src/lib.rs:243-253` | Unauthenticated plaintext `CT_ALERT` accepted on established TLS 1.3 connections (forged `CloseNotify` truncation) |
| **TLS-02** | **HIGH** | `crates/tls-slim/src/lib.rs:303-326, 363-378` | Unbounded `KeyUpdate` flood CPU DoS & TX-buffer amplification (no per-connection rate/count cap) |
| **TLS-03** | **HIGH** | `crates/tls-slim/src/handshake.rs:380-411, 966-1045`; `lib.rs:106-112` | Stateless ticket expiry bypass (`issued_at == 0` / `now_unix_secs == 0`), no key rotation overlap, and `psk_ke` PFS loss |
| **TLS-04** | **HIGH** | `crates/tls-slim/src/lib.rs:286-290, 332-350`; `handshake.rs:464, 669, 900-908` | `acme-tls/1` app-data prohibition not enforced inside `tls-slim` + cert hot-reload/disarm TOCTOU falling back to normal cert chain |
| **CRYPTO-02** | **MEDIUM** | `bins/bao1x-httpd/src/crypto.rs:372-415` | Non-canonical X25519 peer `u ∈ [2^255-19, 2^255-1]` not reduced mod `p` before SCE PKE `EDI2MD` |
| **CRYPTO-03** | **MEDIUM** | `bins/bao1x-httpd/src/crypto.rs:407-458` | SCERAM wipe (`SCE_RESETRAM_CLEAR`) skipped on error returns + `PKE_FR` error flags unchecked |
| **CRYPTO-04** | **MEDIUM** | `bins/bao1x-httpd/src/crypto.rs:505-513, 641-653, 683-696, 730-735` | `PkeJobSlot::clear` zeroizes a stack *copy* of the shared secret (`Copy` enum bug); missing `Drop` & cancel/error wipes |
| **BIO-01** | **MEDIUM** | `crates/bao1x-p256-bio/src/engine.rs:418-464, 620-629` | Unzeroized ECDSA nonce copies (`k_le`, `k_inv_le`) on stack + early `?` skips `k_be.zeroize()` |
| **BIO-02** | **MEDIUM** | `crates/bao1x-p256-bio/src/hal.rs:195-213`; `engine.rs:511-526, 736-753` | `MmioBioP256Transport::init` leaves DMA filter windows unprogrammed; no hang recovery on cancelled BIO job |
| **TLS-05** | **MEDIUM** | `crates/tls-slim/src/handshake.rs:393-408, 443-464, 603, 732-778, 797, 981, 1027-1039`; `lib.rs:129-145`; `sha256.rs:146-179, 244-253` | Missing zeroization on handshake error paths, `try_open_ticket` early returns, stack keys, `RecordScratch`; missing `black_box` in `ct_eq` |
| **SYM-01** | **MEDIUM** | `crates/bao1x-zkne-sym/src/lib.rs:39-109`; `gcm.rs:186-235`; `sha256.rs:146-173` | `Aes128CtrDrbg` missing `Drop` zeroize for `nonce`/`counter`, unzeroized stack copies (`key_bytes`, `h`, `j0`, HMAC pads), accepts empty seed |
| **TLS-06** | **LOW** | `crates/tls-slim/src/lib.rs:261, 390` | RFC 8446 §5.5 AES-128-GCM key-usage limit (`2^24.5` records) not enforced (only `u64::MAX` wrap check) |
| **TLS-07** | **LOW** | `crates/tls-slim/src/parse.rs:113, 138-145, 333-352`; `handshake.rs:381-411` | Minor RFC 8446/8737 ClientHello checks (SNI discarded on `acme-tls/1`, `legacy_version`, `compression_methods`, PSK without `psk_key_exchange_modes`) |
| **BIO-03** | **LOW** | `crates/bao1x-p256-bio/src/engine.rs:713-715`; `hal.rs:180-184` | `AsyncP256Sign` disables RFC 6979 §3.6 TRNG hedging; `clear_fifos_and_events` clears all 4 FIFOs globally; IMEM stack not scrubbed on `Drop` |
| **SYM-02** | **LOW** | `crates/bao1x-zkne-sym/src/aes128.rs:251-413`; `ghash.rs:250-267` | `Zkne` leaves round-10 key words in CPU registers on return; `bmul32` assumes fixed-latency VexRiscv `mul`/`mulhu` |

---

## Detailed Findings

### Area 1: `crates/tls-slim/src/{lib,handshake,parse,sha256}.rs`

#### [TLS-01] `HIGH` — Unauthenticated Plaintext `CT_ALERT` Accepted on Established TLS 1.3 Connections
- **Location:** `crates/tls-slim/src/lib.rs:243-253`
- **Issue:** `EstablishedConn::decrypt_record` processes unencrypted outer `CT_ALERT` (`21`) records before requiring `CT_APPLICATION_DATA` (`23`). When `desc == 0` (`close_notify`), it sets `FLAG_PEER_CLOSED` and returns `Ok(DecryptEvent::CloseNotify { consumed: total })`. Under RFC 8446 §5 & §6.1, all alerts after handshake traffic protection is active **MUST** be encrypted inside `TLSCiphertext`. Any on-path attacker can inject a 7-byte plaintext `15 03 03 00 02 01 00` record to forge an authenticated connection truncation (`CloseNotify`) or spoof arbitrary fatal alerts.
- **Minimal Fix:** Delete lines 243–253 in `crates/tls-slim/src/lib.rs`. All outer record types other than `CT_APPLICATION_DATA` on an established connection must hit line 255 and return `Err(TlsError::UnexpectedMessage)`.

#### [TLS-02] `HIGH` — Unbounded `KeyUpdate` Flood DoS & TX Amplification
- **Location:** `crates/tls-slim/src/lib.rs:303-326, 363-378` (caller amplification in `crates/bao-server/src/lib.rs:1079-1106`)
- **Issue:** `EstablishedConn::decrypt_record` allows an unlimited stream of peer-initiated `KeyUpdate(update_requested = 1)` records (27 bytes each on the wire). Each record forces 3× `hkdf_expand_label` (6× HMAC-SHA256) on RX plus an immediate `encrypt_key_update(false)` (another 3× `hkdf_expand_label` + AES-128-GCM + queued TX reply). A single 1460-byte TCP segment packs 54 `KeyUpdate(1)` messages, saturating the single-core VexRiscv CPU and—if the client stalls reads—amplifying into queued TX replies (`raw_tx`). Additionally, invalid `request_update > 1` returns `UnexpectedMessage` instead of `IllegalParameter` (RFC 8446 §4.6.3), and prior traffic secrets/keys are overwritten without volatile zeroization.
- **Minimal Fix:** Add `key_updates_rx: u8` to `EstablishedConn` (zero struct-size increase due to alignment padding next to `alpn`/`flags`). Reject `KeyUpdate` with `Err(TlsError::UnexpectedMessage)` if `self.alpn == SelectedAlpn::AcmeTls1` or `self.key_updates_rx >= 4` (or enforce a minimum `client_seq` threshold before accepting another `KeyUpdate`). Return `Err(TlsError::IllegalParameter)` when `scratch.buf[4] > 1`, and zeroize the previous secret/key/iv before overwriting.

#### [TLS-03] `HIGH` — Stateless Ticket Expiry Bypass, No Key Rotation Overlap, & `psk_ke` PFS Loss
- **Location:** `crates/tls-slim/src/handshake.rs:380-411, 966-1045`; `crates/tls-slim/src/lib.rs:106-112` (caller: `crates/bao-server/src/config.rs:102`, `bins/bao1x-httpd/src/main.rs:483`)
- **Issue:**
  1. **Permanent Expiry Bypass (`handshake.rs:1033-1039`):** `if config.now_unix_secs > 0 && issued_at > 0` disables expiration whenever `now_unix_secs == 0` (the default before wall-clock sync). Worse, any ticket minted while `now_unix_secs == 0` stores `issued_at = 0` inside the AEAD plaintext and **permanently bypasses expiration even after `now_unix_secs > 0` is later synced**.
  2. **No Key Rotation / Birthday Bound (`lib.rs:106`):** `ServerConfig` accepts only a single `ticket_key: Option<[u8; 16]>` (no `prev_ticket_key` for smooth rotation). In `bao1x-httpd`, `rotate_ticket_key` is called only once at boot. Without periodic rotation, compromising RAM `ticket_key` decrypts all past/future `psk_ke` traffic for the entire uptime, and random 96-bit AES-GCM ticket nonces (`handshake.rs:978-979`) accumulate toward the NIST SP 800-38D §8.3 $2^{32}$ collision bound.
  3. **RFC 8446 §4.6.1 Lifetime Clamp Missing (`handshake.rs:993`):** `ticket_lifetime_secs` is not clamped to $\le 604{,}800$ s (7 days).
  4. **`psk_ke` Downgrade & Unchecked Ticket ALPN (`handshake.rs:393, 402-408`):** `bao-server` defaults to `allow_psk_ke: true`. If a client offers both `psk_dhe_ke` and `psk_ke` with a non-X25519 key share (e.g., P-256), `tls-slim` silently selects non-PFS `psk_ke` instead of falling back to a full X25519 handshake. `_tkt_alpn` is also parsed and ignored.
- **Minimal Fix:**
  - Refuse to issue or accept tickets when `now_unix_secs == 0` (or pass monotonic uptime seconds when wall-clock is unavailable and **always** reject `issued_at == 0` when `now_unix_secs > 0`).
  - Clamp `ticket_lifetime_secs` to `min(604_800)` in both issuance and validation.
  - Add `prev_ticket_key: Option<[u8; 16]>` (and a 1-byte key ID or try-current-then-prev) to `ServerConfig` and rotate every ~1–6 hours in the event loop.
  - Default `allow_psk_ke = false` in production (`bao-server`), requiring `psk_dhe_ke` for forward secrecy.

#### [TLS-04] `HIGH` — `acme-tls/1` App-Data Isolation Missing in `tls-slim` + Cert Hot-Reload/Disarm TOCTOU
- **Location:** `crates/tls-slim/src/lib.rs:286-290, 332-350`; `crates/tls-slim/src/handshake.rs:464, 669, 900-908`
- **Issue:**
  1. **Library Invariant Gap (`lib.rs:287, 332-350`):** While `handshake.rs:381` (no PSK resumption) and `handshake.rs:793` (no `NewSessionTicket`) correctly forbid tickets for `SelectedAlpn::AcmeTls1`, `EstablishedConn::decrypt_record`, `encrypt_app_data`, and `encrypt_app_data_in_scratch` never check `self.alpn == SelectedAlpn::AcmeTls1`. Isolation currently relies *solely* on the caller (`bao-server/src/lib.rs:874-876`) closing immediately. Any future caller or edge path that calls `decrypt_record`/`encrypt_app_data` on an `AcmeTls1` connection will serve HTTP over the ACME validation certificate, violating RFC 8737 §3.
  2. **Async `WaitingCrypto` Cert TOCTOU (`handshake.rs:464` vs `669, 900-908`):** `process_client_hello` hashes `write_certificate_message(config, ...)` and submits P-256 signing; milliseconds later, `emit_server_flight` calls `write_certificate_message(config, ...)` again with the newly borrowed `ServerConfig`. If `acme_alpn_cert_der` is disarmed (`None`) mid-handshake, line 901 silently falls into `else { config.cert_chain }`, emitting the normal certificate on an `acme-tls/1` handshake and corrupting the transcript/CertificateVerify! Hot-reloading `cert_chain` mid-handshake likewise breaks transcript consistency.
- **Minimal Fix:**
  - In `EstablishedConn::decrypt_record` (`lib.rs:287`), return `Err(TlsError::UnexpectedMessage)` on `CT_APPLICATION_DATA` if `self.alpn == SelectedAlpn::AcmeTls1`; add the same guard at the start of `encrypt_app_data` and `encrypt_app_data_in_scratch`.
  - In `write_certificate_message` (`handshake.rs:901`), if `self.alpn == SelectedAlpn::AcmeTls1`, return `Err(TlsError::HandshakeFailure)` whenever `config.acme_alpn_cert_der` is `None` (never fall back to `config.cert_chain`). Store a 32-bit digest/generation of the hashed `Certificate` message in `HandshakeSlot` and verify it matches in `emit_server_flight`.

#### [TLS-05] `MEDIUM` — Incomplete Secret Zeroization in `tls-slim` & Missing `black_box` in `ct_eq`
- **Location:** `crates/tls-slim/src/handshake.rs:393-408, 443-464, 603, 732-778, 797, 981, 1027-1039`; `crates/tls-slim/src/lib.rs:129-145`; `crates/tls-slim/src/sha256.rs:146-179, 244-253`
- **Issue:**
  - `try_open_ticket` (`handshake.rs:1027-1039`) returns `None` on version mismatch or expired ticket *without* calling `zeroize(&mut pt)`, leaving the decrypted 32-byte `psk` on the stack.
  - `HandshakeSlot::poll` does not call `self.clear_secrets()` when `process_client_hello` (after `generate_ephemeral`/`try_open_ticket`), `emit_server_flight`, or `process_client_finished` returns `Err(...)` (relying on caller `cancel()`/`drop()`).
  - Stack temporaries `psk`, `early`, `binder_key`, `fin_key` (`handshake.rs:393-398`), `derived_early`, `derived_hs` (`588, 593`), `sf_key` (`693`), `cf_key` (`774`), `nst_msg` (`797`), `psk` (`981`), and `hmac_sha256` buffers `k_pad`, `buf`, `ipad`, `outer` (`sha256.rs:147-178`) are never zeroized.
  - Shared `RecordScratch` (`lib.rs:129-145`) is never zeroized between connections or on `Drop`.
  - `sha256::ct_eq` (`sha256.rs:244-253`) omits `core::hint::black_box(diff)` (cf. `bao1x-zkne-sym::ct_eq_16`).
- **Minimal Fix:** Wrap `HandshakeSlot::poll` dispatch to call `self.clear_secrets()` on `Err`; call `zeroize(&mut pt)` before every return in `try_open_ticket`; zeroize stack key temporaries and `hmac_sha256` pads; add `core::hint::black_box(diff)` to `ct_eq`; implement `Drop` zeroize for `RecordScratch` (and wipe `scratch.buf[..ct_len]` on decrypt error/completion).

#### [TLS-06] `LOW` — RFC 8446 §5.5 AEAD Record Limit Not Enforced
- **Location:** `crates/tls-slim/src/lib.rs:261, 390`
- **Issue:** Sequence numbers check `== u64::MAX` (preventing 64-bit wrap and nonce reuse), but RFC 8446 §5.5 requires rekeying `TLS_AES_128_GCM_SHA256` before $2^{24.5}$ full-size records (~23.7M records) to bound AEAD confidentiality/integrity advantage.
- **Minimal Fix:** Enforce a record limit (e.g., `const MAX_RECORDS_PER_KEY: u64 = 1 << 24;`) returning `Err(TlsError::SequenceOverflow)` (or prompting `KeyUpdate`).

#### [TLS-07] `LOW` — Minor RFC 8446 / RFC 8737 ClientHello Compliance Gaps
- **Location:** `crates/tls-slim/src/parse.rs:113, 138-145, 333-352`; `crates/tls-slim/src/handshake.rs:381-411`
- **Issue:** `parse_client_hello` does not enforce `legacy_version == 0x0303` (line 113) or `legacy_compression_methods == [0x00]` (lines 138–145); `EXT_SERVER_NAME` (lines 333–352) is parsed and discarded rather than checked against the ACME challenge domain on `acme-tls/1` (RFC 8737 §3); PSK offered without `psk_key_exchange_modes` falls back to full handshake instead of aborting with `missing_extension` (RFC 8446 §4.2.9).
- **Minimal Fix:** Expose parsed SNI on `ParsedClientHello` and validate it against an optional `acme_alpn_sni: Option<&[u8]>` in `ServerConfig`; reject `psk_offer_count > 0 && !(psk_ke || psk_dhe_ke)` if strict RFC 8446 compliance is desired.

---

### Area 2: `crates/bao1x-zkne-sym/src/{aes128,ghash,gcm,sha256,lib}.rs`

#### [SYM-01] `MEDIUM` — `Aes128CtrDrbg` Zeroization & Seed-Length Validation + One-Shot GCM/HMAC Stack Hygiene
- **Location:** `crates/bao1x-zkne-sym/src/lib.rs:39-109`; `crates/bao1x-zkne-sym/src/gcm.rs:186-235`; `crates/bao1x-zkne-sym/src/sha256.rs:146-173`
- **Issue:**
  1. `Aes128CtrDrbg` (`lib.rs:39-44`) does not implement `Drop` to zeroize `self.nonce` and `self.counter` (only `self.key` drops via `Aes128Key::drop`), and leaves `digest`, `key_bytes`, `block`, and `next` unzeroized on the stack in `from_entropy`, `reseed`, and `ratchet`.
  2. `Aes128CtrDrbg::from_entropy` (`lib.rs:48-61`) accepts arbitrarily short seeds (including `&[]`) and sets `seeded = true`.
  3. One-shot `aes128_gcm_encrypt_in_place_with` / `aes128_gcm_decrypt_in_place_with` (`gcm.rs:186-235`, used on every TLS 1.3 record via `SymCrypto`) do **not** zeroize the GHASH authentication subkey `h` or tag mask `j0` on the stack (unlike `Aes128GcmKey::with_ghash`, which zeroizes `h` at `gcm.rs:51-54`—though without a `compiler_fence`). Similarly `sha256::hmac_sha256` (`sha256.rs:147-162`) leaves `key_block`, `ipad`, `opad` on the stack.
- **Minimal Fix:** Implement `Drop` for `Aes128CtrDrbg`; add volatile zeroize + `compiler_fence(Ordering::SeqCst)` for `digest`, `key_bytes`, `block`, `next`, `h`, `j0`, `key_block`, `ipad`, `opad`; add `try_from_entropy(seed: &[u8]) -> Result<Self, CryptoError>` rejecting `seed.len() < 32`.

#### [SYM-02] `LOW` — `Zkne` Register Residue & `bmul32` Multiplier Timing Assumption
- **Location:** `crates/bao1x-zkne-sym/src/aes128.rs:251-413`; `crates/bao1x-zkne-sym/src/ghash.rs:250-267`
- **Issue:**
  - `aes128_key_schedule_zkne` and `aes128_encrypt_words_zkne` are **verified correct with zero `asm!` clobber or aliasing bugs**: every input register is declared `inout(reg)` (preventing LLVM from aliasing any `out(reg)` with an input), memory/stack options (`options(nostack)` and `options(readonly, nostack)`) match memory effects exactly, and round/column/ShiftRows indices match FIPS 197. Only note: round-10 key words remain in general-purpose registers (`k0..k3`) upon return.
  - `bmul32` (`ghash.rs:250-267`) is branchless and table-free with valid 4-bit lane-carry bounds (max lane sum = 8, fits in 4 bits); its constant-time property on Baochip-1x relies on VexRiscv's `MulPlugin` executing `mul`/`mulhu` in fixed cycles (no early-out multiplier).
- **Minimal Fix:** Optionally zero `k0..k3, t0, t1` before exiting `aes128_key_schedule_zkne`; keep hardware multiplier fixed-latency documented as an invariant.

---

### Area 3: `crates/bao1x-p256-bio/src/{rfc6979,engine,hal}.rs`

#### [BIO-01] `MEDIUM` — Unzeroized ECDSA Nonce Copies (`k_le`, `k_inv_le`) & Early-`?` Bypass
- **Location:** `crates/bao1x-p256-bio/src/engine.rs:418-464, 620-629`
- **Issue:**
  - In `launch_attempt` (`engine.rs:418-464`), `k_be` is zeroized at line 463, but `k_le: [u32; 8]` (line 419—the exact ECDSA signing nonce `k`!) is **never zeroized** on the stack. Worse, any `?` error in lines 424–452 (`ensure_program_loaded`, `restart_cores`, `push_fifo_words`) returns early *before* `k_be.zeroize()` runs!
  - In `OneCoreMulBase` (`engine.rs:620-628`), `k_inv_be` is zeroized at line 628, but `k_inv_le: [u32; 8]` (`k^-1 mod n`, from which `d` is trivially recovered given `(r, s, z)`) is **never zeroized**.
- **Minimal Fix:** Make `k_le` and `k_inv_le` mutable, isolate the fallible dispatch inside a block/closure so `k_be.zeroize(); k_le.zeroize();` always executes before returning, and call `k_inv_le.zeroize()` immediately after `push_fifo_words(3, &k_inv_le)`.

#### [BIO-02] `MEDIUM` — Unprogrammed BIO DMA Filter Windows in `MmioBioP256Transport::init` & No Hang Recovery on Cancel
- **Location:** `crates/bao1x-p256-bio/src/hal.rs:195-213`; `crates/bao1x-p256-bio/src/engine.rs:511-526, 736-753`
- **Issue:**
  - `BLEP-002` (`SFR_CONFIG = 0x300`, bits 6 & 7 = 0) and `BLEP-003` (zero reads of write-only SFRs) are strictly satisfied in `hal.rs`. However, `MmioBioP256Transport::init` (used directly in production `bao1x-httpd`, bypassing `BioController`) never writes `SFR_FILTER_BASE_0..3`, `SFR_FILTER_BOUNDS_0..3`, or `SFR_MEM_GUTTER`, relying on reset/bootloader defaults rather than explicitly locking BIO DMA out of RRAM/SRAM.
  - In `BioP256SignEngine::cancel_sign` (`engine.rs:736-753`), cancelling the active hardware job sets `SlotState::CancelledRunning` and waits for `SFR_DBG0[12]` trap with **no timeout**. If a transient hardware fault causes a BIO core to fail to trap, `self.active` never returns to `Idle` and every subsequent TLS handshake stalls indefinitely.
- **Minimal Fix:** Write closed filter bounds + safe gutter address (write-only, never read back per `BLEP-003`) in `MmioBioP256Transport::init`. In `cancel_sign`, if the cancelled `slot_idx` matches `self.active`, halt/clear cores via `stop_cores` and reset `self.active = ActiveHwOp::Idle` (and/or add a bounded poll/cycle timeout in `poll_active_hw`).

#### [BIO-03] `LOW` — Unhedged `AsyncP256Sign`, Global FIFO Clear, & BIO IMEM Stack Residue
- **Location:** `crates/bao1x-p256-bio/src/engine.rs:713-715`; `crates/bao1x-p256-bio/src/hal.rs:180-184, 279-282`
- **Issue:** `AsyncP256Sign::submit_p256_sign` calls `submit_sign_hedged(digest, None)` (pure deterministic RFC 6979 without §3.6 TRNG hedging against physical fault injection). `clear_fifos_and_events` clears all 4 FIFOs (`0x0F`) and all 24 events (`0x00FF_FFFF`) even in `ThreeCore`/`OneCoreSplit` modes (unsafe if Core 3 is shared with `BioGhashBackend`). BIO IMEM stack words containing `d`/`k` are not zeroed on `Drop`.
- **Minimal Fix:** Optional hedging hook on `AsyncP256Sign` if physical FI is in threat model; mask FIFO/event clears per topology if Core 3 is ever shared; scrub BIO IMEM SRAM in `Drop` if BIO is ever repurposed.

---

### Area 4: `bins/bao1x-httpd/src/crypto.rs`

#### [CRYPTO-01] `CRITICAL` — Silent Fallback to Predictable Low-Entropy Seed on SCE TRNG Failure
- **Location:** `bins/bao1x-httpd/src/crypto.rs:830-856, 1049-1062` (caller: `bins/bao1x-httpd/src/main.rs:618-661`)
- **Issue:** If both `try_trng_fifo5_16w()` and `try_trng_raw_buf_16w()` fail at boot (timeout or health-check failure), `collect_trng_seed_512` silently returns `build_fallback_seed(cycles, now_ms, reset_reason ^ last_sr)` (`TrngSeedMode::Fallback`). The caller `main.rs:618-661` does **not** abort on `TrngSeedMode::Fallback(_)`, instead feeding that predictable boot-timer seed into `ZkneSymCrypto` (`Aes128CtrDrbg`), `PkeEphemeralX25519` (X25519 ephemeral scalars), `server_random`, `ticket_key`, and—on first boot—permanently provisioning the RRAM TLS leaf P-256 private key! Furthermore, `Aes128CtrDrbg` is never reseeded with fresh TRNG entropy after boot, and `main.rs:657, 661` uses non-volatile `.fill(0)` (subject to dead-store elimination) instead of `wipe_bytes`.
- **Minimal Fix:** Make `collect_trng_seed_512` return `Result<([u8; 64], TrngSeedMode), CryptoError>` on `riscv32` (removing `build_fallback_seed` from production builds or gating behind `#[cfg(test)]`), and **fail closed** (log & reboot/halt) in `main.rs` on TRNG failure. Replace `.fill(0)` on `sym_seed`/`x25519_seed` with `wipe_bytes`, zeroize `raw` in `condition_words_512`, and periodically reseed `Aes128CtrDrbg` from SCE TRNG.

#### [CRYPTO-02] `MEDIUM` — Non-Canonical X25519 Peer `u`-Coordinates Not Reduced mod `2^255 - 19`
- **Location:** `bins/bao1x-httpd/src/crypto.rs:372-415`
- **Issue:** `MmioPkeBackend::start_x25519` clears bit 255 (`um[31] &= 0x7F`) per RFC 7748 §5, leaving `um ∈ [0, 2^255 - 1]`, and loads `um` directly into `PKE_SEG_PIB` for Montgomery conversion (`PKE_FN_EDI2MD`). For the 19 non-canonical inputs `2^255 - 19 <= um <= 2^255 - 1` (including `um = p = 0x7FFF..FFED ≡ 0 mod p`), feeding an unreduced operand $\ge p$ into SCE PKE's Montgomery engine violates standard Montgomery preconditions ($0 \le a < p$), risking wrong output or failing to map `um = p` to the all-zero point rejected by `is_all_zero_ct`.
- **Minimal Fix:** Perform a single constant-time conditional subtraction of `p = 2^255 - 19` on `um` after `um[31] &= 0x7F` before loading `PKE_SEG_PIB`, guaranteeing `0 <= um < p` for all wire inputs.

#### [CRYPTO-03] `MEDIUM` — SCERAM Wipe Skipped on Error Paths & `PKE_FR` Error Bits Unchecked
- **Location:** `bins/bao1x-httpd/src/crypto.rs:407-458`
- **Issue:**
  - After writing the ephemeral scalar `k` into `PKE_SEG_PKB` (`crypto.rs:407`), early `?` returns from `pke_run_fast(PKE_FN_EDI2MD)` (line 414), `pob_to_pib` (lines 415, 439), or `pke_run_fast(PKE_FN_EDM2I)` (line 441) skip `wr32(SCE_RESETRAM, SCE_RESETRAM_CLEAR)` (line 449), leaving secret scalar/curve state resident in SCERAM.
  - In `finish_x25519` (line 435), `PKE_FR` is read and bit 0 cleared, but hardware fault/error bits (`fr & 0x0E`) are never checked before trusting `PKE_SEG_POB`.
- **Minimal Fix:** Add a small helper/RAII guard in `mmio_pke` that always runs `SCE_RESETRAM = SCE_RESETRAM_CLEAR` + `wait_ramclr()` on any error after loading `PKE_SEG_PKB` and on all exits from `finish_x25519`. Reject `(fr & 0x0E) != 0` with `Err(CryptoError::HardwareFault)`.

#### [CRYPTO-04] `MEDIUM` — Broken Shared-Secret Zeroization in `PkeJobSlot::clear` (`Copy` Bug) & Missing Zeroization
- **Location:** `bins/bao1x-httpd/src/crypto.rs:86-90, 505-513, 641-653, 683-696, 730-735`
- **Issue:**
  - **Bug (`crypto.rs:508-510`):** `PkeSlotState` derives `Copy`, so `if let PkeSlotState::Completed(Ok(mut ss)) = self.state { wipe_32(&mut ss); }` **copies** the 32-byte shared secret onto the stack and wipes only the copy—leaving the real shared secret intact in `self.state`'s bytes when `self.state = PkeSlotState::Empty` overwrites only the discriminant!
  - `complete_active_op` (`crypto.rs:641-653`) discards `res` (`Ok(shared_secret)`) without wiping when `slot.state == CancelledRunning`.
  - `dispatch_next` (`crypto.rs:683-689`) copies `sk` to a local variable and neither wipes local `sk` nor wipes `self.jobs[slot_idx].sk` immediately after `start_x25519` loads hardware.
  - `generate_ephemeral` (`crypto.rs:730-735`) skips wiping `sk` if `run_blocking_once` returns `Err`.
  - `PkeEphemeralX25519` has no `Drop` implementation to wipe `pool_sk`, `jobs`, or `active`; `wipe_32` (`crypto.rs:86-90`) omits `compiler_fence(Ordering::SeqCst)`.
- **Minimal Fix:** Change line 508 to `if let PkeSlotState::Completed(Ok(ref mut ss)) = self.state { wipe_32(ss); }`; wipe `res` on `CancelledRunning`; wipe `sk` right after `start_x25519` and on `generate_ephemeral` error; add `compiler_fence(Ordering::SeqCst)` to `wipe_32`; implement `Drop` on `PkeEphemeralX25519`.

---

## Verified-Good Security Properties (Confirmed Clean)

1. **TLS 1.3 Transcript Hashing & Key Schedule (`tls-slim/src/handshake.rs`):**
   - `th_sh = H(CH || SH)`, `th_cert = H(CH || SH || EE || Cert)`, `th_cv = H(CH || SH || EE || [Cert || CV])`, `th_sf = H(CH .. SF)`, `th_cf = H(CH .. CF)` verified exact across full, `psk_dhe_ke`, `psk_ke`, `acme-tls/1`, and CCS paths (CCS properly excluded from transcript and capped at 1 before `ClientFinished`).
   - `encode_server_hello` and `encode_encrypted_extensions` produce byte-identical outputs between pre-crypto hashing and `emit_server_flight`.
   - `CertificateVerify` 130-byte context (`0x20 * 64 || "TLS 1.3, server CertificateVerify" || 0x00 || th_cert`) matches RFC 8446 §4.4.3.
   - `acme-tls/1` skips PSK resumption (`handshake.rs:381`) and suppresses `NewSessionTicket` (`handshake.rs:793`).
   - PSK binder check (`handshake.rs:399`) aborts handshake with `DecryptError` on mismatch (RFC 8446 §4.2.11.2).
2. **TLS 1.3 Record Layer & Nonce Construction (`tls-slim/src/{lib,sha256}.rs`):**
   - `make_nonce` (`sha256.rs:233-240`): big-endian 64-bit `seq` XORed into `iv[4..12]` matches RFC 8446 §5.3.
   - `seq` overflow prevented at `u64::MAX` (`lib.rs:261, 390`).
   - Outer record length `> 16640` / `< 17`, all-zero inner plaintext (`strip_inner_plaintext`), and inner plaintext `> 16384` all properly rejected with zero panics.
   - `ClientFinished` and `EstablishedConn` verify GCM tag before trusting plaintext.
3. **`bao1x-zkne-sym` Cryptographic Core:**
   - RV32 `Zkne` `aes128_key_schedule_zkne` & `aes128_encrypt_words_zkne` (`aes128.rs:251-413`): exact FIPS 197 algorithm, zero `asm!` clobber/aliasing/memory-option defects, completely avoids SCE AES (`BLEP-007`).
   - `CtBmulGhash` (`ghash.rs:133-292`): exact 2-level Karatsuba + BearSSL `bmul32` + $x^{128}+x^7+x^2+x+1$ reduction, zero secret table lookups/branches.
   - `Aes128GcmKey` & one-shot GCM (`gcm.rs`): strict verify-before-decrypt with `ct_eq_16` (`core::hint::black_box`), exact NIST SP 800-38D `J0 = nonce || 1`, `GCTR` starting at counter `2`.
4. **`bao1x-p256-bio` RFC 6979 & BIO HAL:**
   - `Rfc6979Drbg` (`rfc6979.rs:188-241`): exact RFC 6979 §3.2 + §3.6 HMAC-SHA256 DRBG with proper step h.3 reseed on retry (`next_k()`).
   - `P256_N_LE` & `P256_HALF_N_LE` verified bit-for-bit; `reduce_mod_n_be`, `is_valid_scalar_be`, and `normalize_low_s_be` are strictly constant-time via `subtle`.
   - `hal.rs`: 100% `BLEP-002` compliant (`SFR_CONFIG = 0x300`, bits 6 & 7 = 0), 100% `BLEP-003` compliant (zero reads of write-only SFRs), causal completion invariant (`SFR_DBG0[12]` trap + `SFR_FLEVEL` check) enforced.
5. **SCE PKE `X25519` (`bins/bao1x-httpd/src/crypto.rs`):**
   - `BLEP-006` single-use ephemeral pool pops and immediately wipes `pool_sk[idx]` (`crypto.rs:718-725`); RFC 7748 §5 scalar clamping (`k[0] &= 248; k[31] &= 127; k[31] |= 64;`, constant `kbits = 255`); `PKE_MIMMCR = 0` (`BLEP-005` mitigation); constant-time all-zero shared-secret rejection in both `crypto.rs:453` and `tls-slim/src/handshake.rs:543-550`; RFC 7748 boot KAT enforced.

---

## Prioritized Remediation Order

1. **P0 (Blocker):** Fix **CRYPTO-01** (fail-closed TRNG, remove silent predictable fallback seed from production) and **TLS-01** (remove plaintext `CT_ALERT` on `EstablishedConn`).
2. **P1 (Pre-HN Launch):** Fix **TLS-02** (`KeyUpdate` cap), **TLS-03** (ticket expiry bypass + key rotation + `allow_psk_ke = false`), and **TLS-04** (`acme-tls/1` enforcement in `EstablishedConn` + no cert fallback on disarm).
3. **P2 (Hardening):** Fix **CRYPTO-02** (mod-$p$ reduction of peer `u`), **CRYPTO-03** (unconditional SCERAM wipe + `PKE_FR` check), **CRYPTO-04** (`ref mut ss` wipe bug), **BIO-01** (`k_le`/`k_inv_le` zeroize), **BIO-02** (program BIO DMA filters + cancel/timeout recovery), **TLS-05**, and **SYM-01**.
