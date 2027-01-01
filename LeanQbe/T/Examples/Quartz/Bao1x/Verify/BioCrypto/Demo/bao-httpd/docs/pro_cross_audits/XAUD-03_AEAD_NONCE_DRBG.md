# XAUD-03: Cross-Boundary Cryptographic Audit — Symmetric AEAD, Record Layer, Nonce/Sequence-Number & DRBG Invariants

- **Auditor**: XAUD-03 (Cross-Boundary Crypto Auditor)
- **Trusted Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`), RFC 8446, NIST SP 800-38D, NIST SP 800-90Ar1
- **Scope**:
  - `crates/bao1x-zkne-sym/src/{lib,aes128,ghash,gcm,sha256}.rs`
  - `crates/tls-slim/src/{lib,handshake,sha256}.rs`
  - `crates/bao1x-acme-net/src/tls_provider.rs`
  - `bins/bao1x-httpd/src/{main,crypto}.rs`
  - Cross-boundary caller verification: `crates/bao-server/src/lib.rs`

## Executive Summary

| Severity | Count | Finding IDs |
| :--- | :---: | :--- |
| **CRITICAL** | 0 | — |
| **HIGH** | 2 | `XAUD-03-01`, `XAUD-03-02` |
| **MEDIUM** | 2 | `XAUD-03-03`, `XAUD-03-04` |
| **LOW** | 2 | `XAUD-03-05`, `XAUD-03-06` |

### Verified Sound Invariants (No Defects Found)
- **AES-128-GCM Core (`bao1x-zkne-sym`)**:
  - Completely avoids Baochip-1x SCE AES (`BLEP-007`) via RV32 `Zkne` (`aes32esmi`/`aes32esi`) with branchless `rcon` xtime and register scrubbing (`aes128.rs:264-438`).
  - Host fallback uses constant-time Boyar-Peralta bitsliced S-box (`aes128.rs:454-597`); default GHASH uses constant-time BearSSL `bmul32` + 2-level Karatsuba (`ghash.rs:133-282`) with zero secret-dependent table lookups or branches.
  - Decrypt verifies the 16-byte tag via `subtle::ConstantTimeEq` (`gcm.rs:128, 158, 255, 275-277`) **before** running AES-CTR decryption, preventing unauthenticated plaintext release on forgery.
  - Single-call GCTR length is bounded to `MAX_GCM_PAYLOAD_BYTES = (2^32 - 2) * 16` (`gcm.rs:19, 266-271`), preventing 32-bit counter wraparound onto `J0` (counter `1`).
  - RV32IMAC 4-byte alignment checks (`aes128.rs:98, 173`, `ghash.rs:425`) prevent unaligned word-access traps.
- **DRBG Separation & Backtracking Resistance**:
  - `bins/bao1x-httpd/src/main.rs` instantiates 3 independent `Aes128CtrDrbg` instances (`sym`, `PkeEphemeralX25519::rng`, `ACME_SYM_STORAGE`) from distinct ratcheted 512-bit seeds derived from fail-closed SCE TRNG output (`collect_trng_seed_512`), with zero `rdcycle` fallback.
  - `Aes128CtrDrbg::fill_random` chunks output to `<= 65_536` bytes (`4096` blocks) and ratchets `(key, nonce, counter)` after every chunk (`bao1x-zkne-sym/src/lib.rs:154-199`), guaranteeing no 32-bit counter wraparound and providing forward secrecy.
- **Outbound ACME `rustls` Provider (`bao1x-acme-net/src/tls_provider.rs`)**:
  - Fails closed (`GetRandomFailed` / `EncryptError` / `DecryptError`) when `ACTIVE_SYM` is unregistered (`tls_provider.rs:107-111, 261, 296`).
  - Configures `confidentiality_limit: 1 << 23` (`tls_provider.rs:313`), enabling `rustls` automatic `KeyUpdate` well below RFC 8446 §5.5's $2^{24.5}$ AES-GCM limit.

---

## Detailed Findings

### [HIGH] `XAUD-03-01`: Missing AES-GCM $2^{24.5}$ Confidentiality Limit Enforcement & No Proactive `KeyUpdate` Rekeying in `tls-slim` / `bao-server`

- **Locations**:
  - `crates/tls-slim/src/lib.rs:192-205, 286-288, 496-498`
  - `crates/bao-server/src/lib.rs:1659-1798, 2280-2396`
- **BoringSSL & RFC Reference**:
  - RFC 8446 §5.5 ("Limits on Key Usage"): mandates a hard confidentiality limit of $2^{24.5}$ full-size ($2^{14}$ B) records for `AES-GCM` under a single traffic key (conservatively `1 << 23` in `crates/bao1x-acme-net/src/tls_provider.rs:313`).
  - BoringSSL `ssl/tls_record.cc:175, 303` (sequence overflow checks) and `ssl/tls13_both.cc:680-714` (`tls13_add_key_update`).
- **Failure / Exploit Scenario**:
  `EstablishedConn::decrypt_record` (`tls-slim/src/lib.rs:286`) and `EstablishedConn::encrypt_inner` (`tls-slim/src/lib.rs:496`) only guard against `u64::MAX` ($2^{64} - 1$). Neither `tls-slim` nor `bao-server` enforces RFC 8446 §5.5's $2^{24.5}$ AES-128-GCM confidentiality bound, nor does `EstablishedConn` expose `server_seq` / `client_seq` or a `needs_key_update()` predicate so `BaoWebServer` can proactively emit `KeyUpdate`. On a long-lived HTTP/1.1 keep-alive connection or high-throughput streaming session, `BaoWebServer` will encrypt or decrypt past $2^{24.5}$ records under the same AES-128-GCM key without rekeying, degrading AES-GCM confidentiality/distinguishing bounds below the RFC 8446 security target.
- **Minimal Exact Fix**:
  1. In `crates/tls-slim/src/lib.rs`:
     - Add `pub const MAX_AES_GCM_RECORDS_PER_KEY: u64 = 1 << 23;` (matching `tls_provider.rs:313`, safely below $2^{24.5}$) and `pub const KEY_UPDATE_SOFT_LIMIT: u64 = MAX_AES_GCM_RECORDS_PER_KEY - 1024;`.
     - Expose `pub const fn needs_server_key_update(&self) -> bool { self.server_seq >= KEY_UPDATE_SOFT_LIMIT }` on `EstablishedConn`.
     - In `decrypt_record`, reject `self.client_seq >= MAX_AES_GCM_RECORDS_PER_KEY` with `Err(TlsError::SequenceOverflow)`.
     - In `encrypt_inner`, reject `self.server_seq >= MAX_AES_GCM_RECORDS_PER_KEY` with `Err(TlsError::SequenceOverflow)` (allowing `encrypt_key_update` one final record at `MAX_AES_GCM_RECORDS_PER_KEY` before resetting `server_seq = 0`, or triggering rotation strictly below `MAX_AES_GCM_RECORDS_PER_KEY`).
  2. In `crates/bao-server/src/lib.rs`:
     - Before encrypting application data in `flush_established_stream`, `begin_dynamic_response`, and prebaked response paths, check `if state.conn.needs_server_key_update()`, emit `state.conn.encrypt_key_update(false, &mut self.record_scratch.buf, sym)`, and flush/enqueue the resulting record (aborting the connection on error).

---

### [HIGH] `XAUD-03-02`: Single Static AES-128-GCM Session Ticket Key Never Rotated Post-Boot, Unbounded Random-Nonce Invocations, and Unzeroized Stack Copies

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:781, 961-1043, 1048-1165`
  - `crates/tls-slim/src/handshake.rs:1041-1093`
  - `crates/tls-slim/src/lib.rs:116-124`
  - `crates/bao-server/src/lib.rs:105, 241-251, 1142-1149`
- **BoringSSL & NIST Reference**:
  - BoringSSL `ssl/ssl_session.cc:276-315` (`ssl_ctx_rotate_ticket_encryption_key` rotates keys automatically every `SSL_DEFAULT_TICKET_KEY_ROTATION_INTERVAL` = 48h, retaining only `current` + `prev` and discarding expired keys) and `ssl/ssl_session.cc:359-365` (uses AES-128-CBC + HMAC-SHA256 with a 128-bit random IV, avoiding AES-GCM's 96-bit random-nonce birthday bound).
  - NIST SP 800-38D §8.3 ("Random Bit Generation-Based Construction"): strictly limits a single AES-GCM key with random 96-bit nonces to $\le 2^{32}$ encryptions.
- **Failure / Exploit Scenario**:
  1. `install_boot_cert()` calls `let _ = server.rotate_ticket_key(sym);` once at boot (`main.rs:781`), and neither `run_event_loop` nor `run_event_loop_acme` nor `BaoWebServer` ever rotates `ticket_key` again.
  2. Every full TLS 1.3 handshake encrypts a `NewSessionTicket` via AES-128-GCM using a random 96-bit nonce (`handshake.rs:1054-1067`) under this single static `ticket_key` with **no invocation counter**. Exceeding NIST SP 800-38D §8.3's $2^{32}$ bound risks a 96-bit nonce collision, which under AES-GCM immediately leaks the GHASH subkey $H$, allowing arbitrary ticket forgery and plaintext PSK recovery.
  3. Because `ticket_key` is never rotated for the entire device uptime, a single RAM compromise exposes every session ticket ever issued since boot, eliminating forward secrecy for resumed sessions.
  4. `ServerConfig` (`tls-slim/src/lib.rs:116-123`) derives `Clone, Copy` and holds `pub ticket_key: Option<[u8; 16]>` by value, copying the raw 16-byte key onto the stack on every handshake (`bao-server/src/lib.rs:1145`) without zeroization; `BaoWebServer::ticket_key` is also never zeroized on overwrite or `Drop`.
- **Minimal Exact Fix**:
  1. Track `ticket_key_issued_count: u64` and `ticket_key_rotated_ms: u64` in `BaoWebServer` (optionally retaining `prev_ticket_key` for one grace window matching BoringSSL `ssl/ssl_session.cc:305-311`). Rotate `ticket_key` automatically in `BaoWebServer` (or `bao1x-httpd` event loops) whenever elapsed time `>= 24h` OR `ticket_key_issued_count >= (1 << 20)` (well below NIST SP 800-38D §8.3's $2^{32}$ cap), OR construct the 96-bit GCM nonce deterministically as `[4-byte random salt || 8-byte monotonic counter]` per ticket key so nonce reuse is structurally impossible.
  2. Change `ServerConfig<'a>::ticket_key` to `Option<&'a [u8; 16]>` (eliminating per-handshake stack copies) and zeroize `BaoWebServer::ticket_key` (and `key` temporary) in `rotate_ticket_key`, `set_ticket_key`, and `impl Drop for BaoWebServer`.

---

### [MEDIUM] `XAUD-03-03`: Zero Periodic Hardware TRNG Reseeding Across Firmware DRBGs & Unenforced `MAX_RESEED_COUNT` in `Aes128CtrDrbg`

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:831-841, 961-1165, 1202-1210, 1228, 1304`
  - `crates/bao1x-zkne-sym/src/lib.rs:154-177, 211-218`
- **BoringSSL & NIST Reference**:
  - BoringSSL `crypto/fipsmodule/rand/ctrdrbg.cc.inc:329-332` (`if (drbg->reseed_counter > kMaxReseedCount) { return 0; }` per NIST SP 800-90Ar1 §10.2.1.5.1).
  - BoringSSL `crypto/fipsmodule/rand/rand.cc.inc:163-171, 184` (reseeds thread-local DRBGs every `kReseedInterval = 4096` calls and periodically reseeds the core DRBG from hardware/OS entropy).
- **Failure / Exploit Scenario**:
  1. All three firmware `Aes128CtrDrbg` instances (`sym`, `PkeEphemeralX25519::rng`, and `ACME_SYM_STORAGE`) are seeded once at boot from a single 512-bit SCE TRNG capture (`main.rs:1182`) and are **never reseeded** during runtime. While `ratchet()` provides backtracking resistance, the lack of periodic TRNG reseeding provides **zero break-in recovery (post-compromise security)**: any transient memory disclosure of a DRBG state allows predicting all future outputs (TLS `server_random`, ephemeral X25519 keys, ticket nonces, ACME TLS client nonces) indefinitely until reboot.
  2. In `crates/bao1x-zkne-sym/src/lib.rs:154-177, 214`, `Aes128CtrDrbg` defines `MAX_RESEED_COUNT = 1 << 48` and `needs_reseed()`, but `fill_random()` and `RngSource::fill_bytes()` never check `needs_reseed()` and saturate `reseed_counter` instead of failing closed as required by NIST SP 800-90Ar1 §10.2.1.5.1 and BoringSSL.
- **Minimal Exact Fix**:
  1. In `bins/bao1x-httpd/src/main.rs` (`run_event_loop` and `run_event_loop_acme`), add a periodic TRNG reseed timer (e.g., every 1 hour or 4,096 generate calls) that calls `collect_trng_seed_512()`, feeds fresh 512-bit entropy into `sym.rng_mut().reseed_512(&fresh)` (plus a `reseed_512` method on `PkeEphemeralX25519` and on `ACME_SYM_STORAGE`), and immediately wipes the temporary seed buffer.
  2. In `crates/bao1x-zkne-sym/src/lib.rs:214` (`impl RngSource for Aes128CtrDrbg`), check `if self.needs_reseed() { return Err(CryptoError::HardwareFault); }` before calling `self.fill_random(out)`.

---

### [MEDIUM] `XAUD-03-04`: `BaoWebServer` Silently Swallows `encrypt_key_update` Errors & Lifetime `MAX_PEER_KEY_UPDATES = 4` Breaks Long-Lived Rekeying Clients

- **Locations**:
  - `crates/bao-server/src/lib.rs:1479-1506`
  - `crates/tls-slim/src/lib.rs:28, 345-348, 385-388`
- **BoringSSL & RFC Reference**:
  - BoringSSL `ssl/tls13_both.cc:733-736` (aborts the connection if sending the `KeyUpdate` acknowledgment fails) and `ssl/tls13_both.cc:747-757` (resets `key_update_count = 0` when non-KeyUpdate traffic is processed, preventing DoS floods without capping legitimate long-lived rekeying).
  - RFC 8446 §4.6.3 (receiver MUST send a `KeyUpdate` with `update_not_requested` prior to sending any further application data when `update_requested` is received).
- **Failure / Exploit Scenario**:
  1. In `crates/bao-server/src/lib.rs:1487-1490`, `state.conn.encrypt_key_update(false, &mut self.record_scratch.buf, sym).ok()` silently discards any `Err(...)` (e.g., `SequenceOverflow`, `CryptoBusy`, `UnexpectedMessage`), leaving the connection open without sending the mandatory `KeyUpdate` reply or updating server traffic keys.
  2. In `crates/tls-slim/src/lib.rs:385-388`, `self.key_updates_rx` is incremented monotonically and never reset on application data; with `MAX_PEER_KEY_UPDATES = 4`, any compliant long-lived client (such as `rustls` with `confidentiality_limit = 1 << 23`) that legitimately rotates keys 5 times over a long session is terminated with `UnexpectedMessage`.
- **Minimal Exact Fix**:
  1. In `crates/bao-server/src/lib.rs:1485-1505`, handle `Err(_)` from `encrypt_key_update` by calling `self.abort_established(idx); return;`.
  2. In `crates/tls-slim/src/lib.rs:345` (`CT_APPLICATION_DATA` branch when `pt_len > 0`), reset `self.key_updates_rx = 0;` so `MAX_PEER_KEY_UPDATES` still blocks consecutive `KeyUpdate` DoS floods (matching BoringSSL) while permitting legitimate long-lived key rotation.

---

### [LOW] `XAUD-03-05`: Alert-Code Divergence on Short Encrypted Records (`rec_len < 17`) in `tls-slim` vs BoringSSL

- **Locations**:
  - `crates/tls-slim/src/lib.rs:283-285`
  - `crates/tls-slim/src/handshake.rs:289-294, 787-789`
- **BoringSSL Reference**:
  - BoringSSL `ssl/tls_record.cc:182-193, 220-225`: `Open()` returns `SSL_AD_BAD_RECORD_MAC` (20) for any record shorter than the 16-byte tag (`rec_len < 16`) and for any 16-byte record whose tag fails verification; only an authenticated 0-byte inner plaintext yields `SSL_AD_DECRYPT_ERROR` (51) (or `unexpected_message` per RFC 8446 §5.4).
- **Failure / Exploit Scenario**:
  `EstablishedConn::decrypt_record` (`tls-slim/src/lib.rs:283-285`) rejects `rec_len < 17` with `TlsError::DecodeError` (50) instead of `BadRecordMac` (20), while `HandshakeSlot::feed_wire_inner` (`handshake.rs:292-294`) rejects `rlen == 16` with `DecryptError` (51) before verifying the AEAD tag. Although record length is public on the wire (no secret leak), this creates inconsistent alert codes between handshake and established phases and diverges from BoringSSL.
- **Minimal Exact Fix**:
  In both `EstablishedConn::decrypt_record` and `HandshakeSlot`, reject `rec_len < 16` with `TlsError::BadRecordMac`, and allow `rec_len == 16` (`ct_len == 0`) to pass through `aes128_gcm_decrypt_in_place` so forged 16-byte records return `BadRecordMac` and only tag-authenticated empty inner plaintexts are rejected by `strip_inner_plaintext`.

---

### [LOW] `XAUD-03-06`: Residual Stack/Scratch Secret Zeroization Gaps Across `bao1x-httpd`, `tls-slim`, `bao-server`, and `bao1x-acme-net`

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:976-981, 1166-1179` (`collect_trng_seed_512` leaves raw TRNG `words: [u32; 16]` unzeroized; `condition_words_512` leaves `raw: [u8; 68]`, `h1`, `h2` unzeroized on the stack)
  - `crates/tls-slim/src/handshake.rs:441, 811-838, 1017-1026` (`process_client_finished` leaves decrypted `scratch.buf[..ct_len]` and expected `verify_data` unzeroized on early error returns/exit; `process_client_hello` leaves mismatched PSK binder `expected` unzeroized; `clear_secrets()` omits `self.transcript.zeroize()`)
  - `crates/bao1x-acme-net/src/tls_provider.rs:190-200` (`HmacSha256Key::sign_concat` leaves stack copy `out: [u8; 32]` — holding HKDF-derived TLS 1.3 secrets — unzeroized after `HmacTag::new(&out)`)
  - `crates/bao-server/src/lib.rs:1467-1476` (shared `self.record_scratch.buf[..len]` retains decrypted HTTP plaintext from one connection until overwritten by a larger record from another connection)
- **BoringSSL Reference**:
  - BoringSSL `crypto/mem.cc` (`OPENSSL_cleanse` on all key-material and entropy temporaries before stack frame return).
- **Minimal Exact Fix**:
  - In `bins/bao1x-httpd/src/crypto.rs`: zeroize `words` after `condition_words_512(&words)`, and zeroize `raw`, `h1`, `h2` before returning from `condition_words_512`.
  - In `crates/tls-slim/src/handshake.rs`: zeroize `scratch.buf[..ct_len]` and `expected` on all exit paths in `process_client_finished`, zeroize `expected` on binder mismatch in `process_client_hello`, and call `self.transcript.zeroize()` in `HandshakeSlot::clear_secrets()`.
  - In `crates/bao1x-acme-net/src/tls_provider.rs:198-200`: `let mut out: [u8; 32] = ...; let tag = HmacTag::new(&out); out.zeroize(); tag`.
  - In `crates/bao-server/src/lib.rs:1476`: zeroize `self.record_scratch.buf[..len]` immediately after `handle_decrypted_http` finishes reading it.
