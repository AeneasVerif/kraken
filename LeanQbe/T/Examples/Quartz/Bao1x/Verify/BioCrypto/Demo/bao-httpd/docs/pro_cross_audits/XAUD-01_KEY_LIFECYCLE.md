# XAUD-01: Cross-Boundary Handshake Key Lifecycle, Secret Derivation & Zeroization Audit

**Auditor**: XAUD-01 (Cross-Boundary Crypto Auditor)
**Scope**: End-to-end secret byte lifecycle across:
- `bins/bao1x-httpd/src/{main,crypto,cert,key_persist}.rs`
- `crates/bao1x-zkne-sym/src/{lib,aes128,gcm,ghash,sha256}.rs`
- `crates/bao1x-p256-bio/src/{lib,engine,hal,rfc6979}.rs`
- `crates/tls-slim/src/{lib,handshake,parse,sha256}.rs`
- `crates/bao-server/src/{lib,conn,cert,config}.rs` (+ `bao-sim-host/src/net_pool.rs`, `bao1x-boot-rt/src/lib.rs`, `bao1x-rram-vault/src/{keyvault,signer}.rs`)

**Lifecycle Paths Traced**: Normal boot & handshake, error paths, slowloris/PKE/BIO timeouts, >85% LRU eviction, and soft reboot (`teardown_and_reboot` / `soft_reboot_to_boot1`).
**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`).

---

## Executive Summary

| Severity | Count | Findings |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 2 | `XAUD-01-H01`, `XAUD-01-H02` |
| **MEDIUM** | 3 | `XAUD-01-M01`, `XAUD-01-M02`, `XAUD-01-M03` |
| **LOW** | 4 | `XAUD-01-L01`, `XAUD-01-L02`, `XAUD-01-L03`, `XAUD-01-L04` |

### Positive Highlights (Verified Clean)
- **`crates/bao1x-zkne-sym`**: Exemplary zeroization hygiene (`Aes128Key`, `Aes128CtrDrbg`, `CtBmulKey`, `BioGhashKey`, `Sha256`, `hmac_sha256`, and RV32 `Zkne` inline asm Round 9/10 register scrubbing).
- **TLS 1.3 Key Schedule Math (`crates/tls-slim/src/handshake.rs` & `sha256.rs`)**: HKDF-Extract/Expand-Label, transcript hashes (`th_sh`, `th_cert`, `th_cv`, `th_sf`, `th_cf`), `KeyUpdate` ratcheting, constant-time MAC/tag checks (`subtle::ConstantTimeEq`), and RFC 7748 all-zero X25519 rejection match RFC 8446 & BoringSSL.
- **LRU Eviction & Handshake Timeout Reconciliation (`crates/bao-server/src/lib.rs:867-912`)**: `reconcile_https_slots` reliably cancels in-flight X25519 and P-256 jobs and drops `EstablishedConn` (triggering `EstablishedConn::drop` key zeroization) whenever `TcpPool` reaps or LRU-evicts a socket.

---

## End-to-End Secret Flow Matrix

| Secret Material | Origin | Consumers Across Crates | Normal Drop / Completion | Error / Timeout / Eviction | Soft Reboot (`SFR_RCURST0`) |
|---|---|---|---|---|---|
| Raw SCE TRNG words (`512 b`) | `crypto.rs:973` | `condition_words_512` -> `sym_seed` | `sym_seed` wiped (`main.rs:1203`); **stack `words`/`raw`/`h1`/`h2` NOT wiped** (`L01`) | `words` not wiped on health-check fail (`L01`) | N/A (boot stack) |
| DRBG state (`sym`, `x25519.rng`, `acme_sym`) | `main.rs:1202, 835` | `bao1x-zkne-sym`, `PkeEphemeralX25519` | Ratchets on every `fill_random()`; `Drop` wipes; **never reseeded** (`L03`) | `x25519_seed` leaked on error reboot (`H02`) | **Persists in `.bss` / stack across reset** (`H02`) |
| Leaf & ACME P-256 Private Key `d` | `key_persist.rs:53` (RRAM `"BKV1"`) | `BioP256SignEngine`, `SwP256Signer`, BIO FIFOs & IMEM stack | `sk` wiped (`main.rs:643, 680`); `Drop` wipes CPU RAM | `sk` skipped on panic/reboot (`H02`); **BIO stack SRAM not scrubbed on cancel/drop** (`M03`) | **Persists in `P256_STORAGE` / `ACME_ACCT_SIGNER_STORAGE` / BIO SRAM** (`H02`, `M03`) |
| ECDSA Nonce `k` & `HedgeDrbg` | `engine.rs:586` (`rfc6979.rs`) | `BioP256SignEngine` -> BIO FIFO0 -> BIO stack | `k_be`/`k_le`/`Rfc6979Drbg` wiped on CPU | **BIO core stack SRAM retains `k` & `d` on active `cancel_sign`** (`M03`) | **Persists in BIO SRAM / `P256_STORAGE`** (`H02`, `M03`) |
| X25519 Ephemeral `sk` & Shared Secret `ss` | `crypto.rs:858` (`PkeEphemeralX25519`) | `HandshakeSlot` -> `hkdf_extract` | `pool_sk` wiped on pop; `server_sk`/`shared_secret` wiped | **`ActivePkeOp::PoolRefill.sk`, cancelled `res`, early-`?` `sk` not wiped; `CancelledRunning` slot leak** (`M01`) | **Persists in `X25519_STORAGE.pool_sk`** (`H02`) |
| TLS 1.3 Handshake/Master/App Secrets | `handshake.rs:437, 638-647, 759` | `HandshakeSlot` -> `EstablishedConn` | `clear_secrets()` on `Complete`; `EstablishedConn::drop` wipes | **`early_secret`/`server_hs_secret` linger; `psk_selected` stack copy; `transcript` & `RecordScratch` gaps** (`M02`) | **Persists in `SERVER_STORAGE`** (`H02`) |
| Session Ticket Key (`16 B`) | `main.rs:781` -> `BaoWebServer::ticket_key` | `BaoWebServer` -> `tls_slim::ServerConfig` -> `NewSessionTicket` | **Never rotated; `allow_psk_ke: true` default; `Copy` onto stack every tick; `Debug` leak; no `Drop` wipe** (`H01`) | Never zeroized on `rotate_ticket_key` / `set_ticket_key` (`H01`) | **Persists in `SERVER_STORAGE`** (`H01`, `H02`) |

---

## Detailed Findings

### [HIGH] XAUD-01-H01: Cross-Boundary Forward-Secrecy Downgrade (`allow_psk_ke: true`) Compounded by Unrotated, Unzeroized `ticket_key`

- **Locations**:
  - `crates/bao-server/src/config.rs:143` (`BaoServerConfig::default()` sets `allow_psk_ke: true`, silently overriding `tls_slim::ServerConfig::new()`'s safe default `allow_psk_ke: false` at `crates/tls-slim/src/lib.rs:140`)
  - `bins/bao1x-httpd/src/main.rs:725, 781` (`init_server` uses `BaoServerConfig::default()`; `install_boot_cert` calls `server.rotate_ticket_key(sym)` once at boot, and `run_event_loop` / `run_event_loop_acme` never rotate it thereafter)
  - `crates/bao-server/src/lib.rs:105, 241-251` (`BaoWebServer` has no `Drop` implementation to zeroize `ticket_key`; `rotate_ticket_key` and `set_ticket_key` overwrite `self.ticket_key` without zeroizing the old key or stack local `key`)
  - `crates/bao-server/src/config.rs:57, 94` (`BaoServerConfig` derives `Debug` with raw `pub ticket_key: Option<[u8; 16]>` and has no `Drop`)
  - `crates/tls-slim/src/lib.rs:116, 123` (`ServerConfig` derives `Copy` with by-value `ticket_key: Option<[u8; 16]>`, copied onto the stack on every `drive_handshake()` call at `crates/bao-server/src/lib.rs:1145` and never zeroized)
- **BoringSSL Reference**:
  - `ssl/extensions.cc:2285` & `ssl/internal.h:3591`: BoringSSL only defines `SSL_PSK_DHE_KE` (`0x1`) and refuses non-DHE `psk_ke` (`0x0`) resumption to preserve Forward Secrecy.
  - `ssl/ssl_session.cc:276-323`: `ssl_ctx_rotate_ticket_encryption_key` automatically rotates ticket keys every `SSL_DEFAULT_TICKET_KEY_ROTATION_INTERVAL` (48 h) and drops expired `ticket_key_prev` via `OPENSSL_free` (`crypto/mem.cc:261`, which calls `OPENSSL_cleanse`).
- **Concrete Failure / Exploit Scenario**:
  1. A client resumes a TLS 1.3 session offering `psk_ke` (`0x00`) without an X25519 `key_share`. Because `bao-server` silently flipped `tls-slim`'s `allow_psk_ke` default to `true`, `tls-slim/src/handshake.rs:452-455, 532-534` accepts the handshake with `shared_secret = [0u8; 32]` (no ECDHE forward secrecy).
  2. Because `bao1x-httpd` never rotates `ticket_key` after boot and never zeroizes it on drop or soft reboot (`XAUD-01-H02`), any subsequent compromise of `ticket_key` (via SRAM persistence across soft reboot to `boot1` REPL, stack disclosure from unzeroized `tls_cfg` copies, or debug logging of `BaoServerConfig`) allows passive decryption of all recorded `psk_ke`-resumed traffic from the entire boot uptime.
- **Minimal Exact Fix**:
  1. In `crates/bao-server/src/config.rs:143`, set `allow_psk_ke: false` (matching `tls-slim` and BoringSSL).
  2. Change `tls_slim::ServerConfig<'a>::ticket_key` (`crates/tls-slim/src/lib.rs:123`) from `Option<[u8; 16]>` to `Option<&'a [u8; 16]>` so the ticket key is borrowed by reference rather than copied onto the stack every tick.
  3. Implement `Drop` for `BaoWebServer` and `BaoServerConfig` to volatile-zeroize `ticket_key`, zeroize the old key and stack temporary in `rotate_ticket_key()` / `set_ticket_key()`, and implement manual `Debug` for `BaoServerConfig` redacting `ticket_key`.
  4. In `bins/bao1x-httpd/src/main.rs` (`run_event_loop` & `run_event_loop_acme`), periodically call `server.rotate_ticket_key(sym)` (e.g. every `ticket_lifetime_secs`, or maintain a current/prev pair as in BoringSSL `ssl_session.cc:276-323`).

---

### [HIGH] XAUD-01-H02: Zero Secret Zeroization Across `teardown_and_reboot()` / `soft_reboot_to_boot1()` (All Static `.bss` Keys & Hardware SRAM Persist Across Warm Reset)

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:196-209`: All long-lived cryptographic engines live in `static mut MaybeUninit<T>` (`X25519_STORAGE`, `P256_STORAGE`, `SERVER_STORAGE`, `ACME_SYM_STORAGE`, `ACME_ACCT_SIGNER_STORAGE`) whose `Drop` impls are never executed.
  - `bins/bao1x-httpd/src/main.rs:306-315, 371-381, 432-441, 980-983, 1069-1072`: `teardown_and_reboot()` flushes USB and calls `soft_reboot_to_boot1()` directly without dropping or scrubbing any crypto storage, `sym`, SCERAM, or BIO SRAM.
  - `bins/bao1x-httpd/src/main.rs:553, 563, 639, 641, 678-680, 1208-1210`: Boot error paths invoke `soft_reboot_to_boot1()` / `teardown_and_reboot()` before `wipe_bytes(&mut sk)`, `wipe_bytes(&mut hedge_seed)`, or `wipe_bytes(&mut x25519_seed)` execute.
  - `crates/bao1x-boot-rt/src/lib.rs:188-200`: `soft_reboot_to_boot1()` writes `SYSCTRL.SFR_RCURST0 = 0x55AA` without clearing SRAM.
- **BoringSSL Reference**:
  - `crypto/mem.cc:247-262, 307-316`: BoringSSL unconditionally cleanses secret memory via `OPENSSL_cleanse` before releasing ownership or shutting down contexts.
- **Concrete Failure / Exploit Scenario**:
  On Baochip-1x, `SFR_RCURST0 = 0x55AA` performs a warm SoC reset that retains on-chip SRAM contents and lands in `boot1` UF2 + USB CDC REPL. When a remote reboot (`transport_reboot_requested`) or boot-time fault triggers `teardown_and_reboot()` / `soft_reboot_to_boot1()`, the long-term P-256 leaf key (`priv_be`, `priv_le_words` in `P256_STORAGE`), ACME account private key (`ACME_ACCT_SIGNER_STORAGE`), 16 precomputed X25519 ephemeral private keys (`X25519_STORAGE.pool_sk`), DRBG states (`sym`, `ACME_SYM_STORAGE`, `x25519.rng`), `BaoWebServer::ticket_key`, and up to 128 active `EstablishedConn` traffic secrets (`SERVER_STORAGE`) all remain intact in SRAM after reset.
- **Minimal Exact Fix**:
  1. Add an explicit `wipe_all_crypto_before_reboot()` helper in `bins/bao1x-httpd/src/main.rs` called by `teardown_and_reboot()` (and before `soft_reboot_to_boot1()` in error paths) that tracks initialization flags for each `static mut MaybeUninit<T>` and calls `core::ptr::drop_in_place` on initialized `P256_STORAGE`, `X25519_STORAGE`, `SERVER_STORAGE`, `ACME_ACCT_SIGNER_STORAGE`, `ACME_SYM_STORAGE`, zeroes `sym`, halts/scrubs BIO IMEM/stack SRAM (`0x5012_5000..0x5012_9000`), and triggers `SCE_RESETRAM = 0xA5` (`wait_ramclr`).
  2. In `init_p256_signer` (`main.rs:636-643`) and `init_acme_account_signer` (`main.rs:678-680`), return `Result` from `construct_p256_signer` so `wipe_bytes(&mut sk)` and `wipe_bytes(&mut hedge_seed)` execute unconditionally before rebooting on error.

---

### [MEDIUM] XAUD-01-M01: `PkeEphemeralX25519` Secret Zeroization Gaps & `CancelledRunning` Slot Leak

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:740, 761, 797`: `let op = core::mem::replace(&mut self.active, ActivePkeOp::Idle);` on `#[derive(Clone, Copy)] enum ActivePkeOp`. Replacing with `Idle` only overwrites the enum discriminant, leaving the 32-byte `PoolRefill { sk }` secret intact in `self.active`'s memory (unlike `Drop` at `crypto.rs:615-618`, which wipes `sk` in place first).
  - `bins/bao1x-httpd/src/crypto.rs:762, 769-770`: In `complete_active_op`, when `slot.state == PkeSlotState::CancelledRunning`, `res` (holding `Ok([u8; 32])`, the computed X25519 shared secret) is discarded on the stack without being wiped.
  - `bins/bao1x-httpd/src/crypto.rs:800-805`: In `drain_active_blocking` timeout recovery, `ActivePkeOp::Handshake` sets `slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault))` without checking `if slot.state == PkeSlotState::CancelledRunning` (unlike `reap_or_timeout` at `747-751`). Because a cancelled job is never polled again, the `PkeJobSlot` is permanently leaked.
  - `bins/bao1x-httpd/src/crypto.rs:677, 874`: In `warm_pool` and `generate_ephemeral` (pool-miss path), `let pk = Self::run_blocking_once(&mut self.hw, &sk, &X25519_BASEPOINT)?;` returns early on hardware fault without calling `wipe_32(&mut sk)`.
- **BoringSSL Reference**:
  - `ssl/tls13_server.cc:123-143` & `crypto/mem.cc:307`: Ephemeral ECDHE private scalars and shared secrets are cleansed unconditionally on all normal, cancel, and error exits.
- **Concrete Failure / Exploit Scenario**:
  1. Every background `PoolRefill` completion leaves its 32-byte X25519 private key in `self.active`'s inactive enum bytes until the next `PoolRefill` overwrites it.
  2. If a handshake times out while `PkeEphemeralX25519` is computing its X25519 shared secret (`CancelledRunning`) and `drain_active_blocking` hits a PKE hang, the slot is permanently leaked; 24 such events wedge the entire X25519 queue (`X25519_QUEUE_CAP = 24`).
- **Minimal Exact Fix**:
  1. Remove `Copy` from `ActivePkeOp` (or wipe `sk` in place via `if let ActivePkeOp::PoolRefill { ref mut sk, .. } = self.active { wipe_32(sk); }` before `self.active = ActivePkeOp::Idle` in `reap_or_timeout`, `complete_active_op`, and `drain_active_blocking`).
  2. In `complete_active_op`, wipe `if let Ok(ref mut ss) = res { wipe_32(ss); }` when `slot.state == PkeSlotState::CancelledRunning` or `op` is `Idle`.
  3. In `drain_active_blocking` (`crypto.rs:804`), mirror `reap_or_timeout`: `if slot.state == PkeSlotState::CancelledRunning { slot.clear(); } else { slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault)); }`.
  4. In `warm_pool` (`677`) and `generate_ephemeral` (`874`), match `run_blocking_once` without `?` so `wipe_32(&mut sk)` runs on `Err`.

---

### [MEDIUM] XAUD-01-M02: `HandshakeSlot` Secret Lifetime / Stack-Copy Gaps & Unzeroized Plaintext Scratch Buffers

- **Locations**:
  - `crates/tls-slim/src/handshake.rs:638-648, 762-776`: `self.early_secret` is not zeroized after `derived_early` / `hs_secret` are derived (`638-641`), and `self.server_hs_secret` is not zeroized after `emit_server_flight` encrypts the server flight (`774-776`). Both linger in `HandshakeSlot` for the entire client RTT waiting for `ClientFinished`.
  - `crates/tls-slim/src/handshake.rs:419, 449, 453, 462-464`: `psk_selected: Option<(u16, [u8; 32], bool)>` is `Copy`. At line 462, `if let Some((idx, mut early, use_dhe)) = psk_selected` copies the 32-byte `early_secret` out and only zeroizes the local `early` copy, leaving the original 32-byte `early_secret` unzeroized inside `psk_selected` on the stack.
  - `crates/tls-slim/src/handshake.rs:1017-1026`: `HandshakeSlot::clear_secrets()` does not call `self.transcript.zeroize()` (even though `Sha256::zeroize` was specifically added in `crates/tls-slim/src/sha256.rs:71`).
  - `crates/tls-slim/src/handshake.rs:811-838` & `crates/tls-slim/src/lib.rs:355-409`: Decrypted handshake/alert/KeyUpdate plaintext in `scratch.buf[..ct_len]` is not zeroized on early error returns or after consumption.
  - `crates/bao-server/src/lib.rs:1445-1477` & `crates/bao-server/src/conn.rs:230-245`: Decrypted HTTP request plaintext in `record_scratch.buf[..len]` is never zeroized after `handle_decrypted_http()`, and `EstablishedState` does not zeroize `rx_http` or `TxStream::Dynamic` when dropped on close, timeout, or LRU eviction (returning unzeroized HTTP plaintext to `CappedSlabArena`).
- **BoringSSL Reference**:
  - `ssl/tls13_enc.cc:143-148`: BoringSSL advances `hs->secret` in place so `early_secret` is immediately overwritten when transitioning to `handshake_secret` and `master_secret`.
  - `crypto/mem.cc:247-262`: `OPENSSL_free` unconditionally calls `OPENSSL_cleanse` on all freed buffers before returning memory to the allocator.
- **Concrete Failure / Exploit Scenario**:
  1. During the network RTT between `ServerHello` and `ClientFinished`, a memory disclosure exposes `early_secret` and `server_hs_secret` even though neither is needed again.
  2. On PSK resumption, `early_secret` remains on the stack in `psk_selected` after `process_client_hello` returns.
  3. After serving an authenticated HTTPS request (e.g. containing cookies/tokens) or after LRU eviction, decrypted HTTP plaintext remains in `record_scratch` and freed `CappedSlabArena` slabs.
- **Minimal Exact Fix**:
  1. In `crates/tls-slim/src/handshake.rs:641`, add `zeroize(&mut self.early_secret);`; in `emit_server_flight` (`774`), add `zeroize(&mut self.server_hs_secret);`.
  2. In `process_client_hello` (`462`), use `if let Some((idx, ref mut early, use_dhe)) = psk_selected` so `zeroize(early)` wipes `psk_selected` in place.
  3. In `HandshakeSlot::clear_secrets()` (`1017-1026`), add `self.transcript.zeroize();`.
  4. Zeroize `scratch.buf[..ct_len]` on all return paths of `process_client_finished`, `CT_ALERT`/`CT_HANDSHAKE` in `decrypt_record`, and after `handle_decrypted_http` in `bao-server/src/lib.rs:1476`.
  5. Implement `Drop` for `EstablishedState` (`crates/bao-server/src/conn.rs:230`) to zeroize `self.rx_http` and `TxStream::Dynamic { data, .. }`.

---

### [MEDIUM] XAUD-01-M03: BIO Core IMEM/Stack SRAM Not Scrubbed on Active Cancellation (`cancel_sign`) or `BioP256SignEngine::drop()`

- **Locations**:
  - `crates/bao1x-p256-bio/src/hal.rs:374-377`: `MmioBioP256Transport::stop_cores()` halts the BIO cores and clears FIFOs/events, but never scrubs BIO core stack SRAM (`0x5012_5000..0x5012_9000`).
  - `crates/bao1x-p256-bio/src/engine.rs:222-233, 959-964`: Both `BioP256SignEngine::drop()` and active-job `cancel_sign()` call `stop_cores()` while the BIO cores may be mid-execution of P-256 ECDSA signing (holding the long-term leaf private key `d` and ephemeral nonce `k` in BIO core stack SRAM).
- **BoringSSL Reference**:
  - `crypto/fipsmodule/ecdsa/ecdsa.cc.inc` / `crypto/mem.cc:307`: All ECDSA signing intermediates (`k`, `k_inv`, `d`) are unconditionally cleansed on both normal completion and error/abort paths.
- **Concrete Failure / Exploit Scenario**:
  When a TLS handshake is timed out (3 s slowloris), LRU-evicted, or aborted mid-P-256-signing, `cancel_sign()` halts the BIO cores before the BIO kernel's own epilogue can scrub its stack. Both the long-term P-256 leaf private scalar `d` and the RFC 6979 nonce `k` remain in BIO IMEM/stack SRAM (`0x5012_5000..0x5012_9000`) until another signing job overwrites them, or indefinitely on `Drop` / soft reboot.
- **Minimal Exact Fix**:
  Add a `scrub_core_stacks(&mut self, core_mask: u8)` method (or full IMEM scrub on `Drop` + stack-region scrub on mid-op halt in `stop_cores` / `cancel_sign` that zeroes the stack words above the loaded binary image, and invalidates `self.loaded = LoadedBioP256Program::None` on `Drop` after scrubbing all 4 KiB per core).

---

### [LOW] XAUD-01-L01: Raw TRNG Entropy & Conditioning Stack Buffers Not Zeroized

- **Locations**:
  - `bins/bao1x-httpd/src/crypto.rs:973-984` (`collect_trng_seed_512`: `words` returned by `try_trng_fifo5_16w` / `try_trng_raw_buf_16w` is never wiped)
  - `bins/bao1x-httpd/src/crypto.rs:1071-1088, 1128-1163` (`words` not wiped on health-check failure)
  - `bins/bao1x-httpd/src/crypto.rs:1166-1179` (`condition_words_512`: `raw: [u8; 68]`, `h1: [u8; 32]`, `h2: [u8; 32]` never wiped)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/rand/rand.cc.inc:428-445` / `crypto/mem.cc:307` (`OPENSSL_cleanse` on seed buffers).
- **Concrete Failure Scenario**: Raw hardware TRNG seed bytes and both halves of the conditioned 512-bit root seed remain on the boot stack until overwritten.
- **Minimal Exact Fix**: Volatile-zeroize `words`, `raw`, `h1`, and `h2` (using `zeroize::Zeroize` or `wipe_32` + `compiler_fence`) before returning from `try_trng_*`, `collect_trng_seed_512`, and `condition_words_512`.

---

### [LOW] XAUD-01-L02: `key_persist::wipe_bytes` Missing `compiler_fence(Ordering::SeqCst)` and Early-Return `raw` Wipe Gap

- **Locations**:
  - `bins/bao1x-httpd/src/key_persist.rs:32-36`: `wipe_bytes()` uses `write_volatile` without `core::sync::atomic::compiler_fence(Ordering::SeqCst)` (unlike `crypto.rs:118` and `zeroize::Zeroize`).
  - `bins/bao1x-httpd/src/key_persist.rs:64-66`: Early `?` return on `kv.region().read_bytes(slot.offset(), &mut raw)` skips `wipe_bytes(&mut raw)`.
  - `bins/bao1x-httpd/src/key_persist.rs:76`: Uses non-constant-time `expected_sum != raw[OFF_SUM..OFF_SUM + 32]` (whereas `bao1x-rram-vault/src/keyvault.rs:178` uses `subtle::ConstantTimeEq`).
- **BoringSSL Reference**:
  - `crypto/mem.cc:307-316` (`OPENSSL_cleanse` includes a compiler memory barrier).
- **Minimal Exact Fix**: Delegate `wipe_bytes` to `bao1x_zkne_sym::zeroize_bytes(buf)` (or add `compiler_fence(Ordering::SeqCst)`), wipe `raw` on `read_bytes` error, and use `subtle::ConstantTimeEq` for the SHA-256 integrity comparison.

---

### [LOW] XAUD-01-L03: No Periodic TRNG Reseeding of `Aes128CtrDrbg` or `HedgeDrbg` After Boot

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:977-1042, 1066-1165`: `sym`, `x25519.rng`, `acme_sym`, and `p256.hedge` are seeded once at boot; `Aes128CtrDrbg::reseed_512()` and `BioP256SignEngine::reseed_hedge()` are never invoked during uptime.
- **BoringSSL Reference**:
  - `crypto/fipsmodule/rand/rand.cc.inc:164-166, 428-440` (periodic reseeding from hardware entropy for post-compromise security).
- **Minimal Exact Fix**: Periodically collect 512 bits from `collect_trng_seed_512()` (e.g. hourly when PKE is idle, avoiding SCE contention) and feed `sym.rng_mut().reseed_512(...)` and `p256.reseed_hedge(...)`.

---

### [LOW] XAUD-01-L04: `EstablishedConn` Keys Retained During `SlotPhase::Closing` & `abort_handshake_error` Ignores `TlsError::alert_to_send()`

- **Locations**:
  - `crates/bao-server/src/lib.rs:887-889, 1298-1302, 1841-1870`: Once `maybe_send_close_notify` sends `close_notify` and sets `state.closing = true`, `drive_established` returns immediately at line 1299 and never uses `state.conn` again — yet `EstablishedConn` (holding all 6 traffic key/IV/secret arrays) stays alive in `https_slots[idx]` until `SlotPhase::Closing` finishes or times out (`closing_timeout_ms`).
  - `crates/bao-server/src/lib.rs:1248-1259`: `abort_handshake_error` calls `tls_err.alert_description()` instead of `if let Some(desc) = tls_err.alert_to_send()`, sending a fatal `internal_error` alert even in response to `TlsError::PeerAlert`.
- **BoringSSL Reference**:
  - `ssl/tls_record.cc:493`: Never send a fatal alert in response to a peer alert.
- **Minimal Exact Fix**:
  1. Immediately drop `EstablishedState` (replacing `self.https_slots[idx]` with `HttpsSlotState::Empty` and decrementing `active_large_streams` if set) once `maybe_send_close_notify` has enqueued `close_notify` and called `finish_and_close` / `sock.close()`.
  2. In `abort_handshake_error` (`crates/bao-server/src/lib.rs:1248`), gate alert transmission on `if !flight_sent && let Some(desc) = tls_err.alert_to_send()`.
