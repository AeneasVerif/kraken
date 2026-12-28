# XAUD-01-03-04-R3: Wave-3 Final Convergence Re-Audit — Cross-Boundary Key Lifecycle, AEAD/DRBG & Asymmetric/HW Crypto

**Auditor**: XAUD-01-03-04-R3 (Wave-3 Final Convergence Re-Auditor)
**Scope (Strictly Read-Only)**:
- Wave-2 finding remediation verification (`XAUD-R2-01`..`XAUD-R2-04`):
  - `bins/bao1x-httpd/src/main.rs` (`scrub_crypto_state_for_reboot`, `SERVER_INITIALIZED`, `ACME_RUNNER_INITIALIZED`, `init_x25519`, `construct_p256_signer`, `periodic_trng_reseed`)
  - `bins/bao1x-httpd/src/crypto.rs` (`pke_clock_init`, `try_trng_fifo5_16w`, `try_trng_raw_buf_16w`)
  - `crates/bao1x-x25519-trng/src/engine.rs` (`BioX25519Engine::poll_x25519`)
- New `OPT-1.3` non-blocking PKE & unified 32-slot crypto pipeline audit:
  - `bins/bao1x-httpd/src/crypto.rs` (`PKE_POOL_CAP = 64`, `X25519_QUEUE_CAP = 32`, `PKE_LOW_POOL_WATERMARK = 4`, `prefer_refill_next`, `PkeEphemeralX25519`)
  - `crates/bao1x-p256-bio/src/engine.rs` (`HardwareBioP256SignEngine<32>`)
  - Cross-boundary callers: `crates/tls-slim/src/{lib,handshake}.rs`, `crates/bao-server/src/{lib,conn}.rs`, `crates/bao1x-acme-net/src/{lib,tls_client,tls_provider}.rs`, `crates/bao1x-zkne-sym/src/lib.rs`, `crates/bao1x-x25519-trng/src/{trng,pool,bio_hal,pke_bench}.rs`

**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`), RFC 8446, RFC 7748, RFC 6979, NIST SP 800-38D, NIST SP 800-90Ar1, Baochip-1x `BLEP-001`..`007` & RTL (`bio_bdma.sv`, `cdc_blinded.v`, `trng.sv`, `lfsr129.v`).

---

## Final Convergence Verdict

**STATUS: CONVERGED (0 CRITICAL / 0 HIGH / 0 significant MEDIUM)**

All 4 Wave-2 findings (`XAUD-R2-01` HIGH, `XAUD-R2-02` MEDIUM, `XAUD-R2-03` MEDIUM, `XAUD-R2-04` MEDIUM) are **VERIFIED RESOLVED**, and the new `OPT-1.3` non-blocking SCE PKE (`PKE_POOL_CAP = 64`, `X25519_QUEUE_CAP = 32`, `prefer_refill_next`) + `HardwareBioP256SignEngine<32>` pipeline introduces **zero CRITICAL, zero HIGH, and zero MEDIUM regressions** in secret zeroization, single-use ephemeral key enforcement, constant-time discipline, or hardware state management.

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 0 | — |
| **HIGH** | 0 | — |
| **MEDIUM** | 0 | — |
| **LOW** | 5 | `XAUD-R3-L01`, `XAUD-R3-L02` (new defense-in-depth on `PkeEphemeralX25519`), `XAUD-R2-L01`, `XAUD-R2-L02`, `XAUD-R2-L03` (carry-over) |
| **INFO** | 2 | `XAUD-R3-I01`, `XAUD-R2-I01` |

---

## Wave-2 Finding Verification Matrix

| Wave-2 ID | Severity | Status | Verified Code Evidence |
|---|---|---|---|
| **`XAUD-R2-01`** | HIGH | **RESOLVED** | `SERVER_INITIALIZED` (`main.rs:207, 884`) and `ACME_RUNNER_INITIALIZED` (`main.rs:217, 1020`) gate `core::ptr::drop_in_place` on `SERVER_STORAGE` and `ACME_RUNNER_STORAGE` (`main.rs:238-246`) **before** `wipe_slot` zeroes `.bss` (`main.rs:248-256`). Verified full recursive `Drop` zeroization across `BaoWebServer::drop` (`bao-server/src/lib.rs:3124-3134`), `EstablishedState`/`TxStream` (`bao-server/src/conn.rs:261-267, 339-344`), `EstablishedConn`/`HandshakeSlot`/`RecordScratch`/`TicketKey` (`tls-slim/src/lib.rs:167-172, 226-230`), and `AcmeNetRunner` -> `TlsClient` -> `Aes128GcmCrypter`/`HmacSha256Key` (`bao1x-acme-net/src/tls_provider.rs:179-183, 248-253`). Hardware SCERAM scrub (`main.rs:288-306`) now writes `SCE_RESETRAM = 0x5A` + `fence iorw, iorw` + bounded `SCE_BUSY_RAMCLR` wait (`200_000` iters) + `fence iorw, iorw`, followed by `SCE_RESETRAM = 0xA5` + `fence iorw, iorw` + bounded `SCE_BUSY_RAMCLR` wait + `fence iorw, iorw`. Matches BoringSSL `crypto/mem.cc:247-262, 307-317`. |
| **`XAUD-R2-02`** | MEDIUM | **RESOLVED** | `pke_clock_init()` (`bins/bao1x-httpd/src/crypto.rs:134-206`) now atomically masks M-mode interrupts via `csrrci {0}, mstatus, 8` (`163`) and conditionally restores `MIE` (`192-195`) across the PLL1 bypass/power-down/re-lock sequence, with hardware `mmio_fence()` (`compiler_fence(SeqCst)` + `fence iorw, iorw`) after every CGU step (`164, 168, 174, 179, 184, 189, 200, 202, 204`). Matches `crates/bao1x-x25519-trng/src/pke_bench.rs:158-218`. |
| **`XAUD-R2-03`** | MEDIUM | **RESOLVED** | `try_trng_raw_buf_16w()` (`bins/bao1x-httpd/src/crypto.rs:1204-1276`) keeps `TRNG_AR = 0xA5` (`rngcore_en = 0`, removing the buggy `0x5A` write that caused `lfsr129` to drain `buf_ready`), sets `TRNG_OPT = 0x0001_0000` (Segment B), `TRNG_CRSRC = 0x001F`, and `TRNG_PP = 0x0002` — exact parity with `SceTrng::init_and_start()` (`bao1x-x25519-trng/src/trng.rs:46-64, 178-196`). Both `try_trng_fifo5_16w()` (`1131-1201`) and `try_trng_raw_buf_16w()` issue `mmio_fence()` at every MMIO barrier (`1159, 1167, 1170, 1191, 1197, 1227, 1237, 1266, 1272`). |
| **`XAUD-R2-04`** | MEDIUM | **RESOLVED** | `BioX25519Engine::poll_x25519()` (`crates/bao1x-x25519-trng/src/engine.rs:706-724`) ignores the aggregate `tick_internal(None)` error (`let _ = self.tick_internal(None);`) and reports terminal errors solely from `self.jobs[slot_idx].state`, eliminating cross-job fault misattribution and slot/secret leaks. Parity with `PkeEphemeralX25519::poll_x25519` and `BioP256SignEngine::poll_sign`. |

---

## `OPT-1.3` Non-Blocking PKE & `HardwareBioP256SignEngine<32>` Audit

### 1. `PkeEphemeralX25519` (`bins/bao1x-httpd/src/crypto.rs:68-75, 561-1061`)
- **Single-use ephemeral keypool (`PKE_POOL_CAP = 64`)**:
  - `generate_ephemeral()` (`952-975`) pops strictly from `pool_head`, immediately volatile-wipes both `self.pool_sk[idx]` and `self.pool_pk[idx]` via `wipe_32()` (`958-959`), advances `(pool_head + 1) % 64`, and decrements `pool_len`. No keypair can ever be issued twice.
  - When `pool_len == 0`, `generate_ephemeral()` never spin-blocks (`drain_active_blocking`/`run_blocking_once` removed from live path); it arms `prefer_refill_next = true` (`969`), kicks an async `PoolRefill` if `Idle` (`972`), and returns `Err(CryptoError::QueueFull)`.
  - Verified cross-boundary shedding path: `tls-slim/src/handshake.rs:932` maps `CryptoError::QueueFull -> TlsError::CryptoBusy` (`tls-slim/src/lib.rs:123`), caught by `bao-server/src/lib.rs:1557-1565`, which calls `self.handshakes.cancel_and_free(hs_idx, x25519, p256)` (dropping `Box<HandshakeSlot>` and scrubbing `early_secret`, `buf`, and `transcript`) and cleanly RST-sheds the TCP slot with zero secret leakage.
- **32-slot async queue (`X25519_QUEUE_CAP = 32`) & `prefer_refill_next` alternation (`901-948`)**:
  - `X25519_QUEUE_CAP = 32` fits in `pending_ring: [u8; 32]` and matches `MAX_HANDSHAKES = 32` (`main.rs:152`) and `HardwareBioP256SignEngine<32>` (`main.rs:182`).
  - `dispatch_next()` clears `self.prefer_refill_next = false` **before** calling `start_pool_refill()` (`910-911`), so a `start_x25519` error cannot spin-loop; each loop iteration either returns or pops one entry from `pending_ring` (bounded at `<= 33` iterations).
  - Under sustained load with `pool_len < 4`, launching a `Handshake` sets `prefer_refill_next = true` (`931`), enforcing strict 1:1 alternation between `PoolRefill` and queued `Handshake` DH (and `want_refill` remains `true` whenever `pool_len == 0` even inside `poll_x25519`/`submit_x25519`). Neither DH nor pool refill can starve the other.
- **Zeroization & fault recovery**:
  - `start_pool_refill()` (`883-899`): unconditionally wipes stack `sk` (`897`) on both `Ok` and `Err`.
  - `dispatch_next()` (`920-939`): wipes stack `sk` immediately after `start_x25519` (`923`); on `Err(e)`, wipes `slot.sk` and `slot.peer_pk` (`935-936`) and records `Completed(Err(e))` (and `MmioPkeBackend::start_x25519` wipes SCERAM + stack `k`/`um` at `484-493`).
  - `complete_active_op()` (`819-854`), `reap_or_timeout()` (`789-817`), `drain_active_blocking()` (`856-881`), and `Drop` (`625-642`): all wipe `ActivePkeOp::PoolRefill.sk` **in place** before replacing `self.active` with `Idle`, wipe cancelled shared secrets `ss`, and reset/wipe PKE/SCERAM.
  - `init_x25519()` (`main.rs:607-611`) pre-warms 32 keys at boot in 4 chunks of 8 with `wdt_feed()` + `poll_transport(usb)` between chunks; steady-state idle `tick()` fills up to 64.

### 2. `HardwareBioP256SignEngine<32>` (`bins/bao1x-httpd/src/main.rs:182, 676`; `crates/bao1x-p256-bio/src/engine.rs`)
- `MAX_JOBS = 32` satisfies `1..=255` (`engine.rs:200`), matching `pending_ring: [u8; 32]`, `MAX_HANDSHAKES = 32`, and `X25519_QUEUE_CAP = 32`.
- Production construction preserves `new_hedged(..., BioP256KernelMode::FourCore, hedge_seed)` (`main.rs:676-681`) with 10-minute `p256.reseed_hedge()` (`main.rs:1142`), `drop(hedge_seed); drop(sk);` (`main.rs:766-767`), bounded `BIO_OP_MAX_POLLS = 2_000_000` watchdog, `scrub_loaded_stack_tails()` on normal completion, and `halt_and_scrub_full()` on fault/cancel/`Drop`. **CLEAN.**

---

## Remaining LOW / INFO Findings (Non-Blocking for Convergence)

### [LOW] `XAUD-R3-L01`: `PkeEphemeralX25519::cancel_x25519()` Wildcard Clears `CancelledRunning` on Double-Cancel (Unreachable via `tls-slim`)
- **Location**: `bins/bao1x-httpd/src/crypto.rs:1027-1044` (specifically line `1036`: `_ => { slot.clear(); self.compact_pending(); }`)
- **Parity / BoringSSL Reference**: Compare `BioX25519Engine::cancel_x25519()` (`crates/bao1x-x25519-trng/src/engine.rs:744`), which explicitly makes `JobSlotState::Empty | JobSlotState::CancelledRunning => {}` a no-op; BoringSSL `ssl/ssl_key_share.cc:159-177` (each DH secret strictly isolated to its own handshake).
- **Failure Scenario**: If a direct `AsyncX25519` caller invoked `cancel_x25519(id)` **twice** while `id` is still running on PKE hardware (`CancelledRunning`), the second call would fall into `_ =>` and mark `self.jobs[slot_idx]` as `Empty` while `self.active` still points at `slot_idx`, allowing a subsequent `submit_x25519` to reuse `slot_idx` and receive the cancelled op's result. **Not reachable in `bao1x-httpd`**: both `HandshakeSlot::cancel` and `HandshakeSlot::poison_on_error` (`crates/tls-slim/src/handshake.rs:301-308, 358-366`) immediately set `self.x25519_op = X25519Op::NotNeeded` after a single cancel.
- **Minimal Exact Fix**: At `bins/bao1x-httpd/src/crypto.rs:1036`, replace `_ =>` with:
  ```rust
  PkeSlotState::Empty | PkeSlotState::CancelledRunning => {}
  PkeSlotState::Queued | PkeSlotState::Completed(_) => {
      slot.clear();
      self.compact_pending();
  }
  ```

### [LOW] `XAUD-R3-L02`: `PkeEphemeralX25519::reseed_rng_512()` Retains Pre-Reseed Ephemeral Keys in 64-Entry Pool Across Idle Reseed Windows
- **Location**: `bins/bao1x-httpd/src/crypto.rs:741-743` (`reseed_rng_512`) and `bins/bao1x-httpd/src/main.rs:1120-1147` (`periodic_trng_reseed`)
- **BoringSSL / Parity Reference**: BoringSSL `ssl/ssl_key_share.cc:145-149` (generates fresh X25519 keys on demand from `RAND_bytes`, immediately reflecting DRBG reseeds); `crates/bao1x-x25519-trng/src/pool.rs:26` (`DEFAULT_MAX_KEY_AGE_MS = 60_000` expires stale precomputed keys).
- **Failure Scenario**: During `periodic_trng_reseed()` (every 10 minutes), `x25519.reseed_rng_512()` reseeds `self.rng` for future refills, but up to 64 precomputed `(sk, pk)` pairs generated prior to the reseed remain in `pool_sk` until consumed. Under a transient SRAM disclosure followed by break-in recovery, up to 64 post-reseed handshakes on an idle server could consume pre-reseed ephemeral keys.
- **Minimal Exact Fix**: Inside `PkeEphemeralX25519::reseed_rng_512()` (after `quiesce_for_sce()`), wipe and clear `pool_sk`/`pool_pk` (`pool_head = 0; pool_len = 0;`) — or add a per-entry `created_ms` 60 s TTL matching `EphemeralPool` — so background `tick()` asynchronously refills fresh post-reseed keys (and optionally warm 4 keys immediately).

### Carry-Over Wave-2 LOW Residuals (Unchanged, Non-Blocking)
- **`XAUD-R2-L01` (LOW)**: `Aes128CtrDrbg::fill_bytes` (`crates/bao1x-zkne-sym/src/lib.rs:212-215`) omits `if self.needs_reseed() { return Err(CryptoError::HardwareFault); }` (BoringSSL `crypto/fipsmodule/rand/ctrdrbg.cc.inc:330-332`), and `ACME_SYM_STORAGE` is not periodically reseeded in `periodic_trng_reseed()` (`main.rs:1120-1157`).
- **`XAUD-R2-L02` (LOW)**: `crates/bao1x-x25519-trng/src/bio_hal.rs:284-316, 411-415, 449-457` (non-default `--features bio-x25519` build): silent FIFO `CDC_POLL_LIMIT` expiry, `SFR_DBG0`-only early-trap check, and no BIO IMEM scrub in `stop_all()` (reboot still scrubs all 16 KiB).
- **`XAUD-R2-L03` (LOW)**: `SwP256Signer` fallback (`crates/bao1x-p256-bio/src/engine.rs:877-907`, `--features bio-x25519`) still omits RFC 6979 §3.6 hedging (default production build uses hedged 4-core BIO P-256; BoringSSL `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:240-265`).

### [INFO] `XAUD-R3-I01` & `XAUD-R2-I01` Minor Hygiene Notes
- `bins/bao1x-httpd/src/main.rs:242-256`: Under ACME features, calling `bao1x_acme_net::clear_sym_crypto()` before `wipe_slot(ACME_SYM_STORAGE)` cleanly clears `ACTIVE_SYM` (unreachable after `scrub_crypto_state_for_reboot` since `soft_reboot_to_boot1()` immediately resets the SoC).
- `bins/bao1x-httpd/src/crypto.rs:745, 842`: Passing `sk: &[u8; 32]` by reference to `push_pool` and wiping local `res` after copying into `slot.state` at line `842` eliminates minor transient stack copies (matching `BioX25519Engine::finish_hw_op:521`).
- Carry-over `XAUD-R2-I01`: `Rfc6979Drbg::next_k()` unbounded `loop` (`rfc6979.rs:456-470`, BoringSSL `ecdsa.cc.inc:258` caps at 32); `BioLoaderAdapter` default no-op `scrub_core_imem_tail`; `mmio_pke` uses `compiler_fence` vs `mmio_fence()`.
