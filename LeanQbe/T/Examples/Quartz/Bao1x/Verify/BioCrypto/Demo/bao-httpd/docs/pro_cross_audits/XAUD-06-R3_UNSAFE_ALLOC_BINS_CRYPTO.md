# XAUD-06-R3: Wave-3 Final Convergence Audit of ALL `unsafe` Rust — Part 2 (Allocator, Vault, Firmware Binaries, Crypto ASM/HAL)

**Auditor**: XAUD-06-R3 (Read-Only Cryptographic & Systems Security Audit)
**Date**: 2026-12-26
**Target Repository**: `bao-httpd` (Baochip-1x RV32IMAC + Zkne / Host Simulation)
**Baseline Reports**:
- `docs/pro_cross_audits/XAUD-06_UNSAFE_ALLOC_BINS_CRYPTO.md` (Wave 1)
- `docs/pro_cross_audits/XAUD-06-R2_UNSAFE_ALLOC_BINS_CRYPTO.md` (Wave 2)
**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)

---

## Final Convergence Verdict

**STATUS: CONVERGED — 0 CRITICAL / 0 HIGH / 0 MEDIUM** (3 non-blocking LOW hygiene items carried over, 1 INFO observation).

Part-2 `unsafe` Rust (Allocator, Vault, Firmware Binaries, Crypto ASM/HAL) has **CONVERGED CLEAN** across all 6 audited surfaces:

| # | Audited Surface | Wave-2 Status | Wave-3 Verdict | Summary |
|---|---|---|---|---|
| 1 | `bins/bao1x-httpd/src/` (`main.rs`, `crypto.rs`, `key_persist.rs`, + 5 safe modules) | NOT CONVERGED (2H / 1M / 1L) | **CONVERGED CLEAN (0C/0H/0M)** | `XAUD06-R2-H1`, `XAUD06-R2-H2`, `XAUD06-R2-M1`, and `XAUD-02-R2-05` all verified fixed with zero regressions. |
| 2 | `crates/bao-sim-host/src/capped_alloc.rs` | CONVERGED CLEAN | **CONVERGED CLEAN (0C/0H/0M)** | New all-zero `ArenaState::new()` (`head: 0` `.bss` placement) verified sound; `XAUD06-H1/H2/L3` intact. |
| 3 | `crates/bao1x-rram-vault/src/` (`rram.rs`, `nv_store.rs`, `keyvault.rs`) | CONVERGED CLEAN | **CONVERGED CLEAN (0C/0H/0M)** | Opaque non-`Copy` `HardwareRram`, `BLEP-004` 2-pass I-cache commit + `li {tmp}, 0` scrub, `unsafe` `Sv32KeyVaultClient` `ecall` ABI intact. |
| 4 | `crates/bao1x-p256-bio/src/` (`hal.rs`, `engine.rs`, `lib.rs`) | CONVERGED CLEAN (prod) | **CONVERGED CLEAN (prod)** | `MmioBioP256Transport` `cdc_pace`, `clear_fifos_and_events`, `reseed_hedge` (pure SW, zero MMIO race), SRAM scrub intact. |
| 5 | `crates/bao1x-x25519-trng/src/` (`trng.rs`, `bio_hal.rs`, `csprng.rs`, `engine.rs`, `pool.rs`, `birational.rs`, `pke_bench.rs`) | CONVERGED CLEAN (prod) | **CONVERGED CLEAN (prod)** | `MmioBioTransport`, `SceTrng`, `ChaCha20Csprng`, `EphemeralPool`, and volatile wipes intact. |
| 6 | `crates/bao1x-zkne-sym/src/` (`aes128.rs`) | CONVERGED CLEAN | **CONVERGED CLEAN (0C/0H/0M)** | RV32 `Zkne` `asm!` key schedule & encrypt round-register scrubs + aligned CTR ops intact. |

---

## Wave-2 Remediation Verification Matrix

| Wave-2 ID | Original Severity | Component | Wave-3 Status | Exact Line-by-Line Verification |
|---|---|---|---|---|
| `XAUD06-R2-H1` | HIGH | `bins/bao1x-httpd/src/main.rs:219-282` (`scrub_crypto_state_for_reboot`) | **RESOLVED** | Verified exact Baochip-1x register map against `bao1x-bio-loader/src/regs.rs:13,117-148`: (1) halts all 4 BIO cores via `BIO_SFR_CTRL` (`0x5012_4000`) = `0` + `fence iorw, iorw` + 4x volatile read of `BIO_SFR_CFGINFO` (`0x5012_4004`) + `fence iorw, iorw` for `en_sync[3:0] == 0` CDC settle (`bio_bdma.sv:1738`); (2) clears BIO FIFOs (`BIO_SFR_FIFO_CLR` `0x5012_4048 = 0x0F`) and events (`BIO_SFR_EVENT_CLR` `0x5012_403C = 0x00FF_FFFF`) + fence; (3) zeroes all 4 x 4 KiB BIO SRAM banks (`0x5012_5000..0x5012_9000`) + fence; (4) triggers `SCE_RESETRAM` (`0x4002_801C = 0xA5`) + fence and bounded-polls `(read_volatile(SCE_BUSYSR 0x4002_8010) & (1 << 8)) == 0` (`200_000` iters) + fence + `compiler_fence(SeqCst)`. All static crypto slots (`P256_STORAGE`, `X25519_STORAGE`, `SERVER_STORAGE`, and ACME `ACME_ACCT_SIGNER_STORAGE` / `ACME_SYM_STORAGE`) are volatile-zeroed first (`main.rs:231-240`). Also verified `ungate_bio_and_sce_clocks()` (`main.rs:1340`) runs before the earliest possible `scrub_crypto_state_for_reboot()` call (`main.rs:1354`). Matches BoringSSL `crypto/mem.cc:307-317` (`OPENSSL_cleanse` guaranteed completion). |
| `XAUD06-R2-H2` | HIGH | `bins/bao1x-httpd/src/main.rs:1069-1106, 1177-1180, 1306-1309` & `crypto.rs:723-730, 843-868` | **RESOLVED** | Unified periodic reseed in `periodic_trng_reseed()` called from both `run_event_loop` (`main.rs:1179`) and `run_event_loop_acme` (`main.rs:1308`). Verified all call sites of `unsafe { collect_trng_seed_512() }` across the entire repository (only 2 exist: `main.rs:1346` at early boot before `MmioPkeBackend`/`SceTrng` exist, and `main.rs:1077`). Under `#[cfg(not(feature = "bio-x25519"))]`: `x25519.quiesce_for_sce()` (`crypto.rs:723-725`) calls `drain_active_blocking()` (`crypto.rs:843-868`), draining any in-flight PKE op to `ActivePkeOp::Idle` (without dispatching a new op) and scrubbing SCERAM before `collect_trng_seed_512()` touches `0x4002_8000..0x4002_E04C`; then reseeds `sym`, domain-separated `x25519.reseed_rng_512()`, and `p256.reseed_hedge()` (pure software `HedgeDrbg`, zero BIO MMIO touch), wiping `x_reseed`, `h`, and `fresh`. Under `#[cfg(feature = "bio-x25519")]`: NEVER calls `collect_trng_seed_512()`; draws 64 bytes via `x25519.fill_random(&mut fresh)` (`engine.rs:200`) through `HardwareBioX25519Engine`'s owned `ChaCha20Csprng`/`SceTrng` without corrupting TRNG SFR state, reseeds `sym`, and wipes `fresh`. Matches BoringSSL `crypto/fipsmodule/rand/ctrdrbg.cc.inc:269-310` serialized reseed semantics. Unit test `quiesce_for_sce_drains_inflight_op_to_idle_and_reseed_diverges_keys` (`crypto.rs:1453-1491`) covers idle, refill, handshake drain, and DRBG divergence. |
| `XAUD06-R2-M1` & `XAUD-02-R2-05` | MEDIUM | `bins/bao1x-httpd/src/main.rs`, `key_persist.rs`, `crypto.rs` | **RESOLVED** | Verified all 5 Wave-2 zeroization gaps + `XAUD-02-R2-05` return type hardening: (1) `key_persist.rs:40-126`: `generate_random_p256_secret`, `load_or_provision_key_slot`, `load_or_provision_leaf_secret`, and `generate_ephemeral_leaf_secret` all return `Zeroizing<[u8; 32]>`; local `raw` (`BKV1_RECORD_LEN`) and `sk` are wrapped in `Zeroizing` so every `?` and early `Err` path wipes stack bytes automatically; (2) `main.rs:626-653, 709-733`: `construct_p256_signer` returns `Result<..., CryptoError>`, and `init_p256_signer` wraps `hedge_seed` in `Zeroizing`, explicitly drops `hedge_seed` and `sk` before matching `signer_res`, and returns `Result`; (3) `main.rs:743-779`: `init_acme_account_signer` drops `Zeroizing` `sk` before matching `signer_res`; (4) `main.rs:930-935, 1346-1553`: every early boot error path (`collect_trng_seed_512`, `x25519_seed`/`tcp_seed_bytes`, `init_transport_static`/`build_transport_boxed`, `init_acme_stack`, `init_x25519`, `init_nv_store`, `init_p256_signer`, `init_acme_account_signer`) drops `Zeroizing` seeds and `sym` (`Aes128CtrDrbg::drop`) and calls `scrub_crypto_state_for_reboot()` (directly or via `teardown_and_reboot`) before `soft_reboot_to_boot1()`; (5) `crypto.rs:1161-1164, 1237-1240`: both `try_trng_fifo5_16w` and `try_trng_raw_buf_16w` call `words.zeroize(); compiler_fence(Ordering::SeqCst);` in the `else` branch on health-check or timeout failure. |

---

## Sanity Check of Wave-3 `.bss` Fix & Converged Surfaces

### 1. `crates/bao-sim-host/src/capped_alloc.rs` (All-Zero `head: 0` `.bss` Fix)
- **Location**: `crates/bao-sim-host/src/capped_alloc.rs:251-307, 316, 389, 479, 497, 718`
- **Verification**:
  - `ArenaState::new()` (`capped_alloc.rs:252-266`) initializes every field to zero (`initialized: false`, `base_addr: 0`, `head: 0`, counters `0`), ensuring `static ALLOC: CappedSlabArena<HEAP_CAP_BYTES>` is 100% zero-initialized and placed in `.bss` (0 bytes in RRAM flash instead of `.data`).
  - Every consumer of `self.head` is strictly gated on `self.initialized`:
    - `alloc_inner()` (`capped_alloc.rs:389`) invokes `ensure_init(base, cap)` before reading `self.head` (`line 399`). Inside `ensure_init()`, if `usable < FREE_NODE_SIZE || usable == NONE_OFFSET`, `self.head` is explicitly set to `NONE_OFFSET` (`line 294`) so `alloc_inner` returns `null_mut()` cleanly; otherwise offset `0` is initialized with `FreeNode { size: usable, next: NONE_OFFSET }` and `self.head = 0` (`lines 297-305`).
    - `dealloc_inner()` (`line 479`) and `realloc_inner()` (`line 497`) call `read_meta()`, which immediately returns `None` if `!self.initialized` (`line 316`).
    - `stats()` (`line 718`) calls `ensure_init()` before reading state.
  - All Wave-1/2 invariants remain intact: base-relative `usize` offsets, `base_addr` move guard, Strict Provenance `base.add(...)`, RV32 `csrrci`/`csrsi` without `nomem` + `SeqCst` fences (`lines 644-680`), and up-front `new_size` reservation in `CappedAllocator::realloc` (`line 178`).
- **Verdict**: **CONVERGED CLEAN**.

### 2. `crates/bao1x-rram-vault/src/` (`rram.rs`, `nv_store.rs`, `keyvault.rs`)
- Verified `HardwareRram` remains opaque (`_private: ()`), non-`Copy`/`Clone`/`Default`, `pub const unsafe fn new()` (`rram.rs:260-281`); 2-pass I-cache `commit_word32_icache` preserves `BLEP-004` (zero `RRC_CR` reads) and `li {tmp}, 0` register scrub (`rram.rs:290-380`); `mount_hardware()` and `Sv32KeyVaultClient` `unsafe` `ecall` contracts unchanged.
- **Verdict**: **CONVERGED CLEAN**.

### 3. `crates/bao1x-p256-bio/src/` (`hal.rs`, `engine.rs`, `lib.rs`)
- Verified `MmioBioP256Transport` `unsafe fn new_hardware`/`from_bases`, `ctrl_settle`, `cdc_pace`, and `clear_fifos_and_events` (`hal.rs:161-234`), plus `BioP256SignEngine::reseed_hedge` (`engine.rs:255-260`) is purely in-memory `HedgeDrbg` with zero BIO MMIO interaction.
- **Verdict**: **CONVERGED CLEAN (production)**.

### 4. `crates/bao1x-x25519-trng/src/` (`trng.rs`, `bio_hal.rs`, `csprng.rs`, `engine.rs`, `pool.rs`, `birational.rs`)
- Verified `HardwareBioX25519Engine::fill_random` (`engine.rs:200-202`) safely delegates to `ChaCha20Csprng::fill_random` (`csprng.rs:249-260`) with 64 KiB auto-reseed boundary and volatile zeroization of intermediates.
- **Verdict**: **CONVERGED CLEAN (production)**.

### 5. `crates/bao1x-zkne-sym/src/` (`aes128.rs`)
- Verified RV32 `Zkne` `aes128_key_schedule_zkne` (`aes128.rs:275-335`) and `aes128_encrypt_words_zkne` (`aes128.rs:339-446`) retain `.option push/.option arch, +zkne/.option pop`, exact operand clobber declarations, `options(nostack)` / `options(readonly, nostack)`, and exit register scrubs (`k0..k3, t0..t1` and `t0..t3`).
- **Verdict**: **CONVERGED CLEAN**.

### 6. Other `bins/bao1x-httpd/src/` Modules (`cert.rs`, `demo_app.rs`, `lib.rs`, `ncm_reboot.rs`, `nv.rs`)
- Verified zero `unsafe` or `asm!` blocks across all five remaining modules.

---

## Remaining Non-Blocking LOW / INFO Items (Carried Over / Informational)

None of the items below block convergence (0 CRITICAL / 0 HIGH / 0 MEDIUM):

1. **`[XAUD06-R2-L1]` LOW (Carried Over)** — `bins/bao1x-httpd/src/main.rs:202-215`: Nine `.bss` singletons remain raw `static mut MaybeUninit<T>` rather than `bao1x_boot_rt::StaticSlot<T>` one-shot guards. Single-threaded bare-metal initialization makes aliasing non-exploitable; `StaticSlot<T>` remains a clean future ergonomic hardening.
2. **`[XAUD06-R2-L2]` LOW (Carried Over)** — `crates/bao1x-x25519-trng/src/trng.rs:127-136` & `pke_bench.rs:329-397`: `MmioTrngTransport::{read_reg, write_reg}` lack defense-in-depth `offset <= regs::SFR_CHAIN_RNGCHAINEN3 && (offset & 3) == 0` assertions; benchmark-only `pke_x25519_bench_unsafe_blep006` (OFF by default) still skips SCERAM/`k`/`um` wipe on early `?`.
3. **`[XAUD06-R2-L3]` LOW (`#[cfg(test)]` Only, Carried Over)** — `crates/bao1x-p256-bio/src/lib.rs:942-974, 1033-1055, 1166-1175, 1317-1344` & `crates/bao1x-x25519-trng/src/lib.rs:1007-1037`: Test-only Stacked Borrows raw-pointer aliasing under Miri (zero production impact).
4. **`[XAUD06-R3-I1]` INFO (Non-Default `--features bio-x25519` Build Only)** — `bins/bao1x-httpd/src/main.rs:1097-1105`: Under `--features bio-x25519`, `periodic_trng_reseed()` calls `x25519.fill_random(&mut fresh)` which draws from `ChaCha20Csprng` (which auto-reseeds from `SceTrng` every 64 KiB) without forcing an immediate `SceTrng` pull on an idle device when `< 64 KiB` elapsed in 10 minutes. Exposing `pub fn force_reseed(&mut self) -> Result<(), CryptoError>` on `BioX25519Engine` to call `self.csprng.reseed()` before `fill_random` would provide strict time-bounded break-in recovery for the optional `bio-x25519` build as well (the default `!bio-x25519` production build already forces a fresh 512-bit hardware TRNG pull every 10 minutes).
