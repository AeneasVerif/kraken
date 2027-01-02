# XAUD-06-R2: Wave-2 Exhaustive `unsafe` Rust Re-Audit — Part 2 (Allocator, Vault, Firmware Binaries, Crypto ASM/HAL)

**Auditor**: XAUD-06-R2 (Read-Only Cryptographic & Systems Security Audit)
**Date**: 2026-12-26
**Target Repository**: `bao-httpd` (Baochip-1x RV32IMAC + Zkne / Host Simulation)
**Baseline Report**: `docs/pro_cross_audits/XAUD-06_UNSAFE_ALLOC_BINS_CRYPTO.md`
**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)

---

## Convergence Verdict

**STATUS: NOT CONVERGED** — **0 CRITICAL / 2 HIGH / 1 MEDIUM / 3 LOW**.

- **5 of 6 audited surfaces have CONVERGED CLEAN** (0 CRITICAL / 0 HIGH / 0 MEDIUM):
  - `crates/bao-sim-host/src/capped_alloc.rs` — **CONVERGED CLEAN** (`XAUD06-H1`, `XAUD06-H2`, `XAUD06-L3` all verified fixed)
  - `crates/bao1x-rram-vault/src/` — **CONVERGED CLEAN** (`XAUD06-H3`, `XAUD06-M1`, `XAUD06-M3` register scrub all verified fixed)
  - `crates/bao1x-p256-bio/src/hal.rs` — **CONVERGED CLEAN (production)** (`cdc_pace`, `clear_fifos_and_events`, `is_early_trap_fault`, SRAM scrub all verified)
  - `crates/bao1x-x25519-trng/src/` — **CONVERGED CLEAN (production)** (`FIX-XAUD04-X25519` verified; 2 minor LOW items)
  - `crates/bao1x-zkne-sym/src/` — **CONVERGED CLEAN** (RV32 `Zkne` `asm!` & aligned CTR pointer ops verified)
- **1 surface blocks convergence**: `bins/bao1x-httpd/src/` introduces **2 HIGH** regressions in Wave-1 fixes (`scrub_crypto_state_for_reboot` writes the wrong BIO SFR register and fails to halt running BIO cores or wait for SCERAM clear; 10-minute periodic `unsafe { collect_trng_seed_512() }` races on shared SCE/TRNG MMIO with active `PkeEphemeralX25519` and breaks `HardwareBioX25519Engine`'s owned `SceTrng`), plus **1 MEDIUM** set of residual zeroization gaps (`XAUD06-M3` incomplete).

---

## Wave-1 Remediation Verification Matrix

| Wave-1 ID | Original Severity | Component | Wave-2 Status | Verification Notes |
|---|---|---|---|---|
| `XAUD06-H1` | HIGH | `capped_alloc.rs` (`CappedSlabArena` move UAF) | **RESOLVED** | Base-relative `usize` offsets (`NONE_OFFSET = usize::MAX`), `base_addr` check: rebases cleanly when `live_bytes == 0`, fails closed when `live_bytes > 0` (`capped_alloc.rs:196-337`). |
| `XAUD06-H2` | HIGH | `capped_alloc.rs` (RV32 `csrrci`/`csrsi` `nomem`) | **RESOLVED** | `nomem` removed from both `asm!` blocks; `compiler_fence(SeqCst)` added between CSR ops and `self.lock` (`capped_alloc.rs:644-677`). |
| `XAUD06-H3` | HIGH | `bao1x-rram-vault` (`HardwareRram` safe `Copy`) | **RESOLVED** | `HardwareRram { _private: () }` opaque, non-`Copy`/non-`Clone`/non-`Default`, `pub const unsafe fn new()` (`rram.rs:260-281`), `pub unsafe fn mount_hardware()` (`nv_store.rs:131-139`), 4 `compile_fail` doctests. |
| `XAUD06-M1` | MEDIUM | `bao1x-rram-vault` (`Sv32KeyVaultClient` `ecall`) | **RESOLVED** | `connect`/`ecall_*` marked `pub unsafe fn` with explicit `t0` vs `a7` ABI safety docs; `inout("t0")`, `inlateout("a0")`, `out("a1")`/`inout("a1")` clobbers added (`keyvault.rs:352-449`). |
| `XAUD06-M2` | MEDIUM | `bins/bao1x-httpd` (`MmioPkeBackend`, TRNG) | **PARTIAL / REGRESSED AT CALL SITES** | Declarations fixed (`crypto.rs:212-222, 1034`), **but** `main.rs:1080, 1218` violate `collect_trng_seed_512()`'s exclusive SCE/TRNG MMIO contract (`XAUD06-R2-H2`). |
| `XAUD06-M3` | MEDIUM | `bins/bao1x-httpd` & `rram.rs` (zeroization) | **PARTIAL** | Fixed in `rram.rs:367` (`li {tmp}, 0`), `key_persist.rs:34-37`, `crypto.rs:112-115, 686-697, 812-816, 920-926, 1039, 1044, 1240-1245`. Residual gaps remain in `main.rs`, `key_persist.rs:64-67`, `crypto.rs:1148-1152, 1222-1226` (`XAUD06-R2-M1`). |
| `XAUD06-L1` | LOW | `bins/bao1x-httpd/src/main.rs` (`static mut`) | **OPEN** | 9 `static mut MaybeUninit<T>` remain (`XAUD06-R2-L1`). |
| `XAUD06-L2` | LOW | `bins/bao1x-httpd/src/crypto.rs` (slot leak) | **RESOLVED** | `drain_active_blocking` now clears `CancelledRunning` slots (`crypto.rs:850-854`). |
| `XAUD06-L3` | LOW | `capped_alloc.rs` & `bao1x-p256-bio` test | **PARTIAL** | All 3 `capped_alloc.rs` items fixed (`realloc` transient peak, Strict Provenance `base.add`, `wrapping_add` counters). Test-only Stacked Borrows in `bao1x-p256-bio/src/lib.rs` still open (`XAUD06-R2-L3`). |

---

## Detailed Findings

### [XAUD06-R2-H1] HIGH — `scrub_crypto_state_for_reboot()` Writes Wrong BIO MMIO Register (`0x5012_4020` = `SFR_RXF0`, Not `SFR_CTRL` `0x5012_4000`), Fails to Halt BIO Cores Before SRAM Zeroing, and Does Not Wait for `SCE_RESETRAM` Completion

- **Location**: `bins/bao1x-httpd/src/main.rs:237-250`
- **BoringSSL Reference**: `crypto/mem.cc:307-317` (`OPENSSL_cleanse` must guarantee zeroization actually completes before returning/handing off control) & Baochip-1x `bio_bdma.sv:502-564, 1738`
- **Root Cause**:
  The `XAUD-01-H02` reboot-scrubbing routine in `bins/bao1x-httpd/src/main.rs:237-250` contains three compounding bare-metal hardware bugs:
  ```rust
  #[cfg(target_arch = "riscv32")]
  unsafe {
      // Halt all 4 BIO cores, zero all 4 x 4 KiB BIO SRAM banks, and wipe SCERAM.
      core::ptr::write_volatile(0x5012_4020 as *mut u32, 0x0F00); // BIO SFR_CTRL stop
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
      let mut addr = 0x5012_5000usize;
      while addr < 0x5012_9000usize {
          core::ptr::write_volatile(addr as *mut u32, 0);
          addr += 4;
      }
      core::ptr::write_volatile(0x4002_801C as *mut u32, 0xA5); // SCE_RESETRAM clear
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
  }
  ```
  1. **Wrong BIO register address (`0x5012_4020` instead of `0x5012_4000`)**: Per `crates/bao1x-bio-loader/src/regs.rs:13, 117, 133` and `crates/bao1x-x25519-trng/src/bio_hal.rs:18, 35, 48`, `BIO_BDMA_BASE = 0x5012_4000`, `SFR_CTRL` is at offset **`0x00`** (`0x5012_4000`), and offset **`0x20`** (`0x5012_4020`) is **`SFR_RXF0`** (the read-only FIFO 0 pop port). Writing `0x0F00` to `0x5012_4020` is a hardware no-op that **never halts any BIO core**.
  2. **Wrong `SFR_CTRL` stop value + missing CDC settle + un-cleared BIO FIFOs**: Halting all 4 BIO cores requires writing `0` (not `0x0F00`, which sets `CLKDIV_RESTART[3:0]`) to `SFR_CTRL` (`0x5012_4000`), followed by 4 reads of `SFR_CFGINFO` (`0x5012_4004`) + `fence iorw, iorw` to guarantee `en_sync[3:0] == 0` (`bio_bdma.sv:1738`), plus clearing hardware FIFOs (`SFR_FIFO_CLR` at `0x5012_4048 = 0x0F`) and event flags (`SFR_EVENT_CLR` at `0x5012_403C = 0x00FF_FFFF`).
  3. **Missing `SCE_BUSYSR.RAMCLR` completion poll**: Line 247 triggers `SCE_RESETRAM = 0xA5` (`0x4002_801C`) and immediately returns into `soft_reboot_to_boot1()` without polling `(read_volatile(0x4002_8010) & (1 << 8)) == 0` (`SCE_BUSY_RAMCLR`, cf. `crypto.rs:312-319, 516-518`). Triggering SoC reset immediately can abort the hardware SCERAM clear cycle mid-sweep.
- **Concrete Exploit / Failure Scenario**:
  An attacker (or fault/timeout/remote reboot during active TLS traffic) triggers `teardown_and_reboot()` while a 4-core BIO ECDSA P-256 signing or BIO X25519 operation is running (or with queued secret words in BIO FIFOs / active scalar in SCERAM). Because `0x5012_4020` never clears `SFR_CTRL[3:0]`, `en_sync[k]` remains `1`; per `bio_bdma.sv:1738`, APB writes to `0x5012_5000..0x5012_9000` are ignored by the BIO IMEM SRAM mux while cores are enabled. The long-term P-256 private scalar `d`, RFC 6979 nonce `k`, `k^-1`, BIO FIFO contents, and partially un-swept SCERAM survive warm reboot into `boot1` (e.g., UF2/REPL/debugger inspection), directly defeating the `XAUD-01-H02` zeroization invariant.
- **Minimal Exact Fix** (`bins/bao1x-httpd/src/main.rs:237-250`):
  ```rust
  #[cfg(target_arch = "riscv32")]
  unsafe {
      const BIO_SFR_CTRL: usize = 0x5012_4000;
      const BIO_SFR_CFGINFO: usize = 0x5012_4004;
      const BIO_SFR_EVENT_CLR: usize = 0x5012_403C;
      const BIO_SFR_FIFO_CLR: usize = 0x5012_4048;
      const SCE_BUSYSR: usize = 0x4002_8010;
      const SCE_RESETRAM: usize = 0x4002_801C;
      const SCE_BUSY_RAMCLR: u32 = 1 << 8;

      // 1. Halt all 4 BIO cores (`SFR_CTRL = 0`) and wait for `en_sync == 0` CDC settle.
      core::ptr::write_volatile(BIO_SFR_CTRL as *mut u32, 0);
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
      for _ in 0..4 {
          let _ = core::ptr::read_volatile(BIO_SFR_CFGINFO as *const u32);
      }
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));

      // 2. Clear BIO FIFOs & events, then zero all 4 x 4 KiB BIO SRAM banks.
      core::ptr::write_volatile(BIO_SFR_FIFO_CLR as *mut u32, 0x0F);
      core::ptr::write_volatile(BIO_SFR_EVENT_CLR as *mut u32, 0x00FF_FFFF);
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
      let mut addr = 0x5012_5000usize;
      while addr < 0x5012_9000usize {
          core::ptr::write_volatile(addr as *mut u32, 0);
          addr += 4;
      }

      // 3. Trigger hardware SCERAM clear and wait (bounded) for `SCE_BUSY_RAMCLR` to finish.
      core::ptr::write_volatile(SCE_RESETRAM as *mut u32, 0xA5);
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
      for _ in 0..2_000_000u32 {
          if (core::ptr::read_volatile(SCE_BUSYSR as *const u32) & SCE_BUSY_RAMCLR) == 0 {
              break;
          }
      }
      core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
  }
  ```

---

### [XAUD06-R2-H2] HIGH — Periodic 10-Minute `unsafe { collect_trng_seed_512() }` Violates Exclusive SCE/TRNG MMIO Ownership Contract, Racing With In-Flight `PkeEphemeralX25519` and Breaking `HardwareBioX25519Engine`'s Owned `SceTrng`

- **Locations**:
  - `bins/bao1x-httpd/src/main.rs:1078-1091` (`run_event_loop`)
  - `bins/bao1x-httpd/src/main.rs:1216-1229` (`run_event_loop_acme`)
  - Contract definitions: `bins/bao1x-httpd/src/crypto.rs:217-221, 1032-1034, 1108-1146` and `crates/bao1x-x25519-trng/src/trng.rs:110-114, 178-201, 241-244`
- **BoringSSL Reference**: `crypto/fipsmodule/rand/ctrdrbg.cc.inc:241-300` (serialized DRBG reseed with exclusive entropy source ownership, never clobbering active crypto accelerator state)
- **Root Cause**:
  Both `run_event_loop` (`main.rs:1080`) and `run_event_loop_acme` (`main.rs:1218`) invoke `unsafe { collect_trng_seed_512() }` every 10 minutes (`TRNG_RESEED_INTERVAL_MS = 600_000`) unconditionally during live traffic, directly violating the `# Safety` contract added in Wave-1 (`crypto.rs:1033`: *"Caller must hold exclusive M-mode ownership of SCE/TRNG MMIO (`0x4002_8000..0x4002_F000`)"*):
  1. **Default (`!bio-x25519`) build — Concurrent SCE MMIO race with active PKE**:
     - `x25519` (`PkeEphemeralX25519<MmioPkeBackend>`) holds exclusive ownership of `0x4002_8000..0x4002_D000` (`main.rs:514`).
     - Just above the reseed check, `x25519.tick(now_ms)` (`main.rs:1043, 1181`) launches non-blocking SCE PKE X25519 operations (`ActivePkeOp::Handshake` or `ActivePkeOp::PoolRefill`) and returns while the SCE PKE hardware is actively running.
     - Without quiescing or draining `x25519`, `collect_trng_seed_512()` -> `try_trng_fifo5_16w()` (`crypto.rs:1109-1146`) writes shared SCE control registers `SCE_SCEMODE` (`0x4002_8000`), `SCE_SUBCLKEN` (`0x4002_8004`), `SCE_FIFOEN` (`0x4002_8030`), and `SCE_FIFOCLR` (`0x4002_8034 = 0x0000_FF05`) while PKE is active.
     - Additionally, `x25519`'s own `Aes128CtrDrbg` (which generates all TLS 1.3 ephemeral X25519 private keys) is never reseeded during this periodic refresh.
  2. **`bio-x25519` build — Permanent `SceTrng` hardware state corruption**:
     - `x25519` (`HardwareBioX25519Engine`) already owns `SceTrng<MmioTrngTransport>` at `0x4002_E000` (`main.rs:546`), with `self.initialized == true` expecting raw `SFR_BUF` mode (`SFR_PP = 0x0002`, `SFR_OPT = 0x0001_0000`, `SFR_CHAIN0..3 = 0xFFFF_FFFF`).
     - Calling `collect_trng_seed_512()` directly behind `SceTrng`'s back rewrites `TRNG_CRSRC = 0xFFFF`, `TRNG_POSTPROC = 0xF821`, `TRNG_OPT = 0x0001_0040`, `TRNG_CHAIN0 = 0xFFFF_FFFE`, `TRNG_CHAIN1 = 0xFFFF_FFFC`, and stops `TRNG_AR = 0xA5` — while leaving `SceTrng.initialized == true`.
     - On the very next 64 KiB `ChaCha20Csprng` auto-reseed, `SceTrng::refill()` (`trng.rs:242`) skips `init_and_start()` because `self.initialized == true`, then polls `SFR_SR.BUFREADY` against a TRNG left configured in FIFO-5 postproc mode -> **times out and permanently faults `HardwareBioX25519Engine` with `CryptoError::HardwareFault`**.
- **Concrete Exploit / Failure Scenario**:
  - Under default build (`!bio-x25519`): sustained TLS handshake load across the 10-minute mark triggers `collect_trng_seed_512()` mid-PKE-op, mutating `SCE_SCEMODE`/`SCE_FIFOEN`/`SCE_FIFOCLR` concurrently with PKE and causing handshake failures or SCE stalls.
  - Under `--features bio-x25519`: after 10 minutes of uptime, `collect_trng_seed_512()` silently breaks `SceTrng`'s hardware configuration; once `ChaCha20Csprng` crosses its next 64 KiB reseed boundary, all subsequent ephemeral X25519 keygen fails with `HardwareFault` until reboot.
- **Minimal Exact Fix**:
  1. On `PkeEphemeralX25519<B>` (`bins/bao1x-httpd/src/crypto.rs`), add:
     - `pub fn quiesce_for_sce(&mut self) -> Result<(), CryptoError> { self.drain_active_blocking() }` (drains/completes any in-flight PKE op so SCE is strictly idle before TRNG touches `0x4002_8000..0x4002_8034`), and
     - `pub fn reseed_rng_512(&mut self, seed: &[u8; 64]) { self.rng.reseed_512(seed); }`.
  2. In `main.rs:1078-1091` and `1216-1229`:
     - Under `#[cfg(not(feature = "bio-x25519"))]`: call `if x25519.quiesce_for_sce().is_ok()` BEFORE `unsafe { collect_trng_seed_512() }`, and mix a domain-separated share into `x25519.reseed_rng_512(...)` as well (using e.g. `sym.fill_random` after reseeding `sym`).
     - Under `#[cfg(feature = "bio-x25519")]`: NEVER call `collect_trng_seed_512()`; instead draw fresh TRNG-backed bytes through `x25519`'s owned `ChaCha20Csprng`/`SceTrng` (exposing a `pub fn force_trng_reseed_and_fill(&mut self, out: &mut [u8; 64]) -> Result<(), CryptoError>` on `BioX25519Engine` that calls `self.csprng.reseed()?; self.csprng.fill_random(out)`).

---

### [XAUD06-R2-M1] MEDIUM — Residual Secret Zeroization Gaps Across Error & Early-Reboot Paths (`XAUD06-M3` Incomplete)

- **Locations**:
  1. `bins/bao1x-httpd/src/main.rs:595-621, 693` (`construct_p256_signer`)
  2. `bins/bao1x-httpd/src/main.rs:730-732` (`init_acme_account_signer`)
  3. `bins/bao1x-httpd/src/main.rs:766, 885, 908, 918, 1292-1294` (early boot error reboots)
  4. `bins/bao1x-httpd/src/key_persist.rs:64-67` (`load_or_provision_key_slot`)
  5. `bins/bao1x-httpd/src/crypto.rs:1148-1152, 1222-1226` (`try_trng_fifo5_16w`, `try_trng_raw_buf_16w`)
- **BoringSSL Reference**: `crypto/mem.cc:307-317` (`OPENSSL_cleanse`); `crypto/fipsmodule/rand/ctrdrbg.cc.inc` (cleanse temporary key/entropy stack buffers on ALL exit paths, including error returns)
- **Root Cause**:
  Several Wave-1 `XAUD06-M3` sites remain unfixed:
  1. **`main.rs:605, 615` (`construct_p256_signer`)**: Calls `.unwrap_or_else(|_| soft_reboot_to_boot1())` directly while `sk` and `hedge_seed` are still live and unzeroized in `init_p256_signer`'s stack frame (`main.rs:693`), and skips `scrub_crypto_state_for_reboot()` (leaving `X25519_STORAGE` + BIO/SCERAM intact across warm reboot).
  2. **`main.rs:730-732` (`init_acme_account_signer`)**: `AcmeAccountSigner::<2>::from_secret_bytes(&sk).unwrap_or_else(|_| teardown_and_reboot(usb, clock))` invokes `teardown_and_reboot` BEFORE `wipe_bytes(&mut sk)` on line 732.
  3. **`main.rs:1292-1294, 766, 885, 908, 918`**: Boot error paths call `soft_reboot_to_boot1()` without wiping stack secrets (`x25519_seed`, `tls_seed`, `sym` DRBG state) or calling `scrub_crypto_state_for_reboot()`.
  4. **`key_persist.rs:64-67` (`load_or_provision_key_slot`)**: `let mut raw = [0u8; BKV1_RECORD_LEN]; kv.region().read_bytes(slot.offset(), &mut raw).map_err(|_| CryptoError::HardwareFault)?;` returns via `?` without wiping partially read `"BKV1"` key bytes in `raw`.
  5. **`crypto.rs:1148-1152, 1222-1226` (`try_trng_fifo5_16w`, `try_trng_raw_buf_16w`)**: On health-check failure (`else { None }`), `words: [u32; 16]` is dropped without calling `words.zeroize()`.
- **Concrete Failure Scenario**:
  On Baochip-1x, main SRAM persists across warm `soft_reboot_to_boot1()`. Any error during P-256 signer init, ACME account init, RRAM readback, or TRNG health-check fallback leaves raw private scalars (`sk`), `"BKV1"` record bytes, DRBG seeds, or raw TRNG words resident on the SRAM stack into `boot1`.
- **Minimal Exact Fix**:
  - In `key_persist.rs:64`: wrap `raw` in `zeroize::Zeroizing::new([0u8; BKV1_RECORD_LEN])` (already in workspace deps).
  - In `crypto.rs:1150, 1224`: call `words.zeroize();` in the `else` branch before returning `None`.
  - In `main.rs:595-621`: have `construct_p256_signer` return `Result<&'static mut ActiveP256Signer, CryptoError>` so `init_p256_signer` unconditionally wipes `sk` & `hedge_seed` before calling `teardown_and_reboot(usb, clock)` on `Err`.
  - In `main.rs:730-732`: match on `from_secret_bytes(&sk)`, call `wipe_bytes(&mut sk)` on BOTH arms before `teardown_and_reboot`.
  - In `main.rs:1292-1294, 884-886`: wipe `x25519_seed`/`tcp_seed_bytes`/`tls_seed`, drop `sym` (invoking `Aes128CtrDrbg::drop`), and call `scrub_crypto_state_for_reboot()` before `soft_reboot_to_boot1()`.

---

### [XAUD06-R2-L1] LOW — `bins/bao1x-httpd/src/main.rs` Retains Nine Unguarded `static mut MaybeUninit<T>` Singletons (`XAUD06-L1` Open)

- **Location**: `bins/bao1x-httpd/src/main.rs:198-211, 227-236, 492-495, 529-532, 556-559, 606-609, 616-619, 733-736, 795-798, 889-924, 1335-1338, 1423-1426`
- **Root Cause**:
  Nine `.bss` singletons remain raw `static mut MaybeUninit<T>` without `bao1x_boot_rt::StaticSlot<T>` one-shot `AtomicBool` guards. Additionally, `scrub_crypto_state_for_reboot()` (`main.rs:228-235`) writes through `core::ptr::addr_of_mut!(P256_STORAGE / X25519_STORAGE / SERVER_STORAGE / ACME_*)` while `run_event_loop` / `run_event_loop_acme` still hold live `&mut` references to those statics on their stack frames (technically a Stacked Borrows aliasing violation, though non-exploitable on bare metal because `teardown_and_reboot -> !` never returns to those references and `wipe_slot` is `#[inline(never)]` volatile).
- **Minimal Exact Fix**:
  Migrate the 9 `static mut MaybeUninit<T>` slots to `bao1x_boot_rt::StaticSlot<T>` (with an explicit `unsafe fn scrub_for_reboot(&self)` helper on `StaticSlot` called only immediately before `soft_reboot_to_boot1()`).

---

### [XAUD06-R2-L2] LOW — `MmioTrngTransport` Unchecked Register Offsets & Benchmark-Only `pke_bench.rs` Early `?` Zeroization Gap

- **Locations**:
  1. `crates/bao1x-x25519-trng/src/trng.rs:125-137` (`MmioTrngTransport::read_reg`, `write_reg`)
  2. `crates/bao1x-x25519-trng/src/pke_bench.rs:329-397` (`pke_x25519_bench_unsafe_blep006`, behind `#[cfg(feature = "bench-pke-comparison")]`, OFF by default)
- **Root Cause**:
  1. `TrngTransport::read_reg(&mut self, offset: usize)` and `write_reg(&mut self, offset: usize, val: u32)` are safe trait methods on `MmioTrngTransport` that perform `(self.base + offset) as *const/mut u32` with no bounds or 4-byte alignment check (unlike `MmioBioBus` in `bao1x-bio-loader` which asserts `offset <= 0xFC && offset % 4 == 0`). While constructing `MmioTrngTransport` requires `unsafe`, bounds-checking `offset <= regs::SFR_CHAIN_RNGCHAINEN3 && (offset & 3) == 0` enforces defense-in-depth against out-of-range MMIO or RV32 unaligned access traps.
  2. In benchmark-only `pke_x25519_bench_unsafe_blep006`, `pke_run(...)?` and `pob_to_pib(...)?` return directly from the function before executing `SCE_RESETRAM_CLEAR` (line 384) and `zeroize_volatile(&mut k); zeroize_volatile(&mut um);` (lines 395-396).
- **Minimal Exact Fix**:
  1. Add `assert!(offset <= regs::SFR_CHAIN_RNGCHAINEN3 && (offset & 3) == 0);` in `MmioTrngTransport::read_reg` and `write_reg`.
  2. Wrap the inner body of `pke_x25519_bench_unsafe_blep006` in a closure `(|| -> Result<[u8; 32], CryptoError> { ... })()` matching `bins/bao1x-httpd/src/crypto.rs:418-482` so SCERAM, `k`, and `um` are always wiped on `Err`.

---

### [XAUD06-R2-L3] LOW (`#[cfg(test)]` Only) — Unit-Test Stacked Borrows Aliasing Under Miri

- **Locations**:
  1. `crates/bao1x-p256-bio/src/lib.rs:942-974, 1033-1055, 1166-1175, 1317-1344` (`XAUD06-L3` still open)
  2. `crates/bao1x-x25519-trng/src/lib.rs:1007-1037` (`xaud04_07_zeroize_completed_slot_and_drop_in_place`)
- **Root Cause**:
  1. In `bao1x-p256-bio` unit tests, `write_volatile(&mut fake_sfrs[...], ...)` and `&mut fake_imem` create unique `&mut` borrows over test arrays while `mmio` holds raw pointers into those arrays.
  2. In `bao1x-x25519-trng/src/lib.rs:1016, 1033`, `ss_ptr` and `sk_ptr` are derived from `&self` (`debug_completed_ss_ptr` / `debug_active_refill_sk_ptr`), then `&mut eng` / `ManuallyDrop::drop(&mut eng2)` runs (invalidating earlier shared pointers under Stacked Borrows) before `read_volatile(ss_ptr)` / `read_volatile(sk_ptr)`.
- **Minimal Exact Fix**:
  - In `bao1x-p256-bio` tests: keep `let sfr_ptr = fake_sfrs.as_mut_ptr();` and write via `sfr_ptr.add(idx).write_volatile(...)`.
  - In `bao1x-x25519-trng` test: derive `ss_ptr` / `sk_ptr` from `&mut eng` (`addr_of_mut!`) or inspect via a `#[cfg(test)]` raw-byte slice helper on `eng` after `poll_x25519` / `drop`.

---

## Verified Clean Surfaces (Wave-2 Re-Audit)

| Module | `unsafe` / `asm!` Surface Verified | Verdict |
|---|---|---|
| `crates/bao-sim-host/src/capped_alloc.rs` | `CappedAllocator::realloc` (up-front `new_size` reserve), `CappedSlabArena` base-relative offsets + `base_addr` move guard + `realloc_inner` (shrink / right-grow / fallback) + RV32 `csrrci`/`csrsi` without `nomem` + `SeqCst` fences + `wrapping_add` counters | **CLEAN** |
| `crates/bao1x-rram-vault/src/rram.rs` | Opaque non-`Copy` `HardwareRram`, `unsafe new()`, 2-pass I-cache `commit_word32_icache` (`BLEP-004` zero `RRC_CR` reads, `li {tmp}, 0` register scrub, `scratch_page.zeroize()`, `Zeroizing` buffers), `cache_flush` | **CLEAN** |
| `crates/bao1x-rram-vault/src/nv_store.rs` | `pub unsafe fn mount_hardware()` with disjoint compile-time checked partitions (`0x603B_0000..0x603B_4000` & `0x603B_4000..0x603C_4000`) | **CLEAN** |
| `crates/bao1x-rram-vault/src/keyvault.rs` | `unsafe fn connect` / `ecall_status` / `ecall_public_key` / `ecall_sign_hash` with `inout("t0")`, `inlateout("a0")`, `out("a1")`/`inout("a1")` clobbers and explicit `t0` vs `a7` ABI safety docs | **CLEAN** |
| `crates/bao1x-p256-bio/src/hal.rs` | `unsafe fn new_hardware`/`from_bases`, `BLEP-002`/`BLEP-003` enforcement, `cdc_pace` (3× `SFR_CFGINFO` + fences), `clear_fifos_and_events`, `is_early_trap_fault`, `scrub_bio_stack_sram`/`scrub_bio_full_sram`/`scrub_core_imem_tail` (halts core first per `bio_bdma.sv:1738`) | **CLEAN (prod)** |
| `crates/bao1x-x25519-trng/src/bio_hal.rs`, `birational.rs`, `pool.rs`, `csprng.rs`, `engine.rs` | `MmioBioTransport` `BLEP-002`/`BLEP-003` + full IMEM readback + `ctrl_settle`/`cdc_pace`, `zeroize_volatile`/`zeroize_u32_volatile`, `EphemeralPool` single-use pop+wipe, in-place `ref mut` zeroization in `engine.rs` | **CLEAN (prod)** |
| `crates/bao1x-zkne-sym/src/aes128.rs` | `aes128_key_schedule_zkne` (exact 44-word writes, early-clobbers, `k0..k3, t0..t1` reg scrub, `.option push/pop`), `aes128_encrypt_words_zkne` (exact 44-word reads, `options(readonly, nostack)`, `t0..t3` reg scrub), aligned 32-bit `ctr_xor_in_place` & `ctr_xor_stream` | **CLEAN** |
