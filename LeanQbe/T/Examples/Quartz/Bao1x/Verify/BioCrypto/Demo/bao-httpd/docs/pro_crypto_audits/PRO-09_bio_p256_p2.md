# Cryptographic Security Audit — Slice PRO-09 (`bao1x-p256-bio` Engine Part 2 & HAL)

- **Audited Files**:
  - `crates/bao1x-p256-bio/src/engine.rs` (lines 451–907)
  - `crates/bao1x-p256-bio/src/hal.rs` (lines 1–717)
- **Trusted References**:
  - BoringSSL: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc`, `crypto/mem.cc`
  - Baochip-1x Silicon Errata: `BLEP-001`, `BLEP-002`, `BLEP-003`, `bio_bdma.sv`, `xous-core#1019`, `xous-core#1039`
  - Reference Controller: `crates/bao1x-bio-loader/src/{controller.rs, regs.rs}`

## Summary of Findings

| Severity | Count | Findings |
| :--- | :---: | :--- |
| **CRITICAL** | 0 | — |
| **HIGH** | 2 | **PRO-09-1** (`OneCoreOnlineS` early-trap FIFO confusion leaks 32 bits of $k^{-1}$ & emits `z` as `s`), **PRO-09-2** (`MmioBioP256Transport` missing `SFR_CTRL` CDC settle, IMEM word-0 latch, and RV32 `fence iorw, iorw`) |
| **MEDIUM** | 2 | **PRO-09-3** (Unhedged deterministic RFC 6979 default without post-sign verification), **PRO-09-4** (Unzeroized `k_sc`/`k_inv_sc` stack copies in `OneCoreMulBase`) |
| **LOW** | 4 | **PRO-09-5** (`cancel_sign` leaves stale `Queued` indices in `pending_ring`), **PRO-09-6** (Unchecked FIFO full/empty in `push_fifo_words`/`pop_fifo_words`), **PRO-09-7** (Partial IMEM readback verify & cores left running on push error), **PRO-09-8** (Global DMA filter overwrite with unmasked cores running & missing `Isochronous` check in `BioLoaderAdapter`) |
| **INFO** | 1 | **PRO-09-9** (Residual BIO IMEM/stack SRAM secrets on `cancel_sign`/`Drop` & `try_bio_or_fallback` doc note) |

### Silicon Errata Compliance Checklist
- **`BLEP-001` (BIO register aliasing / `C-BUG2` / `fence`)**: N/A to host Rust code; embedded blobs are externally scanned.
- **`BLEP-002` (`SFR_CONFIG[7:6]` DMA filter disable bits)**: **PASS** — `hal.rs:78, 225` writes `SFR_CONFIG_SAFE_ISOCHRONOUS = 0x300` (bits 6 & 7 strictly `0`); `BioLoaderAdapter` delegates to `BioController`.
- **`BLEP-003` (Write-only BIO SFRs)**: **PASS** — zero reads of `0x84, 0x88, 0xA0, 0xA4, 0xE0..0xFC` anywhere in `hal.rs`.
- **`xous-core#1019` (Ragged LE IMEM packing)**: **PASS** — `imem_word_from_bytes` (`hal.rs:98-103`) uses `u32::from_le_bytes` with zero-padded high bytes.
- **`xous-core#1039` (`SFR_EXTCLOCK` bitmask)**: **PASS** — `hal.rs:240-241` clears only `!(mask as u32)`.

---

## Detailed Findings

### [HIGH] PRO-09-1: `OneCoreOnlineS` Early-Trap FIFO Level Confusion Leaks 32 Bits of $k^{-1} \bmod n$ and Emits Digest `z` as `s`
- **Location**: `crates/bao1x-p256-bio/src/engine.rs:530-535, 645-648, 675-686`; `crates/bao1x-p256-bio/src/hal.rs:334-345, 461-476`
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:165-181` (BoringSSL computes $s = k^{-1}(m + rd) \bmod n$ atomically and only declassifies the completed $(r, s)$ scalars; $k^{-1}$ is never exposed in outputs or telemetry).
- **Exploit / Failure Scenario**:
  In `OneCoreOnlineS`, the host pushes 8 words to all four hardware FIFOs (`engine.rs:645-648`):
  - `FIFO0` = `r` (8 words)
  - `FIFO1` = `d` (8 words)
  - `FIFO2` = `z` (8 words)
  - `FIFO3` = `k_inv` (8 words, secret $k^{-1} \bmod n$)

  Completion is polled via `is_op_complete([0, 0, 8, 1])` (`engine.rs:532`). However, both `MmioBioP256Transport::is_op_complete` (`hal.rs:339-343`) and `BioLoaderAdapter::is_op_complete` (`hal.rs:465-474`) **ignore banks where `need == 0`** and only check `fifo_level(bank) >= need` for `need > 0`:
  ```rust
  for (bank, &need) in expected_levels.iter().enumerate() {
      if need > 0 && self.fifo_level(bank) < need {
          return false;
      }
  }
  ```
  If Core 0 traps prematurely (e.g., due to an IMEM corruption, illegal instruction, or voltage/clock fault) **before** consuming its input FIFOs, `SFR_DBG0[12] == 1` while `SFR_FLEVEL` holds `[8, 8, 8, 8]`. Because `8 >= 8` (FIFO2) and `8 >= 1` (FIFO3), `is_op_complete([0, 0, 8, 1])` returns `true`! Subsequently:
  1. `pop_fifo_words(2, &mut s_words)` (`engine.rs:675`) pops the unconsumed **digest `z`** and treats it as `s_raw_be`, emitting `(r, normalize_low_s_be(z))` as a "completed" signature whenever `1 <= z < n`.
  2. `pop_fifo_words(3, &mut cyc)` (`engine.rs:676`) pops `k_inv_le[0]` — **the least-significant 32 bits of the secret nonce inverse $k^{-1} \bmod n$** — and stores it in public telemetry `self.stats.last_online_s_cycles` (`engine.rs:685`).
- **Minimal Exact Fix**:
  Read `SFR_FLEVEL` once in `is_op_complete` and require **exact** FIFO level equality across all 4 banks (`level == expected_levels[bank]`, including `0` for consumed input FIFOs). For single-core modes (or once all cores in `core_mask` have trapped), treat `SFR_DBG0[12] == 1` with mismatched FIFO levels as an immediate `CryptoError::HardwareFault`.
  ```rust
  fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
      if (self.reg_read(regs::SFR_DBG0) & SFR_DBG_TRAP_BIT) == 0 {
          return false;
      }
      let flevel = self.reg_read(regs::SFR_FLEVEL);
      for (bank, &need) in expected_levels.iter().enumerate() {
          let level = ((flevel >> (bank * 4)) & 0xF) as u8;
          if level != need {
              return false;
          }
      }
      true
  }
  ```

---

### [HIGH] PRO-09-2: `MmioBioP256Transport` Omits `SFR_CTRL` CDC Settle Reads, IMEM Word-0 Latch, and RV32 `fence iorw, iorw`
- **Location**: `crates/bao1x-p256-bio/src/hal.rs:203-214, 262-273, 294-312, 315-318`
- **BoringSSL / Hardware Reference**: `bio_bdma.sv:1738, 1969, 2368`; reference implementation in `crates/bao1x-bio-loader/src/controller.rs:244-258, 317-327` and `crates/bao1x-bio-loader/src/regs.rs:444-451`; BoringSSL `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:120-182` (race-free deterministic execution of scalar multiplication and signing).
- **Exploit / Failure Scenario**:
  `MmioBioP256Transport` lacks four hardware synchronization invariants enforced by `BioController`:
  1. **No `pclk -> aclk` CDC settle in `halt_masked()` (`hal.rs:209-214`)**: `halt_masked` writes `SFR_CTRL` and returns after a bare `compiler_fence(Ordering::SeqCst)`. Calling `load_program()` (`hal.rs:262-273`) immediately writes IMEM while `en_sync[k]` may still be `1` on `aclk`, causing `bio_bdma.sv:1738` (`imem_wr_mode = en_sync == 0`) to silently drop the first IMEM word writes (notably on `OneCoreSplit` mode switches between `OneCoreMulBase` and `OneCoreOnlineS`, or after `cancel_sign`).
  2. **No CDC settle between halt and `clear_fifos_and_events()` in `restart_cores()` (`hal.rs:295-296`) and `stop_cores()` (`hal.rs:316-317`)**: Still-running BIO cores can push/pop FIFOs or set event bits *after* `SFR_FIFO_CLR`/`SFR_EVENT_CLR`.
  3. **No dummy IMEM word-0 read and no post-restart 3× `SFR_CFGINFO` settle in `restart_cores()` (`hal.rs:298-311`)**: Missing the `imem_read(core, 0)` APB bridge latch (`bio.c:652`) and the 3× `SFR_CFGINFO` CDC settle reads (`controller.rs:248-251`) allows the immediately following `push_fifo_words()` to race with `a_restart[k]` resetting `regfifo[k]` (`bio_bdma.sv:1969`), silently dropping `k` or `d` words.
  4. **No hardware memory barrier**: `compiler_fence(Ordering::SeqCst)` emits zero RISC-V instructions; `MmioBioBus::fence()` (`regs.rs:444-451`) emits `fence iorw, iorw` on `riscv32` to order uncached MMIO writes.
- **Minimal Exact Fix**:
  Add `fence_io()` (emitting `core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags))` under `#[cfg(target_arch = "riscv32")]`) and `ctrl_settle()` (polling `(SFR_CTRL & 0x0FF0) == 0` followed by 3× `reg_read(regs::SFR_CFGINFO)`). Call `ctrl_settle()` in `halt_masked()` and `restart_cores()`, and perform `let _ = self.imem_read(core, 0);` for each core in `mask` before asserting `start_val` in `restart_cores()`.

---

### [MEDIUM] PRO-09-3: Unhedged Deterministic RFC 6979 Default Without Post-Sign Verification Enables Fault-Injection Key Recovery
- **Location**: `crates/bao1x-p256-bio/src/engine.rs:565-589, 688-710, 726-728, 793-795`
- **BoringSSL Reference**: `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:240-265` (BoringSSL always mixes fresh CSPRNG entropy with `SHA512(priv_key || digest)` via `ec_random_nonzero_scalar`, ensuring a faulted signature never shares a nonce with an unfaulted signature).
- **Exploit / Failure Scenario**:
  `P256SignEngine::submit_sign` (`engine.rs:726-728`) and `AsyncP256Sign::submit_p256_sign` (`engine.rs:793-795`) unconditionally call `self.submit_sign_hedged(digest, None)` (pure deterministic RFC 6979 with zero TRNG hedging). Meanwhile, neither `FullMultiCore` (`engine.rs:565-589`) nor `OneCoreOnlineS` (`engine.rs:688-710`) verifies the BIO-produced `(r, s)` against `self.pub_sec1` before returning it. On 700 MHz BIO cores without ECC SRAM or lockstep redundancy, any single transient or injected fault during signing of a repeatable digest (e.g., non-TLS callers, ACME, or replayed prehash) yields a faulty signature $(r, s')$ under the same deterministic nonce $k$ as a valid signature $(r, s)$, allowing full recovery of the ECDSA private key $d$.
- **Minimal Exact Fix**:
  Thread fresh 32-byte CSPRNG hedging entropy into `submit_sign` (matching BoringSSL's hedged nonce generation) or require an optional CSPRNG hook on `BioP256SignEngine` so the trait entry points always hedge RFC 6979 §3.6 by default; optionally verify `(r, s)` before releasing signatures on fault-sensitive paths.

---

### [MEDIUM] PRO-09-4: Unzeroized `p256::Scalar` Nonce Copies (`k_sc`, `k_inv_sc`) and `FieldBytes` Temporary on Stack in `OneCoreMulBase`
- **Location**: `crates/bao1x-p256-bio/src/engine.rs:630-638`
- **BoringSSL Reference**: `crypto/mem.cc` (`OPENSSL_cleanse` volatile zeroization of secret material) and `crypto/fipsmodule/ecdsa/ecdsa.cc.inc:269` (`CONSTTIME_SECRET(k.words, sizeof(k.words))`).
- **Exploit / Failure Scenario**:
  While `engine.rs` carefully zeroizes `k_be`, `k_le`, `k_inv_be`, and `k_inv_le` (annotated `BIO-01`), lines 630–638 create stack copies of the secret ECDSA nonce $k$ and its modular inverse $k^{-1} \bmod n$ that are **never zeroized**:
  ```rust
  let k_sc = <Scalar as Reduce<U256>>::reduce_bytes((&k_be).into());
  k_be.zeroize();
  let Some(k_inv_sc) = Option::<Scalar>::from(k_sc.invert()) else { ... };
  let mut k_inv_be: [u8; 32] = k_inv_sc.to_bytes().into();
  ```
  `p256::Scalar` is `Copy` and does not implement `Drop`/`ZeroizeOnDrop`. Both `k_sc` and `k_inv_sc` (plus the temporary `FieldBytes` returned by `k_inv_sc.to_bytes()`) remain intact on the VexRiscv stack after `poll_active_hw()` returns. Exposure of either $k$ or $k^{-1}$ from a single signature directly yields the private key $d = r^{-1}(sk - z) \bmod n$.
- **Minimal Exact Fix**:
  ```rust
  let mut k_sc = <Scalar as Reduce<U256>>::reduce_bytes((&k_be).into());
  k_be.zeroize();
  let k_inv_opt = Option::<Scalar>::from(k_sc.invert());
  k_sc.zeroize();
  let Some(mut k_inv_sc) = k_inv_opt else {
      self.finish_slot(slot_idx, Err(CryptoError::HardwareFault));
      return;
  };
  let mut k_inv_bytes = k_inv_sc.to_bytes();
  k_inv_sc.zeroize();
  let mut k_inv_be: [u8; 32] = k_inv_bytes.into();
  k_inv_bytes.zeroize();
  let mut k_inv_le = be_bytes_to_le_words(&k_inv_be);
  k_inv_be.zeroize();
  ```

---

### [LOW] PRO-09-5: `cancel_sign` on a `Queued` Job Leaves Stale `slot_idx` in `pending_ring`
- **Location**: `crates/bao1x-p256-bio/src/engine.rs:747-767` (interacting with `296-299, 479-484`)
- **BoringSSL Reference**: N/A (async engine queue state machine).
- **Exploit / Failure Scenario**:
  When `cancel_sign(id)` cancels a `Queued` job (`was_running == false`), it wipes `self.slots[slot_idx]` to `SlotState::Empty` without removing `slot_idx` from `self.pending_ring` or decrementing `self.pending_len`. If a peer triggers `MAX_JOBS` submit-then-cancel cycles (e.g., aborted TLS handshakes) while one BIO job is `Running`, `pending_len` reaches `MAX_JOBS` with stale indices, causing `submit_sign_hedged` (`engine.rs:296`) to reject new sign requests with `CryptoError::QueueFull` even when `MAX_JOBS - 1` slots are `Empty`. Additionally, reusing a cancelled `slot_idx` places duplicate indices into `pending_ring`, enabling out-of-order dispatch.
- **Minimal Exact Fix**:
  In `cancel_sign`, when `!was_running`, compact `pending_ring` by removing the matching `slot_idx` entry (bounded `O(MAX_JOBS)` where `MAX_JOBS <= 255`) and decrementing `pending_len`.

---

### [LOW] PRO-09-6: Unchecked FIFO Full/Empty in `push_fifo_words` and `pop_fifo_words`
- **Location**: `crates/bao1x-p256-bio/src/hal.rs:320-332, 347-359, 453-459, 478-484`
- **BoringSSL / Hardware Reference**: `crates/bao1x-bio-loader/src/controller.rs:525-555` (`fifo_try_push` / `fifo_try_pop`); `bio_bdma.sv` (writes to a full 8-word FIFO are silently dropped; reads from an empty FIFO return stale `last_pop`).
- **Exploit / Failure Scenario**:
  Neither `MmioBioP256Transport` nor `BioLoaderAdapter` checks `SFR_FLEVEL` before pushing or popping words. If a FIFO is unexpectedly non-empty before `push_fifo_words`, the MSW of `k`, `d`, `z`, or `k_inv` is silently dropped by hardware; if `pop_fifo_words` is invoked with fewer than `out.len()` words present, stale `last_pop` data is returned as `Ok(())`.
- **Minimal Exact Fix**:
  In `BioLoaderAdapter`, use `self.ctrl.fifo_try_push(f, w)` / `self.ctrl.fifo_try_pop(f)` (mapping errors to `CryptoError::HardwareFault`). In `MmioBioP256Transport`, check `self.fifo_level(fifo as usize) < 8` before each push and `self.fifo_level(fifo as usize) >= out.len() as u8` before popping.

---

### [LOW] PRO-09-7: Partial IMEM Readback Verify & Cores Left Running on Partial `push_fifo_words` Failure
- **Location**: `crates/bao1x-p256-bio/src/hal.rs:274-283`; `crates/bao1x-p256-bio/src/engine.rs:431-470, 642-664`
- **BoringSSL / Hardware Reference**: `crates/bao1x-bio-loader/src/controller.rs:384-397` (full-word IMEM readback verification).
- **Exploit / Failure Scenario**:
  1. `MmioBioP256Transport::load_program` (`hal.rs:274-283`) only verifies word `0` and `last_word_idx`, leaving up to 1,022 interior instruction words unverified against APB write glitches.
  2. In `launch_attempt` (`engine.rs:431-470`) and `OneCoreOnlineS` dispatch (`engine.rs:642-664`), if `push_fifo_words` fails after `restart_cores` succeeded (on a checked or fallible transport), the BIO cores are left running with partial secret words (`k` or `d`) in the FIFOs while `self.active` remains `Idle`.
- **Minimal Exact Fix**:
  Verify every written word in `MmioBioP256Transport::load_program` (matching `BioController::load_imem_bytes`); on `Err` in `launch_attempt` and `OneCoreOnlineS` dispatch, call `self.transport.stop_cores(mask)`.

---

### [LOW] PRO-09-8: Global DMA Filter Reconfiguration With Unmasked Cores Running & Missing `Isochronous` Check in `BioLoaderAdapter`
- **Location**: `crates/bao1x-p256-bio/src/hal.rs:218-249, 396-412`
- **Hardware Reference**: `bio_bdma.sv:2528` (filter registers are assumed static relative to active DMA), `BLEP-002` (`SFR_CONFIG = 0x300`).
- **Exploit / Failure Scenario**:
  1. In 3-core (`0x07`) or 1-core (`0x01`) mode, `MmioBioP256Transport::init` only halts `core_mask` before overwriting global `SFR_CONFIG`, `SFR_MEM/PERI_GUTTER_WO`, and all 4 `SFR_FILTER_BASE/BOUNDS_*_WO` pairs (and clearing all 4 FIFOs and 24 event bits). If Core 3 is concurrently running DMA (e.g., `StaticThreePlusOne`), reprogramming live filter registers violates `bio_bdma.sv:2528`.
  2. `BioLoaderAdapter::init` (`hal.rs:396-412`) never verifies or sets `SafeSfrConfig::ISOCHRONOUS_FILTERED`, so a `BioController` initialized in another clocking mode will silently mis-clock the P-256 kernels.
- **Minimal Exact Fix**:
  Document that `MmioBioP256Transport::init` requires all DMA-issuing BIO cores to be halted before initialization (or halt `0x0F` when configuring global filters); in `BioLoaderAdapter::init`, enforce `SafeSfrConfig::ISOCHRONOUS_FILTERED` via `self.ctrl.set_sfr_config(SafeSfrConfig::ISOCHRONOUS_FILTERED)`.

---

### [INFO] PRO-09-9: Residual BIO IMEM/Stack Secrets on `cancel_sign`/`Drop` & `try_bio_or_fallback` Doc Note
- **Location**: `crates/bao1x-p256-bio/src/engine.rs:161-170, 760-765, 816-828`
- **Details**:
  1. `stop_cores` halts BIO cores and pulses `SFR_FIFO_CLR`, but does not scrub the BIO cores' private 4 KiB IMEM/stack SRAM where `d`, `k`, and scalar-mul intermediates reside during execution. On `Drop` (or before reassigning BIO to another peripheral), wiping BIO IMEM/stack SRAM provides defense-in-depth.
  2. `BioOrSwP256Engine::try_bio_or_fallback` (`engine.rs:825`) returns `Err(CryptoError::InvalidInput)` rather than falling back to `SwP256Signer` if the requested `BioP256KernelMode` Cargo feature is disabled (because `check_mode_enabled` returns `InvalidInput`), slightly diverging from its doc comment ("returns `Err` only if `secret_be` itself is invalid").
