# XAUD-06: Exhaustive `unsafe` Rust Audit — Part 2 (Allocators, Binaries, RRAM Vault, Zkne `asm!`, BIO P-256 HAL, `#![forbid(unsafe_code)]`)

**Auditor**: XAUD-06 (Read-Only Cryptographic & Systems Security Audit)
**Date**: 2026-12-26
**Target Repository**: `bao-httpd` (Baochip-1x RV32IMAC + Zkne / Host Simulation)
**Trusted Behavioral Reference**: BoringSSL (`/google/src/files/head/depot/google3/third_party/openssl/boringssl/src/`)

---

## Executive Summary

An exhaustive line-by-line audit of all `unsafe` blocks, `unsafe fn`, `unsafe impl`, inline `asm!`, raw pointers, `static mut`, `MaybeUninit`, `UnsafeCell`, `GlobalAlloc`, `Send`/`Sync`, and `#![forbid(unsafe_code)]` boundaries was performed across Part 2 of the codebase:

| Crate / Binary | `unsafe` Surface Audited | Status / Top Severity |
|---|---|---|
| `crates/bao-sim-host/src/capped_alloc.rs` & `virtual_nic.rs` | `GlobalAlloc`, `CappedSlabArena`, RV32 `csrrci`/`csrsi` `asm!`, `Sync`, `TapNic` libc FFI | **2 HIGH**, 1 LOW |
| `crates/bao1x-rram-vault/src/` | `HardwareRram` I-cache commit `asm!`, `cache_flush`, `Sv32KeyVaultClient` `ecall` `asm!` | **1 HIGH**, **1 MEDIUM**, 1 MEDIUM (reg scrub) |
| `bins/bao1x-httpd/src/` | `static mut MaybeUninit`, `MmioPkeBackend`, `pke_clock_init`, TRNG MMIO, `wipe_bytes`, clock ungating | **2 MEDIUM**, 2 LOW |
| `crates/bao1x-zkne-sym/src/` | RV32 `Zkne` `aes32esmi`/`aes32esi` `asm!` kernels, aligned `u32` CTR pointer ops | **CLEAN** (1 INFO) |
| `crates/bao1x-p256-bio/src/` | `MmioBioP256Transport` HAL (`new_hardware`, `from_bases`), unit-test MMIO shim | **CLEAN (prod)** (1 LOW in `#[cfg(test)]`) |
| `bins/bao1x-sram-loader/src/` | `NullAlloc`, SRAM `copy_nonoverlapping`/`from_raw_parts`, `jump_to_sram` `asm!`, `CorigineUdc::new` | **CLEAN** |
| `bins/bao1x-ncm-probe/src/` | `NullAlloc`, `CorigineNcm::new_default_ifram1` (uses safe `StaticSlot`/`StaticBuf`) | **CLEAN** |
| `bins/bao1x-bench-sram/src/` | `NullAlloc`, IFRAM0 scratch slice, SCE/BIO/PKE/TRNG MMIO | **CLEAN** |
| All 12 `#![forbid(unsafe_code)]` crates | `src/`, `build.rs`, `include!()` generated outputs, `Cargo.toml` | **VERIFIED ZERO ESCAPES** |

### Severity Tally
- **CRITICAL**: 0
- **HIGH**: 3 (`XAUD06-H1`, `XAUD06-H2`, `XAUD06-H3`)
- **MEDIUM**: 3 (`XAUD06-M1`, `XAUD06-M2`, `XAUD06-M3`)
- **LOW**: 3 (`XAUD06-L1`, `XAUD06-L2`, `XAUD06-L3`)
- **INFO**: 1 (`XAUD06-I1`)

---

## Detailed Findings

### [XAUD06-H1] HIGH — `CappedSlabArena` Safe API Causes Use-After-Free / Memory Corruption on Struct Move (Self-Referential Raw Pointers)

- **Location**: `crates/bao-sim-host/src/capped_alloc.rs:247-270, 272-350, 352-401, 409-426, 486-514`
- **BoringSSL Reference**: `crypto/mem.cc:90-97` (disjoint valid allocation pointer invariants)
- **Root Cause**:
  `CappedSlabArena<CAP>` embeds its backing byte array `buf: UnsafeCell<AlignedBuf<CAP>>` inline and stores **absolute raw pointers** into `self.buf` inside `ArenaState::head: *mut FreeNode`, every `FreeNode::next: *mut FreeNode`, and every `AllocMeta::block_start: usize`.
  However:
  1. `CappedSlabArena::new()` (line 420) is a **safe** `pub const fn` returning `CappedSlabArena<CAP>` by value, and `CappedSlabArena` is `Unpin` (freely movable on the stack, into `Box`, or via `core::mem::swap`).
  2. `CappedSlabArena::stats(&self)` (line 501) and `CappedSlabArena::try_alloc(&self, layout)` (line 487) are **safe** public methods that invoke `ensure_init(base, CAP)`, writing `self.head = start as *mut FreeNode` (an absolute pointer to the current address of `self.buf`) and setting `self.initialized = true`.
  3. If a caller initializes the arena (even with **zero** live allocations, e.g., via `stats()`, or after `try_alloc` + `free`), moves the `CappedSlabArena` value to a new address, and subsequently calls safe `try_alloc(...)`, `ensure_init` returns early because `self.initialized == true` and `alloc_inner` reads/writes through the **dangling `self.head` pointer** pointing into the moved-from stack frame or freed memory.
  - Note: In `bins/bao1x-httpd/src/main.rs:192`, `ALLOC` is a `static`, so production bare-metal firmware does not move it; however, `CappedSlabArena` is an exported public library API in `bao-sim-host` with a 100%-safe-Rust UB trigger.
- **Minimal Trigger (100% Safe Rust)**:
  ```rust
  use core::alloc::Layout;
  use bao_sim_host::capped_alloc::CappedSlabArena;

  let arena = CappedSlabArena::<4096>::new();
  let _ = arena.stats(); // sets initialized = true and head = &arena.buf (stack addr A)
  let moved = Box::new(arena); // moves arena to heap addr B; head still points to stack addr A
  // Dereferences dangling stack pointer A -> UB / stack corruption in safe Rust!
  let _ = moved.try_alloc(Layout::from_size_align(64, 8).unwrap());
  ```
- **Exact Fix**:
  1. Replace absolute pointers in `ArenaState::head`, `FreeNode::next`, and `AllocMeta::block_start` with `usize` byte offsets relative to `base` (using `usize::MAX` as `NONE`, resolving via `base.add(off)`), which also resolves Strict Provenance violations (`XAUD06-L3`).
  2. Record `base_addr: usize` in `ArenaState` and enforce pin-safety: either mark `CappedSlabArena` `!Unpin` (`core::marker::PhantomPinned`) and require `Pin<&Self>` for `try_alloc`/`free`, **or** in `with_lock` detect `state.base_addr != base as usize` — if `state.live_bytes == 0`, rebase cleanly (trivial with relative offsets), and if `state.live_bytes > 0`, fail closed (panic/return null) rather than dereferencing dangling memory.

---

### [XAUD06-H2] HIGH — `CappedSlabArena::with_lock` RV32 Interrupt Critical Section Uses `options(nomem)`, Allowing Compiler Reordering Across `csrrci`/`csrsi` (Deadlock)

- **Location**: `crates/bao-sim-host/src/capped_alloc.rs:442-448, 457-464`
- **BoringSSL Reference**: `crypto/mem.cc:101-113` (allocator lock & re-entrancy safety invariants)
- **Root Cause**:
  `CappedSlabArena` is the production `#[global_allocator]` for `bins/bao1x-httpd` on RV32 (`bins/bao1x-httpd/src/main.rs:191-192`). On `target_arch = "riscv32"`, `with_lock` disables M-mode interrupts before acquiring `self.lock` and re-enables them after releasing `self.lock`:
  ```rust
  // Acquire (lines 458-462)
  core::arch::asm!(
      "csrrci {0}, mstatus, 8",
      out(reg) prev,
      options(nomem, nostack, preserves_flags),
  );
  // ... self.lock.compare_exchange_weak(false, true, Acquire, Relaxed) ...

  // Release in UnlockGuard::drop (lines 443-446)
  // self.lock.store(false, Ordering::Release);
  core::arch::asm!(
      "csrsi mstatus, 8",
      options(nomem, nostack, preserves_flags),
  );
  ```
  Because **`options(nomem)`** is specified, Rust lowers these `asm!` blocks to LLVM inline assembly with `memory(inaccessiblemem: readwrite)` — explicitly telling LLVM they do **not** alias accessible memory (including `self.lock`). LLVM is therefore legally permitted to:
  - hoist `self.lock.compare_exchange_weak(false, true, ...)` **above** `csrrci mstatus, 8`, and/or
  - sink `self.lock.store(false, Ordering::Release)` **below** `csrsi mstatus, 8`.
  If an M-mode interrupt fires in either window while `self.lock == true` and enters the allocator, the ISR spins forever on single-core RV32 (**hard deadlock until 50 s WDT reset**).
  Compare `crates/bao1x-rram-vault/src/rram.rs:259-263, 340-343`, which correctly omits `nomem` on `csrrci`/`csrsi mstatus, 0x8`.
- **Minimal Trigger**:
  Compile `bao1x-httpd` for `riscv32imac-unknown-none-elf` with LTO/inlining enabled (`opt-level = "s"`/`3`) while M-mode IRQs are enabled; LLVM is free to schedule `amoswap`/`lr.w`/`sc.w` on `self.lock` outside the `csrrci`/`csrsi` bracket.
- **Exact Fix**:
  Remove `nomem` from both `asm!` blocks and add explicit `core::sync::atomic::compiler_fence(Ordering::SeqCst)` barriers:
  ```rust
  // On entry:
  unsafe {
      core::arch::asm!(
          "csrrci {0}, mstatus, 8",
          out(reg) prev,
          options(nostack, preserves_flags),
      );
  }
  core::sync::atomic::compiler_fence(Ordering::SeqCst);

  // In UnlockGuard::drop, after self.lock.store(false, Ordering::Release):
  core::sync::atomic::compiler_fence(Ordering::SeqCst);
  unsafe {
      core::arch::asm!(
          "csrsi mstatus, 8",
          options(nostack, preserves_flags),
      );
  }
  ```

---

### [XAUD06-H3] HIGH — `HardwareRram` Is a Safe `Copy` Unit Struct Permitting Unchecked Safe-Rust Overwrite of Executing XIP Firmware (`.text`/`.rodata`) and M-Mode Key-Vault

- **Location**: `crates/bao1x-rram-vault/src/rram.rs:231-237, 353-408`
- **BoringSSL Reference**: Rust memory-model soundness (`&'static` immutability) & Baochip-1x `BLEP-004` / M-mode TCB isolation
- **Root Cause**:
  `pub struct HardwareRram;` is a public unit struct deriving `Debug, Default, Clone, Copy` with a **safe** `pub const fn new() -> Self` and a **safe** `RramBackend::write_word32_raw(&mut self, page_addr: u32, data: &[u8; 32])` implementation.
  `write_word32_raw` validates only `0x6006_0000 <= page_addr < 0x603D_A000`. That range encompasses:
  1. `0x6006_0000..0x603B_0000`: The executing firmware's own XIP `.text` and `.rodata` (including live `&'static [u8]` / `&'static str` references). Mutating memory backing active `&'static` references via a **safe** Rust function is immediate **Undefined Behavior** and allows arbitrary self-modifying code without `unsafe`.
  2. `0x603D_9000..0x603D_A000`: The M-mode Key-Vault page storing TLS leaf and ACME private keys — completely bypassing `RramRegion::new_user_data`'s compile-time anti-KeyVault guard (`rram.rs:466-476`).
  3. `commit_word32_icache` executes M-mode privileged `csrrci mstatus, 0x8` (`rram.rs:260`), which traps with Illegal Instruction if called from S-mode/U-mode despite having a safe API.
  4. Because `HardwareRram` is `Copy` and a unit struct, any safe code can construct aliased handles at will.
- **Minimal Trigger (100% Safe Rust on Baochip-1x)**:
  ```rust
  use bao1x_rram_vault::{HardwareRram, RramBackend};
  let mut hw = HardwareRram; // or HardwareRram::new()
  // Overwrites XIP firmware .text/.rodata or M-mode Key-Vault with zero `unsafe`:
  let _ = hw.write_word32_raw(0x6006_0000, &[0u8; 32]);
  let _ = hw.write_word32_raw(0x603D_9000, &[0u8; 32]);
  ```
- **Exact Fix**:
  Make `HardwareRram` a non-`Copy`, non-`Default` opaque struct with an `unsafe` constructor:
  ```rust
  #[derive(Debug)]
  pub struct HardwareRram {
      _priv: (),
  }
  impl HardwareRram {
      /// # Safety
      /// Caller must run in M-mode with exclusive ownership of the RRC controller (`0x4000_0000`)
      /// and must confine all writes to RRAM partitions disjoint from live XIP `.text`/`.rodata`
      /// (e.g., via `RramRegion::new_user_data` or `RramRegion::new_keyvault`).
      pub const unsafe fn new() -> Self {
          Self { _priv: () }
      }
  }
  ```
  (Also mark `RramBackend::write_word32_raw` or restrict `HardwareRram` creation strictly to `unsafe` callers.)

---

### [XAUD06-M1] MEDIUM — `Sv32KeyVaultClient::ecall_*` Are Safe `pub fn`s Issuing Raw `ecall` With Legacy `t0` ABI & Unchecked Register-Preservation Assumptions

- **Location**: `crates/bao1x-rram-vault/src/keyvault.rs:337-395`
- **BoringSSL Reference**: FFI / syscall ABI safety contract
- **Root Cause**:
  `Sv32KeyVaultClient::ecall_status`, `ecall_public_key(&mut [u8; 64])`, and `ecall_sign_hash(&[u8; 32], &mut [u8; 64])` are **safe `pub fn`s** that unconditionally execute inline `asm!("ecall", ...)` on `riscv32` using `in("t0")` (`91`/`93`/`94`, `dabao-sdk` legacy ABI):
  1. **ABI mismatch footgun**: `crates/bao1x-sv32-vault` uses `a7` (`1..=8`) as the `ecall` opcode, whereas `bao1x-rram-vault::Sv32KeyVaultClient` loads `t0` (`91`/`93`/`94`) and leaves `a7` holding an **arbitrary compiler-allocated value**. If invoked under `bao1x-sv32-vault`'s M-mode trap handler (or in M-mode with no S-mode trap handler), `ecall` either traps fatally (`mcause = 11`) or dispatches a random `a7` opcode with mismatched `a0`/`a1` buffer pointers.
  2. **Unchecked register preservation**: `in("t0")` (lines 343, 362, 382) and `in("a1")` (line 384) tell LLVM the trap handler **never modifies `t0` or `a1`**. Both `t0` and `a1` are caller-saved in the RV32 ABI; any trap handler that clobbers `t0`/`a1` without restoring them silently corrupts live Rust variables across the `ecall`.
  3. **Unsafe hypercall contract exposed as safe API**: Passing raw pointers (`pub_xy.as_mut_ptr()`, `sig.as_mut_ptr()`) to an external M-mode handler assumes the installed trap handler honors exact 32 B / 64 B bounds.
- **Minimal Trigger**:
  Call `Sv32KeyVaultClient::ecall_sign_hash(&digest, &mut sig)` from safe code when `bao1x-sv32-vault`'s `a7`-dispatched trap handler is active (or in M-mode bare-metal `bao1x-httpd`).
- **Exact Fix**:
  1. Mark `ecall_status`, `ecall_public_key`, `ecall_sign_hash`, and `Sv32KeyVaultClient::connect` as `unsafe fn` with explicit `# Safety` preconditions specifying the required M-mode `t0`-ABI trap handler and full GPR-save/restore guarantee (or deprecate in favor of `bao1x-sv32-vault`'s `a7` ABI).
  2. Change `in("t0")` to `inout("t0") id => _` and `in("a1")` to `inout("a1") ptr => _` so LLVM never assumes `t0`/`a1` survive `ecall` untouched.

---

### [XAUD06-M2] MEDIUM — `MmioPkeBackend` and `collect_trng_seed_512` Expose Safe Aliased Raw SCE MMIO Access in `pub mod crypto`

- **Location**: `bins/bao1x-httpd/src/crypto.rs:206-213, 396-520, 973-989` (exported via `bins/bao1x-httpd/src/lib.rs:11`)
- **BoringSSL Reference**: Hardware crypto singleton ownership / mutual exclusion
- **Root Cause**:
  `pub struct MmioPkeBackend;` derives `Debug, Default, Clone, Copy` with a **safe** `pub const fn new() -> Self` and safe `PkeHwBackend` methods (`start_x25519`, `is_done`, `finish_x25519`, `reset_and_wipe`) that issue raw volatile MMIO writes across SCE CTRL (`0x4002_8000`), SDMA (`0x4002_9000`), PKE (`0x4002_C000`), and SCERAM (`0x4002_0800..0x4002_1420`).
  Likewise, `pub fn collect_trng_seed_512()` is a **safe** `pub fn` that writes `SCE_SCEMODE`, `SCE_SUBCLKEN`, `SCE_FIFOEN`, `SCE_FIFOCLR`, and `TRNG_*` MMIO registers directly.
  Because `MmioPkeBackend` is `Copy` and both APIs are safe, any safe caller can construct two handles or call `collect_trng_seed_512()` while a non-blocking `PkeEphemeralX25519` handshake is in flight, racing on shared SCE hardware state and corrupting X25519/TRNG operations (or faulting if SCE clocks are gated / unmapped).
  *(Currently mitigated in `bins/bao1x-httpd/src/main.rs` because TRNG runs once before PKE and only one `MmioPkeBackend` is instantiated, but the public library API in `bao1x_httpd::crypto` is unsound.)*
- **Minimal Trigger**:
  ```rust
  let a = bao1x_httpd::crypto::MmioPkeBackend::new();
  let mut b = a; // Copy! Two independent mutable handles to the same SCE PKE MMIO!
  ```
- **Exact Fix**:
  Remove `Clone, Copy, Default` from `MmioPkeBackend`, add `_priv: ()`, and make `MmioPkeBackend::new()` `pub const unsafe fn new() -> Self` (matching `MmioBioP256Transport::new_hardware()` in `crates/bao1x-p256-bio/src/hal.rs:121`). Mark `collect_trng_seed_512()` as `pub unsafe fn` documenting exclusive SCE/TRNG MMIO ownership.

---

### [XAUD06-M3] MEDIUM — Secret Material Zeroization Gaps (Stack Buffers, Early `?` Returns, `wipe_bytes` Fence, and RRAM `asm!` Register Residue)

- **Locations**:
  1. `bins/bao1x-httpd/src/crypto.rs:976-981, 1071-1088, 1128-1162, 1166-1179` (`collect_trng_seed_512`, `try_trng_*`, `condition_words_512`)
  2. `bins/bao1x-httpd/src/crypto.rs:674-680, 762-774, 871-876` (`PkeEphemeralX25519::warm_pool`, `complete_active_op`, `generate_ephemeral`)
  3. `bins/bao1x-httpd/src/key_persist.rs:32-36, 63-66` (`wipe_bytes`, `load_or_provision_key_slot`)
  4. `bins/bao1x-httpd/src/main.rs:543-569, 641-643, 678-680` (`construct_p256_signer`, `init_acme_account_signer`)
  5. `crates/bao1x-rram-vault/src/rram.rs:325` (`HardwareRram::commit_word32_icache`)
- **BoringSSL Reference**: `crypto/mem.cc:307-317` (`OPENSSL_cleanse` with compiler memory clobber); `crypto/fipsmodule/rand/ctrdrbg.cc` (zeroizing temporary seed/entropy stack buffers on all exit paths)
- **Root Cause**:
  1. **Root TRNG entropy & DRBG seed left on stack**: `collect_trng_seed_512()` does not zeroize `words: [u32; 16]` after calling `condition_words_512(&words)`. Inside `condition_words_512()`, `raw: [u8; 68]` (all 512 bits of raw TRNG root entropy) and `h1`/`h2` (the full 64-byte root CSPRNG seed) are never zeroized before returning. `try_trng_fifo5_16w()` and `try_trng_raw_buf_16w()` also leave `words` unzeroized on health-check failure.
  2. **Ephemeral X25519 scalars & cancelled shared secrets leaked on error/cancel paths**:
     - `PkeEphemeralX25519::warm_pool` (line 677) and `generate_ephemeral` (line 874) use `?` on `Self::run_blocking_once(&mut self.hw, &sk, &X25519_BASEPOINT)?`, returning early before `wipe_32(&mut sk)`.
     - `complete_active_op` (lines 762, 769-770) drops `res: Result<[u8; 32], CryptoError>` (containing a computed X25519 shared secret) without wiping it when `slot.state == PkeSlotState::CancelledRunning`.
  3. **Missing compiler fence in `key_persist::wipe_bytes`**: `key_persist.rs:32-36` loops `write_volatile` without a trailing `compiler_fence(Ordering::SeqCst)` (unlike `crypto.rs::wipe_32` line 118 and `zeroize::Zeroize`). Also, at `key_persist.rs:64-66`, a partial `read_bytes` error returns via `?` without wiping `raw`.
  4. **Unwiped P-256 private scalar on reboot error paths**: In `bins/bao1x-httpd/src/main.rs:678-680` (`init_acme_account_signer`) and `553`/`563` (`construct_p256_signer`), error branches call `teardown_and_reboot`/`soft_reboot_to_boot1` without first calling `wipe_bytes(&mut sk)` / `wipe_bytes(&mut hedge_seed)` (Baochip-1x SRAM persists across soft reboot).
  5. **Register residue in `HardwareRram::commit_word32_icache`**: At `rram.rs:301-325`, register `tmp` holds `words[7]` (potentially the last 4 bytes of a `"BKV1"` private key record) upon exit from the `asm!` block and is not cleared (`li {tmp}, 0`), whereas `bao1x-zkne-sym/src/aes128.rs:308-313, 419-422` explicitly scrubs scratch registers.
- **Exact Fix**:
  - Replace `key_persist::wipe_bytes` and `crypto::wipe_32` with `zeroize::Zeroize::zeroize` (already in the dependency tree via `bao1x-zkne-sym::zeroize_bytes`, zero `unsafe`, includes `compiler_fence(SeqCst)`).
  - Zeroize `mut words`, `raw`, `h1`, `h2` in `collect_trng_seed_512` / `condition_words_512` / `try_trng_*`.
  - Match on `run_blocking_once` in `warm_pool` / `generate_ephemeral` so `sk` is wiped on `Err`, and wipe `Ok(mut ss)` in `complete_active_op` when `CancelledRunning`.
  - Wipe `sk`/`hedge_seed` before reboot in `main.rs:553, 563, 679` and `raw` on `read_bytes` error in `key_persist.rs:65`.
  - Append `"li {tmp}, 0"` before closing the `asm!` block in `crates/bao1x-rram-vault/src/rram.rs:321`.

---

### [XAUD06-L1] LOW — `bins/bao1x-httpd/src/main.rs` Uses Unguarded `static mut MaybeUninit<T>` Instead of `StaticSlot<T>`

- **Location**: `bins/bao1x-httpd/src/main.rs:196-209, 447-450, 482-485, 509-512, 554-557, 564-567, 681-684, 743-746, 837-840, 845-854, 869-872, 1251-1254, 1339-1342`
- **Root Cause**:
  Nine large `.bss` singletons (`USB_STORAGE`, `X25519_STORAGE`, `P256_STORAGE`, `SERVER_STORAGE`, `STATUS_CACHE_STORAGE`, `ACME_SYM_STORAGE`, `ACME_DEMUX_STORAGE`, `ACME_RUNNER_STORAGE`, `ACME_ACCT_SIGNER_STORAGE`) are declared as raw `static mut MaybeUninit<T>` and initialized via `(*core::ptr::addr_of_mut!(...)).write(...)` with no `AtomicBool` one-shot guard.
  Currently non-triggerable because each init helper is private and called once from `httpd_main() -> !`, but any future refactor calling an init helper twice silently creates aliased `&'static mut` references (UB).
  Notably, `bao1x-sram-loader`, `bao1x-ncm-probe`, and `bao1x-bench-sram` already use `bao1x_boot_rt::StaticSlot<T>` (which enforces single-init via `AtomicBool`).
- **Exact Fix**:
  Replace all nine `static mut *_STORAGE: MaybeUninit<T>` declarations with `static *_STORAGE: bao1x_boot_rt::StaticSlot<T> = StaticSlot::new();` and call `.init(val)` (eliminating 12 `unsafe` blocks in `main.rs`).

---

### [XAUD06-L2] LOW — `PkeEphemeralX25519::drain_active_blocking` Leaks Queue Slot on Timeout of a `CancelledRunning` Job

- **Location**: `bins/bao1x-httpd/src/crypto.rs:798-805`
- **Root Cause**:
  When `drain_active_blocking` times out an in-flight `ActivePkeOp::Handshake { slot_idx, .. }`, line 804 unconditionally sets `slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault))` without checking `if slot.state == PkeSlotState::CancelledRunning { slot.clear(); }` (unlike `reap_or_timeout` at lines 747-751 and `complete_active_op` at lines 769-773). Because a cancelled job is never polled again, that `self.jobs[24]` slot is permanently leaked until reboot.
- **Exact Fix**:
  ```rust
  if slot.state == PkeSlotState::CancelledRunning {
      slot.clear();
  } else {
      slot.state = PkeSlotState::Completed(Err(CryptoError::HardwareFault));
  }
  ```

---

### [XAUD06-L3] LOW — Allocator Edge Cases (`CappedAllocator::realloc` Transient Peak, `CappedSlabArena` Strict Provenance & 32-Bit Counter Wrap) + Test-Only Stacked Borrows Issue in `bao1x-p256-bio`

- **Locations**:
  1. `crates/bao-sim-host/src/capped_alloc.rs:166-189` (`CappedAllocator::realloc`)
  2. `crates/bao-sim-host/src/capped_alloc.rs:261, 309, 327, 339, 348, 360, 362` (`CappedSlabArena`)
  3. `crates/bao1x-p256-bio/src/lib.rs:944-963` (`#[cfg(test)]` only)
- **BoringSSL Reference**: `crypto/mem.cc:285-305` (`OPENSSL_realloc` holds both `orig_ptr` and newly allocated `ret` live simultaneously during copy)
- **Root Cause**:
  1. `CappedAllocator::realloc` only reserves `delta = new_size - old_size` before calling `self.inner.realloc(ptr, layout, new_size)`. When `inner.realloc` moves the allocation (as `GlobalAlloc`'s default `realloc` on `CappedSlabArena` always does), both `old_size` and `new_size` are simultaneously live in `inner`, allowing physical memory to transiently exceed `limit_bytes` by up to `old_size`.
  2. `CappedSlabArena` performs integer-to-pointer casts (`start as *mut FreeNode`, `(ptr as usize - META_SIZE) as *const AllocMeta`) rather than provenance-preserving `base.add(off)` / `ptr.sub(META_SIZE)` (fails `-Zmiri-strict-provenance`).
  3. `self.alloc_count += 1`, `self.dealloc_count += 1`, `self.failed_allocs += 1` (lines 339, 348, 360) use unchecked addition on 32-bit `usize` (panics in debug builds after `2^32` ops on RV32; use `wrapping_add(1)`).
  4. In `crates/bao1x-p256-bio/src/lib.rs:944-963` (unit test only), `write_volatile(&mut fake_sfrs[...], ...)` creates a unique `&mut` reference to `fake_sfrs` while `mmio` holds a raw pointer into `fake_sfrs`, which invalidates `mmio`'s pointer under Miri's Stacked Borrows.
- **Exact Fix**:
  1. In `CappedAllocator::realloc` (if strict physical-peak enforcement is desired), reserve `new_size` before `inner.realloc` and release `old_size` on success (or release `new_size` on failure).
  2. Switch `CappedSlabArena` to relative offsets + `base.add(off)` (also fixes `XAUD06-H1`) and `wrapping_add(1)` for telemetry counters.
  3. In `crates/bao1x-p256-bio/src/lib.rs:925-963`, hold `let sfr_ptr = fake_sfrs.as_mut_ptr();` and perform test writes via `sfr_ptr.add(hal::regs::SFR_FLEVEL / 4).write_volatile(...)`.

---

### [XAUD06-I1] INFO — Audited Clean `unsafe` Surfaces & `#![forbid(unsafe_code)]` Verification Matrix

#### 1. Audited Clean `unsafe` Modules
- **`crates/bao1x-zkne-sym/src/aes128.rs`**:
  - `aes128_key_schedule_zkne` (`lines 264-327`): Writes exactly 44 `u32` words (`0..=172` byte offsets), uses `out(reg)` (early-clobber) for all scratch/limit registers (`rke`, `rcon`, `t0`, `t1`), omits `nomem`/`readonly`, wraps `.option arch, +zkne` with `.option push`/`.option pop`, and explicitly scrubs `k0..k3, t0..t1` before exit.
  - `aes128_encrypt_words_zkne` (`lines 331-438`): Reads exactly 44 `u32` words across Round 0, 5 double-round loop iterations (Rounds 1..9 + Round 10 key load at `rkp = base + 128`, offsets `32..44` = `160..172`), and Round 10 `aes32esi`. Uses `options(readonly, nostack)` (no `pure`), disjoint `inout`/`out` operands, and scrubs Round 9 state `t0..t3` before exit.
  - `ctr_xor_in_place` (`lines 107-117`) & `ctr_xor_stream` (`lines 183-190`): Explicitly guard 4-byte pointer alignment and `offset + 16 <= len` before `*const u32` / `*mut u32` reads/writes.
  - *Note*: `#[cfg(target_arch = "riscv32")]` unconditionally assumes Baochip-1x VexRiscv `Zkne` support (would SIGILL on generic RV32 without `Zkne`).
- **`crates/bao1x-p256-bio/src/hal.rs`**:
  - `MmioBioP256Transport::new_hardware()` (`line 121`) and `from_bases()` (`line 132`) are properly `pub const unsafe fn` delegating all MMIO to `bao1x_bio_loader::MmioBioBus` (with `BLEP-002`/`BLEP-003` enforcement and RV32 fences).
- **`crates/bao-sim-host/src/virtual_nic.rs`**:
  - `TapNic` (`lines 484-567`): Valid `#[repr(C)]` 40-byte `IfReq` layout, NUL-terminated `ifname`, proper `fd` cleanup on error and in `Drop`, bounded `libc::read`/`write`.
- **`bins/bao1x-sram-loader/src/main.rs`**:
  - `NullAlloc` (`lines 42-47`), `HardwareSramTarget` (`lines 61-103` — strictly bounded to `[0x6100_0000, 0x611D_F000]`, disjoint from loader SRAM1 `0x611E_0000..0x611F_FFFF`, overflow-checked, 4-byte alignment enforced in `protocol.rs:107`), `jump_to_sram` (`lines 147-166` — masks `mstatus.MIE` & `mie`, issues `fence iorw, iorw`, `fence.i`, `.word 0x500F`, 4× `nop`, `jr {entry}` with `options(noreturn)`), `StaticSlot` UDC init (`line 196`).
- **`bins/bao1x-ncm-probe/src/main.rs`**:
  - `NullAlloc` (`lines 44-49`), single `unsafe { CorigineNcm::new_default_ifram1() }` stored in `StaticSlot` (`line 143`); zero `static mut`.
- **`bins/bao1x-bench-sram/src/main.rs`**:
  - `NullAlloc`, `StaticSlot`/`StaticBuf` (zero `static mut`), disjoint `IFRAM0_SCRATCH_ADDR` (`0x5000_2000..0x5000_6000`), benchmark-only SCE/BIO/PKE/TRNG MMIO.
- **`crates/bao1x-rram-vault/src/rram.rs` (I-cache commit sequence)**:
  - `commit_word32_icache` (`lines 246-350`): Correctly never reads `RRC_CR` (`0x4000_0000`, `BLEP-004` anti-brick), omits `nomem` on `csrrci`/`csrsi`/commit `asm!`, prewarms I-cache via stack scratch on Pass 1, flushes I$/D$ (`cache_flush`) before re-enabling interrupts, and enforces hard bounds `0x6006_0000..0x603D_A000`.

#### 2. `#![forbid(unsafe_code)]` Verification Matrix (All 12 Targets)

| Crate / Target | `#![forbid(unsafe_code)]` Location | `src/` & `build.rs` / `include!()` | Separate `tests/` / `examples/` / `main.rs` Note | Verdict |
|---|---|---|---|---|
| `crates/tls-rustls` | `src/lib.rs:2` | 0 `unsafe` | `tests/mem_bench.rs`, `examples/rv32_size_check.rs` (separate crates) | **CLEAN** |
| `crates/acme-min` | `src/lib.rs:2` | 0 `unsafe` | None | **CLEAN** |
| `crates/http-core` | `src/lib.rs:2` | 0 `unsafe` (incl. `xip_assets.rs`) | `tests/http_core_tests.rs` (`CountingAlloc`) | **CLEAN** |
| `crates/bao-server` | `src/lib.rs:2` | 0 `unsafe` | `tests/loopback_e2e.rs` (OpenSSL FFI), `examples/rv32_size_check.rs` | **CLEAN** |
| `crates/bao-traits` | `src/lib.rs:2` | 0 `unsafe` | None | **CLEAN** |
| `crates/bao1x-outbound` | `src/lib.rs:2` | 0 `unsafe` | `examples/rv32_size_check.rs` | **CLEAN** |
| `crates/src-browser` | `src/lib.rs:2` | 0 `unsafe` (incl. `src_routes.rs`) | None | **CLEAN** |
| `crates/tls-slim` | `src/lib.rs:2` | 0 `unsafe` | `tests/openssl_interop.rs` (OpenSSL FFI) | **CLEAN** |
| `crates/bao1x-acme-net` | `src/lib.rs:2` | 0 `unsafe` | `examples/rv32_size_check.rs` | **CLEAN** |
| `crates/status-page` | `src/lib.rs:2` | 0 `unsafe` | `tests/zero_alloc.rs` (`CountingAlloc`) | **CLEAN** |
| `bins/bao1x-sram-loader` (lib) | `src/lib.rs:2` | 0 `unsafe` (`lib.rs`, `protocol.rs`) | Binary `src/main.rs` has audited HW `unsafe` (no `forbid`) | **CLEAN** |
| `bins/bao1x-ncm-probe` (lib) | `src/lib.rs:2` | 0 `unsafe` (`lib.rs`, `net.rs`) | Binary `src/main.rs` has audited HW `unsafe` (no `forbid`) | **CLEAN** |

**Zero `#![forbid(unsafe_code)]` escapes exist anywhere in the repository.**
