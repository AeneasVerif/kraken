# `bao-httpd` Comprehensive `unsafe` Rust Audit & Elimination Report (`W4-3`)

**Date:** 2026-12-26
**Scope:** Every `.rs` source file across all 32 crates/binaries under `bao-httpd` (excluding `target/` and `.cargo-target/`).
**Concurrency Read-Only Scope:** `crates/bao1x-x25519-trng/` (`W2-5`), `crates/status-page/` (`W3-4B`), `crates/bao-sim-host/src/net_pool.rs`, and `bins/bao1x-httpd/` were audited **read-only** per active sibling lock rules.

---

## 1. Executive Summary

| Metric | Before Audit | After Audit | Notes |
|---|---:|---:|---|
| Library crates enforcing `#![forbid(unsafe_code)]` | **0** | **12** (+9 added by W4-3, +3 sibling crates) | Zero `unsafe` in protocol, HTTP, ACME, framing, outbound, server, and probe/loader protocol libs |
| Library crates enforcing `#![deny(unsafe_code)]` | **0** | **1** (`tls-slim`) | Single 3-line `#[allow(unsafe_code)]` `zeroize()` (`write_volatile` + `compiler_fence`), 0 third-party deps |
| Soundness / UB bugs fixed | 5 latent UB classes | **5 fixed** | Safe raw-ptr deref, DMA `&mut` aliasing, `CappedSlabArena` Stacked Borrows UB, release-stripped MMIO/DMA `debug_assert!`, unguarded `SiliconSModeMemory` |
| `static mut` eliminated in editable crates/bins | 12 (`boot-rt` + `ncm-probe` + `sram-loader` + `bench-sram`) | **0** (-12) | Replaced with audited `bao1x_boot_rt::{StaticSlot, StaticBuf}` + `AtomicBool` |
| Avoidable `unsafe` eliminated (`acme-min`, `sv32-vault`, `ncm-probe`, `sram-loader`, `bench-sram`) | 18 sites | **0** (-18) | Zero runtime overhead; RV32 stack frames verified `< 1.3 KiB` |
| `RUSTFLAGS="-D warnings"` verification | — | **100% PASS** | All 17 modified crates/bins + `bao1x-httpd` (`sram-boot,transport-ncm`) compile cleanly for `riscv32imac-unknown-none-elf` and pass all host tests |

---

## 2. Before vs. After `unsafe` Inventory (All Crates)

Counts exclude comments, string literals, and `'static mut` lifetime syntax. `SrcU` counts `unsafe {`, `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe extern`, `#[unsafe(...)]`, and `static mut` in `src/` and `build.rs`. `TestU` counts `tests/` and `examples/` (OpenSSL FFI test harnesses, `CountingAlloc`, RV32 size-check bump allocators).

| Crate / Binary | Cat | Before `SrcU` (`static mut`) | After `SrcU` (`static mut`) | `TestU` | Crate-Root Lint | Action / Status |
|---|---|---:|---:|---:|---|---|
| `crates/bao-traits` | 1 | 0 (0) | **0 (0)** | 0 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `crates/http-core` | 1 | 0 (0) | **0 (0)** | 5 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `crates/acme-min` | 1 | 1 (0) | **0 (0)** | 0 | `#![forbid(unsafe_code)]` | Removed `from_utf8_unchecked`; added `#![forbid(unsafe_code)]` |
| `crates/bao-server` | 1 | 0 (0) | **0 (0)** | 30 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `crates/bao1x-outbound` | 1 | 0 (0) | **0 (0)** | 7 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `crates/tls-rustls` | 1 | 0 (0) | **0 (0)** | 17 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `tools/usb-bridge/bao-frame` | 1 | 0 (0) | **0 (0)** | 0 | `#![forbid(unsafe_code)]` | Added `#![forbid(unsafe_code)]` |
| `crates/tls-slim` | 1 | 1 (0) | **1 (0)** | 11 | `#![deny(unsafe_code)]` | Added `#![deny(unsafe_code)]`; scoped `#[allow(unsafe_code)]` to `sha256::zeroize` + fence |
| `crates/status-page` *(RO)* | 1 | 0 (0) | **0 (0)** | 5 | `#![forbid(unsafe_code)]` | Audited RO; sibling W3-4B added `#![forbid(unsafe_code)]` |
| `crates/bao1x-acme-net` *(new)* | 1 | — | **0 (0)** | 6 | `#![forbid(unsafe_code)]` | Audited RO; already `#![forbid(unsafe_code)]` |
| `crates/src-browser` *(new)* | 1 | — | **0 (0)** | 0 | `#![forbid(unsafe_code)]` | Audited RO; already `#![forbid(unsafe_code)]` |
| `tools/tls-conformance` *(new)* | 1 | — | **0 (0)** | 0 | none (bin) | Audited RO; 0 `unsafe` |
| `bins/bao1x-ncm-probe` | 2 | 11 (4) | **4 (0)** | 0 | `lib.rs`: `#![forbid(unsafe_code)]` | Eliminated all 4 `static mut` + 3 `unsafe` blocks via `StaticSlot`/`StaticBuf` |
| `bins/bao1x-sram-loader` | 2 | 11 (1) | **10 (0)** | 0 | `lib.rs`: `#![forbid(unsafe_code)]` | Eliminated `static mut`; hardened `HardwareSramTarget` bounds/empty guards |
| `bins/bao1x-bench-sram` | 2 | 37 (5) | **26 (0)** | 0 | none (bin) | Eliminated all 5 `static mut` + 6 `unsafe` blocks via `StaticSlot`/`StaticBuf`/`AtomicBool` |
| `crates/bao1x-boot-rt` | 2/3 | 36 (2) | **40 (0)** | 3 | none | Removed 2 linker `static mut`; added encapsulated `StaticSlot`/`StaticBuf` (+6 sites) |
| `crates/bao-sim-host` | 2/3 | 60 (0) | **60 (0)** | 0 | none | Fixed `CappedSlabArena` Stacked Borrows `&mut [u8; CAP]` UB + panic-safe lock guard |
| `crates/bao1x-bio-loader` | 3 | 26 (0) | **26 (0)** | 0 | none | Promoted `MmioBioBus` MMIO bounds/alignment/BLEP-003 `debug_assert!` to release `assert!` |
| `crates/bao1x-p256-bio` | 3 | 6 (0) | **7 (0)** | 0 | none | Promoted `imem_read`/`imem_write` `debug_assert!` to release `assert!` |
| `crates/bao1x-sv32-vault` | 3 | 20 (0) | **20 (0)** | 0 | none | Sealed `SiliconSModeMemory` behind `unsafe fn new()`, guarded `va==0`/empty, removed avoidable `unsafe` in `rram.rs` |
| `crates/bao1x-usb-hs` | 3 | 76 (0) | **88 (0)** | 0 | none | Fixed safe `EventTrb::read_volatile` UB, eliminated DMA `&mut` refs via `*_ptr` helpers, added `addr_of!` & 16 B align checks |
| `crates/bao1x-usb-ncm` | 3 | 81 (0) | **93 (0)** | 0 | none | Eliminated DMA `&mut` refs via `*_ptr` helpers, fixed `addr_of!`, promoted slot `debug_assert!` to `assert!` |
| `crates/bao1x-rram-vault` | 3 | 8 (0) | **8 (0)** | 0 | none | Audited sound (I-cache 2-pass RRAM commit, hard bounds/align checks, M-mode `ecall`) |
| `crates/bao1x-telemetry` | 3 | 4 (0) | **4 (0)** | 0 | none | Audited sound (strict MMIO whitelist + forbidden-range guard + verified CSR allowlist) |
| `crates/bao1x-w5500` | 3 | 26 (0) | **26 (0)** | 0 | none | Audited sound (IFRAM bounds checks, P0-4 EOT tamper guard, volatile DMA staging) |
| `crates/bao1x-zkne-sym` | 3 | 12 (0) | **15 (0)** | 0 | none | Audited sound (RV32 `Zkne` inline `asm!` + volatile key/subkey zeroization) |
| `crates/bao1x-x25519-trng` *(RO)* | 3 | 32 (0) | **36 (0)** | 0 | none | Audited RO (BIO/TRNG/PKE MMIO + volatile zeroize; see §6.9 note on `debug_assert!`) |
| `bins/bao1x-httpd` *(RO)* | 2/3 | 31 (5) | **57 (9)** | 0 | none | Audited RO per coordination lock; drop-in `StaticSlot` migration documented in §5.2 |
| `bins/bao1x-bench` *(legacy)* | 2/3 | 95 (7) | **95 (7)** | 0 | none | Legacy RRAM-boot bench (superseded by `bao1x-bench-sram`); audited in §6.10 |
| `bins/bao-virtual` | 3 | 2 (0) | **2 (0)** | 0 | none | Audited sound (`libc::signal` + `libc::ppoll` only) |
| `tools/usb-bridge/bao-usb-bridge` | 3 | 9 (0) | **9 (0)** | 0 | none | Audited sound (Linux termios/PTY/TUN-TAP/poll syscalls; note `ptsname` single-thread invariant) |
| `tools/usb-usbfs-bridge` | 3 | 27 (0) | **27 (0)** | 0 | none | Audited sound (`ioctl`/`ppoll` + `fd` declared before `slots` for safe `Drop` order) |

*(Note: `bao1x-usb-hs` and `bao1x-usb-ncm` `SrcU` counts rose by +12 each strictly because safe-wrapper `&mut self` methods on `TransferTrb`/`EpContext`/`ErstEntry` were preserved for API compatibility alongside the new sound `unsafe fn *_ptr(*mut Self)` raw-pointer methods used by the hardware drivers — eliminating all `&mut` aliasing UB on DMA memory.)*

---

## 3. Category 1 — Pure Protocol & Parsing Crates (`#![forbid(unsafe_code)]`)

### Crates Now Enforcing `#![forbid(unsafe_code)]` (12 Library Crates)
1. `crates/bao-traits/src/lib.rs`
2. `crates/http-core/src/lib.rs`
3. `crates/acme-min/src/lib.rs` — **removed** `unsafe { String::from_utf8_unchecked(out) }` in `crates/acme-min/src/base64url.rs:20`, replaced with zero-panic, zero-reallocation `String::from_utf8(out).unwrap_or_default()`.
4. `crates/bao-server/src/lib.rs`
5. `crates/bao1x-outbound/src/lib.rs`
6. `crates/tls-rustls/src/lib.rs`
7. `tools/usb-bridge/bao-frame/src/lib.rs`
8. `bins/bao1x-ncm-probe/src/lib.rs` (L2/L3/L4 ARP/ICMP/UDP responder & NTB16 burst logic)
9. `bins/bao1x-sram-loader/src/lib.rs` (BSRM wire protocol, IEEE CRC-32, SRAM bounds validator)
10. `crates/status-page/src/lib.rs` *(audited RO; already `#![forbid(unsafe_code)]`)*
11. `crates/bao1x-acme-net/src/lib.rs` *(audited RO; already `#![forbid(unsafe_code)]`)*
12. `crates/src-browser/src/lib.rs` *(audited RO; already `#![forbid(unsafe_code)]`)*

### `crates/tls-slim` — `#![deny(unsafe_code)]` + Zero-Dependency `zeroize()` Evaluation
`crates/tls-slim` has **zero third-party dependencies** (only `bao-traits`) and only a single `unsafe` line across the entire TLS 1.3 state machine: `core::ptr::write_volatile(b, 0)` inside `crates/tls-slim/src/sha256.rs:zeroize()`.
- **Decision:** Keep zero external dependencies (avoiding adding `zeroize` to `tls-slim/Cargo.toml`), enforce `#![deny(unsafe_code)]` at crate root (`crates/tls-slim/src/lib.rs`), and scope a single `#[allow(unsafe_code)]` exclusively to `pub fn zeroize(buf: &mut [u8])` with an explicit `// SAFETY:` invariant and trailing `compiler_fence(Ordering::SeqCst)`.
- **Cost:** 0 B ROM, 0 B RAM, 0 extra crates in dependency graph; statically blocks any `unsafe` anywhere else in the TLS 1.3 handshake/record parser.

---

## 4. Soundness Bugs Found & Fixed

### Bug #1 (CRITICAL UB): Safe Public `EventTrb::read_volatile(*const Self)` + Intermediate DMA References
- **Location:** `crates/bao1x-usb-hs/src/trb.rs:393`, `crates/bao1x-usb-hs/src/udc.rs:991`, `crates/bao1x-usb-ncm/src/trb.rs:400`, `crates/bao1x-usb-ncm/src/ncm.rs:438`
- **Root Cause:**
  1. `bao1x-usb-hs`'s `EventTrb::read_volatile(ptr: *const Self)` was a **safe** `pub fn` that dereferenced an arbitrary raw pointer (safe code could call `EventTrb::read_volatile(ptr::null())` -> immediate UB).
  2. Both `bao1x-usb-hs` and `bao1x-usb-ncm` used `&(*ptr).dw3` (and `dw0..dw2`) before `read_volatile`, constructing intermediate shared Rust references `&u32` to hardware-mutated DMA ring memory.
- **Fix:** Marked `EventTrb::read_volatile` as `pub unsafe fn` in `bao1x-usb-hs` (matching `bao1x-usb-ncm`) and replaced all `&(*ptr).field` expressions with `core::ptr::addr_of!((*ptr).field)` across both crates.

### Bug #2 (HIGH UB): `&mut` Aliasing on Hardware DMA Descriptors + Unaligned `EventTrb.dw0` Deref + Release-Stripped Slot `debug_assert!`
- **Location:** `crates/bao1x-usb-hs/src/{trb.rs,udc.rs}`, `crates/bao1x-usb-ncm/src/{trb.rs,ncm.rs}`
- **Root Cause:**
  1. Both UDC drivers constructed `&mut TransferTrb`, `&mut EpContext`, and `&mut ErstEntry` references into IFRAM1 DMA rings concurrently read/written by Corigine hardware (`noalias` exclusivity violation under Rust aliasing rules), and initialized TRB rings with non-volatile `*trb = TransferTrb::default()`.
  2. `handle_transfer_event` read `#[repr(C, align(16))] TransferTrb` from hardware-supplied `evt.dw0` after `check_ptr` bounds validation without checking 16-byte alignment (unaligned volatile read UB if low 4 bits are set).
  3. `rx_slot_slice`, `tx_slot_slice_mut`, and `epcx_mut` used `debug_assert!` for bounds checks, which vanish in `--release` builds.
- **Fix:**
  - Added raw-pointer volatile methods (`zeroize_ptr`, `write_link_ptr`, `write_control_data_ptr`, `write_control_status_ptr`, `write_bulk_normal_ptr`, `EpContext::write_config_ptr`, `EpContext::write_dq_ptr`, `EpContext::zeroize_ptr`, `ErstEntry::write_ptr`) using `addr_of_mut!` + `write_volatile` and migrated all internal driver sites so **zero `&mut` references to DMA descriptors** are created.
  - Added 16-byte alignment validation `(addr & (align_of::<TransferTrb>() - 1)) == 0` before volatile `TransferTrb` reads in `bao1x-usb-hs` (and `bao1x-usb-ncm`'s `trb_pointer_in_ep_ring` enforces both alignment and per-endpoint ring bounds).
  - Promoted `epcx_ptr`, `rx_slot_slice`, and `tx_slot_slice_mut` bounds guards from `debug_assert!` to release-mode `assert!`.

### Bug #3 (CRITICAL UB): Stacked Borrows / Tree Borrows Aliasing in `CappedSlabArena::with_lock`
- **Location:** `crates/bao-sim-host/src/capped_alloc.rs:429-442`
- **Root Cause:** `let base = unsafe { (*self.buf.get()).0.as_mut_ptr() };` invoked `[u8; CAP]::as_mut_ptr(&mut self)`, creating a transient `&mut [u8; CAP]` spanning the entire heap buffer on every `alloc`, `dealloc`, and `stats` call — invalidating every live pointer/reference previously allocated from the arena! Additionally, `with_lock` leaked the spinlock if the closure unwound on host.
- **Fix:** Replaced with `core::ptr::addr_of_mut!((*self.buf.get()).0).cast::<u8>()` (zero intermediate `&mut` reference created) and added a RAII `UnlockGuard` `Drop` guard.

### Bug #4 (HIGH UB): Release-Stripped Bounds/Alignment `debug_assert!` in Safe Public `MmioBioBus` & `MmioBioP256Transport`
- **Location:** `crates/bao1x-bio-loader/src/regs.rs:400-430`, `crates/bao1x-p256-bio/src/hal.rs:157-170`
- **Root Cause:** Safe public `BioBus` trait methods (`read_sfr`, `write_sfr`, `read_imem_word`, `write_imem_word`) only checked `reg_offset < BIO_BDMA_LEN && (reg_offset & 3) == 0`, `!is_blep003_write_only(reg_offset)`, and `word_idx < BIO_IMEM_WORDS` with `debug_assert!`, allowing safe code in `--release` to trigger arbitrary out-of-bounds or unaligned MMIO pointer dereferences (or BLEP-003 write-only traps).
- **Fix:** Promoted all bounds, alignment, and BLEP-003 guards to release-mode `assert!`.

### Bug #5 (HIGH UB): Safe Construction of Arbitrary Physical Memory Dereference Oracle (`SiliconSModeMemory`) + Zero-Len Null `copy_nonoverlapping`
- **Location:** `crates/bao1x-sv32-vault/src/ecall.rs:439-459`
- **Root Cause:** `pub struct SiliconSModeMemory;` was constructible in safe Rust while implementing safe `SModeMemory::{copy_from_s, copy_to_s}` calling `core::ptr::copy_nonoverlapping(va as *const u8, ...)` on arbitrary `u32` addresses. Furthermore, calling `copy_nonoverlapping` with `va == 0` and `len == 0` is immediate UB.
- **Fix:** Sealed `SiliconSModeMemory` with a private field behind `pub const unsafe fn new() -> Self` (documenting the M-mode Sv32 page-validation precondition) and added `if slice.is_empty() { return true; }` and `if va == 0 { return false; }` guards. Also removed an avoidable `unsafe { scratch.as_mut_ptr().add(1) }` in `crates/bao1x-sv32-vault/src/rram.rs:131` (replaced with safe `scratch[1..].as_mut_ptr()`).

---

## 5. Category 2 — Runtime `static mut` Elimination & RV32 Stack Verification

### 5.1 Encapsulated `StaticSlot<T>` & `StaticBuf<T>` (`crates/bao1x-boot-rt/src/static_slot.rs`)
Added a tiny, zero-allocation, `#[no_std]` module in `bao1x-boot-rt` encapsulating `.bss` single-ownership placement once:
- `StaticSlot<T>`: `AtomicBool` + `UnsafeCell<MaybeUninit<T>>` with `#[inline(always)] init(&'static self, val: T) -> &'static mut T` and `try_init(...)`.
- `StaticBuf<T>`: `AtomicBool` + `UnsafeCell<T>` with `#[inline(always)] take(&'static self) -> &'static mut T` and `try_take()`.
- Guarantees at runtime via `AtomicBool::swap(true, Ordering::AcqRel)` that no `&'static mut T` can ever be aliased.
- Also eliminated the 2 `static mut _sheap/_eheap` linker symbols in `crates/bao1x-boot-rt/src/lib.rs:128` (replaced with immutable `extern "C" { static _sheap: u8; static _eheap: u8; }`).

### 5.2 Refactored Binaries & Exact RV32 Stack Frame Measurements
Decoded directly from the compiled RV32IMAC release ELFs (`readelf` + prologue SP-decrement decode):

| Binary | `static mut` Before -> After | ELF `.text` | ELF `.bss` | Entry Function Stack Frame | Budget (`< 4 KiB`) |
|---|---:|---:|---:|---:|---|
| `bins/bao1x-ncm-probe` | 4 -> **0** | 38,308 B | 75,476 B | `probe_main`: **688 B** (`addi sp, sp, -688`) | PASS (5.9× headroom) |
| `bins/bao1x-sram-loader` | 1 -> **0** | 21,088 B | 41,328 B | `loader_main`: **1,264 B** (`addi sp, sp, -1264`) | PASS (3.2× headroom) |
| `bins/bao1x-bench-sram` | 5 -> **0** | 157,112 B | 107,896 B | `bench_main`: **496 B** (`c.addi16sp -496`) | PASS (8.3× headroom) |
| `bins/bao1x-httpd` *(RO, `sram-boot,transport-ncm`)* | 9 *(RO)* | 238,984 B | 1,308,432 B | `httpd_main`: **1,184 B** (`addi sp, sp, -1184`) | PASS (3.5× headroom) |

**Recommended Drop-In Migration for `bins/bao1x-httpd/src/main.rs` (once unlocked):**
Replace `static mut USB_STORAGE / PKE_STORAGE / BIO_STORAGE / P256_STORAGE / SERVER_STORAGE` (and any new static slots) with `bao1x_boot_rt::StaticSlot<T>` (`static USB_STORAGE: StaticSlot<UsbTransport> = StaticSlot::new();` -> `USB_STORAGE.init(...)`). Based on `probe_main` and `loader_main` above, `#[inline(always)]` preserves RVO and adds 0 B to `httpd_main`'s 1,184 B stack frame while eliminating all `static mut` UB exposure in production firmware.

---

## 6. Category 3 — Audit of Remaining Unavoidable Silicon / OS Boundary `unsafe`

Every remaining `unsafe` site across the repository was audited for aliasing, volatility, alignment, thread-safety (`Sync`/`Send`), and lifetime invariants:

1. **`crates/bao1x-boot-rt` (40 sites, 0 `static mut`)**:
   - `start.rs` / `lib.rs` / `regs.rs` / `clocks.rs` / `duart.rs` / `se0.rs` / `sram_trim.rs` / `timer.rs` / `wdt.rs`: RV32 startup `global_asm!`, `mtvec` CSR, VexRiscv cache flush (`fence.i` + `.word 0x500F`), WDT/CGU/DUART/IOX/TICKTIMER volatile MMIO. All audited sound; zero forbidden RRC/EVC/WFI accesses.
   - `static_slot.rs`: 2 `unsafe impl Sync` + 4 `unsafe` derefs strictly gated behind one-way `AtomicBool::swap(true, AcqRel)`.
2. **`crates/bao1x-usb-hs` (88 sites) & `crates/bao1x-usb-ncm` (93 sites)**:
   - Corigine UDC MMIO (`0x5020_2000`), `IRQARRAY1` (`0xE000_5000`), `PC13` SE0 GPIO, and IFRAM1 DMA rings/buffers. After Bug #1/#2 fixes: zero `&mut` references to DMA descriptors, `addr_of!`/`addr_of_mut!` used everywhere, 16-byte alignment verified on hardware `EventTrb.dw0`, and release `assert!`s protect all slot slices.
3. **`crates/bao1x-bio-loader` (26 sites)**:
   - `MmioBioBus` (now release-asserted for bounds/alignment/BLEP-003), `IframMailboxHandle` (exclusively uses `addr_of!`/`addr_of_mut!` + `read_volatile`/`write_volatile` + `fence iorw, iorw` — zero `&mut` aliasing!), and `scheduler.rs` `fence iorw, iorw`. Audited sound.
4. **`crates/bao1x-p256-bio` (7 sites)**:
   - `MmioBioP256Transport` SFR/IMEM volatile MMIO (now release-asserted on `core < 4 && word_idx < BIO_IMEM_WORDS`). Audited sound.
5. **`crates/bao1x-rram-vault` (8 sites)**:
   - `HardwareRram`: 2-pass I-cache-resident 32 B RRAM commit (`asm!`, IRQs masked, zero `RRC_CR` reads, hard `0x6006_0000..0x603D_A000` + 32 B align validation, scratch zeroized), plus M-mode `ecall` client. Audited sound.
6. **`crates/bao1x-sv32-vault` (20 sites)**:
   - `trap.rs`: Sv32 `satp`/`sfence.vma`/`mret`/`MPRV` CSR transitions, M-mode WDT feed & reboot MMIO.
   - `rram.rs`: M-mode RRAM commit + volatile zeroize.
   - `ecall.rs`: `SiliconEcallDispatcher` `ecall` `asm!` and sealed `SiliconSModeMemory::new()` (Bug #5 fixed).
   - `sha256.rs`: volatile secret zeroize. Audited sound.
7. **`crates/bao1x-telemetry` (4 sites)**:
   - `bus.rs` & `adc.rs`: strict address whitelist + forbidden-range rejection (`is_mmio_forbidden` && `is_mmio_whitelisted`, `is_allowed_addr`) + verified-present VexRiscv CSR `csrr` allowlist. Audited sound.
8. **`crates/bao1x-w5500` (26 sites)**:
   - `spim2.rs`: `UDMA_SPIM2` / `IOX` MMIO + uncached IFRAM0 volatile TX/RX/CMD staging, bounded by `SPIM2_*_BYTES` and P0-4 EOT tamper guard. Audited sound.
9. **`crates/bao1x-zkne-sym` (15 sites)**:
   - `aes128.rs`: RV32 `Zkne` (`aes32esmi`/`aes32esi`) inline `asm!` (all clobbered regs declared in operand lists) + volatile key/subkey/GCM tag zeroization. Audited sound.
10. **`crates/bao1x-x25519-trng` *(RO Audit, 36 sites)***:
    - `bio_hal.rs`, `trng.rs`, `pke_bench.rs`, `birational.rs`, `pool.rs`: BIO/TRNG/PKE volatile MMIO and volatile secret zeroization.
    - **RO Follow-Up Recommendation (for W2-5):** Promote `debug_assert!(core < 4 && word_idx < BIO_IMEM_WORDS)` in `bio_hal.rs:179,187` to `assert!`, matching `bao1x-p256-bio`.
11. **`crates/bao-sim-host` (60 sites)**:
    - `capped_alloc.rs`: `CappedAllocator` & `CappedSlabArena` `GlobalAlloc` + free-list pointer manipulation (Bug #3 Stacked Borrows UB fixed!).
    - `virtual_nic.rs`: Linux `/dev/net/tun` `open`/`ioctl(TUNSETIFF)`/`read`/`write`/`close`. Audited sound.
12. **Host Tools & Legacy Bins**:
    - `bins/bao-virtual` (2 sites): `libc::signal` (`SIGPIPE`/`SIGINT`/`SIGTERM`) + `libc::ppoll`. Audited sound.
    - `tools/usb-bridge/bao-usb-bridge/src/sys.rs` (9 sites): Linux `open`/`fcntl`/`tcgetattr`/`tcsetattr`/`cfmakeraw`/`posix_openpt`/`grantpt`/`unlockpt`/`ptsname`/`ioctl(TUNSETIFF)`/`pipe`/`read`/`write`/`poll`. Audited sound for single-threaded bridge (`ptsname` uses static libc storage; switch to `ptsname_r` if ever multi-threaded).
    - `tools/usb-usbfs-bridge/src/{sys.rs,usbfs.rs}` (27 sites): Linux `sigaction`/`open`/`fcntl`/`ioctl(USBDEVFS_*)`/`read`/`write`/`ppoll`. Verified `UsbfsDevice` declares `fd: OwnedFd` **before** `slots: Vec<UsbfsSlot>`, guaranteeing kernel URBs are synchronously cancelled on `close(fd)` before heap buffers drop. Audited sound.
    - `bins/bao1x-bench` *(legacy RRAM bench, 95 sites, 7 `static mut`)*: Superseded by `bins/bao1x-bench-sram`; kept untouched as historical RRAM benchmark artifact.

---

## 7. Verification Matrix (`RUSTFLAGS="-D warnings"`)

Every modified crate and binary was verified with zero compiler warnings:

| Crate / Binary | Host `cargo test --release` | RV32 `cargo build --release --target riscv32imac-unknown-none-elf` |
|---|---|---|
| `crates/bao-traits` | PASS (0 tests, compiles clean) | PASS |
| `crates/http-core` | PASS (10/10 tests) | PASS |
| `crates/acme-min` | PASS (11 unit + 3 e2e = 14/14 tests) | PASS |
| `crates/bao-server` | PASS (unit + loopback e2e) | PASS |
| `crates/bao1x-outbound` | PASS (all tests) | PASS |
| `crates/tls-rustls` | PASS (unit + mem_bench) | PASS |
| `crates/tls-slim` | PASS (10/10 OpenSSL interop & fuzz tests) | PASS |
| `tools/usb-bridge/bao-frame` | PASS (3/3 tests) | PASS |
| `crates/bao-sim-host` | PASS (11 unit + 1 12 MiB integration = 12/12) | PASS (`--no-default-features`) |
| `crates/bao1x-bio-loader` | PASS (8/8 tests) | PASS |
| `crates/bao1x-p256-bio` | PASS (6/6 incl. Verilated `bio_sim` 4-core & 3-core) | PASS |
| `crates/bao1x-sv32-vault` | PASS (5/5 security audit tests) | PASS |
| `crates/bao1x-usb-hs` | PASS (10/10 tests) | PASS |
| `crates/bao1x-usb-ncm` | PASS (15/15 incl. OOB release panic & 15k fuzz) | PASS |
| `crates/bao1x-boot-rt` | PASS (9/9 incl. `StaticSlot` & `StaticBuf` tests) | PASS |
| `bins/bao1x-ncm-probe` | PASS (7/7 `--lib` tests) | PASS |
| `bins/bao1x-sram-loader` | PASS (7/7 `--lib` tests) | PASS |
| `bins/bao1x-bench-sram` | N/A (bare-metal bin) | PASS |
| `bins/bao1x-httpd` *(RO verify)* | N/A (`--features sram-boot,transport-ncm`) | PASS (`httpd_main` stack = **1,184 B < 4 KiB**) |
