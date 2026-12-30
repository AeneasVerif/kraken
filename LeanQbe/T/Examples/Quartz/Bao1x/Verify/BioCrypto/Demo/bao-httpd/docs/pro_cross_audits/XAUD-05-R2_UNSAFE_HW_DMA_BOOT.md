# XAUD-05-R2: Wave 2 Exhaustive Re-Audit of `unsafe` Rust, Inline Assembly, MMIO, DMA, Boot Runtime & Sv32 Vault (Part 1)

**Auditor:** XAUD-05-R2 (Rust Soundness & Embedded Hardware Security Auditor)
**Mode:** Strictly Read-Only Source Re-Audit (post-Wave 1: `IMP-HW-XAUD` + `FIX-SV32-XAUD05`)
**Scope (6 Crates + 3 Linker Scripts):**
1. `crates/bao1x-boot-rt/src/` + `link/{bao1x.x, bao1x_sram.x}`
2. `crates/bao1x-usb-hs/src/`
3. `crates/bao1x-usb-ncm/src/`
4. `crates/bao1x-bio-loader/src/`
5. `crates/bao1x-telemetry/src/`
6. `crates/bao1x-sv32-vault/src/` + `link/bao1x_sv32_vault.x`

---

## Convergence Verdict

> **STATUS: NOT CONVERGED — 1 Remaining Significant MEDIUM Soundness/UB Finding (`XAUD-05-R2-01`)**
>
> All **14/14** Wave 1 findings (`XAUD-05-01` through `XAUD-05-14`) are **VERIFIED FIXED** with zero regressions across all 6 crates and all Baochip-1x anti-brick / silicon-errata invariants hold. However, exhaustive Wave 2 inspection uncovered **1 previously missed MEDIUM safe-Rust NULL-dereference / unsigned-underflow UB bug** in `bao1x-usb-ncm::CorigineHwBackend` (`XAUD-05-R2-01`), plus **3 LOW defense-in-depth items** (`XAUD-05-R2-02..04`). Fixing `XAUD-05-R2-01` (~15 lines) will bring Part 1 to **CONVERGED (0 CRITICAL / 0 HIGH / 0 MEDIUM)**.

| Severity | Wave 1 (`XAUD-05`) | Wave 1 Fixes Verified | Wave 2 New/Remaining | Finding IDs |
|---|---:|---:|---:|---|
| **CRITICAL** | 2 | 2 / 2 | **0** | — |
| **HIGH** | 4 | 4 / 4 | **0** | — |
| **MEDIUM** | 5 | 5 / 5 | **1** | `XAUD-05-R2-01` |
| **LOW** | 3 | 3 / 3 | **3** | `XAUD-05-R2-02`, `XAUD-05-R2-03`, `XAUD-05-R2-04` |

---

## Section 1: Wave 1 Fix Verification Matrix (`XAUD-05-01` .. `XAUD-05-14`)

| ID | Wave 1 Severity | Verification Status | Exact Code Evidence Verified |
|---|---|---|---|
| `XAUD-05-01` | CRITICAL | **VERIFIED FIXED** | `bao1x-sv32-vault/src/sv32.rs:222` defaults `map_bio_bdma: false`; `sv32.rs:308-310` (`validate`), `320` (`is_s_mode_forbidden`), and `557-559` (`build_with_base_pa`) unconditionally reject `BIO_BDMA` (`0x5012_4000..0x5012_D000`); `audit.rs:83-87` and `150-154` enforce `BIO_BDMA` unmapped in both `s_mode_policy` and `mprv_vault_policy`. |
| `XAUD-05-02` | CRITICAL | **VERIFIED FIXED** | `bao1x-sv32-vault/src/trap.rs:390-399` atomically clears `MPRV` and checks `mstatus.MPP == 3`, branching nested M-mode traps to `_m_vault_nested_m_trap` (`trap.rs:506-516`) with `sp = _m_vault_stack_top - 256` (preserving active `TrapFrame` at `-144..0`) and non-returning reboot; `trap.rs:443-446` reloads `gp = __global_pointer$` under `.option norelax` before calling `bao_sv32_trap_handler`; `trap.rs:462-504` restores `mepc`, `mstatus`, `x1..x31` cleanly. |
| `XAUD-05-03` | HIGH | **VERIFIED FIXED** | `bao1x-bio-loader/src/regs.rs:365-366` removed `Clone, Copy` from `MmioBioBus`; `regs.rs:424-429` enforces `BLEP-002` `assert!((value & FORBIDDEN_FILTER_DISABLE_MASK) == 0)` on `SFR_CONFIG` writes inside `MmioBioBus::write_sfr`; unit tests added (`regs.rs:467-496`). |
| `XAUD-05-04` | HIGH | **VERIFIED FIXED** | `dma_fence()` (`compiler_fence(SeqCst)` + `asm!("fence iorw, iorw")`) implemented in `bao1x-usb-hs/src/regs.rs:224-230` and `bao1x-usb-ncm/src/regs.rs:231-237` and applied across every TRB write (`dw0..dw2` before `dw3` cycle bit, and after `dw3`), `EventTrb::read_volatile` (`dw3` before `dw0..dw2`), Link TRB cycle toggle, `EpContext`, `ErstEntry`, `knock_doorbell`, `issue_command`, DMA buffer transfers, and `se0.rs`. Zero unfenced `compiler_fence`-only barriers remain in USB DMA paths. |
| `XAUD-05-05` | HIGH | **VERIFIED FIXED** | `bao1x-telemetry/src/adc.rs:119-219` removed `Default, Clone, Copy`, made `dma_buf_phys` private, added `pub unsafe fn new(...)` validating `is_valid_ifram_dma_word`, restricts `ADC_RX_SADDR` writes to `self.dma_buf_phys`, caps `ADC_RX_SIZE <= 4`, and masks `HW_UDMA_CTRL_CG` writes strictly to `UDMA_CG_ADC_BIT`. (See `XAUD-05-R2-03` for minor LOW defense-in-depth hardening.) |
| `XAUD-05-06` | HIGH | **VERIFIED FIXED** | `bao1x-sv32-vault/src/rram.rs:98-114` adds `_private: ()` + `pub const unsafe fn new()`; `lib.rs:113` tightens `hw::NV_RRAM_MIN_WRITE` to `0x603B_0000` (matching `bao1x_sv32_vault.x:131` and `bao1x.x:43` firmware ceilings); `rram.rs:146-149` derives both `cr` and `page` from a single `scratch.as_mut_ptr()`, eliminating Stacked Borrows invalidation. |
| `XAUD-05-07` | MEDIUM | **VERIFIED FIXED** | `bao1x-boot-rt/src/regs.rs:71` defines `ICLKGR_UDC_BIT = 1 << 4` (`0x10`) and `ICLKGR_BIO_BIT = 1 << 7` (`0x80`); `bao1x-boot-rt/src/lib.rs:211` checks `ICLKGR_UDC_BIT` before touching `CORIGINE_USBCMD`; unit test verified (`lib.rs:269-275`). |
| `XAUD-05-08` | MEDIUM | **VERIFIED FIXED** | `bao1x-usb-hs/src/udc.rs` removed all `slice::from_raw_parts(_mut)` over IFRAM1 and uses volatile `dma_write_bytes`/`dma_read_bytes` + `dma_fence()` exclusively. `bao1x-usb-ncm/src/ncm.rs:322-324, 1048, 1059, 1083, 1094, 1118-1164` tracks `rx_dma_owned`/`tx_dma_owned`, panics on any borrow of a DMA-owned slot, brackets borrows with `dma_fence()`, and uses volatile `dma_read_bytes`/`dma_write_bytes` for EP0/EP1/RX frame copies (`rx_slot_read`). |
| `XAUD-05-09` | MEDIUM | **VERIFIED FIXED** | `bao1x-sv32-vault/src/sv32.rs:381-383, 461-465, 696-745` restricts `validate_s_mode_buffer` to `s_ram_ranges` (`s_main_stack`, `s_trap_stack`, `s_data`), rejecting all mapped MMIO apertures, IFRAM, RRAM, and guard pages; `ecall.rs:471-501` adds defense-in-depth SRAM range check in `SiliconSModeMemory`. |
| `XAUD-05-10` | MEDIUM | **VERIFIED FIXED** | `bao1x-sv32-vault/src/sv32.rs:621-627` maps `pt_sram` as `PteFlags::MAP_RO` in `mprv_root` (0 extra page tables; still fits exact 32 KiB / 8 tables); `audit.rs:178-182, 450-461` enforces RO on `pt_sram` in `mprv_vault_policy` while keeping it forbidden in `s_mode_policy`; `trap.rs:127-175` atomically saves/clears `MIE` (`csrrci`) and restores `satp`/`MPP`/`MPRV`/`MIE` via `MprvRestoreGuard`. |
| `XAUD-05-11` | MEDIUM | **VERIFIED FIXED** | `bao1x-sv32-vault/src/trap.rs:210-354` marks both `silicon_wdt_feed` and `silicon_soft_reboot_boot1` `pub unsafe fn`, adds `fence iorw, iorw` around all 3 WDT writes (with `MPRV|MIE` save/restore), and implements full UDC halt (`ICLKGR[4]`) + Dabao `PC13` 200 ms SE0 disconnect + `RCURST0 = 0x55AA` + spin fallback. (See `XAUD-05-R2-02` for 1-word `nomem` asm option cleanup.) |
| `XAUD-05-12` | LOW | **VERIFIED FIXED** | `bao1x-boot-rt/src/lib.rs:145-154` declares `static mut _sheap: UnsafeCell<u8>` and constructs the heap pointer via `addr_of_mut!(_sheap) as usize` + `with_exposed_provenance_mut`. |
| `XAUD-05-13` | LOW | **VERIFIED FIXED** | All safe `pub fn` MMIO wrappers in `bao1x-boot-rt` (`lib.rs`, `wdt.rs`, `se0.rs`, `sram_trim.rs`, `duart.rs`, `timer.rs`, `clocks.rs`) are now gated with `#[cfg(target_arch = "riscv32")]` and covered by host test `lib.rs:278-293`. |
| `XAUD-05-14` | LOW | **VERIFIED FIXED** | `bao1x-sv32-vault/src/rram.rs:128` now emits `"fence iorw, iorw"` before `"fence.i"` and `".word 0x500F"`. |

---

## Section 2: Wave 2 Remaining / Newly Discovered Findings

### [MEDIUM] `XAUD-05-R2-01`: Safe `UdcBackend::ep0_*` Methods on `CorigineHwBackend` Dereference NULL (`0x0000_0000`) and Underflow `trb_count - 1` Before `bringup()`, and `submit_*` Remain Armed After `teardown_for_reboot()`

- **Location:**
  - `crates/bao1x-usb-ncm/src/ncm.rs:291-310` (`EpRingState::advance_enq`)
  - `crates/bao1x-usb-ncm/src/ncm.rs:335-351` (`CorigineHwBackend::new`)
  - `crates/bao1x-usb-ncm/src/ncm.rs:687-710` (`CorigineHwBackend::teardown_for_reboot`)
  - `crates/bao1x-usb-ncm/src/ncm.rs:719-853` (`ep0_set_address`, `ep0_send`, `ep0_ack_no_data`, `ep0_receive_bounded`, `ep0_stall`)
  - `crates/bao1x-usb-ncm/src/ncm.rs:956-960` (`ep_halt` with `ep_num == 0`)
  - `crates/bao1x-usb-ncm/src/ncm.rs:1008-1113` (`submit_intr_in`, `submit_bulk_out`, `submit_bulk_in`)
- **Root Cause:**
  1. `CorigineHwBackend::new(ifram_base)` initializes `ep_rings = [EpRingState::empty(); PEI_COUNT]`, where `ep_rings[0].base_addr == 0`, `ep_rings[0].trb_count == 0`, and `ep_rings[0].enabled == false`. Its `# Safety` contract requires only exclusive hardware/IFRAM1 ownership — not that `bringup()` has run before calling safe `UdcBackend` methods.
  2. Unlike `submit_intr_in`/`submit_bulk_out`/`submit_bulk_in` (which check `self.ep_rings[pei].enabled`) and `begin_event_drain`/`hw_ep_regs` (which check `self.initialized`), **none** of the 5 safe `UdcBackend::ep0_*` methods (nor `ep_halt(0, ...)`) check `self.initialized && self.ep_rings[0].enabled`.
  3. Calling any of them prior to `bringup()` (including via safe `CorigineNcm::backend_mut()`) executes:
     - `TransferTrb::write_control_*_ptr(0x0000_0000 as *mut TransferTrb, ...)` — **immediate NULL-pointer volatile write (Rust UB)**.
     - `ep0.advance_enq()` evaluating `self.trb_count - 1` when `trb_count == 0` — **integer underflow** (panic in debug, wrapping to `usize::MAX` in release).
  4. Additionally, `teardown_for_reboot()` (`ncm.rs:687-710`) clears `self.initialized = false` and zeros IFRAM1, but leaves `self.ep_rings[pei].enabled == true` (forgetting `self.ep_rings = [EpRingState::empty(); PEI_COUNT]`). Calling `submit_intr_in`, `submit_bulk_out`, or `submit_bulk_in` after `teardown_for_reboot()` therefore still writes TRBs and knocks doorbells on a halted/reset controller.
- **Concrete Trigger (Safe Rust after valid `new()`):**
  ```rust
  let mut hw = unsafe { CorigineHwBackend::new(DEFAULT_UDC_IFRAM_BASE).unwrap() };
  hw.ep0_ack_no_data(0); // Writes volatile TRB to NULL (0x0000_0000) + underflows trb_count - 1!
  ```
- **Minimal Exact Fix:**
  1. Guard all 5 `ep0_*` methods with:
     ```rust
     if !self.initialized || !self.ep_rings[0].enabled {
         return; // (`return false;` in `ep0_receive_bounded`)
     }
     ```
     (Note: `bringup()` calls `self.init_ep0()?` at line 656 and sets `self.initialized = true` at line 672 *before* calling `self.ep0_set_address(0, 0)` at line 677, so bring-up behavior is 100% unchanged.)
  2. In `submit_intr_in`, `submit_bulk_out`, and `submit_bulk_in`, add `!self.initialized ||` to the entry guard; and in `pop_event` / `commit_erdp_and_check_more`, return `None` / `false` if `!self.initialized`.
  3. In `teardown_for_reboot()`, reset `self.ep_rings = [EpRingState::empty(); PEI_COUNT];`.

---

### [LOW] `XAUD-05-R2-02`: `options(nomem, ...)` on `csrc mstatus, {mprv}` in `silicon_soft_reboot_boot1()`

- **Location:** `crates/bao1x-sv32-vault/src/trap.rs:290-296`
- **Root Cause:**
  `silicon_soft_reboot_boot1()` clears `mstatus.MPRV` so subsequent volatile MMIO accesses to `AOBUREG_FLAGS` (`0x4006_5004`), `SYSCTRL_SFR_ICLKGR` (`0x4004_0068`), and `SYSCTRL_SFR_RCURST0` (`0x4004_0080`) bypass `mprv_root` (where those pages are unmapped). However, line 295 passes `options(nomem, nostack, preserves_flags)`, unlike every other `mstatus.MPRV`-modifying `asm!` block in `bao1x-sv32-vault` (`trap.rs:147, 166, 223, 237`; `rram.rs:204, 209, 231`), which intentionally omit `nomem` so the compiler cannot reorder memory operations across the translation-mode change.
- **Minimal Exact Fix:**
  Change `trap.rs:295` from `options(nomem, nostack, preserves_flags)` to `options(nostack, preserves_flags)`.

---

### [LOW] `XAUD-05-R2-03`: `HardwareAdcBus` Is `Sync` with `&self` Non-Atomic RMW on `HW_UDMA_CTRL_CG` and Allows Safe `ADC_RX_CFG` Enable Against Stale `ADC_RX_SADDR`/`ADC_RX_SIZE`

- **Location:** `crates/bao1x-telemetry/src/adc.rs:119-219`
- **Root Cause:**
  1. `HardwareAdcBus` auto-implements `Sync` (its fields are `Option<fn(u32)>` and `usize`), while `AdcBus::write32(&self, ...)` performs a non-atomic read-modify-write on `HW_UDMA_CTRL_CG` (`adc.rs:207-209`) and exposes mutable DMA register writes through `&self`.
  2. Although `write32` blocks writing a bad `ADC_RX_SADDR` or `ADC_RX_SIZE > 4`, if hardware `ADC_RX_SADDR` or `ADC_RX_SIZE` still holds a stale reset or `boot1` value, a direct safe caller of `bus.write32(ADC_RX_CFG, RX_CFG_SIZE_32 | RX_CFG_EN)` before writing `ADC_RX_SADDR`/`ADC_RX_SIZE` could arm uDMA against that stale address/size.
- **Minimal Exact Fix:**
  1. Add `_not_sync: core::marker::PhantomData<*const ()>` (making `HardwareAdcBus: !Sync`, and optionally `unsafe impl Send for HardwareAdcBus {}`).
  2. In `HardwareAdcBus::write32`, whenever `addr == ADC_RX_CFG && (val & RX_CFG_EN) != 0`, verify `read_volatile(ADC_RX_SADDR) as usize == self.dma_buf_phys && read_volatile(ADC_RX_SIZE) <= 4` (or rewrite `ADC_RX_SADDR = self.dma_buf_phys` and clamp `ADC_RX_SIZE`) before enabling DMA.

---

### [LOW] `XAUD-05-R2-04`: Tight M-Mode Stack Headroom in `ECALL_NV_LOAD(CertBundle)` (`~12.8 KiB` Release / `>16 KiB` Debug Overflows Into `.m_bss`)

- **Location:**
  - `crates/bao1x-sv32-vault/link/bao1x_sv32_vault.x:30, 37-38` (`16 KiB` M-mode stack directly above `SRAM_M` `.m_data`/`.m_bss` with no guard page)
  - `crates/bao1x-sv32-vault/src/ecall.rs:751` (`buf = [0u8; 4064]`)
  - `crates/bao1x-sv32-vault/src/rram.rs:389-390` (`scratch_a = [0u8; 4064]`, `scratch_b = [0u8; 4064]`)
- **Root Cause:**
  `ECALL_NV_LOAD(CertBundle)` allocates a 4 KiB buffer in `dispatch_raw` and calls `nv_load_cert`, which allocates two more 4 KiB buffers (`scratch_a`, `scratch_b`) simultaneously on the 16 KiB M-mode stack (`~12.8 KiB` in release; `>18 KiB` in unoptimized/debug builds if match-arm buffers aren't overlapped, overflowing `_m_vault_stack_bottom` directly into `.m_bss` where vault keys reside).
- **Minimal Exact Fix:**
  Validate Slot A and Slot B headers/CRCs using a single 32-byte streaming CRC loop (or a single 4 KiB scratch buffer) in `nv_load_cert`, cutting peak M-mode stack usage by 8 KiB.

---

## Section 3: Baochip-1x Silicon Safety & Anti-Brick Re-Verification Matrix

| Hardware / Soundness Invariant | Wave 2 Status | Evidence |
|---|---|---|
| **ZERO `WFI` instructions** (`xous-core#843`) | **PASS** | Exhaustive grep confirms 0 `wfi` instructions across all 6 crates. |
| **ZERO reads of `RRC_CR` (`0x4000_0000`)** | **PASS** | Only `Bao1xRram` touches `0x4000_0000` via write-only full constants `0xFC00`/`0xFC02` (`rram.rs:117-118, 155, 164, 213`). |
| **`BLEP-002` (`SFR_CONFIG[7] == 0`) enforced end-to-end** | **PASS** | `BIO_BDMA` unmapped in S-mode (`XAUD-05-01`), `MmioBioBus` non-`Copy` + runtime assert (`XAUD-05-03`), `SafeSfrConfig` checked. |
| **`BLEP-003` write-only BIO SFRs never read** | **PASS** | `MmioBioBus::read_sfr` panics on `is_blep003_write_only`; `bao1x-telemetry` blacklists all 12 addresses. |
| **WDT armed as Instruction #1 (`0x4004_1000`)** | **PASS** | `bao1x-boot-rt/src/start.rs:38-64` unchanged; `silicon_wdt_feed` fenced (`trap.rs:225-230`). |
| **RRAM write floor `>= 0x603B_0000`, ceiling `< 0x603D_9000`** | **PASS** | Consistent across `bao1x.x:43`, `bao1x_sv32_vault.x:131`, and `bao1x-sv32-vault/src/lib.rs:113`. |
| **Sv32 `mprv_root` & `app_root` `<= 32 KiB`, `W^X`, `pt_sram` RO** | **PASS** | 5 tables (20 KiB) S-mode + 3 CoW tables (32 KiB total) M-mode `MPRV=1`, `pt_sram` RO in `mprv_root` & unmapped in `app_root`. |
| **USB DMA `fence iorw, iorw` & `dma_owned` tracking** | **PASS (modulo `XAUD-05-R2-01`)** | All TRB/Event/doorbell/buffer fences verified in `bao1x-usb-hs` & `bao1x-usb-ncm`; fix `ep0_*` init guard (`XAUD-05-R2-01`). |
