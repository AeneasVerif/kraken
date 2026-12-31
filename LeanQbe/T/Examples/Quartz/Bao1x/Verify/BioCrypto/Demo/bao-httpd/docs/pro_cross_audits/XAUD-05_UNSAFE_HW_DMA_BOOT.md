# XAUD-05: Exhaustive Audit of `unsafe` Rust, Inline Assembly, MMIO, DMA, Boot Runtime & Sv32 Vault (Part 1)

**Auditor:** XAUD-05 (Rust Soundness & Embedded Hardware Security Auditor)
**Mode:** Strictly Read-Only Source Audit
**Scope (6 Crates):**
1. `crates/bao1x-boot-rt/`
2. `crates/bao1x-usb-hs/`
3. `crates/bao1x-usb-ncm/`
4. `crates/bao1x-bio-loader/`
5. `crates/bao1x-telemetry/`
6. `crates/bao1x-sv32-vault/`

---

## Executive Summary

| Severity | Count | Finding IDs |
|---|---:|---|
| **CRITICAL** | 2 | `XAUD-05-01`, `XAUD-05-02` |
| **HIGH** | 4 | `XAUD-05-03`, `XAUD-05-04`, `XAUD-05-05`, `XAUD-05-06` |
| **MEDIUM** | 5 | `XAUD-05-07`, `XAUD-05-08`, `XAUD-05-09`, `XAUD-05-10`, `XAUD-05-11` |
| **LOW** | 3 | `XAUD-05-12`, `XAUD-05-13`, `XAUD-05-14` |
| **INFO** | 1 | `XAUD-05-15` (Silicon Safety & Anti-Brick Verification Matrix) |

---

## Detailed Findings

### [CRITICAL] `XAUD-05-01`: Mapping `BIO_BDMA` SFRs & IMEM (`0x5012_4000..0x5012_D000`) `R+W` into Untrusted S-mode Enables Complete Sv32 Key-Vault Bypass and Chip Bricking (`BLEP-002`)

- **Location:**
  - `crates/bao1x-sv32-vault/src/sv32.rs:178-181, 221, 539-547`
  - `crates/bao1x-sv32-vault/src/lib.rs:129-130`
  - `crates/bao1x-sv32-vault/src/audit.rs:59-116`
- **Root Cause:**
  `Sv32Layout::dabao_default()` sets `map_bio_bdma: true`, causing `Sv32TablePool::build_with_base_pa()` to map the entire BIO-BDMA peripheral aperture `0x5012_4000..0x5012_D000` with `PteFlags::MAP_RW` directly into the untrusted S-mode `httpd-tls` address space (`app_root`). This aperture includes:
  - `0x5012_4000`: `SFR_CTRL` (start/stop/restart BIO cores)
  - `0x5012_4008`: `SFR_CONFIG` (bit 7 = `DISABLE_FILTER_MEM`, which per **`BLEP-002`** disables **both** memory and peripheral DMA filters)
  - `0x5012_40E0..0x5012_40FC`: `SFR_FILTER_BASE/BOUNDS[0..3]`
  - `0x5012_5000..0x5012_8FFF`: `BIO IMEM0..3` (executable instruction RAM for all 4 PicoRV32 BIO cores)

  Because the 4 BIO PicoRV32 cores perform direct AXI/AHB DMA that **bypasses VexRiscv's Sv32 MMU**, exposing `0x5012_4000..0x5012_8FFF` to S-mode completely defeats both the Sv32 Key-Vault isolation and the Sv32 anti-brick boundary.
- **Concrete Exploit / Trigger:**
  From a compromised S-mode `httpd-tls` process (e.g., Heartbleed/RCE):
  1. Write `0x380` to `0x5012_4008` (`SFR_CONFIG[7] = 1`), disabling all BIO DMA filters (`BLEP-002`).
  2. Halt BIO Core 0 (`*(0x5012_4000 as *mut u32) = 0`), write a 6-instruction PicoRV32 DMA loop into `0x5012_5000` (`IMEM0`) that copies `0x603D_9000..0x603D_9FFF` (M-mode Key-Vault RRAM) and `0x6100_0000..0x6100_3FFF` (M-mode key SRAM) into `IFRAM0` (`0x5000_0000`), and start Core 0 (`*(0x5012_4000 as *mut u32) = 0x111`).
  3. Read the TLS leaf and ACME private keys directly from `0x5000_0000` in S-mode.
  4. Alternatively, have BIO Core 0 read `0x4000_0000` (`RRC_CR`) or write `0x4000_00F0` / `0x6000_0000` (`boot0`), permanently bricking the chip.
- **Minimal Concrete Fix:**
  1. Default `map_bio_bdma: false` in `Sv32Layout::dabao_default()` and **never** map `0x5012_4000..0x5012_8FFF` (BIO SFRs and IMEM) into S-mode.
  2. Keep BIO control, DMA filter programming, and IMEM loading strictly in M-mode (either pre-loaded before `enter_supervisor_mode` or via audited `ecall`s). If S-mode requires direct BIO data-plane access, map **only** `IFRAM0` mailbox (`0x5000_0000`) and (optionally) the page-mapped FIFO aliases `0x5012_9000..0x5012_CFFF`.
  3. Add `0x5012_4000..0x5012_9000` to `AuditPolicy::s_mode_policy` as a forbidden range.

---

### [CRITICAL] `XAUD-05-02`: `_m_vault_trap_entry` Does Not Reload `gp` (`x3`) Before Calling Rust M-mode Trap Handler & Corrupts `TrapFrame` on Nested M-mode Traps

- **Location:**
  - `crates/bao1x-sv32-vault/src/trap.rs:212-266`
  - `crates/bao1x-sv32-vault/link/bao1x_sv32_vault.x:97`
- **Root Cause:**
  1. `bao1x_sv32_vault.x:97` defines `PROVIDE(__global_pointer$ = . + 0x800);` for RISC-V linker relaxation (`gp`-relative addressing). On trap entry from S-mode, `_m_vault_trap_entry` saves `x3` (`gp`) at `2*4(sp)` and switches `sp` to `_m_vault_stack_top`, but **never reloads `gp`** before `call bao_sv32_trap_handler`. Any linker-relaxed global load/store in M-mode Rust code will dereference the S-mode-controlled `gp` register.
  2. `_m_vault_trap_entry` unconditionally resets `sp` via `la sp, _m_vault_stack_top; addi sp, sp, -144` without checking `mstatus.MPP`. If a synchronous exception occurs while already in M-mode (e.g., an `MPRV=1` page fault — see `XAUD-05-10`), the nested trap overwrites the active `TrapFrame` at `_m_vault_stack_top - 144`.
- **Concrete Exploit / Trigger:**
  A compromised S-mode sets `gp` (`x3`) to a crafted address (e.g., pointing into S-mode SRAM or `0x4000_0000 - offset`) and executes `ecall`. When `bao_sv32_trap_handler` executes any `gp`-relaxed static access, M-mode reads/writes attacker-chosen memory (hijacking `VaultMonitor` state or bricking via `RRC_CR`).
- **Minimal Concrete Fix:**
  After saving `x3` and `x5..x31` in `_m_vault_trap_entry`, reload `gp` under `.option norelax`:
  ```asm
      .option push
      .option norelax
      la      gp, __global_pointer$
      .option pop
  ```
  Additionally, inspect `mstatus.MPP` (`bits [12:11]`); if `MPP == 3` (trap originated in M-mode), branch to a dedicated non-returning fatal M-mode fault handler (triggering `soft_reboot_to_boot1` without feeding WDT) instead of overwriting the live `TrapFrame`.

---

### [HIGH] `XAUD-05-03`: `MmioBioBus` Derives `Clone, Copy`, Allowing Safe Code with `&BioController` to Bypass `BLEP-002` Filter Protection and Break Hardware Exclusivity

- **Location:**
  - `crates/bao1x-bio-loader/src/regs.rs:362-366, 416-425`
  - `crates/bao1x-bio-loader/src/controller.rs:118-120`
- **Root Cause:**
  `MmioBioBus::new_silicon()` is `unsafe` because it requires exclusive hardware ownership of BIO-BDMA MMIO (`0x5012_4000..0x5012_8FFF`). `BioController` wraps `MmioBioBus` to enforce `BLEP-002` (`SFR_CONFIG[7] == 0`), `BLEP-003` (`DmaFilterShadow`), and halted-core IMEM writes. However:
  1. `MmioBioBus` derives `Clone, Copy` (`regs.rs:362`).
  2. `BioController::bus(&self) -> &B` returns a shared reference to the inner `MmioBioBus` (`controller.rs:118`).
  3. `BioBus::write_sfr(&mut self, reg_offset, value)` is a **safe** method that does not reject `SFR_CONFIG[7]` (`BLEP-002`).
- **Concrete Exploit / Trigger (100% Safe Rust):**
  ```rust
  fn bypass_blep002(ctrl: &BioController<MmioBioBus>) {
      let mut raw_bus: MmioBioBus = *ctrl.bus(); // Copy from &MmioBioBus!
      raw_bus.write_sfr(offset::SFR_CONFIG, config_bits::DISABLE_FILTER_MEM); // BLEP-002!
      raw_bus.write_sfr(offset::SFR_FILTER_BASE_0_WO, 0x60000); // Expose RRAM to BIO!
  }
  ```
  This breaks the exclusive ownership invariant, desynchronizes `DmaFilterShadow`, allows concurrent IMEM writes while cores run, and disables hardware BIO DMA filters in safe Rust.
- **Minimal Concrete Fix:**
  1. Remove `Clone, Copy` from `#[derive(Debug)] pub struct MmioBioBus`.
  2. As defense-in-depth, enforce `assert!((value & config_bits::FORBIDDEN_FILTER_DISABLE_MASK) == 0)` inside `MmioBioBus::write_sfr` whenever `reg_offset == offset::SFR_CONFIG`.

---

### [HIGH] `XAUD-05-04`: Missing Hardware Memory Fences (`fence iorw, iorw`) Around Corigine USB-HS DMA Descriptors, Payload Buffers, and Doorbells

- **Location:**
  - `crates/bao1x-usb-hs/src/trb.rs:254, 277, 280, 324, 327, 378, 381, 438, 441, 491, 575, 616, 631, 665`
  - `crates/bao1x-usb-hs/src/udc.rs:145, 352, 354, 378, 383, 409, 414, 468, 475, 489, 520, 547, 553, 561, 570, 598, 890, 1068, 1153, 1162, 1193, 1203, 1232, 1259`
  - `crates/bao1x-usb-hs/src/se0.rs:41, 63, 79, 95, 114`
  - `crates/bao1x-usb-ncm/src/trb.rs:253, 275, 278, 326, 329, 380, 383, 440, 443, 493, 577, 618, 633, 667`
  - `crates/bao1x-usb-ncm/src/ncm.rs:297, 365, 367, 431, 436, 462, 467, 724, 922, 997, 1062, 1108, 1119, 1146, 1166, 1276, 1286`
  - `crates/bao1x-usb-ncm/src/se0.rs:41, 61, 77, 93, 112`
- **Root Cause:**
  Both `bao1x-usb-hs` and `bao1x-usb-ncm` use **only** `core::sync::atomic::compiler_fence(Ordering::SeqCst)` around DMA descriptor publication (`dplo/dphi/dw2` before `dw3` cycle bit), Link TRB cycle toggling, `EventTrb` cycle-bit polling (`dw3` before `dw0..dw2`), IFRAM1 TX payload writes, and `REG_DOORBELL` MMIO writes. On RV32IMAC, `compiler_fence` emits **zero instructions**. Under RISC-V RVWMO and with AHB/AXI interconnect write buffers between VexRiscv, IFRAM1 (`0x5002_0000`), and Corigine UDC MMIO (`0x5020_2400`), the UDC doorbell write or `dw3` cycle-bit write can become visible before payload or `dplo/dw2` writes drain to IFRAM1, causing stale/corrupt DMA transfers or `SYSTEM_ERR`.
- **Minimal Concrete Fix:**
  Add a shared `io_fence()` helper (identical to `bao1x-bio-loader/src/mailbox.rs:428-435`):
  ```rust
  #[inline(always)]
  pub(crate) fn io_fence() {
      core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
      #[cfg(target_arch = "riscv32")]
      unsafe {
          core::arch::asm!("fence iorw, iorw", options(nostack, preserves_flags));
      }
  }
  ```
  Replace all DMA/MMIO `compiler_fence(Ordering::SeqCst)` calls in `trb.rs`, `udc.rs`, `ncm.rs`, and `se0.rs` with `io_fence()`.

---

### [HIGH] `XAUD-05-05`: Safe `HardwareAdcBus` Allows Safe Rust to Overwrite Arbitrary `IFRAM0`/`IFRAM1` DMA Memory (USB/BIO Rings) and Clock-Gate UDMA

- **Location:** `crates/bao1x-telemetry/src/adc.rs:115-165`
- **Root Cause:**
  `HardwareAdcBus` has public fields (`pub dma_buf_phys: usize`, `pub delay_fn`), derives `Default, Clone, Copy`, and implements `AdcBus::write32(&self, addr, val)` as a **safe `&self` method** performing `core::ptr::write_volatile(addr as *mut u32, val)` on `HW_UDMA_CTRL_CG`, `UDMA_ADC` registers, and `self.dma_buf_phys`. Because `is_valid_ifram_dma_word()` accepts **any** 4-byte aligned address in `IFRAM0` (`0x5000_0000..0x5001_F000`) or `IFRAM1` (`0x5002_0000..0x5004_0000`), safe Rust code can overwrite live Corigine USB TRBs/NTB16 buffers, BIO `IframMailbox` state, or any `&'static [u8]` / `&'static mut [u8]` placed in `.ifram0`/`.ifram1`, violating Rust aliasing rules (instant UB) and corrupting DMA.
- **Concrete Exploit / Trigger (100% Safe Rust on `riscv32`):**
  ```rust
  let bus = HardwareAdcBus { delay_fn: None, dma_buf_phys: 0x5002_0000 }; // Corigine NCM RX ring!
  bus.write32(0x5002_0000, 0xDEAD_BEEF); // Overwrites live USB DMA buffer / aliases &[u8]
  bus.write32(HW_UDMA_CTRL_CG, 0);       // Disables all UDMA clocks
  ```
- **Minimal Concrete Fix:**
  Make `dma_buf_phys` private, remove `Default, Clone, Copy`, and require an `unsafe` constructor:
  ```rust
  pub struct HardwareAdcBus {
      delay_fn: Option<fn(u32)>,
      dma_buf_phys: usize,
  }
  impl HardwareAdcBus {
      /// # Safety
      /// Caller must guarantee exclusive ownership of `UDMA_ADC` and the 4-byte aligned
      /// IFRAM scratch word at `dma_buf_phys` for the lifetime of this bus.
      pub unsafe fn new(dma_buf_phys: usize, delay_fn: Option<fn(u32)>) -> Result<Self, AdcError> { ... }
  }
  ```

---

### [HIGH] `XAUD-05-06`: Safe Public `Bao1xRram` Enables Arbitrary Safe RRAM Overwrites (Overlapping XIP Code/Assets) + Stacked Borrows UB in `commit_commands`

- **Location:**
  - `crates/bao1x-sv32-vault/src/rram.rs:65-76, 97-98, 128-132, 226-252`
  - `crates/bao1x-sv32-vault/src/lib.rs:111`
  - `crates/bao1x-sv32-vault/link/bao1x_sv32_vault.x:131`
- **Root Cause:**
  1. **Safe Public Unit Struct:** `pub struct Bao1xRram;` (`rram.rs:98`) can be constructed in 100% safe Rust and implements `RramBackend::write_word32` for any 32-byte aligned address in `[0x6016_0000, 0x603D_9000)`. In `Sv32Layout::dabao_default()`, `0x6016_0000..0x6020_0000` is mapped `R+X` (`xip_assets`), and `bao1x_sv32_vault.x:131` allows firmware `.text`/`.rodata` up to `0x603C_0000`. Thus safe M-mode Rust can construct `Bao1xRram` and overwrite live XIP instructions or static `&'static [u8]` data (UB).
  2. **Stacked Borrows UB in `commit_commands` (`rram.rs:129-131`):**
     ```rust
     let mut scratch = [0u32; 2];
     let cr: u32 = scratch.as_mut_ptr() as u32;
     let page: u32 = scratch[1..].as_mut_ptr() as u32;
     ```
     `scratch[1..].as_mut_ptr()` creates a second `&mut` borrow of `scratch`, invalidating `cr`'s Stacked Borrows Unique tag before the inline `asm!` writes through `cr` on Pass 1.
- **Minimal Concrete Fix:**
  1. Give `Bao1xRram` a private field (`_private: ()`) and `pub const unsafe fn new() -> Self`.
  2. Tighten `hw::NV_RRAM_MIN_WRITE` from `0x6016_0000` to `hw::NV_CERT_SLOT_A` (`0x603C_0000`) so NV writes can never overlap firmware `.text`/`.rodata` or `xip_assets`.
  3. Derive both pointers from one raw pointer:
     ```rust
     let mut scratch = [0u32; 2];
     let base = scratch.as_mut_ptr();
     let cr = base as u32;
     let page = unsafe { base.add(1) } as u32;
     ```

---

### [MEDIUM] `XAUD-05-07`: Wrong `SYSCTRL_SFR_ICLKGR` Bit Mask (`0x80` Instead of `0x10`) Checked for Corigine UDC Clock Gate in `soft_reboot_to_boot1()`

- **Location:** `crates/bao1x-boot-rt/src/lib.rs:165, 192-199`
- **Root Cause:**
  `soft_reboot_to_boot1()` gates its `CORIGINE_USBCMD` (`0x5020_2420`) halt sequence on:
  ```rust
  if (reg_read(SYSCTRL_SFR_ICLKGR) & 0x80) != 0 { ... }
  ```
  Per `docs/telemetry/STATUS_REGISTERS.md:128` and `crates/bao1x-telemetry/src/regs.rs:105-106`, `SYSCTRL_SFR_ICLKGR[7]` (`0x80`) is **`BIO_BDMA`**, whereas **`UDC` is bit 4 (`0x10`)**.
- **Failure Scenario:**
  - If BIO is clocked (`bit 7 = 1`) while UDC is clock-gated (`bit 4 = 0`), `soft_reboot_to_boot1()` reads/writes unclocked `CORIGINE_USBCMD`, risking an AHB bus hang until WDT expires.
  - If UDC is clocked (`bit 4 = 1`) while BIO is off (`bit 7 = 0`), `soft_reboot_to_boot1()` skips halting UDC before resetting the SoC.
- **Minimal Concrete Fix:**
  Replace `& 0x80` with `& 0x10` (and define `pub const ICLKGR_UDC_BIT: u32 = 1 << 4;` in `bao1x-boot-rt/src/regs.rs`).

---

### [MEDIUM] `XAUD-05-08`: Non-Volatile Slices Over DMA-Shared IFRAM1 Memory & Safe `UdcBackend` DMA-Aliasing Hazard

- **Location:**
  - `crates/bao1x-usb-hs/src/udc.rs:652-655, 1063, 1315`
  - `crates/bao1x-usb-ncm/src/ncm.rs:722, 995, 1083-1098`
- **Root Cause:**
  1. Both USB drivers construct ordinary Rust slices (`&[u8]` / `&mut [u8]`) over uncached IFRAM1 DMA buffers via `core::slice::from_raw_parts(_mut)` and use non-volatile `copy_from_slice` / `pop_slice`. LLVM may elide, tear, or speculatively read/write through non-volatile references to DMA memory.
  2. In `bao1x-usb-ncm`, `CorigineHwBackend` implements `UdcBackend::rx_slot_slice(&self, slot)` and `tx_slot_slice_mut(&mut self, slot)` as **safe** methods without tracking whether `slot` is currently armed for hardware DMA. A direct caller of `CorigineHwBackend` can call `submit_bulk_out(0, 8192)` and then `rx_slot_slice(0)` in safe Rust, creating a `&[u8]` aliasing live hardware DMA writes (data race / UB).
- **Minimal Concrete Fix:**
  1. Copy to/from IFRAM1 staging buffers using volatile word/byte loops surrounded by `io_fence()` instead of `slice::from_raw_parts(_mut)` + `copy_from_slice`.
  2. Track `rx_dma_owned: [bool; NCM_RX_SLOTS]` / `tx_dma_owned: [bool; NCM_TX_SLOTS]` inside `CorigineHwBackend` (panicking or returning `Option` if a slot is hardware-owned), or mark `rx_slot_slice`/`tx_slot_slice_mut` `unsafe` on `UdcBackend`.

---

### [MEDIUM] `XAUD-05-09`: `validate_s_mode_buffer` Accepts Mapped MMIO Peripheral Pages, Allowing S-mode to Trigger Non-Volatile Byte-Width `memcpy` on MMIO Registers from M-mode

- **Location:**
  - `crates/bao1x-sv32-vault/src/sv32.rs:675-703`
  - `crates/bao1x-sv32-vault/src/ecall.rs:461-491, 602-763`
- **Root Cause:**
  `Sv32TablePool::validate_s_mode_buffer()` only checks that every 4 KiB page in `[va, va + len)` is mapped with `V|R` (or `V|R|W`) in `app_root`. Because S-mode `app_root` maps `UDMA`, `IOX`, `CORIGINE_USB`, `IRQARRAY`, `TICKTIMER`, and `TIMER0` as `MAP_RW`, a malicious S-mode caller can pass any of those MMIO addresses to `ECALL_SIGN_TLS13_HS`, `ECALL_SIGN_ACME_JWS`, `ECALL_NV_STORE_CERT`, or `ECALL_NV_LOAD`. M-mode's `SiliconSModeMemory` then executes `core::ptr::copy_nonoverlapping` (non-volatile byte accesses) across 32-bit-only MMIO registers.
- **Minimal Concrete Fix:**
  Record the allowed S-mode RAM ranges (S-mode stacks + `s_data`, optionally `IFRAM0`/`IFRAM1`) in `Sv32TablePool` and require `validate_s_mode_buffer()` to reject any page outside S-mode RAM (i.e., reject all MMIO apertures).

---

### [MEDIUM] `XAUD-05-10`: `mprv_root` Omits `pt_sram`, Causing Page Fault if `VaultMonitor::dispatch_raw` Runs Under `with_mprv_satp`

- **Location:**
  - `crates/bao1x-sv32-vault/src/sv32.rs:594-629`
  - `crates/bao1x-sv32-vault/src/trap.rs:124-157`
- **Root Cause:**
  `build_mprv_vault_table()` does not map `layout.pt_sram_start..layout.pt_sram_end` (`0x6100_8000..0x6101_0000`) into `mprv_root`. If the M-mode trap handler wraps `VaultMonitor::dispatch_raw(&pool, ...)` in `with_mprv_satp(mprv_satp, app_satp, ...)`, `pool.validate_s_mode_buffer()` reads `pool.tables` in `pt_sram` while `MPRV=1`, immediately triggering a load page fault in M-mode (which re-enters `_m_vault_trap_entry` and triggers `XAUD-05-02`'s nested-trap corruption!). Additionally, `with_mprv_satp` does not clear `mstatus.MIE` or document `MIE == 0` as a `# Safety` precondition.
- **Minimal Concrete Fix:**
  Either map `pt_sram` as `PteFlags::MAP_RO` in `mprv_root` (updating `AuditPolicy::mprv_vault_policy` to allow RO `pt_sram` while keeping it non-writable), or document and enforce that `pool.validate_s_mode_buffer` runs prior to `with_mprv_satp`. Also add `MIE == 0` to `with_mprv_satp`'s `# Safety` contract (or save/clear/restore `MIE`).

---

### [MEDIUM] `XAUD-05-11`: `silicon_soft_reboot_boot1()` Omits Corigine UDC Halt & Dabao `PC13` 200 ms SE0 Disconnect; `silicon_wdt_feed()` Missing Fence; Both Are Safe `pub fn`s

- **Location:** `crates/bao1x-sv32-vault/src/trap.rs:162-191`
- **Root Cause:**
  1. `silicon_soft_reboot_boot1()` clears `AOBUREG[1].warm_boot` and writes `SYSCTRL_SFR_RCURST0 = 0x55AA` without halting Corigine UDC (`ICLKGR[4]`) or asserting Dabao `PC13` (`SE0`) LOW for ~200 ms. Per `BAO1X_ERRATA_AND_ISSUES.md` §2 P1-1.1, omitting the `PC13` SE0 pulse causes the USB host to miss the disconnect and fail to re-enumerate `boot1`.
  2. `silicon_wdt_feed()` omits `fence iorw, iorw` between unlocking `WDT_LOCK` (`0x4004_1C00`) and writing `WDT_INTCLR` (`0x4004_100C`).
  3. Both functions are `pub fn` (safe) despite requiring M-mode (`MPRV=0`) and executing raw volatile MMIO writes.
- **Minimal Concrete Fix:**
  Mark both `pub unsafe fn`, add `fence iorw, iorw` after `WDT_LOCK` unlock and before re-lock in `silicon_wdt_feed()`, and replicate the full UDC-halt (`ICLKGR[4]`) + `PC13` 200 ms SE0 disconnect + spin-fallback sequence from `bao1x-boot-rt::soft_reboot_to_boot1()`.

---

### [LOW] `XAUD-05-12`: `heap_region()` Derives `*mut u8` from Immutable 1-Byte `static _sheap: u8`

- **Location:** `crates/bao1x-boot-rt/src/lib.rs:128-137`
- **Root Cause:**
  `unsafe extern "C" { static _sheap: u8; static _eheap: u8; }` declares `_sheap` as a 1-byte immutable `static`. Casting `core::ptr::addr_of!(_sheap) as *mut u8` yields a pointer whose provenance is a 1-byte read-only object; writing to the entire heap through it violates strict provenance / LLVM object-size assumptions.
- **Minimal Concrete Fix:**
  Declare `static mut _sheap: core::cell::UnsafeCell<u8>;` (or use `core::ptr::addr_of_mut!(_sheap)` on `static mut _sheap: [u8; 0]`, or expose provenance via `addr_of!(_sheap) as usize` and `core::ptr::with_exposed_provenance_mut`).

---

### [LOW] `XAUD-05-13`: Safe `pub fn` MMIO Wrappers in `bao1x-boot-rt` Lack `#[cfg(target_arch = "riscv32")]` Guards

- **Location:**
  - `crates/bao1x-boot-rt/src/lib.rs:98, 171` (`early_init`, `soft_reboot_to_boot1`)
  - `crates/bao1x-boot-rt/src/wdt.rs:55, 62, 71, 91, 104, 116, 123`
  - `crates/bao1x-boot-rt/src/se0.rs:22, 51`
  - `crates/bao1x-boot-rt/src/sram_trim.rs:109`
  - `crates/bao1x-boot-rt/src/duart.rs:18`
  - `crates/bao1x-boot-rt/src/timer.rs:25, 123`
  - `crates/bao1x-boot-rt/src/clocks.rs:87`
- **Root Cause:**
  Unlike `Duart::write_byte` and `TickTimer::raw_ms` (which guard raw MMIO with `#[cfg(target_arch = "riscv32")]`), these safe `pub fn`s unconditionally dereference hardcoded physical addresses (`0x4004_1000`, `0x5012_F000`, etc.) on all targets. Calling any of them from safe host test code causes immediate UB / SIGSEGV.
- **Minimal Concrete Fix:**
  Add `#[cfg(target_arch = "riscv32")]` guards (with safe no-op/zero stubs on non-`riscv32`), matching `Duart::write_byte` and `TickTimer::raw_ms`.

---

### [LOW] `XAUD-05-14`: `Bao1xRram::cache_flush()` Missing Leading `fence iorw, iorw`

- **Location:** `crates/bao1x-sv32-vault/src/rram.rs:111-123`
- **Root Cause:**
  `Bao1xRram::cache_flush()` emits `fence.i; .word 0x500F; 4×nop` without a preceding `fence iorw, iorw` (unlike `bao1x-boot-rt/src/lib.rs:76-85`). Adding `fence iorw, iorw` before `fence.i` ensures all prior MMIO/RRAM writes complete before cache invalidation.
- **Minimal Concrete Fix:**
  Prepend `"fence iorw, iorw",` to the `asm!` block in `Bao1xRram::cache_flush()`.

---

### [INFO] `XAUD-05-15`: Baochip-1x Silicon Safety, Anti-Brick & Soundness Verification Matrix

| Invariant / Primitive | Status | Evidence |
|---|---|---|
| **ZERO `WFI` instructions** (`xous-core#843`) | **PASS** | Exhaustive grep across all 6 crates confirms 0 `wfi` instructions emitted. |
| **ZERO reads of `RRC_CR` (`0x4000_0000`)** | **PASS** | `Bao1xRram` writes full constants `0xFC00`/`0xFC02` only (`rram.rs:195`, `137`, `146`); all other 5 crates never access `0x4000_0000`. |
| **ZERO direct `SFR_CONFIG[7]` (`BLEP-002`) writes** | **PASS (with caveats)** | `bao1x-bio-loader` `SafeSfrConfig` rejects bits 6 & 7. **Caveat:** Bypassable via `XAUD-05-01` (S-mode `BIO_BDMA` mapping) and `XAUD-05-03` (`MmioBioBus: Copy`). |
| **WDT armed as Instruction #1** | **PASS** | `bao1x-boot-rt/src/start.rs:38-64` masks IRQs and arms `WDT @ 0x4004_1000` (`0x4131_4CF0`, 25 s / 50 s hard reset) before `gp`, `sp`, `.bss`, `.data`, clocks, or USB. |
| **`bootwait = Enable` preserved** | **PASS** | Zero writes to IFR (`0x6040_0000`) or `BootWaitCoding`; `soft_reboot_to_boot1` clears `AOBUREG[1].warm_boot` (bit 1). |
| **RRAM write bounds (`[0x6006_0000, 0x603B_0000)`)** | **PASS (with note)** | `bao1x.x` hard-asserts `_sidata >= 0x6006_0300` and `_image_end <= 0x603B_0000`. `bao1x-sv32-vault` NV writes target `0x603C_0000..0x603D_4000` (inside reserved Vault/NV window `< 0x603D_9000` KeyVault / `< 0x603D_A000` OWC/ACL); see `XAUD-05-06` to tighten min write from `0x6016_0000` to `0x603C_0000`. |
| **`StaticSlot<T>` & `StaticBuf<T>` soundness** | **PASS** | `bao1x-boot-rt/src/static_slot.rs`: `Sync` requires `T: Send`, methods require `&'static self` (preventing drop-after-take), and `AtomicBool::swap(true, Ordering::AcqRel)` guarantees at most one `&'static mut T`. |
| **BIO `IframMailbox` & `BLEP-003` shadow** | **PASS** | `bao1x-bio-loader/src/mailbox.rs`: uses `addr_of!`/`addr_of_mut!` + volatile reads/writes + `fence iorw, iorw`, validates buffers against `DmaFilterShadow`, never reads write-only `BLEP-003` SFRs. |
| **Telemetry `HardwareBus` RO whitelist** | **PASS** | `bao1x-telemetry/src/bus.rs`: enforces disjoint whitelist/blacklist, guards BIO/USB reads on `CGU_ICLKGR[7]`/`[4]`, never reads absent `mhpmcounter3..31` CSRs. |
